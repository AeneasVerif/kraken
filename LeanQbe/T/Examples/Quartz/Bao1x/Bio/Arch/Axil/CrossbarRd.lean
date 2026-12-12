/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO 1×2 AXI4-Lite Read Crossbar (`axil_crossbar_rd`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd`)

Quartz model of `axil_crossbar_rd.v` specialised to `/axil_demux/axil_crossbar_rd_inst`:
- `S_COUNT = 1`, `M_COUNT = 2`, `DATA_WIDTH = 32`, `ADDR_WIDTH = 32`
- `S_ACCEPT = 16` (`FIFO_ADDR_WIDTH = 5`, 32-entry response FIFO, 6-bit pointers)
- `M_ISSUE = {16, 16}` (`FIFO_ADDR_WIDTH = 5`, 6-bit pointers; `fifo_select[31:0]` unread for
  `S_COUNT = 1` and removed by synthesis: 32 FF × 2 masters = 64 FF removed)
- `M_BASE_ADDR = {32'h6000_0000, 32'h4000_0000}`, `M_ADDR_WIDTH = {32'd29, 32'd29}`
- `S_AR_REG_TYPE = 0`, `S_R_REG_TYPE = 2` (`USE_ECO = 1`, `71` FF)
- `M_AR_REG_TYPE = {1, 1}` (`37` FF each), `M_R_REG_TYPE = {0, 0}`

## State Reconciliation (`263` FF exact)
- Local `s_ifaces_0` FIFO: `80` FF (`fifo_select[31:0]` 32 + `fifo_decerr[31:0]` 32 +
  `fifo_wr_ptr_reg` 6 + `fifo_rd_ptr_reg` 6 + `fifo_rd_select_reg` 1 + `fifo_rd_decerr_reg` 1 +
  `fifo_rd_valid_reg` 1 + `fifo_half_full_reg` 1)
- Local `m_ifaces_{0,1}` FIFOs: `2 × 13 = 26` FF (`fifo_wr_ptr_reg` 6 + `fifo_rd_ptr_reg` 6 +
  `fifo_half_full_reg` 1; `fifo_select[31:0]` removed by synthesis since `S_COUNT = 1`)
  - Total local FF: `80 + 26 = 106` FF (matches `ff_inventory.txt` line 472)
- Sub-instances:
  - `s_ifaces_0__addr_inst`: `6` FF (`CrossbarAddrRdState`)
  - `s_ifaces_0__reg_inst`: `71` FF (`AxilRSkidSliceState`, ECO #13)
  - `m_ifaces_{0,1}__a_arb_inst`: `2 × 3 = 6` FF (`Arbiter1State`, sync reset)
  - `m_ifaces_{0,1}__reg_inst`: `2 × 37 = 74` FF (`AxilAddrSimpleSliceState`)
- Total subtree: `106 + 6 + 71 + 6 + 74 = 263` FF (exact match with `ff_inventory.txt`).

## Reset Style
All local FIFOs, `sAddr`, `sReg`, and `m{0,1}.reg` (`257` FF) use **asynchronous active-high
`rst`** clearing to `0`. The two master arbiters `m{0,1}.arb` (`6` FF) use **synchronous
active-high `rst`** clearing to `0`.

## Silicon Erratum (R95 P0-10): `DECERR` Does Not Gate `int_axil_rready`
In both Baochip-1x's upstream RTL (`axil_crossbar_rd.v:299`:
`assign int_axil_rready[m*M_COUNT +: M_COUNT] = (r_valid && m_axil_rready_mux) << r_select;`)
and the fabricated gate-level netlist (`U178`/`U179`/`U201` for `int_m_axil_rready[0..1]`,
`U129` for `m_ifaces_0__fifo_rd_ptr_reg` clock-gate enable), `int_axil_rready` is **NOT**
gated by `!fifo_rd_decerr_reg`. Under pipelined interleaved mapped + unmapped reads, silicon
spuriously asserts `m{0,1}.rready = 1` on the `DECERR` beat and can pop a pipelined master
response (`qCrossbarRd_decerr_rready_erratum`, reachable from `crossbarRdResetState`).
Baochip-1x BIO is immune because `/prv_axil` (`picorv32_axi_adapter`) is single-outstanding
(`CrossbarRdConservation.qCrossbarRd_single_outstanding_immune`, discharged in closed loop by
`AdapterCrossbarBridge.qAdapterCrossbar_discharges_single_outstanding_immunity`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. FIFO & Per-Master Sub-Steppers -/

/-- Slave-side response-routing FIFO step (`S_ACCEPT = 16`, `FIFO_ADDR_WIDTH = 5`, `80` FF).
Async active-high `rst` clears all 80 flops to `0`. -/
@[expose] def stepSlaveRespFifo {var fn}
    (rst wrEn wrSel wrDecerr rdEn : QExpr var fn .bool)
    (st : QExpr var fn CrossbarSlaveRespFifoState.qtype) :
    QEExpr var fn CrossbarSlaveRespFifoState.qtype :=
  (quartz|
    let s := $st
    let wrIdx := s.fifo_wr_ptr_reg[4:0]
    let rdIdx := s.fifo_rd_ptr_reg[4:0]
    let notEmpty := s.fifo_rd_ptr_reg != s.fifo_wr_ptr_reg
    let doPop := notEmpty && (!s.fifo_rd_valid_reg || $rdEn)
    let selUpd := s.fifo_select[wrIdx := $wrSel]
    let decUpd := s.fifo_decerr[wrIdx := $wrDecerr]
    let diff := s.fifo_wr_ptr_reg - s.fifo_rd_ptr_reg
    let halfFullNext := diff[5] || diff[4]
    if $rst then default
    else
      { fifo_wr_ptr_reg    := if $wrEn then s.fifo_wr_ptr_reg + 1#6 else s.fifo_wr_ptr_reg
      , fifo_rd_ptr_reg    := if doPop then s.fifo_rd_ptr_reg + 1#6 else s.fifo_rd_ptr_reg
      , fifo_select        := if $wrEn then selUpd else s.fifo_select
      , fifo_decerr        := if $wrEn then decUpd else s.fifo_decerr
      , fifo_rd_select_reg := if doPop then s.fifo_select[rdIdx] else s.fifo_rd_select_reg
      , fifo_rd_decerr_reg := if doPop then s.fifo_decerr[rdIdx] else s.fifo_rd_decerr_reg
      , fifo_rd_valid_reg  := if doPop then true else (s.fifo_rd_valid_reg && !$rdEn)
      , fifo_half_full_reg := halfFullNext : CrossbarSlaveRespFifoState })

/-- Master-side response-tracking FIFO step (`M_ISSUE = 16`, `FIFO_ADDR_WIDTH = 5`, `13` FF).
Async active-high `rst` clears all 13 flops to `0`. -/
@[expose] def stepMasterFifo {var fn}
    (rst wrEn rdEn : QExpr var fn .bool)
    (st : QExpr var fn CrossbarMasterFifoState.qtype) :
    QEExpr var fn CrossbarMasterFifoState.qtype :=
  (quartz|
    let s := $st
    let diff := s.fifo_wr_ptr_reg - s.fifo_rd_ptr_reg
    let halfFullNext := diff[5] || diff[4]
    if $rst then default
    else
      { fifo_wr_ptr_reg    := if $wrEn then s.fifo_wr_ptr_reg + 1#6 else s.fifo_wr_ptr_reg
      , fifo_rd_ptr_reg    := if $rdEn then s.fifo_rd_ptr_reg + 1#6 else s.fifo_rd_ptr_reg
      , fifo_half_full_reg := halfFullNext : CrossbarMasterFifoState })

/-- Per-master read interface step (`m_ifaces[n]`, `53` FF = `13` fifo + `3` arb + `37` reg). -/
@[expose] def stepCrossbarRdMaster {var fn}
    (rst : QExpr var fn .bool)
    (sAr : QExpr var fn AxilAddr.qtype)
    (intArValid intRReady : QExpr var fn .bool)
    (mRsp : QExpr var fn AxilRdRsp.qtype)
    (st : QExpr var fn CrossbarRdMasterState.qtype) :
    QEExpr var fn (.pair CrossbarRdMasterState.qtype (.pair .bool AxilRdReq.qtype)) :=
  (quartz|
    let s := $st
    let mr := $mRsp
    let aGrant := s.arb.grant_reg
    let aGval  := s.arb.grant_valid_reg
    let aGenc  := s.arb.grant_encoded_reg
    let arRdyMux := s.reg.s_axil_aready_reg
    let arValMux := $intArValid && aGval
    let intArRdy := !aGenc && aGval && arRdyMux
    let aReq := $intArValid && !aGrant && !s.fifo.fifo_half_full_reg
    let aAck := aGrant && $intArValid && arRdyMux
    let fifoWrEn := arValMux && arRdyMux && aGval
    let fifoRdEn := mr.r.valid && $intRReady
    let fifoNext := $stepMasterFifo($rst, fifoWrEn, fifoRdEn, s.fifo)
    let (arbNext, _) := $stepArbiter1(s.arb,
      { rst := $rst, request := aReq, acknowledge := aAck : Arbiter1In })
    let arIn : AxilAddr := { addr := ($sAr).addr, prot := ($sAr).prot, valid := arValMux }
    let (regNext, (_, mArOut)) := $stepAddrSimpleSlice($rst, arIn, mr.arready, s.reg)
    let stNext : CrossbarRdMasterState := { fifo := fifoNext, arb := arbNext, reg := regNext }
    let mReqOut : AxilRdReq := { ar := mArOut, rready := $intRReady }
    (stNext, (intArRdy, mReqOut)))

/-- Single-cycle step of the 1×2 AXI4-Lite read crossbar (`263` FF). -/
@[expose] def stepCrossbarRd {var fn}
    (st : QExpr var fn CrossbarRdState.qtype)
    (inp : QExpr var fn CrossbarRdIn.qtype) :
    QEExpr var fn (.pair CrossbarRdState.qtype CrossbarRdOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let aSel := s.sAddr.m_select_reg
    let aVal := s.sAddr.m_axil_avalid_reg
    let intArVal0 := aVal && !aSel
    let intArVal1 := aVal && aSel
    let rSel := s.sFifo.fifo_rd_select_reg
    let rDec := s.sFifo.fifo_rd_decerr_reg
    let rVal := s.sFifo.fifo_rd_valid_reg
    let mRRdyMux := s.sReg.m_axil_rready_reg
    let rDataMux := if rDec then 0#32
                    else if rSel then i.m1.r.data else i.m0.r.data
    let rRespMux := if rDec then 0b11#2
                    else if rSel then i.m1.r.resp else i.m0.r.resp
    let rValMux  := (if rDec then true
                     else if rSel then i.m1.r.valid else i.m0.r.valid) && rVal
    let intRRdy0 := rVal && mRRdyMux && !rSel
    let intRRdy1 := rVal && mRRdyMux && rSel
    let fifoRdEn := rValMux && mRRdyMux && rVal
    let fifoWrEn := s.sAddr.m_rc_valid_reg && !s.sFifo.fifo_half_full_reg
    let m0Res := $stepCrossbarRdMaster(i.rst, i.s.ar, intArVal0, intRRdy0, i.m0, s.m0)
    let m1Res := $stepCrossbarRdMaster(i.rst, i.s.ar, intArVal1, intRRdy1, i.m1, s.m1)
    let mAreRdy := if aSel then (m1Res.2).1 else (m0Res.2).1
    let addrIn : CrossbarAddrIn :=
      { rst := i.rst, s_axil_a := i.s.ar, m_axil_aready := mAreRdy,
        m_wc_ready := true, m_rc_ready := !s.sFifo.fifo_half_full_reg }
    let sAddrRes := $stepCrossbarAddrRd(s.sAddr, addrIn)
    let sFifoNext :=
      $stepSlaveRespFifo(i.rst, fifoWrEn, s.sAddr.m_select_reg, s.sAddr.m_decerr_reg,
        fifoRdEn, s.sFifo)
    let rMuxIn : AxilR := { data := rDataMux, resp := rRespMux, valid := rValMux }
    let sRegRes := $stepRSkidSliceEco13(i.rst, rMuxIn, i.s.rready, s.sReg)
    let stNext : CrossbarRdState :=
      { sFifo := sFifoNext, sAddr := sAddrRes.1, sReg := sRegRes.1,
        m0 := m0Res.1, m1 := m1Res.1 }
    let outVal : CrossbarRdOut :=
      { s := { arready := (sAddrRes.2).s_axil_aready, r := (sRegRes.2).2 },
        m0 := (m0Res.2).2, m1 := (m1Res.2).2 }
    (stNext, outVal))

/-- Standalone `QSeqModule` for `/axil_demux/axil_crossbar_rd_inst` (`263` FF). -/
@[expose] def qCrossbarRd :
    QSeqModule CrossbarRdIn.qtype CrossbarRdState.qtype CrossbarRdOut.qtype :=
  mkSeq "axil_crossbar_rd_1x2" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepCrossbarRd(st, inp))

/-! ## 2. Reset State, Well-Formedness & Exact Flop Count (`<= std3`) -/

/-- Canonical reset state of `CrossbarSlaveRespFifoState` (`80` FF cleared to `0`). -/
@[expose] def slaveRespFifoResetState : CrossbarSlaveRespFifoState :=
  { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6
  , fifo_select := QVec.replicate 32 0#1, fifo_decerr := QVec.replicate 32 0#1
  , fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := 0#1
  , fifo_rd_valid_reg := 0#1, fifo_half_full_reg := 0#1 }

/-- Canonical reset state of `CrossbarMasterFifoState` (`13` FF cleared to `0`). -/
@[expose] def masterFifoResetState : CrossbarMasterFifoState :=
  { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6, fifo_half_full_reg := 0#1 }

/-- Canonical reset state of `CrossbarRdMasterState` (`53` FF cleared to `0`). -/
@[expose] def crossbarRdMasterResetState : CrossbarRdMasterState :=
  { fifo := masterFifoResetState
  , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
  , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
              m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 } }

/-- Canonical reset state of `qCrossbarRd` (all `263` flip-flops cleared to `0`). -/
@[expose] def crossbarRdResetState : CrossbarRdState :=
  { sFifo := slaveRespFifoResetState
  , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
               m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
  , sReg  := { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
               s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32,
               temp_s_axil_rresp_reg := 0#2, temp_s_axil_rvalid_reg := 0#1 }
  , m0    := crossbarRdMasterResetState
  , m1    := crossbarRdMasterResetState }

/-- Exact silicon async-reset overlay for `CrossbarRdState` (`257` async-clear + `6` preserved
sync-reset-only arbiter flops). -/
@[expose] def crossbarRdAsyncRst {var fn}
    (st : QExpr var fn CrossbarRdState.qtype) : QEExpr var fn CrossbarRdState.qtype :=
  (quartz|
    let s := $st
    let clr : CrossbarRdState := default
    { clr with
      m0 := { clr.m0 with arb := s.m0.arb }
    , m1 := { clr.m1 with arb := s.m1.arb } })

/-- PHOAS well-formedness certificate for `qCrossbarRd` (`<= std3`). -/
theorem qCrossbarRd_wf : qCrossbarRd.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Exact state bitwidth & zero-padding proof for `qCrossbarRd` (`263` FF). -/
theorem qCrossbarRd_dims :
    CrossbarRdState.qtype.size = 263 ∧
    CrossbarRdState.qtype.hasNoPadding = true ∧
    CrossbarSlaveRespFifoState.qtype.size +
      2 * CrossbarMasterFifoState.qtype.size = 106 ∧
    CrossbarSlaveRespFifoState.qtype.size +
      CrossbarAddrRdState.qtype.size +
      AxilRSkidSliceState.qtype.size +
      2 * CrossbarRdMasterState.qtype.size = 263 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Pure Functional Step Specification & Equivalence (`<= std3`) -/

/-- Pure Lean specification of `stepSlaveRespFifo`. -/
@[expose] def slaveRespFifoSpec (rst wrEn wrSel wrDecerr rdEn : BitVec 1)
    (st : CrossbarSlaveRespFifoState) : CrossbarSlaveRespFifoState :=
  if rst == 1#1 then slaveRespFifoResetState
  else
    let wrIdx := (st.fifo_wr_ptr_reg.extractLsb' 0 5).toNat
    let rdIdx := (st.fifo_rd_ptr_reg.extractLsb' 0 5).toNat
    let notEmpty := st.fifo_rd_ptr_reg != st.fifo_wr_ptr_reg
    let doPop := notEmpty && ((st.fifo_rd_valid_reg == 0#1) || (rdEn == 1#1))
    let diff := st.fifo_wr_ptr_reg - st.fifo_rd_ptr_reg
    let halfFullNext :=
      BitVec.ofBool ((diff.extractLsb' 5 1 == 1#1) || (diff.extractLsb' 4 1 == 1#1))
    { fifo_wr_ptr_reg    := if wrEn == 1#1 then st.fifo_wr_ptr_reg + 1#6 else st.fifo_wr_ptr_reg
    , fifo_rd_ptr_reg    := if doPop then st.fifo_rd_ptr_reg + 1#6 else st.fifo_rd_ptr_reg
    , fifo_select        := if wrEn == 1#1 then st.fifo_select.modify wrIdx (fun _ => wrSel)
                            else st.fifo_select
    , fifo_decerr        := if wrEn == 1#1 then st.fifo_decerr.modify wrIdx (fun _ => wrDecerr)
                            else st.fifo_decerr
    , fifo_rd_select_reg := if doPop then st.fifo_select.getD 0#1 rdIdx else st.fifo_rd_select_reg
    , fifo_rd_decerr_reg := if doPop then st.fifo_decerr.getD 0#1 rdIdx else st.fifo_rd_decerr_reg
    , fifo_rd_valid_reg  := BitVec.ofBool (if doPop then true
                              else (st.fifo_rd_valid_reg == 1#1) && (rdEn == 0#1))
    , fifo_half_full_reg := halfFullNext }

/-- Pure Lean specification of `stepMasterFifo`. -/
@[expose] def masterFifoSpec (rst wrEn rdEn : BitVec 1)
    (st : CrossbarMasterFifoState) : CrossbarMasterFifoState :=
  if rst == 1#1 then { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6, fifo_half_full_reg := 0#1 }
  else
    let diff := st.fifo_wr_ptr_reg - st.fifo_rd_ptr_reg
    let halfFullNext :=
      BitVec.ofBool ((diff.extractLsb' 5 1 == 1#1) || (diff.extractLsb' 4 1 == 1#1))
    { fifo_wr_ptr_reg    := if wrEn == 1#1 then st.fifo_wr_ptr_reg + 1#6 else st.fifo_wr_ptr_reg
    , fifo_rd_ptr_reg    := if rdEn == 1#1 then st.fifo_rd_ptr_reg + 1#6 else st.fifo_rd_ptr_reg
    , fifo_half_full_reg := halfFullNext }

/-- Pure Lean specification of `stepCrossbarRdMaster`. -/
@[expose] def crossbarRdMasterSpec (rst : BitVec 1) (sAr : AxilAddr)
    (intArValid intRReady : BitVec 1) (mRsp : AxilRdRsp)
    (st : CrossbarRdMasterState) : CrossbarRdMasterState × BitVec 1 × AxilRdReq :=
  let aGrant := st.arb.grant_reg == 1#1
  let aGval  := st.arb.grant_valid_reg == 1#1
  let aGenc  := st.arb.grant_encoded_reg == 1#1
  let arRdyMux := st.reg.s_axil_aready_reg == 1#1
  let iAv := intArValid == 1#1
  let arValMux := iAv && aGval
  let intArRdy := !aGenc && aGval && arRdyMux
  let aReq := iAv && !aGrant && (st.fifo.fifo_half_full_reg == 0#1)
  let aAck := aGrant && iAv && arRdyMux
  let fifoWrEn := arValMux && arRdyMux && aGval
  let fifoRdEn := (mRsp.r.valid == 1#1) && (intRReady == 1#1)
  let fifoNext := masterFifoSpec rst (BitVec.ofBool fifoWrEn) (BitVec.ofBool fifoRdEn) st.fifo
  let arbNext  := (arbiter1StepSpec st.arb
    { rst := rst, request := BitVec.ofBool aReq, acknowledge := BitVec.ofBool aAck }).1
  let (regNext, _, mArOut) := addrSimpleSliceSpec rst
    { addr := sAr.addr, prot := sAr.prot, valid := BitVec.ofBool arValMux } mRsp.arready st.reg
  ({ fifo := fifoNext, arb := arbNext, reg := regNext },
   BitVec.ofBool intArRdy,
   { ar := mArOut, rready := intRReady })

/-- Pure Lean specification of one `qCrossbarRd` cycle (`263` FF). -/
@[expose] def crossbarRdStepSpec (st : CrossbarRdState) (inp : CrossbarRdIn) :
    CrossbarRdState × CrossbarRdOut :=
  let aSel := st.sAddr.m_select_reg == 1#1
  let aVal := st.sAddr.m_axil_avalid_reg == 1#1
  let intArVal0 := BitVec.ofBool (aVal && !aSel)
  let intArVal1 := BitVec.ofBool (aVal && aSel)
  let rSel := st.sFifo.fifo_rd_select_reg == 1#1
  let rDec := st.sFifo.fifo_rd_decerr_reg == 1#1
  let rVal := st.sFifo.fifo_rd_valid_reg == 1#1
  let mRRdyMux := st.sReg.m_axil_rready_reg == 1#1
  let rDataMux := if rDec then 0#32
                  else if rSel then inp.m1.r.data else inp.m0.r.data
  let rRespMux := if rDec then 0b11#2
                  else if rSel then inp.m1.r.resp else inp.m0.r.resp
  let rValMux  := (if rDec then true
                   else if rSel then inp.m1.r.valid == 1#1 else inp.m0.r.valid == 1#1) && rVal
  let intRRdy0 := BitVec.ofBool (rVal && mRRdyMux && !rSel)
  let intRRdy1 := BitVec.ofBool (rVal && mRRdyMux && rSel)
  let fifoRdEn := BitVec.ofBool (rValMux && mRRdyMux && rVal)
  let fifoWrEn := BitVec.ofBool
    ((st.sAddr.m_rc_valid_reg == 1#1) && (st.sFifo.fifo_half_full_reg == 0#1))
  let (m0Next, intArRdy0, m0Out) :=
    crossbarRdMasterSpec inp.rst inp.s.ar intArVal0 intRRdy0 inp.m0 st.m0
  let (m1Next, intArRdy1, m1Out) :=
    crossbarRdMasterSpec inp.rst inp.s.ar intArVal1 intRRdy1 inp.m1 st.m1
  let mAreRdy := if aSel then intArRdy1 else intArRdy0
  let addrIn : CrossbarAddrIn :=
    { rst := inp.rst, s_axil_a := inp.s.ar, m_axil_aready := mAreRdy,
      m_wc_ready := 1#1, m_rc_ready := BitVec.ofBool (st.sFifo.fifo_half_full_reg == 0#1) }
  let (sAddrNext, sAddrOut) := crossbarAddrRdSpec st.sAddr addrIn
  let sFifoNext := slaveRespFifoSpec inp.rst fifoWrEn st.sAddr.m_select_reg st.sAddr.m_decerr_reg
    fifoRdEn st.sFifo
  let rMuxIn : AxilR := { data := rDataMux, resp := rRespMux, valid := BitVec.ofBool rValMux }
  let (sRegNext, _, sROut) := rSkidSliceEco13Spec inp.rst rMuxIn inp.s.rready st.sReg
  ({ sFifo := sFifoNext, sAddr := sAddrNext, sReg := sRegNext, m0 := m0Next, m1 := m1Next },
   { s := { arready := sAddrOut.s_axil_aready, r := sROut }, m0 := m0Out, m1 := m1Out })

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

/-- Exact step equivalence for `stepMasterFifo` (`13` FF). -/
theorem stepMasterFifo_eq (rst wrEn rdEn : BitVec 1) (st : CrossbarMasterFifoState) :
    (stepMasterFifo (.const rst) (.const wrEn) (.const rdEn) (.const st.toQ)).interp =
      (masterFifoSpec rst wrEn rdEn st).toQ := by
  rcases st with ⟨wp, rp, hf⟩
  dsimp only [stepMasterFifo]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun diff hdiff =>
    qLet (P := fun x => x = _) (fun halfFullNext hhf => ?_)))
  subst s
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarMasterFifoState.toQ] at hdiff hhf
  simp only [bv1_or_spec] at hhf
  subst hdiff; subst hhf
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases wrEn with rfl | rfl <;> rcases bv1_cases rdEn with rfl | rfl <;> rfl
  · rfl

/-- Arbitrary-`QExpr` wrapper for `stepMasterFifo_eq`. -/
theorem stepMasterFifo_interp
    (rstE wrEnE rdEnE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn CrossbarMasterFifoState.qtype) :
    (stepMasterFifo rstE wrEnE rdEnE stE).interp =
      (masterFifoSpec rstE.interp wrEnE.interp rdEnE.interp
        (CrossbarMasterFifoState.ofQ stE.interp)).toQ := by
  have h := stepMasterFifo_eq rstE.interp wrEnE.interp rdEnE.interp
    (CrossbarMasterFifoState.ofQ stE.interp)
  rw [CrossbarMasterFifoState.toQ_ofQ] at h
  exact h

/-- Exact step equivalence for `stepSlaveRespFifo` (`80` FF). -/
theorem stepSlaveRespFifo_eq (rst wrEn wrSel wrDecerr rdEn : BitVec 1)
    (st : CrossbarSlaveRespFifoState) :
    (stepSlaveRespFifo (.const rst) (.const wrEn) (.const wrSel) (.const wrDecerr)
      (.const rdEn) (.const st.toQ)).interp =
      (slaveRespFifoSpec rst wrEn wrSel wrDecerr rdEn st).toQ := by
  rcases st with ⟨wp, rp, fsel, fdec, rds, rdd, rdv, hf⟩
  dsimp only [stepSlaveRespFifo]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun wrIdx hwrIdx =>
    qLet (P := fun x => x = _) (fun rdIdx hrdIdx =>
    qLet (P := fun x => x = _) (fun notEmpty hne =>
    qLet (P := fun x => x = _) (fun doPop hpop =>
    qBind (P := fun x => x = _) (fun selUpd hselUpd =>
    qBind (P := fun x => x = _) (fun decUpd hdecUpd =>
    qLet (P := fun x => x = _) (fun diff hdiff =>
    qLet (P := fun x => x = _) (fun halfFullNext hhf => ?_)))))))))
  subst s
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarSlaveRespFifoState.toQ] at hwrIdx hrdIdx hne hpop hdiff hhf
  simp only [bv1_and_spec, bv1_or_spec, bv1_isZero_spec,
    bv1_ofBool_eq_one] at hne hpop hhf
  have hNeEq : notEmpty = BitVec.ofBool (rp != wp) := by
    rw [hne]; cases h : (rp == wp) <;> simp [bne, h]
  have hPopEq : doPop = BitVec.ofBool ((rp != wp) && ((rdv == 0#1) || (rdEn == 1#1))) := by
    rw [hpop, hNeEq]; rcases bv1_cases rdv with rfl | rfl <;> simp [bv1_ofBool_eq_one]
  subst hwrIdx; subst hrdIdx; subst hNeEq; subst hPopEq; subst hdiff; subst hhf
  subst hselUpd; subst hdecUpd
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases wrEn with rfl | rfl <;>
      rcases bv1_cases rdEn with rfl | rfl <;>
      rcases bv1_cases rdv with rfl | rfl <;>
      cases hneB : (rp != wp) <;>
      (dsimp only [QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt,
        QUnop.interp, QBinop.interp, CrossbarSlaveRespFifoState.toQ];
       simp only [slaveRespFifoSpec, hneB, Bool.false_and, Bool.true_and, Bool.true_or,
        Bool.or_true, beq_self_eq_true, bv1_ofBool_true, bv1_ofBool_false, bv1_and_spec,
        bv1_isZero_spec, bv1_ne_zero_eq_beq1, bv1_ofBool_eq_one, ↓reduceIte]; rfl)
  · simp only [slaveRespFifoSpec]; rfl

/-- Arbitrary-`QExpr` wrapper for `stepSlaveRespFifo_eq`. -/
theorem stepSlaveRespFifo_interp
    (rstE wrEnE wrSelE wrDecE rdEnE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn CrossbarSlaveRespFifoState.qtype) :
    (stepSlaveRespFifo rstE wrEnE wrSelE wrDecE rdEnE stE).interp =
      (slaveRespFifoSpec rstE.interp wrEnE.interp wrSelE.interp wrDecE.interp rdEnE.interp
        (CrossbarSlaveRespFifoState.ofQ stE.interp)).toQ := by
  have h := stepSlaveRespFifo_eq rstE.interp wrEnE.interp wrSelE.interp wrDecE.interp rdEnE.interp
    (CrossbarSlaveRespFifoState.ofQ stE.interp)
  rw [CrossbarSlaveRespFifoState.toQ_ofQ] at h
  exact h

/-- Arbitrary-`QExpr` wrapper for `stepArbiter1`. -/
theorem stepArbiter1_interp
    (stE : QExpr QType.interp QType.interpFn Arbiter1State.qtype)
    (inpE : QExpr QType.interp QType.interpFn Arbiter1In.qtype) :
    (stepArbiter1 stE inpE).interp =
      let p := arbiter1StepSpec (Arbiter1State.ofQ stE.interp) (Arbiter1In.ofQ inpE.interp)
      (p.1.toQ, p.2.toQ) := by
  have h := qArbiter1_step_eq (Arbiter1State.ofQ stE.interp) (Arbiter1In.ofQ inpE.interp)
  rw [Arbiter1State.toQ_ofQ, Arbiter1In.toQ_ofQ] at h
  have h1 := congrArg (fun p => Arbiter1State.toQ p.1) h
  have h2 := congrArg (fun p => Arbiter1Out.toQ p.2) h
  simp only [Arbiter1State.toQ_ofQ, Arbiter1Out.toQ_ofQ] at h1 h2
  exact Prod.ext h1 h2

/-- Arbitrary-`QExpr` wrapper for `stepAddrSimpleSlice`. -/
theorem stepAddrSimpleSlice_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (sAddrE : QExpr QType.interp QType.interpFn AxilAddr.qtype)
    (mReadyE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn AxilAddrSimpleSliceState.qtype) :
    (stepAddrSimpleSlice rstE sAddrE mReadyE stE).interp =
      let p := addrSimpleSliceSpec rstE.interp (AxilAddr.ofQ sAddrE.interp) mReadyE.interp
                 (AxilAddrSimpleSliceState.ofQ stE.interp)
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  have h := stepAddrSimpleSlice_eq rstE.interp (AxilAddr.ofQ sAddrE.interp) mReadyE.interp
    (AxilAddrSimpleSliceState.ofQ stE.interp)
  rw [AxilAddr.toQ_ofQ, AxilAddrSimpleSliceState.toQ_ofQ] at h
  have h1 := congrArg (fun p => AxilAddrSimpleSliceState.toQ p.1) h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => AxilAddr.toQ p.2.2) h
  simp only [AxilAddrSimpleSliceState.toQ_ofQ, AxilAddr.toQ_ofQ] at h1 h21 h22
  exact Prod.ext h1 (Prod.ext h21 h22)

/-- Arbitrary-`QExpr` wrapper for `stepRSkidSliceEco13`. -/
theorem stepRSkidSliceEco13_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (mRE : QExpr QType.interp QType.interpFn AxilR.qtype)
    (sReadyE : QExpr QType.interp QType.interpFn .bool)
    (stE : QExpr QType.interp QType.interpFn AxilRSkidSliceState.qtype) :
    (stepRSkidSliceEco13 rstE mRE sReadyE stE).interp =
      let p := rSkidSliceEco13Spec rstE.interp (AxilR.ofQ mRE.interp) sReadyE.interp
                 (AxilRSkidSliceState.ofQ stE.interp)
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  have h := stepRSkidSliceEco13_eq rstE.interp (AxilR.ofQ mRE.interp) sReadyE.interp
    (AxilRSkidSliceState.ofQ stE.interp)
  rw [AxilR.toQ_ofQ, AxilRSkidSliceState.toQ_ofQ] at h
  have h1 := congrArg (fun p => AxilRSkidSliceState.toQ p.1) h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => AxilR.toQ p.2.2) h
  simp only [AxilRSkidSliceState.toQ_ofQ, AxilR.toQ_ofQ] at h1 h21 h22
  exact Prod.ext h1 (Prod.ext h21 h22)

/-- Arbitrary-`QExpr` wrapper for `stepCrossbarAddrRd`. -/
theorem stepCrossbarAddrRd_interp
    (stE : QExpr QType.interp QType.interpFn CrossbarAddrRdState.qtype)
    (inpE : QExpr QType.interp QType.interpFn CrossbarAddrIn.qtype) :
    (stepCrossbarAddrRd stE inpE).interp =
      let p := crossbarAddrRdSpec (CrossbarAddrRdState.ofQ stE.interp)
                 (CrossbarAddrIn.ofQ inpE.interp)
      (p.1.toQ, p.2.toQ) := by
  have h := qCrossbarAddrRd_step_eq
    (CrossbarAddrRdState.ofQ stE.interp) (CrossbarAddrIn.ofQ inpE.interp)
  rw [CrossbarAddrRdState.toQ_ofQ, CrossbarAddrIn.toQ_ofQ] at h
  have h1 := congrArg (fun p => CrossbarAddrRdState.toQ p.1) h
  have h2 := congrArg (fun p => CrossbarAddrOut.toQ p.2) h
  simp only [CrossbarAddrRdState.toQ_ofQ, CrossbarAddrOut.toQ_ofQ] at h1 h2
  exact Prod.ext h1 h2

/-- Exact step equivalence for `stepCrossbarRdMaster` (`53` FF). -/
theorem stepCrossbarRdMaster_eq (rst : BitVec 1) (sAr : AxilAddr)
    (intArValid intRReady : BitVec 1) (mRsp : AxilRdRsp) (st : CrossbarRdMasterState) :
    (stepCrossbarRdMaster (.const rst) (.const sAr.toQ) (.const intArValid)
      (.const intRReady) (.const mRsp.toQ) (.const st.toQ)).interp =
      let p := crossbarRdMasterSpec rst sAr intArValid intRReady mRsp st
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  rcases st with ⟨fifo, ⟨ag, agv, age⟩, reg⟩
  rcases sAr with ⟨sa, sp, sv⟩
  rcases mRsp with ⟨marr, ⟨mrd, mrr, mrv⟩⟩
  dsimp only [stepCrossbarRdMaster]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun mr hmr =>
    qLet (P := fun x => x = _) (fun aGrant haGrant =>
    qLet (P := fun x => x = _) (fun aGval haGval =>
    qLet (P := fun x => x = _) (fun aGenc haGenc =>
    qLet (P := fun x => x = _) (fun arRdyMux harRdy =>
    qLet (P := fun x => x = _) (fun arValMux harVal =>
    qLet (P := fun x => x = _) (fun intArRdy hintArRdy =>
    qLet (P := fun x => x = _) (fun aReq haReq =>
    qLet (P := fun x => x = _) (fun aAck haAck =>
    qLet (P := fun x => x = _) (fun fifoWrEn hfw =>
    qLet (P := fun x => x = _) (fun fifoRdEn hfr =>
    qBind (P := fun x => x = _) (fun fifoNext hfifoNext =>
    qBind (P := fun x => x = _) (fun arbRes harbRes =>
    qBind (P := fun x => x = _) (fun arIn harIn =>
    qBind (P := fun x => x = _) (fun regRes hregRes =>
    qBind (P := fun x => x = _) (fun stNext hstNext =>
    qBind (P := fun x => x = _) (fun mReqOut hmReqOut => ?_))))))))))))))))))
  subst s; subst mr
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarRdMasterState.toQ, Arbiter1State.toQ, AxilAddrSimpleSliceState.toQ,
    CrossbarMasterFifoState.toQ, AxilRdRsp.toQ, AxilR.toQ] at haGrant haGval haGenc harRdy harVal
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarRdMasterState.toQ, Arbiter1State.toQ, AxilAddrSimpleSliceState.toQ,
    CrossbarMasterFifoState.toQ, AxilRdRsp.toQ, AxilR.toQ] at hintArRdy haReq haAck hfw hfr
  simp only [bv1_and_spec] at harVal
  simp only [bv1_and_spec, bv1_isZero_spec, bv1_ofBool_eq_one] at hintArRdy haReq haAck hfw hfr
  subst aGrant; subst aGval; subst aGenc; subst arRdyMux
  have hArV : arValMux = BitVec.ofBool ((intArValid == 1#1) && (agv == 1#1)) := by
    rw [harVal]
  have hIntR : intArRdy = BitVec.ofBool
      (!(age == 1#1) && (agv == 1#1) && (reg.s_axil_aready_reg == 1#1)) := by
    rw [hintArRdy]; simp [Bool.and_assoc]
  have hReqEq : aReq = BitVec.ofBool
      ((intArValid == 1#1) && !(ag == 1#1) && (fifo.fifo_half_full_reg == 0#1)) := by
    rw [haReq]; rcases bv1_cases fifo.fifo_half_full_reg with h | h <;> simp [h]
  have hAckEq : aAck = BitVec.ofBool
      ((ag == 1#1) && (intArValid == 1#1) && (reg.s_axil_aready_reg == 1#1)) := by
    rw [haAck]; simp [Bool.and_assoc]
  have hFwEq : fifoWrEn = BitVec.ofBool
      (((intArValid == 1#1) && (agv == 1#1)) && (reg.s_axil_aready_reg == 1#1) &&
       (agv == 1#1)) := by
    rw [hfw, hArV]; simp [bv1_ofBool_eq_one, Bool.and_assoc]
  have hFrEq : fifoRdEn = BitVec.ofBool ((mrv == 1#1) && (intRReady == 1#1)) := by
    rw [hfr]
  subst hArV; subst hIntR; subst hReqEq; subst hAckEq; subst hFwEq; subst hFrEq
  rw [stepMasterFifo_interp] at hfifoNext
  simp only [qeexpr_interp_bind] at harbRes
  rw [stepArbiter1_interp] at harbRes
  rw [stepAddrSimpleSlice_interp] at hregRes
  simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarRdMasterState.toQ,
    CrossbarMasterFifoState.ofQ_toQ, Arbiter1State.ofQ_toQ, AxilAddrSimpleSliceState.ofQ_toQ,
    AxilRdRsp.toQ, AxilAddr.toQ] at hfifoNext harbRes hregRes
  have hArInOf : AxilAddr.ofQ arIn =
      { addr := sa, prot := sp, valid := BitVec.ofBool ((intArValid == 1#1) && (agv == 1#1)) } := by
    rw [harIn]; rfl
  rw [hArInOf] at hregRes
  subst hfifoNext; subst harbRes; subst hregRes; subst hstNext; subst hmReqOut
  rfl

/-- Arbitrary-`QExpr` wrapper for `stepCrossbarRdMaster_eq`. -/
theorem stepCrossbarRdMaster_interp
    (rstE : QExpr QType.interp QType.interpFn .bool)
    (sArE : QExpr QType.interp QType.interpFn AxilAddr.qtype)
    (intArValidE intRReadyE : QExpr QType.interp QType.interpFn .bool)
    (mRspE : QExpr QType.interp QType.interpFn AxilRdRsp.qtype)
    (stE : QExpr QType.interp QType.interpFn CrossbarRdMasterState.qtype) :
    (stepCrossbarRdMaster rstE sArE intArValidE intRReadyE mRspE stE).interp =
      let p := crossbarRdMasterSpec rstE.interp (AxilAddr.ofQ sArE.interp)
                 intArValidE.interp intRReadyE.interp
                 (AxilRdRsp.ofQ mRspE.interp) (CrossbarRdMasterState.ofQ stE.interp)
      (p.1.toQ, (p.2.1, p.2.2.toQ)) := by
  have h := stepCrossbarRdMaster_eq rstE.interp (AxilAddr.ofQ sArE.interp)
    intArValidE.interp intRReadyE.interp (AxilRdRsp.ofQ mRspE.interp)
    (CrossbarRdMasterState.ofQ stE.interp)
  rw [AxilAddr.toQ_ofQ, AxilRdRsp.toQ_ofQ, CrossbarRdMasterState.toQ_ofQ] at h
  exact h

/-- Exact single-step equivalence between `qCrossbarRd.stepFn` and `crossbarRdStepSpec`. -/
theorem qCrossbarRd_step_eq (st : CrossbarRdState) (inp : CrossbarRdIn) :
    let res := qCrossbarRd.stepFn st.toQ inp.toQ
    (CrossbarRdState.ofQ res.1, CrossbarRdOut.ofQ res.2) = crossbarRdStepSpec st inp := by
  have hQ : qCrossbarRd.stepFn st.toQ inp.toQ =
      let p := crossbarRdStepSpec st inp; (p.1.toQ, p.2.toQ) := by
    rcases st with ⟨sFifo, sAddr, sReg, m0, m1⟩
    rcases inp with ⟨rst, ⟨sAr, sRr⟩, m0In, m1In⟩
    dsimp only [qCrossbarRd, mkSeq, qseq_stepFn_eq, QFns.interp, stepCrossbarRd]
    refine qLet (P := fun x => x = _) (fun st0 hst0 =>
      qLet (P := fun x => x = _) (fun inp0 hinp0 =>
      qLet (P := fun x => x = _) (fun s hs =>
      qLet (P := fun x => x = _) (fun i hi =>
      qLet (P := fun x => x = _) (fun aSel haSel =>
      qLet (P := fun x => x = _) (fun aVal haVal =>
      qLet (P := fun x => x = _) (fun intArVal0 hintArVal0 =>
      qLet (P := fun x => x = _) (fun intArVal1 hintArVal1 =>
      qLet (P := fun x => x = _) (fun rSel hrSel =>
      qLet (P := fun x => x = _) (fun rDec hrDec =>
      qLet (P := fun x => x = _) (fun rVal hrVal =>
      qLet (P := fun x => x = _) (fun mRRdyMux hmRRdy =>
      qLet (P := fun x => x = _) (fun rDataMux hrData =>
      qLet (P := fun x => x = _) (fun rRespMux hrResp =>
      qLet (P := fun x => x = _) (fun rValMux hrValM =>
      qLet (P := fun x => x = _) (fun intRRdy0 hintRRdy0 =>
      qLet (P := fun x => x = _) (fun intRRdy1 hintRRdy1 =>
      qLet (P := fun x => x = _) (fun fifoRdEn hfr =>
      qLet (P := fun x => x = _) (fun fifoWrEn hfw =>
      qBind (P := fun x => x = _) (fun m0Res hm0Res =>
      qBind (P := fun x => x = _) (fun m1Res hm1Res =>
      qLet (P := fun x => x = _) (fun mAreRdy hmAreRdy =>
      qBind (P := fun x => x = _) (fun addrIn haddrIn =>
      qBind (P := fun x => x = _) (fun sAddrRes hsAddrRes =>
      qBind (P := fun x => x = _) (fun sFifoNext hsFifoNext =>
      qBind (P := fun x => x = _) (fun rMuxIn hrMuxIn =>
      qBind (P := fun x => x = _) (fun sRegRes hsRegRes =>
      qBind (P := fun x => x = _) (fun stNext hstNext =>
      qBind (P := fun x => x = _) (fun outVal houtVal =>
        ?_)))))))))))))))))))))))))))))
    dsimp only [QExpr.interp, QPath.get] at hst0 hinp0
    subst st0; subst inp0; subst s; subst i
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
      CrossbarRdState.toQ, CrossbarRdIn.toQ, CrossbarAddrRdState.toQ,
      CrossbarSlaveRespFifoState.toQ, AxilRSkidSliceState.toQ, AxilRdRsp.toQ,
      AxilR.toQ] at haSel haVal hintArVal0 hintArVal1 hrSel hrDec hrVal
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
      CrossbarRdState.toQ, CrossbarRdIn.toQ, CrossbarAddrRdState.toQ,
      CrossbarSlaveRespFifoState.toQ, AxilRSkidSliceState.toQ, AxilRdRsp.toQ,
      AxilR.toQ] at hmRRdy hrData hrResp hrValM hintRRdy0 hintRRdy1 hfr hfw
    simp only [bv1_and_spec, bv1_isZero_spec] at hintArVal0 hintArVal1
    simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_isZero_spec,
      bv1_ofBool_eq_one] at hrData hrResp hrValM hintRRdy0 hintRRdy1 hfr hfw
    subst aSel; subst aVal; subst rSel; subst rDec; subst rVal; subst mRRdyMux
    have hAv0 : intArVal0 = BitVec.ofBool
        ((sAddr.m_axil_avalid_reg == 1#1) && !(sAddr.m_select_reg == 1#1)) := by
      rw [hintArVal0]; simp [bv1_ofBool_eq_one]
    have hAv1 : intArVal1 = BitVec.ofBool
        ((sAddr.m_axil_avalid_reg == 1#1) && (sAddr.m_select_reg == 1#1)) := by
      rw [hintArVal1]
    have hRvM : rValMux = BitVec.ofBool
        ((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if (sFifo.fifo_rd_select_reg == 1#1) = true
               then m1In.r.valid == 1#1 else m0In.r.valid == 1#1) &&
         (sFifo.fifo_rd_valid_reg == 1#1)) := by
      rw [hrValM]
      rcases bv1_cases sFifo.fifo_rd_decerr_reg with h | h <;>
        rcases bv1_cases sFifo.fifo_rd_select_reg with h2 | h2 <;>
        (simp [h, h2] <;> rfl)
    have hRr0 : intRRdy0 = BitVec.ofBool
        ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
         !(sFifo.fifo_rd_select_reg == 1#1)) := by
      rw [hintRRdy0]; simp [Bool.and_assoc]
    have hRr1 : intRRdy1 = BitVec.ofBool
        ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
         (sFifo.fifo_rd_select_reg == 1#1)) := by
      rw [hintRRdy1]; simp [Bool.and_assoc]
    have hFrEq : fifoRdEn = BitVec.ofBool
        (((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
           else if (sFifo.fifo_rd_select_reg == 1#1) = true
                then m1In.r.valid == 1#1 else m0In.r.valid == 1#1) &&
          (sFifo.fifo_rd_valid_reg == 1#1)) &&
         (sReg.m_axil_rready_reg == 1#1) && (sFifo.fifo_rd_valid_reg == 1#1)) := by
      rw [hfr, hRvM]; simp [bv1_ofBool_eq_one, Bool.and_assoc]
    have hFwEq : fifoWrEn = BitVec.ofBool
        ((sAddr.m_rc_valid_reg == 1#1) && (sFifo.fifo_half_full_reg == 0#1)) := by
      rw [hfw]; rcases bv1_cases sFifo.fifo_half_full_reg with h | h <;> simp [h]
    subst hAv0; subst hAv1; subst hrData; subst hrResp
    subst hRvM; subst hRr0; subst hRr1; subst hFrEq; subst hFwEq
    rw [stepCrossbarRdMaster_interp] at hm0Res hm1Res
    rw [stepCrossbarAddrRd_interp] at hsAddrRes
    rw [stepSlaveRespFifo_interp] at hsFifoNext
    rw [stepRSkidSliceEco13_interp] at hsRegRes
    simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarRdState.toQ,
      CrossbarRdIn.toQ, AxilRdReq.toQ, AxilAddr.ofQ_toQ, AxilRdRsp.ofQ_toQ,
      CrossbarRdMasterState.ofQ_toQ] at hm0Res hm1Res
    simp only [QExpr.interp, QPath.get, QType.structGetAt, CrossbarRdState.toQ,
      CrossbarRdIn.toQ, CrossbarSlaveRespFifoState.ofQ_toQ, AxilRSkidSliceState.ofQ_toQ,
      CrossbarAddrRdState.toQ] at hsAddrRes hsFifoNext hsRegRes
    subst hm0Res; subst hm1Res
    have hAreEq : mAreRdy =
        if (sAddr.m_select_reg == 1#1) = true then
          (crossbarRdMasterSpec rst sAr
            (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && (sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
              (sFifo.fifo_rd_select_reg == 1#1)))
            m1In m1).2.1
        else
          (crossbarRdMasterSpec rst sAr
            (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && !(sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
              !(sFifo.fifo_rd_select_reg == 1#1)))
            m0In m0).2.1 := by
      rw [hmAreRdy]; simp only [QExpr.interp, QPath.get, bv1_ne_zero_eq_beq1]
    subst hAreEq
    have hAddrInOf : CrossbarAddrIn.ofQ addrIn =
        { rst := rst, s_axil_a := sAr
        , m_axil_aready :=
            if (sAddr.m_select_reg == 1#1) = true then
              (crossbarRdMasterSpec rst sAr
                (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && (sAddr.m_select_reg == 1#1)))
                (BitVec.ofBool
                  ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
                   (sFifo.fifo_rd_select_reg == 1#1)))
                m1In m1).2.1
            else
              (crossbarRdMasterSpec rst sAr
                (BitVec.ofBool ((sAddr.m_axil_avalid_reg == 1#1) && !(sAddr.m_select_reg == 1#1)))
                (BitVec.ofBool
                  ((sFifo.fifo_rd_valid_reg == 1#1) && (sReg.m_axil_rready_reg == 1#1) &&
                   !(sFifo.fifo_rd_select_reg == 1#1)))
                m0In m0).2.1
        , m_wc_ready := 1#1
        , m_rc_ready := BitVec.ofBool (sFifo.fifo_half_full_reg == 0#1) } := by
      rw [haddrIn]; rfl
    have hRMuxOf : AxilR.ofQ rMuxIn =
        { data := if (sFifo.fifo_rd_decerr_reg == 1#1) = true then 0#32
                  else if (sFifo.fifo_rd_select_reg == 1#1) = true then m1In.r.data else m0In.r.data
        , resp := if (sFifo.fifo_rd_decerr_reg == 1#1) = true then 3#2
                  else if (sFifo.fifo_rd_select_reg == 1#1) = true then m1In.r.resp else m0In.r.resp
        , valid := BitVec.ofBool
            ((if (sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if (sFifo.fifo_rd_select_reg == 1#1) = true
                   then m1In.r.valid == 1#1 else m0In.r.valid == 1#1) &&
             (sFifo.fifo_rd_valid_reg == 1#1)) } := by
      rw [hrMuxIn]; rfl
    rw [hAddrInOf] at hsAddrRes
    rw [hRMuxOf] at hsRegRes
    subst hsAddrRes; subst hsFifoNext; subst hsRegRes
    subst hstNext; subst houtVal
    rfl
  dsimp only
  rw [hQ]
  simp only [CrossbarRdState.ofQ_toQ, CrossbarRdOut.ofQ_toQ]

/-! ## 4b. 6-Bit Modular Pointer Arithmetic Helpers -/

theorem bv6_sub_pos {wp rp : BitVec 6} (h : rp ≠ wp) : 0 < (wp - rp).toNat := by
  have hne : wp.toNat ≠ rp.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq.symm)
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  rw [BitVec.toNat_sub]; omega

theorem bv6_add1_sub_eq (wp rp : BitVec 6) : (wp + 1#6) - rp = (wp - rp) + 1#6 := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv6_add1_sub_add1 (wp rp : BitVec 6) : (wp + 1#6) - (rp + 1#6) = wp - rp := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv6_sub_add1_toNat {wp rp : BitVec 6} (h : rp ≠ wp) :
    (wp - (rp + 1#6)).toNat = (wp - rp).toNat - 1 := by
  have hne : wp.toNat ≠ rp.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq.symm)
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv6_add1_sub_le (wp rp : BitVec 6) :
    ((wp + 1#6) - rp).toNat ≤ (wp - rp).toNat + 1 := by
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv6_add1_sub_toNat {wp rp : BitVec 6} (h : (wp - rp).toNat < 32) :
    ((wp + 1#6) - rp).toNat = (wp - rp).toNat + 1 := by
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

theorem bv6_rp_add_diff (wp rp : BitVec 6) :
    rp + BitVec.ofNat 6 (wp - rp).toNat = wp := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 := wp.isLt; have hlt2 := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv6_rp_add_succ (rp : BitVec 6) (d : Nat) :
    rp + BitVec.ofNat 6 (d + 1) = (rp + 1#6) + BitVec.ofNat 6 d := by
  apply BitVec.eq_of_toNat_eq
  have hlt := rp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem bv6_rp_add1_add_diff_sub1 {wp rp : BitVec 6} {d : Nat}
    (hLast : d + 1 = (wp - rp).toNat) :
    (rp + 1#6) + BitVec.ofNat 6 d = wp := by
  rw [← bv6_rp_add_succ, hLast, bv6_rp_add_diff]

/-! ## 5. All-Trace Read Address Routing & BDMA Isolation Safety Theorems (`<= std3`) -/

/-- Standard AXI4-Lite slave AR channel stability: while `rst = 0`, `s.ar.valid = 1`, and
`s.arready = 0`, the master holds `s.ar.valid = 1` and `s.ar.addr` unchanged on the next cycle. -/
@[expose] def axilRdAddrStable (s0 : CrossbarRdState) (inputs : Nat → CrossbarRdIn) : Prop :=
  ∀ k, (inputs k).rst = 0#1 →
    (inputs k).s.ar.valid = 1#1 →
    (CrossbarRdOut.ofQ (qCrossbarRd.outAt s0.toQ (fun i => (inputs i).toQ) k)).s.arready = 0#1 →
    (inputs (k + 1)).s.ar.valid = 1#1 ∧ (inputs (k + 1)).s.ar.addr = (inputs k).s.ar.addr

/-- Inductive routing isolation invariant for `qCrossbarRd`. -/
@[expose] def crossbarRdIsoInv (st : CrossbarRdState) (curAr : AxilAddr) : Prop :=
  (st.m0.reg.m_axil_avalid_reg = 1#1 → inPeriWindow st.m0.reg.m_axil_aaddr_reg = true) ∧
  (st.m1.reg.m_axil_avalid_reg = 1#1 → inMemWindow st.m1.reg.m_axil_aaddr_reg = true) ∧
  (st.sAddr.m_axil_avalid_reg = 1#1 →
    st.sAddr.state_reg = 1#1 ∧
    st.sAddr.s_axil_aready_reg = 0#1 ∧
    curAr.valid = 1#1 ∧
    (st.sAddr.m_select_reg = 0#1 → inPeriWindow curAr.addr = true) ∧
    (st.sAddr.m_select_reg = 1#1 → inMemWindow curAr.addr = true))

/-- Single-step preservation of `crossbarRdIsoInv` under AXI4-Lite AR stability. -/
theorem crossbarRdIsoInv_step (st : CrossbarRdState) (inp nextInp : CrossbarRdIn)
    (hInv : crossbarRdIsoInv st inp.s.ar)
    (hStable : inp.rst = 0#1 → inp.s.ar.valid = 1#1 → st.sAddr.s_axil_aready_reg = 0#1 →
      nextInp.s.ar.valid = 1#1 ∧ nextInp.s.ar.addr = inp.s.ar.addr) :
    crossbarRdIsoInv (crossbarRdStepSpec st inp).1 nextInp.s.ar := by
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  rcases hInv with ⟨hM0, hM1, hSA⟩
  rcases bv1_cases inp.rst with hRst | hRst
  · refine ⟨?_, ?_, ?_⟩
    · intro hv
      simp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst] at hv ⊢
      rcases bv1_cases st.m0.reg.s_axil_aready_reg with hSr | hSr
      · simp only [hSr] at hv ⊢
        rcases bv1_cases inp.m0.arready with hMr | hMr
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
      simp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst] at hv ⊢
      rcases bv1_cases st.m1.reg.s_axil_aready_reg with hSr | hSr
      · simp only [hSr] at hv ⊢
        rcases bv1_cases inp.m1.arready with hMr | hMr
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
      simp only [crossbarRdStepSpec, crossbarAddrRdSpec, hRst] at hv ⊢
      by_cases hTrig :
          ((!(st.sAddr.state_reg == 1#1) && (inp.s.ar.valid == 1#1) &&
            (st.sAddr.s_axil_aready_reg == 0#1)) = true)
      · have hInIdle : st.sAddr.state_reg = 0#1 := by
          rcases bv1_cases st.sAddr.state_reg with h | h <;> simp_all
        have hArV : inp.s.ar.valid = 1#1 := by
          rcases bv1_cases inp.s.ar.valid with h | h <;> simp_all
        have hArR : st.sAddr.s_axil_aready_reg = 0#1 := by
          rcases bv1_cases st.sAddr.s_axil_aready_reg with h | h <;> simp_all
        have hStab := hStable hRst hArV hArR
        simp only [hInIdle, hArV, hArR, h01, Bool.false_eq_true, Bool.not_false, Bool.true_and,
          Bool.false_and, beq_self_eq_true, ↓reduceIte, bv1_ofBool_true, bv1_ofBool_false] at hv ⊢
        have hHit : (inPeriWindow inp.s.ar.addr || inMemWindow inp.s.ar.addr) = true := by
          cases h1 : inPeriWindow inp.s.ar.addr <;> cases h2 : inMemWindow inp.s.ar.addr <;>
            simp_all
        refine ⟨trivial, trivial, hStab.1, ?_, ?_⟩
        · intro hSel
          rw [hStab.2]
          cases hM : inMemWindow inp.s.ar.addr <;> cases hP : inPeriWindow inp.s.ar.addr <;>
            simp_all
        · intro hSel
          rw [hStab.2]
          cases hM : inMemWindow inp.s.ar.addr <;> cases hP : inPeriWindow inp.s.ar.addr <;>
            simp_all
      · simp only [hTrig, h01, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        have hPrevAv : st.sAddr.m_axil_avalid_reg = 1#1 := by
          rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
        have hCur := hSA hPrevAv
        have hStab := hStable hRst hCur.2.2.1 hCur.2.1
        have hHold : ((st.sAddr.m_axil_avalid_reg == 1#1) &&
            ((if (st.sAddr.m_select_reg == 1#1) = true then
                (crossbarRdMasterSpec 0#1 inp.s.ar
                  (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) &&
                    (st.sAddr.m_select_reg == 1#1)))
                  (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
                    (st.sReg.m_axil_rready_reg == 1#1) && (st.sFifo.fifo_rd_select_reg == 1#1)))
                  inp.m1 st.m1).2.1
              else
                (crossbarRdMasterSpec 0#1 inp.s.ar
                  (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) &&
                    !(st.sAddr.m_select_reg == 1#1)))
                  (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
                    (st.sReg.m_axil_rready_reg == 1#1) && !(st.sFifo.fifo_rd_select_reg == 1#1)))
                  inp.m0 st.m0).2.1) == 0#1)) = true :=
          (bv1_ofBool_eq_one_iff _).mp hv
        simp only [hCur.1, hHold, Bool.not_true, Bool.false_and, Bool.not_false,
          ↓reduceIte, beq_self_eq_true, bv1_ofBool_true]
        refine ⟨trivial, rfl, hStab.1, ?_, ?_⟩
        · intro hSel; rw [hStab.2]; exact hCur.2.2.2.1 hSel
        · intro hSel; rw [hStab.2]; exact hCur.2.2.2.2 hSel
  · refine ⟨?_, ?_, ?_⟩
    · intro hv; simp [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst] at hv
    · intro hv; simp [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst] at hv
    · intro hv; simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRst] at hv

/-- **All-Trace Read Crossbar Window Isolation Theorem (`<= std3`)**:
Starting from `crossbarRdResetState`, for ANY AXI4-Lite-stable input sequence
`inputs : Nat → CrossbarRdIn` (including arbitrary resets, stalls, and backpressure), at EVERY
cycle `t : Nat`:
1. Every valid read forwarded to `m0` (`peri_axil`) has `inPeriWindow addr = true`
   (`0x4000_0000/29`) and NEVER lies in `mem_axil` (`0x6000_0000/29`).
2. Every valid read forwarded to `m1` (`mem_axil`) has `inMemWindow addr = true`
   (`0x6000_0000/29`) and NEVER lies in `peri_axil` (`0x4000_0000/29`). -/
theorem qCrossbarRd_window_isolation_trace (inputs : Nat → CrossbarRdIn)
    (hStable : axilRdAddrStable crossbarRdResetState inputs) (t : Nat) :
    let out := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
    (out.m0.ar.valid = 1#1 → inPeriWindow out.m0.ar.addr = true) ∧
    (out.m1.ar.valid = 1#1 → inMemWindow out.m1.ar.addr = true) ∧
    (out.m0.ar.valid = 1#1 → inMemWindow out.m0.ar.addr = false) ∧
    (out.m1.ar.valid = 1#1 → inPeriWindow out.m1.ar.addr = false) := by
  have hInv : ∀ k, crossbarRdIsoInv
      (CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k))
      (inputs k).s.ar := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide)⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      let curSt := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m)
      have hStep := qCrossbarRd_step_eq curSt (inputs m)
      have hToQ : curSt.toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m :=
        CrossbarRdState.toQ_ofQ _
      have hFst : CrossbarRdState.ofQ (qCrossbarRd.stepFn
          (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m)
          (inputs m).toQ).1 = (crossbarRdStepSpec curSt (inputs m)).1 := by
        rw [← hToQ]; exact congrArg Prod.fst hStep
      have hSnd : CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
          (fun i => (inputs i).toQ) m) = (crossbarRdStepSpec curSt (inputs m)).2 := by
        simp only [qseq_outAt_eq]; rw [← hToQ]; exact congrArg Prod.snd hStep
      rw [hFst]
      refine crossbarRdIsoInv_step curSt (inputs m) (inputs (m + 1)) ih ?_
      intro hRst hVal hArR
      apply hStable m hRst hVal
      rw [hSnd]
      exact hArR
  have hCur := hInv t
  let st := CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
  have hStep := qCrossbarRd_step_eq st (inputs t)
  have hToQ : st.toQ =
      qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t :=
    CrossbarRdState.toQ_ofQ _
  have hOutEq : CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t) =
      (crossbarRdStepSpec st (inputs t)).2 := by
    simp only [qseq_outAt_eq]; rw [← hToQ]; exact congrArg Prod.snd hStep
  dsimp only
  rw [hOutEq]
  simp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec]
  refine ⟨hCur.1, hCur.2.1, ?_, ?_⟩
  · intro hv
    have hp := hCur.1 hv
    cases hm : inMemWindow st.m0.reg.m_axil_aaddr_reg
    · rfl
    · exact absurd ⟨hp, hm⟩ (window_disjoint _)
  · intro hv
    have hm := hCur.2.1 hv
    cases hp : inPeriWindow st.m1.reg.m_axil_aaddr_reg
    · rfl
    · exact absurd ⟨hp, hm⟩ (window_disjoint _)

/-- Inductive invariant for master-0 suppression when no slave read targets `peri_axil`. -/
@[expose] def crossbarRdNoPeriInv (st : CrossbarRdState) : Prop :=
  (st.sAddr.m_axil_avalid_reg = 1#1 → st.sAddr.m_select_reg = 1#1) ∧
  st.m0.arb.grant_valid_reg = 0#1 ∧
  st.m0.reg.m_axil_avalid_reg = 0#1

/-- Inductive invariant for master-1 suppression when no slave read targets `mem_axil`. -/
@[expose] def crossbarRdNoMemInv (st : CrossbarRdState) : Prop :=
  (st.sAddr.m_axil_avalid_reg = 1#1 → st.sAddr.m_select_reg = 0#1) ∧
  st.m1.arb.grant_valid_reg = 0#1 ∧
  st.m1.reg.m_axil_avalid_reg = 0#1

/-- Unconditional all-trace master-0 suppression: if no valid read targets `peri_axil`,
`m0.ar.valid = 0` at EVERY cycle `t` (no stability hypothesis required). -/
theorem qCrossbarRd_no_peri_trace (inputs : Nat → CrossbarRdIn)
    (hNoPeri : ∀ k, (inputs k).s.ar.valid = 1#1 → inPeriWindow (inputs k).s.ar.addr = false)
    (t : Nat) :
    (CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (inputs i).toQ) t)).m0.ar.valid = 0#1 := by
  have hInv : ∀ k, crossbarRdNoPeriInv
      (CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ]
      exact ⟨fun h => absurd h (by decide), rfl, rfl⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarRdState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarRd_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hSA, hArb, hReg⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hInt0 :
          ((st.sAddr.m_axil_avalid_reg == 1#1) && !(st.sAddr.m_select_reg == 1#1)) = false := by
        rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h
        · simp [h]
        · simp [h, hSA h]
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarRdStepSpec, crossbarAddrRdSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.ar.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.ar.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.ar.valid with h | h <;> simp_all
            have hNP := hNoPeri m hV
            simp only [hTrig, hNP, Bool.false_or, ↓reduceIte] at hv ⊢
            cases hM : inMemWindow (inputs m).s.ar.addr <;> simp_all
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_axil_avalid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
            exact hSA hPrev
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec, hRst, hInt0, hArb]
        · simp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst, h01,
            hInt0, hArb, hReg, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false, ↓reduceIte]
          rcases bv1_cases st.m0.reg.s_axil_aready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m0.arready with hMr | hMr <;> simp [hSr, hMr]
      · refine ⟨fun hv => ?_, ?_, ?_⟩
        · simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRst] at hv
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec, hRst]
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst]
  have hCur := hInv t
  generalize hStEq : CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarRdState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarRd_step_eq st (inputs t))
  dsimp only at hOut
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact hCur.2.2

/-- Unconditional all-trace master-1 suppression: if no valid read targets `mem_axil`,
`m1.ar.valid = 0` at EVERY cycle `t`. -/
theorem qCrossbarRd_no_mem_trace (inputs : Nat → CrossbarRdIn)
    (hNoMem : ∀ k, (inputs k).s.ar.valid = 1#1 → inMemWindow (inputs k).s.ar.addr = false)
    (t : Nat) :
    (CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (inputs i).toQ) t)).m1.ar.valid = 0#1 := by
  have hInv : ∀ k, crossbarRdNoMemInv
      (CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ]
      exact ⟨fun h => absurd h (by decide), rfl, rfl⟩
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarRdState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarRd_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hSA, hArb, hReg⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hInt1 :
          ((st.sAddr.m_axil_avalid_reg == 1#1) && (st.sAddr.m_select_reg == 1#1)) = false := by
        rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h
        · simp [h]
        · simp [h, hSA h]
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarRdStepSpec, crossbarAddrRdSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.ar.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.ar.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.ar.valid with h | h <;> simp_all
            have hNM := hNoMem m hV
            simp only [hTrig, hNM, Bool.or_false, ↓reduceIte] at hv ⊢
            cases hP : inPeriWindow (inputs m).s.ar.addr <;> simp_all
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_axil_avalid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_axil_avalid_reg with h | h <;> simp_all
            exact hSA hPrev
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec, hRst, hInt1, hArb]
        · simp only [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst, h01,
            hInt1, hArb, hReg, Bool.false_and, Bool.false_eq_true, bv1_ofBool_false, ↓reduceIte]
          rcases bv1_cases st.m1.reg.s_axil_aready_reg with hSr | hSr <;>
            rcases bv1_cases (inputs m).m1.arready with hMr | hMr <;> simp [hSr, hMr]
      · refine ⟨fun hv => ?_, ?_, ?_⟩
        · simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRst] at hv
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec, hRst]
        · simp [crossbarRdStepSpec, crossbarRdMasterSpec, addrSimpleSliceSpec, hRst]
  have hCur := hInv t
  generalize hStEq : CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarRdState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarRd_step_eq st (inputs t))
  dsimp only at hOut
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact hCur.2.2

/-- Exact silicon ECO #13 non-backpressure condition on `sReg` (`qAxilRegRdS`):
the slave never deasserts `s.rready` on a cycle where `sReg` simultaneously holds a valid read
response (`s_axil_rvalid_reg = 1`) and is ready to accept another beat (`m_axil_rready_reg = 1`).
Implied immediately by `sr.s_axil_rvalid_reg = 1#1 → sRReady = 1#1` (satisfied by `/prv_axil`
`picorv32_axi_adapter` on every cycle — including idle and write cycles where `s.rready = 0` —
as proved in `AdapterCrossbarBridge.qPicoAxilAdapter_satisfies_noEco13Backpressure`) and by
unconditional `sRReady = 1#1`. -/
@[expose] def rdNoEco13Backpressure (sr : AxilRSkidSliceState) (sRReady : BitVec 1) : Prop :=
  ¬(sr.m_axil_rready_reg = 1#1 ∧ sr.s_axil_rvalid_reg = 1#1 ∧ sRReady = 0#1)

/-- All-trace unmapped read DECERR safety (under exact ECO #13 non-backpressure):
if every valid read address lies outside both windows (`inAnyWindow addr = false`), then:
1. Neither master EVER sees a valid read (`m0.ar.valid = 0 ∧ m1.ar.valid = 0` for all `t`).
2. Whenever `rdNoEco13Backpressure` holds at every cycle (in particular whenever
   `s_axil_rvalid_reg = 1 → s.rready = 1`, as maintained by `/prv_axil`), EVERY read response
   returned to the slave carries `rresp = axilRespDecerr` (`2'b11`) and `rdata = 0#32`. -/
theorem qCrossbarRd_unmapped_decerr_trace_safe (inputs : Nat → CrossbarRdIn)
    (hUnmapped : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hNoEco : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      rdNoEco13Backpressure st.sReg (inputs k).s.rready)
    (t : Nat) :
    let out := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.ar.valid = 0#1 ∧
    out.m1.ar.valid = 0#1 ∧
    (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32) := by
  have hNoPeri : ∀ k, (inputs k).s.ar.valid = 1#1 → inPeriWindow (inputs k).s.ar.addr = false := by
    intro k hv
    have hu := hUnmapped k hv
    simp only [inAnyWindow, Bool.or_eq_false_iff] at hu
    exact hu.1
  have hNoMem : ∀ k, (inputs k).s.ar.valid = 1#1 → inMemWindow (inputs k).s.ar.addr = false := by
    intro k hv
    have hu := hUnmapped k hv
    simp only [inAnyWindow, Bool.or_eq_false_iff] at hu
    exact hu.2
  let P (st : CrossbarRdState) : Prop :=
    (st.sAddr.m_rc_valid_reg = 1#1 → st.sAddr.m_decerr_reg = 1#1) ∧
    (∀ i : Nat, i < 32 →
      (∃ d : Nat, d < (st.sFifo.fifo_wr_ptr_reg - st.sFifo.fifo_rd_ptr_reg).toNat ∧
        ((st.sFifo.fifo_rd_ptr_reg + BitVec.ofNat 6 d).extractLsb' 0 5).toNat = i) →
      st.sFifo.fifo_decerr.getD 0#1 i = 1#1) ∧
    (st.sFifo.fifo_rd_valid_reg = 1#1 → st.sFifo.fifo_rd_decerr_reg = 1#1) ∧
    (st.sReg.s_axil_rvalid_reg = 1#1 →
      st.sReg.s_axil_rresp_reg = axilRespDecerr ∧ st.sReg.s_axil_rdata_reg = 0#32) ∧
    (st.sReg.temp_s_axil_rvalid_reg = 1#1 →
      st.sReg.temp_s_axil_rresp_reg = axilRespDecerr ∧ st.sReg.temp_s_axil_rdata_reg = 0#32)
  have hP : ∀ k, P (CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ]
      refine ⟨fun h => absurd h (by decide), ?_, fun h => absurd h (by decide),
              fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      intro i _ ⟨d, hd, _⟩
      change d < (0#6 - 0#6).toNat at hd
      simp at hd
    | succ m ih =>
      simp only [qseq_stateAt_succ]
      generalize hStEq : CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m) = st at ih
      have hToQ : st.toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        rw [← hStEq, CrossbarRdState.toQ_ofQ]
      have hStep := congrArg Prod.fst (qCrossbarRd_step_eq st (inputs m))
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hRc, hFifoArr, hRdDec, hSReg, hTReg⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      rcases bv1_cases (inputs m).rst with hRst | hRst
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hv
          simp only [crossbarRdStepSpec, crossbarAddrRdSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte] at hv ⊢
          by_cases hTrig :
              ((!(st.sAddr.state_reg == 1#1) && ((inputs m).s.ar.valid == 1#1) &&
                (st.sAddr.s_axil_aready_reg == 0#1)) = true)
          · have hV : (inputs m).s.ar.valid = 1#1 := by
              rcases bv1_cases (inputs m).s.ar.valid with h | h <;> simp_all
            simp [hTrig, hNoPeri m hV, hNoMem m hV]
          · simp only [hTrig] at hv ⊢
            have hPrev : st.sAddr.m_rc_valid_reg = 1#1 := by
              rcases bv1_cases st.sAddr.m_rc_valid_reg with h | h <;> simp_all
            exact hRc hPrev
        · intro i hi ⟨d, hd, hidx⟩
          simp only [crossbarRdStepSpec, slaveRespFifoSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte, bv1_ofBool_eq_one] at hd hidx ⊢
          generalize hWrDef : ((st.sAddr.m_rc_valid_reg == 1#1) &&
            (st.sFifo.fifo_half_full_reg == 0#1)) = wrEn at hd ⊢
          generalize hPopDef : ((st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) &&
            ((st.sFifo.fifo_rd_valid_reg == 0#1) ||
             (((if (st.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if (st.sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
               (st.sFifo.fifo_rd_valid_reg == 1#1)) &&
              (st.sReg.m_axil_rready_reg == 1#1) &&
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
          simp only [crossbarRdStepSpec, slaveRespFifoSpec, hRst, h01, Bool.false_eq_true,
            ↓reduceIte, bv1_ofBool_eq_one] at hv ⊢
          generalize hPopDef : ((st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) &&
            ((st.sFifo.fifo_rd_valid_reg == 0#1) ||
             (((if (st.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if (st.sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
               (st.sFifo.fifo_rd_valid_reg == 1#1)) &&
              (st.sReg.m_axil_rready_reg == 1#1) &&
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
          have hNoE := hNoEco m
          dsimp only at hNoE
          rw [hStEq] at hNoE
          rcases bv1_cases (inputs m).s.rready with hRR | hRR
          · simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hRR, h01,
              Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.and_false, Bool.not_false,
              ↓reduceIte, bv1_ofBool_eq_one] at hv ⊢
            rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · simp only [hMr, h01, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              exact hSReg hv
            · rcases bv1_cases st.sReg.s_axil_rvalid_reg with hSv | hSv
              · simp only [hMr, hSv, beq_self_eq_true, h01, Bool.not_false, Bool.true_and,
                  Bool.false_and, Bool.or_false, ↓reduceIte] at hv ⊢
                have hRv : st.sFifo.fifo_rd_valid_reg = 1#1 := by
                  rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
                have hDec := hRdDec hRv
                simp [hDec, axilRespDecerr]
              · exact absurd ⟨hMr, hSv, hRR⟩ hNoE
          · simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hRR, h01, Bool.false_eq_true,
              beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.and_true, ↓reduceIte,
              bv1_ofBool_eq_one] at hv ⊢
            rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · simp only [hMr, h01, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte] at hv ⊢
              have hTv : st.sReg.temp_s_axil_rvalid_reg = 1#1 := by
                rcases bv1_cases st.sReg.temp_s_axil_rvalid_reg with h | h <;> simp_all
              exact hTReg hTv
            · simp only [hMr, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_and,
                Bool.or_false, ↓reduceIte] at hv ⊢
              have hRv : st.sFifo.fifo_rd_valid_reg = 1#1 := by
                rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
              have hDec := hRdDec hRv
              simp [hDec, axilRespDecerr]
        · intro hv
          have hNoE := hNoEco m
          dsimp only at hNoE
          rw [hStEq] at hNoE
          rcases bv1_cases (inputs m).s.rready with hRR | hRR
          · rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · simp [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hRR, hMr] at hv ⊢
              exact hTReg hv
            · rcases bv1_cases st.sReg.s_axil_rvalid_reg with hSv | hSv
              · simp [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hRR, hMr, hSv] at hv ⊢
                exact hTReg hv
              · exact absurd ⟨hMr, hSv, hRR⟩ hNoE
          · simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hRR, h01, Bool.false_eq_true,
              beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte] at hv ⊢
            rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · simp [hMr] at hv
            · simp only [hMr, beq_self_eq_true, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hv ⊢
              exact hTReg hv
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hv; simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRst] at hv
        · intro i _ ⟨d, hd, _⟩
          simp only [crossbarRdStepSpec, slaveRespFifoSpec, hRst] at hd
          change d < (0#6 - 0#6).toNat at hd
          simp at hd
        · intro hv
          simp only [crossbarRdStepSpec, slaveRespFifoSpec, hRst,
            beq_self_eq_true, ↓reduceIte] at hv
          exact absurd hv (by decide)
        · intro hv; simp [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst] at hv
        · intro hv; simp [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst] at hv
  refine ⟨qCrossbarRd_no_peri_trace inputs hNoPeri t,
          qCrossbarRd_no_mem_trace inputs hNoMem t, ?_⟩
  have hCur := hP t
  generalize hStEq : CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t) = st at hCur
  have hToQ : st.toQ =
      qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t := by
    rw [← hStEq, CrossbarRdState.toQ_ofQ]
  have hOut := congrArg Prod.snd (qCrossbarRd_step_eq st (inputs t))
  dsimp only at hOut
  simp only [qseq_outAt_eq]
  rw [← hToQ, hOut]
  exact hCur.2.2.2.1

/-- All-trace unmapped read DECERR safety (specialised to unconditional `s.rready = 1`;
corollary of `qCrossbarRd_unmapped_decerr_trace_safe`). -/
theorem qCrossbarRd_unmapped_decerr_trace (inputs : Nat → CrossbarRdIn)
    (hUnmapped : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hRReady : ∀ k, (inputs k).s.rready = 1#1)
    (t : Nat) :
    let out := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.ar.valid = 0#1 ∧
    out.m1.ar.valid = 0#1 ∧
    (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32) :=
  qCrossbarRd_unmapped_decerr_trace_safe inputs hUnmapped
    (fun k h => by have hr := hRReady k; rw [hr] at h; exact absurd h.2.2 (by decide)) t

/-- **1-Request-Yields-1-Response Slave FIFO Accounting (`<= std3`)**:
When `rst = 0` and the slave FIFO is below wrap-around (`(wr_ptr - rd_ptr).toNat < 32`), the
total number of in-flight responses buffered in `sFifo` (`(wr_ptr - rd_ptr).toNat + (if rd_valid
= 1 then 1 else 0)`) evolves as
`old + (if wrEn = 1 then 1 else 0) - (if rdEn = 1 ∧ rd_valid = 1 then 1 else 0)`. -/
theorem slaveRespFifo_count_step (wrEn wrSel wrDecerr rdEn : BitVec 1)
    (st : CrossbarSlaveRespFifoState)
    (hNoOverflow : (st.fifo_wr_ptr_reg - st.fifo_rd_ptr_reg).toNat < 32) :
    let nxt := slaveRespFifoSpec 0#1 wrEn wrSel wrDecerr rdEn st
    let cnt (s : CrossbarSlaveRespFifoState) : Nat :=
      (s.fifo_wr_ptr_reg - s.fifo_rd_ptr_reg).toNat + (if s.fifo_rd_valid_reg = 1#1 then 1 else 0)
    cnt nxt + (if rdEn = 1#1 ∧ st.fifo_rd_valid_reg = 1#1 then 1 else 0) =
      cnt st + (if wrEn = 1#1 then 1 else 0) := by
  dsimp only [slaveRespFifoSpec]
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  simp only [h01, Bool.false_eq_true, ↓reduceIte]
  by_cases hEq : st.fifo_rd_ptr_reg = st.fifo_wr_ptr_reg
  · have hEqB : (st.fifo_rd_ptr_reg != st.fifo_wr_ptr_reg) = false := by
      simp [hEq]
    have hZ : (st.fifo_wr_ptr_reg - st.fifo_rd_ptr_reg).toNat = 0 := by
      rw [hEq]; simp
    have hInc := bv6_add1_sub_toNat hNoOverflow
    rcases bv1_cases wrEn with rfl | rfl <;> rcases bv1_cases rdEn with rfl | rfl <;>
      rcases bv1_cases st.fifo_rd_valid_reg with h | h <;>
      simp [h, hEqB, hZ, hInc]
  · have hNeB : (st.fifo_rd_ptr_reg != st.fifo_wr_ptr_reg) = true := by
      simp [bne_iff_ne, hEq]
    have hPos := bv6_sub_pos hEq
    have hInc := bv6_add1_sub_toNat hNoOverflow
    have hDec := bv6_sub_add1_toNat hEq
    have hBoth : ((st.fifo_wr_ptr_reg + 1#6) - (st.fifo_rd_ptr_reg + 1#6)).toNat =
        (st.fifo_wr_ptr_reg - st.fifo_rd_ptr_reg).toNat :=
      congrArg BitVec.toNat (bv6_add1_sub_add1 st.fifo_wr_ptr_reg st.fifo_rd_ptr_reg)
    have h10 : ((1#1 : BitVec 1) == 0#1) = false := rfl
    have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
    rcases bv1_cases wrEn with rfl | rfl <;> rcases bv1_cases rdEn with rfl | rfl <;>
      rcases bv1_cases st.fifo_rd_valid_reg with h | h <;>
      (simp only [h, hNeB, hInc, hDec, hBoth, h01, h10, h01ne, beq_self_eq_true, Bool.true_and,
        Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bv1_ofBool_true,
        and_self, and_false, and_true] <;> omega)

/-! ## 6. Symbolic Single-Transaction Forwarding & Non-Vacuity Witnesses (`<= std3`) -/

/-- Ground 6-bit FIFO pointer slice facts used in single-transaction walkthroughs. -/
theorem bv6_fifo_ground_extracts :
    ((0#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((0#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((1#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((1#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((1#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
    ((1#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
    ((0#6 : BitVec 6).extractLsb' 0 5).toNat = 0 ∧
    ((1#6 : BitVec 6).extractLsb' 0 5).toNat = 1 ∧
    inPeriWindow 0#32 = false ∧ inMemWindow 0#32 = false := by
  decide

/-- Helper: execute `n` cycles of `crossbarRdStepSpec`. -/
@[expose] def crossbarRdRun (s0 : CrossbarRdState) (inputs : Nat → CrossbarRdIn) :
    Nat → CrossbarRdState
  | 0 => s0
  | n + 1 => (crossbarRdStepSpec (crossbarRdRun s0 inputs n) (inputs n)).1

/-- Exact correspondence between `qCrossbarRd.stateAt` and `crossbarRdRun`. -/
theorem qCrossbarRd_stateAt_eq_run (s0 : CrossbarRdState) (inputs : Nat → CrossbarRdIn) (n : Nat) :
    CrossbarRdState.ofQ (qCrossbarRd.stateAt s0.toQ (fun i => (inputs i).toQ) n) =
      crossbarRdRun s0 inputs n := by
  induction n with
  | zero => simp [qseq_stateAt_zero, crossbarRdRun, CrossbarRdState.ofQ_toQ]
  | succ k ih =>
    simp only [qseq_stateAt_succ, crossbarRdRun]
    have hToQ : (crossbarRdRun s0 inputs k).toQ =
        qCrossbarRd.stateAt s0.toQ (fun i => (inputs i).toQ) k := by
      rw [← ih, CrossbarRdState.toQ_ofQ]
    have hStep := congrArg Prod.fst (qCrossbarRd_step_eq (crossbarRdRun s0 inputs k) (inputs k))
    dsimp only at hStep
    rw [← hToQ, hStep]

/-- **Mapped Peripheral Read Forwarding Witness (`0x4000_0000/29`)**:
For any symbolic `addr` in `inPeriWindow`, `prot`, `rdata`, `rresp`, a single read presented
after reset warmup is forwarded to Master 0 (`m0.ar = { addr, prot, valid := 1 }`), NEVER
asserts `m1.ar.valid`, and delivers `m0`'s exact `(rdata, rresp)` on `s.r`. -/
theorem qCrossbarRd_peri_txn_forwards (addr : BitVec 32) (prot : BitVec 3)
    (rdata : BitVec 32) (rresp : BitVec 2)
    (hPeri : inPeriWindow addr = true) :
    let idleIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := addr, prot := prot, valid := 1#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let rspIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := addr, prot := prot, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := rdata, resp := rresp, valid := 1#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 3 then reqIn
      else if k == 4 then rspIn
      else idleIn
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 4).s.arready = 1#1 ∧
    (outAt 4).m0.ar = { addr := addr, prot := prot, valid := 1#1 } ∧
    (∀ k, (outAt k).m1.ar.valid = 0#1) ∧
    (outAt 5).s.r = { data := rdata, resp := rresp, valid := 1#1 } := by
  have hNotMem : inMemWindow addr = false := by
    cases hm : inMemWindow addr
    · rfl
    · exact absurd ⟨hPeri, hm⟩ (window_disjoint addr)
  intro idleIn reqIn rspIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarRd_stateAt_eq_run crossbarRdResetState inputs k
    have hToQ : (crossbarRdRun crossbarRdResetState inputs k).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarRdState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarRd_step_eq (crossbarRdRun crossbarRdResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarRdOut.ofQ (qCrossbarRd.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hNoMem : ∀ k, (inputs k).s.ar.valid = 1#1 → inMemWindow (inputs k).s.ar.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h3 : k ≤ 3
      · simp [inputs, h0, h3, reqIn, hNotMem]
      · by_cases h4 : k = 4
        · subst h4; simp [inputs, rspIn] at hv
        · simp [inputs, h0, h3, h4, idleIn] at hv
  let st1 : CrossbarRdState :=
    { crossbarRdResetState with
      sReg := { crossbarRdResetState.sReg with m_axil_rready_reg := 1#1 }
    , m0   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } }
    , m1   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } } }
  let st2 : CrossbarRdState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } }
    , m1    := { st1.m1 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } } }
  let st3 : CrossbarRdState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with fifo_wr_ptr_reg := 1#6 }
    , sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    , m0    := { st2.m0 with
                 arb := { grant_reg := 1#1, grant_valid_reg := 1#1, grant_encoded_reg := 0#1 } } }
  let st4 : CrossbarRdState :=
    { st3 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    , m0    := { fifo := { masterFifoResetState with fifo_wr_ptr_reg := 1#6 }
               , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
               , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr,
                           m_axil_aprot_reg := prot, m_axil_avalid_reg := 1#1 } } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = reqIn := rfl
  have hi4 : inputs 4 = rspIn := rfl
  have h1 : crossbarRdRun crossbarRdResetState inputs 1 = st1 := by
    change (crossbarRdStepSpec crossbarRdResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, idleIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarRdRun crossbarRdResetState inputs 2 = st2 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hPeri, hNotMem]; rfl
  have h3 : crossbarRdRun crossbarRdResetState inputs 3 = st3 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarRdRun crossbarRdResetState inputs 4 = st4 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, st4, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarRdRun crossbarRdResetState inputs 5).sReg =
      { m_axil_rready_reg := 1#1, s_axil_rdata_reg := rdata, s_axil_rresp_reg := rresp,
        s_axil_rvalid_reg := 1#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 } := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 4) (inputs 4)).1.sReg = _
    rw [h4, hi4]; rfl
  refine ⟨?_, ?_, fun k => qCrossbarRd_no_mem_trace inputs hNoMem k, ?_⟩
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 5]; simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, h5]

/-- **Mapped Memory Read Forwarding Witness (`0x6000_0000/29`)**:
For any symbolic `addr` in `inMemWindow`, `prot`, `rdata`, `rresp`, a single read is forwarded
to Master 1 (`m1.ar = { addr, prot, valid := 1 }`), NEVER asserts `m0.ar.valid`, and delivers
`m1`'s exact `(rdata, rresp)` on `s.r`. -/
theorem qCrossbarRd_mem_txn_forwards (addr : BitVec 32) (prot : BitVec 3)
    (rdata : BitVec 32) (rresp : BitVec 2)
    (hMem : inMemWindow addr = true) :
    let idleIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := addr, prot := prot, valid := 1#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let rspIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := addr, prot := prot, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := rdata, resp := rresp, valid := 1#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 3 then reqIn
      else if k == 4 then rspIn
      else idleIn
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 4).s.arready = 1#1 ∧
    (outAt 4).m1.ar = { addr := addr, prot := prot, valid := 1#1 } ∧
    (∀ k, (outAt k).m0.ar.valid = 0#1) ∧
    (outAt 5).s.r = { data := rdata, resp := rresp, valid := 1#1 } := by
  have hNotPeri : inPeriWindow addr = false := by
    cases hp : inPeriWindow addr
    · rfl
    · exact absurd ⟨hp, hMem⟩ (window_disjoint addr)
  intro idleIn reqIn rspIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarRd_stateAt_eq_run crossbarRdResetState inputs k
    have hToQ : (crossbarRdRun crossbarRdResetState inputs k).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarRdState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarRd_step_eq (crossbarRdRun crossbarRdResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarRdOut.ofQ (qCrossbarRd.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hNoPeri : ∀ k, (inputs k).s.ar.valid = 1#1 → inPeriWindow (inputs k).s.ar.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h3 : k ≤ 3
      · simp [inputs, h0, h3, reqIn, hNotPeri]
      · by_cases h4 : k = 4
        · subst h4; simp [inputs, rspIn] at hv
        · simp [inputs, h0, h3, h4, idleIn] at hv
  let st1 : CrossbarRdState :=
    { crossbarRdResetState with
      sReg := { crossbarRdResetState.sReg with m_axil_rready_reg := 1#1 }
    , m0   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } }
    , m1   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } } }
  let st2 : CrossbarRdState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } }
    , m1    := { st1.m1 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } } }
  let st3 : CrossbarRdState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6
               , fifo_select := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1) }
    , sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    , m1    := { st2.m1 with
                 arb := { grant_reg := 1#1, grant_valid_reg := 1#1, grant_encoded_reg := 0#1 } } }
  let st4 : CrossbarRdState :=
    { st3 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6
               , fifo_select := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1)
               , fifo_rd_select_reg := 1#1, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 1#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    , m1    := { fifo := { masterFifoResetState with fifo_wr_ptr_reg := 1#6 }
               , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
               , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr,
                           m_axil_aprot_reg := prot, m_axil_avalid_reg := 1#1 } } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = reqIn := rfl
  have hi4 : inputs 4 = rspIn := rfl
  have h1 : crossbarRdRun crossbarRdResetState inputs 1 = st1 := by
    change (crossbarRdStepSpec crossbarRdResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, idleIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarRdRun crossbarRdResetState inputs 2 = st2 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hNotPeri, hMem]; rfl
  have h3 : crossbarRdRun crossbarRdResetState inputs 3 = st3 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarRdRun crossbarRdResetState inputs 4 = st4 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, st4, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarRdRun crossbarRdResetState inputs 5).sReg =
      { m_axil_rready_reg := 1#1, s_axil_rdata_reg := rdata, s_axil_rresp_reg := rresp,
        s_axil_rvalid_reg := 1#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 } := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 4) (inputs 4)).1.sReg = _
    rw [h4, hi4]; rfl
  refine ⟨?_, ?_, fun k => qCrossbarRd_no_peri_trace inputs hNoPeri k, ?_⟩
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 4, h4]; rfl
  · rw [hOutEq 5]; simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, h5]

/-- **Unmapped Read DECERR Witness**:
For any symbolic `addr` outside both windows (`inAnyWindow addr = false`), a read is accepted
by the crossbar, NEVER asserts valid on either `m0` or `m1`, and returns `s.r = { data := 0,
resp := axilRespDecerr, valid := 1 }`. -/
theorem qCrossbarRd_unmapped_txn_decerr (addr : BitVec 32) (prot : BitVec 3)
    (hUnmapped : inAnyWindow addr = false) :
    let idleIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarRdIn :=
      { rst := 0#1
      , s  := { ar := { addr := addr, prot := prot, valid := 1#1 }, rready := 1#1 }
      , m0 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1 := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 2 then reqIn
      else idleIn
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (outAt 3).s.arready = 1#1 ∧
    (∀ k, (outAt k).m0.ar.valid = 0#1 ∧ (outAt k).m1.ar.valid = 0#1) ∧
    (outAt 5).s.r = { data := 0#32, resp := axilRespDecerr, valid := 1#1 } := by
  have hUnm : inPeriWindow addr = false ∧ inMemWindow addr = false := by
    simpa [inAnyWindow, Bool.or_eq_false_iff] using hUnmapped
  intro idleIn reqIn inputs outAt
  have hOutEq : ∀ k, outAt k = (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs k)
      (inputs k)).2 := by
    intro k
    have hR := qCrossbarRd_stateAt_eq_run crossbarRdResetState inputs k
    have hToQ : (crossbarRdRun crossbarRdResetState inputs k).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hR, CrossbarRdState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarRd_step_eq (crossbarRdRun crossbarRdResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarRdOut.ofQ (qCrossbarRd.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  have hAllUnm : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false := by
    intro k hv
    by_cases h0 : k = 0
    · subst h0; simp [inputs, idleIn] at hv
    · by_cases h2 : k ≤ 2
      · simp [inputs, h0, h2, reqIn, hUnmapped]
      · simp [inputs, h0, h2, idleIn] at hv
  have hRR : ∀ k, (inputs k).s.rready = 1#1 := by
    intro k; by_cases h0 : k = 0 <;> by_cases h2 : k ≤ 2 <;> simp [inputs, idleIn, reqIn, h0, h2]
  let st1 : CrossbarRdState :=
    { crossbarRdResetState with
      sReg := { crossbarRdResetState.sReg with m_axil_rready_reg := 1#1 }
    , m0   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } }
    , m1   := { crossbarRdMasterResetState with
                reg := { crossbarRdMasterResetState.reg with s_axil_aready_reg := 1#1 } } }
  let st2 : CrossbarRdState :=
    { st1 with
      sAddr := { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_rc_valid_reg := 1#1 }
    , m0    := { st1.m0 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } }
    , m1    := { st1.m1 with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr,
                                      m_axil_aprot_reg := prot, m_axil_avalid_reg := 0#1 } } }
  let st3 : CrossbarRdState :=
    { st2 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6
               , fifo_decerr := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1) }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 1#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 } }
  let st4 : CrossbarRdState :=
    { st1 with
      sFifo := { slaveRespFifoResetState with
                 fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6
               , fifo_decerr := (QVec.replicate 32 0#1).modify 0 (fun _ => 1#1)
               , fifo_rd_decerr_reg := 1#1, fifo_rd_valid_reg := 1#1 }
    , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
                 m_axil_avalid_reg := 0#1, m_decerr_reg := 1#1, m_rc_valid_reg := 0#1 } }
  have hG := bv6_fifo_ground_extracts
  have hi0 : inputs 0 = idleIn := rfl
  have hi1 : inputs 1 = reqIn := rfl
  have hi2 : inputs 2 = reqIn := rfl
  have hi3 : inputs 3 = idleIn := rfl
  have hi4 : inputs 4 = idleIn := rfl
  have h1 : crossbarRdRun crossbarRdResetState inputs 1 = st1 := by
    change (crossbarRdStepSpec crossbarRdResetState (inputs 0)).1 = st1
    rw [hi0]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, idleIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h2 : crossbarRdRun crossbarRdResetState inputs 2 = st2 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 1) (inputs 1)).1 = st2
    rw [h1, hi1]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG, hUnm.1, hUnm.2]; rfl
  have h3 : crossbarRdRun crossbarRdResetState inputs 3 = st3 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 2) (inputs 2)).1 = st3
    rw [h2, hi2]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, reqIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h4 : crossbarRdRun crossbarRdResetState inputs 4 = st4 := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 3) (inputs 3)).1 = st4
    rw [h3, hi3]
    dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
      slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
      rSkidSliceEco13Spec, st1, st2, st3, st4, idleIn, crossbarRdResetState,
      crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState]
    simp only [hG]; rfl
  have h5 : (crossbarRdRun crossbarRdResetState inputs 5).sReg =
      { m_axil_rready_reg := 1#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := axilRespDecerr,
        s_axil_rvalid_reg := 1#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 } := by
    change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 4) (inputs 4)).1.sReg = _
    rw [h4, hi4]; rfl
  refine ⟨?_, fun k =>
    ⟨(qCrossbarRd_unmapped_decerr_trace inputs hAllUnm hRR k).1,
     (qCrossbarRd_unmapped_decerr_trace inputs hAllUnm hRR k).2.1⟩, ?_⟩
  · rw [hOutEq 3, h3]; rfl
  · rw [hOutEq 5]; simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, h5]

/-! ## 7. End-to-End 1-Request-Yields-1-Response Conservation (`<= std3`) -/

/-- Number of cycles in `0 .. n - 1` where predicate `p` holds. -/
@[expose] def countHandshakes (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countHandshakes p n + if p n then 1 else 0

/-- Pre-accepted read-request credit (`0` or `1`) held inside `sAddr` after pushing into `sFifo`
and before completing the `s.ar` handshake on `s_axil_aready = 1`. -/
@[expose] def preAcceptedRd (sa : CrossbarAddrRdState) : Nat :=
  (if sa.state_reg = 1#1 ∧ sa.m_rc_valid_reg = 0#1 then 1 else 0) +
  (if sa.s_axil_aready_reg = 1#1 then 1 else 0)

/-- Number of in-flight responses buffered in `sFifo` (`0 .. 18`). -/
@[expose] def sFifoCount (sf : CrossbarSlaveRespFifoState) : Nat :=
  (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat +
  (if sf.fifo_rd_valid_reg = 1#1 then 1 else 0)

/-- Number of buffered read responses held in `sReg` (`0 .. 2`). -/
@[expose] def sRegRdCount (sr : AxilRSkidSliceState) : Nat :=
  (if sr.s_axil_rvalid_reg = 1#1 then 1 else 0) +
  (if sr.temp_s_axil_rvalid_reg = 1#1 then 1 else 0)

private theorem bv6_halfFull_of_16_17 {d : BitVec 6} (h : d.toNat = 16 ∨ d.toNat = 17) :
    BitVec.ofBool ((d.extractLsb' 5 1 == 1#1) || (d.extractLsb' 4 1 == 1#1)) = 1#1 := by
  rcases h with h16 | h17
  · have hd : d = 16#6 := BitVec.eq_of_toNat_eq (by simpa using h16)
    subst hd; decide
  · have hd : d = 17#6 := BitVec.eq_of_toNat_eq (by simpa using h17)
    subst hd; decide

/-- Unconditional zero-overflow invariant for `sFifo` (`diff ≤ 17 < 32`) driven purely by the
registered `fifo_half_full_reg` backpressure (`wrEn = 1 → fifo_half_full_reg = 0`). -/
theorem slaveRespFifo_noOverflow_step (wrEn wrSel wrDecerr rdEn : BitVec 1)
    (sf : CrossbarSlaveRespFifoState)
    (hBound : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat ≤ 17)
    (hHf : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat = 17 → sf.fifo_half_full_reg = 1#1)
    (hWrGate : wrEn = 1#1 → sf.fifo_half_full_reg = 0#1) :
    let nxt := slaveRespFifoSpec 0#1 wrEn wrSel wrDecerr rdEn sf
    (nxt.fifo_wr_ptr_reg - nxt.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    ((nxt.fifo_wr_ptr_reg - nxt.fifo_rd_ptr_reg).toNat = 17 → nxt.fifo_half_full_reg = 1#1) := by
  dsimp only [slaveRespFifoSpec]
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  simp only [h01, Bool.false_eq_true, ↓reduceIte]
  have hLt32 : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat < 32 := by omega
  have hInc := bv6_add1_sub_toNat hLt32
  have hBoth : ((sf.fifo_wr_ptr_reg + 1#6) - (sf.fifo_rd_ptr_reg + 1#6)).toNat =
      (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat :=
    congrArg BitVec.toNat (bv6_add1_sub_add1 sf.fifo_wr_ptr_reg sf.fifo_rd_ptr_reg)
  have hWrZero : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat = 17 → wrEn = 0#1 := by
    intro h17
    rcases bv1_cases wrEn with rfl | rfl
    · rfl
    · have h0 := hWrGate rfl
      have h1 := hHf h17
      rw [h0] at h1; exact absurd h1 (by decide)
  by_cases hEq : sf.fifo_rd_ptr_reg = sf.fifo_wr_ptr_reg
  · have hEqB : (sf.fifo_rd_ptr_reg != sf.fifo_wr_ptr_reg) = false := by simp [hEq]
    have hZ : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat = 0 := by rw [hEq]; simp
    rcases bv1_cases wrEn with rfl | rfl <;> simp [hEqB, hZ, hInc]
  · have hNeB : (sf.fifo_rd_ptr_reg != sf.fifo_wr_ptr_reg) = true := by simp [bne_iff_ne, hEq]
    have hDec := bv6_sub_add1_toNat hEq
    rcases bv1_cases wrEn with rfl | rfl <;>
      cases hPop : (sf.fifo_rd_valid_reg == 0#1) || (rdEn == 1#1)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, h01]
      exact ⟨hBound, fun h17 => bv6_halfFull_of_16_17 (Or.inr h17)⟩
    · simp only [hNeB, Bool.and_true, Bool.false_eq_true, ↓reduceIte, h01, hDec]
      exact ⟨by omega, fun h17 => by omega⟩
    · simp only [Bool.and_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hInc]
      have hNe17 : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat ≠ 17 := fun h17 =>
        absurd (hWrZero h17) (by decide)
      exact ⟨by omega, fun h17 => bv6_halfFull_of_16_17 (Or.inl (by omega))⟩
    · simp only [hNeB, Bool.and_true, beq_self_eq_true, ↓reduceIte, hBoth]
      have hNe17 : (sf.fifo_wr_ptr_reg - sf.fifo_rd_ptr_reg).toNat ≠ 17 := fun h17 =>
        absurd (hWrZero h17) (by decide)
      exact ⟨by omega, fun h17 => absurd h17 hNe17⟩

private theorem preAcceptedRd_step (sa : CrossbarAddrRdState) (sAr : AxilAddr)
    (mAreRdy mRcRdy : BitVec 1)
    (hIdle : sa.state_reg = 0#1 → sa.m_rc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 0#1)
    (hBusy : sa.state_reg = 1#1 → sa.s_axil_aready_reg = 0#1)
    (hAct : sa.state_reg = 1#1 ∨ sa.s_axil_aready_reg = 1#1 → sAr.valid = 1#1) :
    let res := crossbarAddrRdSpec sa
      { rst := 0#1, s_axil_a := sAr, m_axil_aready := mAreRdy,
        m_wc_ready := 1#1, m_rc_ready := mRcRdy }
    (res.1.state_reg = 0#1 → res.1.m_rc_valid_reg = 0#1 ∧ res.1.m_axil_avalid_reg = 0#1) ∧
    (res.1.state_reg = 1#1 → res.1.s_axil_aready_reg = 0#1) ∧
    (preAcceptedRd res.1 +
      (if sAr.valid = 1#1 ∧ sa.s_axil_aready_reg = 1#1 then 1 else 0) =
     preAcceptedRd sa +
      (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 then 1 else 0)) := by
  rcases sa with ⟨st, ardy, sel, aval, dec, rcv⟩
  rcases sAr with ⟨addr, prot, av⟩
  rcases bv1_cases st with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := hIdle rfl
    rcases bv1_cases ardy with rfl | rfl <;> rcases bv1_cases av with rfl | rfl <;>
      cases hP : inPeriWindow addr <;> cases hM : inMemWindow addr <;>
      simp_all [crossbarAddrRdSpec, preAcceptedRd]
  · have hAr0 := hBusy rfl
    have hAv1 := hAct (Or.inl rfl)
    subst hAr0; subst hAv1
    rcases bv1_cases aval with rfl | rfl <;> rcases bv1_cases rcv with rfl | rfl <;>
      rcases bv1_cases mAreRdy with rfl | rfl <;> rcases bv1_cases mRcRdy with rfl | rfl <;>
      simp [crossbarAddrRdSpec, preAcceptedRd]

/-- Single-step count conservation for the ECO #13 R-channel skid slice (`qAxilRegRdS`) under
`rdNoEco13Backpressure`. -/
theorem sRegRdCount_step (sr : AxilRSkidSliceState) (rIn : AxilR) (sRReady : BitVec 1)
    (hInv : skidSliceInv sr.m_axil_rready_reg sr.s_axil_rvalid_reg sr.temp_s_axil_rvalid_reg)
    (hNoEco : rdNoEco13Backpressure sr sRReady) :
    let res := rSkidSliceEco13Spec 0#1 rIn sRReady sr
    skidSliceInv res.1.m_axil_rready_reg res.1.s_axil_rvalid_reg res.1.temp_s_axil_rvalid_reg ∧
    sRegRdCount res.1 + (if sr.s_axil_rvalid_reg = 1#1 ∧ sRReady = 1#1 then 1 else 0) =
      sRegRdCount sr + (if rIn.valid = 1#1 ∧ sr.m_axil_rready_reg = 1#1 then 1 else 0) := by
  rcases sr with ⟨mr, sd, srs, sv, td, tr, tv⟩
  rcases rIn with ⟨rd, rr, mv⟩
  simp only [skidSliceInv, rdNoEco13Backpressure] at hInv hNoEco
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    rcases bv1_cases tv with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
    rcases bv1_cases sRReady with rfl | rfl <;>
    simp_all [rSkidSliceEco13Spec, skidSliceInv, sRegRdCount]

/-- **All-Trace Read 1-Request-Yields-1-Response Conservation (under exact ECO #13
non-backpressure, `<= std3`)**:
Starting from `crossbarRdResetState`, over ANY AXI4-Lite-stable read sequence with `rst = 0`
and `rdNoEco13Backpressure` (satisfied by `/prv_axil` `picorv32_axi_adapter` on every cycle,
including idle and write cycles where `s.rready = 0`), at EVERY cycle `t : Nat`:
1. `sFifo` NEVER overflows (`(wr_ptr - rd_ptr).toNat ≤ 17 < 32`, proved purely from the
   registered `fifo_half_full_reg` backpressure).
2. Exact 1-to-1 conservation holds across the entire read crossbar (`sAddr + sFifo + sReg`):
   `#(accepted s.ar handshakes) + preAcceptedRd = sFifoCount + sRegRdCount + #(delivered s.r)`. -/
theorem qCrossbarRd_req_rsp_conservation_trace_safe (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilRdAddrStable crossbarRdResetState inputs)
    (hNoEco : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      rdNoEco13Backpressure st.sReg (inputs k).s.rready)
    (t : Nat) :
    let st (k : Nat) := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    ((st t).sFifo.fifo_wr_ptr_reg - (st t).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    countHandshakes (fun k => (inputs k).s.ar.valid == 1#1 && (out k).s.arready == 1#1) t +
      preAcceptedRd (st t).sAddr =
      sFifoCount (st t).sFifo + sRegRdCount (st t).sReg +
      countHandshakes (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1) t := by
  let st (k : Nat) := CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
  let out (k : Nat) := CrossbarRdOut.ofQ
    (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.state_reg = 1#1 → (st k).sAddr.s_axil_aready_reg = 0#1) ∧
      (((st k).sAddr.state_reg = 1#1 ∨ (st k).sAddr.s_axil_aready_reg = 1#1) →
        (inputs k).s.ar.valid = 1#1) ∧
      ((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
      (((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat = 17 →
        (st k).sFifo.fifo_half_full_reg = 1#1) ∧
      skidSliceInv (st k).sReg.m_axil_rready_reg (st k).sReg.s_axil_rvalid_reg
        (st k).sReg.temp_s_axil_rvalid_reg ∧
      countHandshakes (fun i => (inputs i).s.ar.valid == 1#1 && (out i).s.arready == 1#1) k +
        preAcceptedRd (st k).sAddr =
        sFifoCount (st k).sFifo + sRegRdCount (st k).sReg +
        countHandshakes (fun i => (out i).s.r.valid == 1#1 && (inputs i).s.rready == 1#1) k := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarRdState.ofQ_toQ, crossbarRdResetState,
        slaveRespFifoResetState, skidSliceInv, countHandshakes, preAcceptedRd, sFifoCount,
        sRegRdCount]
      refine ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd h (by decide),
        fun h => by rcases h with h | h <;> exact absurd h (by decide),
        by decide, fun h => absurd h (by decide),
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hBusy, hAct, hBound, hHf, hSkid, hBal⟩
      have hToQ : (st m).toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarRdState.toQ_ofQ]
      have hStepAll := qCrossbarRd_step_eq (st m) (inputs m)
      have hStNext : st (m + 1) = (crossbarRdStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst hStepAll
        dsimp only [st] at h1 ⊢
        simp only [qseq_stateAt_succ]
        rw [← hToQ]; exact h1
      have hOutCur : out m = (crossbarRdStepSpec (st m) (inputs m)).2 := by
        have h2 := congrArg Prod.snd hStepAll
        dsimp only [out] at h2 ⊢
        simp only [qseq_outAt_eq]
        rw [← hToQ]; exact h2
      have hRstM := hNoRst m
      have hNoEM := hNoEco m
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
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.r.valid == 1#1
          else (inputs m).m0.r.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo hBound hHf hWrGate
      have hFifoBal := slaveRespFifo_count_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.r.valid == 1#1
          else (inputs m).m0.r.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo (by omega)
      have hAddrBal := preAcceptedRd_step (st m).sAddr (inputs m).s.ar
        (if ((st m).sAddr.m_select_reg == 1#1) = true then
          (crossbarRdMasterSpec 0#1 (inputs m).s.ar
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m1 (st m).m1).2.1
         else
          (crossbarRdMasterSpec 0#1 (inputs m).s.ar
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) && !((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m0 (st m).m0).2.1)
        (BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1))
        hIdle hBusy hAct
      have hRegBal := sRegRdCount_step (st m).sReg
        { data := if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then 0#32
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.r.data else (inputs m).m0.r.data
        , resp := if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then 3#2
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.r.resp else (inputs m).m0.r.resp
        , valid := BitVec.ofBool
            ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
             ((st m).sFifo.fifo_rd_valid_reg == 1#1)) }
        (inputs m).s.rready hSkid hNoEM
      have hActNext : (st (m + 1)).sAddr.state_reg = 1#1 ∨
          (st (m + 1)).sAddr.s_axil_aready_reg = 1#1 → (inputs (m + 1)).s.ar.valid = 1#1 := by
        intro hN
        rw [hStNext] at hN
        have hArReadyEq : (out m).s.arready = (st m).sAddr.s_axil_aready_reg := by
          rw [hOutCur]; rfl
        rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
        · obtain ⟨hRc0, hAv0⟩ := hIdle hS0
          rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hR0 | hR1
          · rcases bv1_cases (inputs m).s.ar.valid with hV0 | hV1
            · simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRstM, hS0, hR0, hRc0, hAv0, hV0] at hN
            · exact (hStable m hRstM hV1 (by rw [hArReadyEq, hR0])).1
          · simp [crossbarRdStepSpec, crossbarAddrRdSpec, hRstM, hS0, hR1, hRc0, hAv0] at hN
        · have hR0 := hBusy hS1
          have hV1 := hAct (Or.inl hS1)
          exact (hStable m hRstM hV1 (by rw [hArReadyEq, hR0])).1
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
                   then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sFifo.fifo_rd_valid_reg = 1#1 then (1 : Nat) else 0) =
          (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
        rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h1 | h1 <;>
          rcases bv1_cases (st m).sReg.m_axil_rready_reg with h2 | h2 <;>
          cases hX : (if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
            else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                 then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) <;>
          simp [h1, h2]
      have hAccIff :
          (if (((inputs m).s.ar.valid == 1#1) && ((out m).s.arready == 1#1)) = true
           then (1 : Nat) else 0) =
          (if (inputs m).s.ar.valid = 1#1 ∧ (st m).sAddr.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hOutCur]; dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]
        rcases bv1_cases (inputs m).s.ar.valid with h1 | h1 <;>
          rcases bv1_cases (st m).sAddr.s_axil_aready_reg with h2 | h2 <;> simp [h1, h2]
      have hRspIff :
          (if (((out m).s.r.valid == 1#1) && ((inputs m).s.rready == 1#1)) = true
           then (1 : Nat) else 0) =
          (if (st m).sReg.s_axil_rvalid_reg = 1#1 ∧ (inputs m).s.rready = 1#1
           then 1 else 0) := by
        rw [hOutCur]; dsimp only [crossbarRdStepSpec, rSkidSliceEco13Spec]
        rcases bv1_cases (st m).sReg.s_axil_rvalid_reg with h1 | h1 <;>
          rcases bv1_cases (inputs m).s.rready with h2 | h2 <;> simp [h1, h2]
      refine ⟨?_, ?_, hActNext, ?_, ?_, ?_, ?_⟩
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hAddrBal.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hAddrBal.2.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hNoOv.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hNoOv.2
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hRegBal.1
      · have hA' : preAcceptedRd (st (m + 1)).sAddr +
            (if (inputs m).s.ar.valid = 1#1 ∧ (st m).sAddr.s_axil_aready_reg = 1#1 then 1 else 0) =
            preAcceptedRd (st m).sAddr +
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hAddrBal.2.2
        have hF' : sFifoCount (st (m + 1)).sFifo +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) =
            sFifoCount (st m).sFifo +
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
          have hF := hFifoBal
          dsimp only [sFifoCount] at hF ⊢
          rw [hFwIff, hFrIff] at hF
          exact hF
        have hR' : sRegRdCount (st (m + 1)).sReg +
            (if (st m).sReg.s_axil_rvalid_reg = 1#1 ∧ (inputs m).s.rready = 1#1 then 1 else 0) =
            sRegRdCount (st m).sReg +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
          rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hRegBal.2
        simp only [countHandshakes]
        rw [hAccIff, hRspIff]
        omega
  exact ⟨(hInv t).2.2.2.1, (hInv t).2.2.2.2.2.2⟩

/-- **All-Trace Read 1-Request-Yields-1-Response Conservation (`<= std3`)**:
specialised to unconditional `s.rready = 1` (corollary of
`qCrossbarRd_req_rsp_conservation_trace_safe`). -/
theorem qCrossbarRd_req_rsp_conservation_trace (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilRdAddrStable crossbarRdResetState inputs)
    (hRReady : ∀ k, (inputs k).s.rready = 1#1)
    (t : Nat) :
    let st (k : Nat) := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    ((st t).sFifo.fifo_wr_ptr_reg - (st t).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    countHandshakes (fun k => (inputs k).s.ar.valid == 1#1 && (out k).s.arready == 1#1) t +
      preAcceptedRd (st t).sAddr =
      sFifoCount (st t).sFifo + sRegRdCount (st t).sReg +
      countHandshakes (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1) t :=
  qCrossbarRd_req_rsp_conservation_trace_safe inputs hNoRst hStable
    (fun k h => by have hr := hRReady k; rw [hr] at h; exact absurd h.2.2 (by decide)) t

/-- **Reachable-From-Reset Fabricated Silicon Erratum Witness (R95 P0-10,
`axil_crossbar_rd.v:299`, `<= std3`)**:
Starting directly from `crossbarRdResetState` with `s.rready = 1` on EVERY cycle (zero ECO #13
backpressure), issuing 3 pipelined reads — mapped `AR1` (`0x4000_0000` → `m0`), unmapped `AR2`
(`0x2000_0000` → `DECERR`, retaining `m_select_reg = 0`), and mapped `AR3` (`0x4000_0000` →
`m0`) — reaches cycle `11` with `sFifo` holding `AR2`'s synthetic `DECERR` head
(`fifo_rd_valid_reg = 1, fifo_rd_decerr_reg = 1, fifo_rd_select_reg = 0`) while `m0.fifo` still
holds `AR3` (`wr_ptr = 2, rd_ptr = 1`). When `m0` responds to `AR3` (`0x22222222`) on cycle
`11`, fabricated silicon `qCrossbarRd` spuriously asserts `out.m0.rready = 1`, pops `m0.fifo`
(`fifo_rd_ptr_reg : 1 → 2`), and drops `0x22222222` while `sReg` latches `AR2`'s synthetic
`DECERR` (`rdata = 0`). -/
theorem qCrossbarRd_decerr_rready_erratum :
    let mkIn (av : BitVec 1) (addr : BitVec 32) (m0rv : BitVec 1) : CrossbarRdIn :=
      { rst := 0#1
      , s   := { ar := { addr := addr, prot := 0#3, valid := av }, rready := 1#1 }
      , m0  := { arready := 1#1, r := { data := 0x22222222#32, resp := 0#2, valid := m0rv } }
      , m1  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k ≤ 3 then mkIn 1#1 0x40000000#32 0#1
      else if k ≤ 6 then mkIn 1#1 0x20000000#32 0#1
      else if k ≤ 9 then mkIn 1#1 0x40000000#32 0#1
      else if k == 10 then mkIn 1#1 0x40000000#32 1#1
      else if k == 11 then mkIn 0#1 0#32 1#1
      else mkIn 0#1 0#32 0#1
    let stAt (k : Nat) := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (stAt 11).sFifo.fifo_rd_valid_reg = 1#1 ∧
    (stAt 11).sFifo.fifo_rd_decerr_reg = 1#1 ∧
    (stAt 11).m0.fifo.fifo_wr_ptr_reg = 2#6 ∧
    (stAt 11).m0.fifo.fifo_rd_ptr_reg = 1#6 ∧
    (outAt 11).m0.rready = 1#1 ∧
    (stAt 12).m0.fifo.fifo_rd_ptr_reg = 2#6 ∧
    (stAt 12).sReg.s_axil_rvalid_reg = 1#1 ∧
    (stAt 12).sReg.s_axil_rresp_reg = axilRespDecerr ∧
    (stAt 12).sReg.s_axil_rdata_reg = 0#32 := by
  intro mkIn inputs stAt outAt
  let v0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
  let vD1 := v0.modify 1 (fun _ => 1#1)
  let mkS (st ardy av dec rcv : BitVec 1)
      (wr rd : BitVec 6) (rdec rv : BitVec 1) (vd : QVec (BitVec 1) 32)
      (sv : BitVec 1) (sd : BitVec 32) (sr : BitVec 2)
      (w0 r0 : BitVec 6) (g0 ar0 av0 : BitVec 1) (a0 a1 : BitVec 32) : CrossbarRdState :=
    { sAddr := { state_reg := st, s_axil_aready_reg := ardy, m_select_reg := 0#1,
                 m_axil_avalid_reg := av, m_decerr_reg := dec, m_rc_valid_reg := rcv }
    , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := v0,
                 fifo_decerr := vd, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := rdec,
                 fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
    , sReg  := { m_axil_rready_reg := 1#1, s_axil_rdata_reg := sd, s_axil_rresp_reg := sr,
                 s_axil_rvalid_reg := sv, temp_s_axil_rdata_reg := 0#32,
                 temp_s_axil_rresp_reg := 0#2, temp_s_axil_rvalid_reg := 0#1 }
    , m0    := { fifo := { fifo_wr_ptr_reg := w0, fifo_rd_ptr_reg := r0, fifo_half_full_reg := 0#1 }
               , arb  := { grant_reg := g0, grant_valid_reg := g0, grant_encoded_reg := 0#1 }
               , reg  := { s_axil_aready_reg := ar0, m_axil_aaddr_reg := a0,
                           m_axil_aprot_reg := 0#3, m_axil_avalid_reg := av0 } }
    , m1    := { fifo := { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6,
                           fifo_half_full_reg := 0#1 }
               , arb  := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
               , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a1,
                           m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 } } }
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
  let exp : Nat → CrossbarRdState
    | 0  => crossbarRdResetState
    | 1  => mkS 1#1 0#1 1#1 0#1 1#1 0#6 0#6 0#1 0#1 v0 0#1 0#32 0#2
              0#6 0#6 0#1 1#1 0#1 0#32 0#32
    | 2  => mkS 1#1 0#1 1#1 0#1 0#1 1#6 0#6 0#1 0#1 v0 0#1 0x22222222#32 0#2
              0#6 0#6 1#1 1#1 0#1 0x40000000#32 0x40000000#32
    | 3  => mkS 0#1 1#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 v0 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 0#1 1#1 0x40000000#32 0x40000000#32
    | 4  => mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 v0 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 1#1 0#1 0x40000000#32 0x40000000#32
    | 5  => mkS 1#1 0#1 0#1 1#1 1#1 1#6 1#6 0#1 1#1 v0 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 1#1 0#1 0x20000000#32 0x20000000#32
    | 6  => mkS 0#1 1#1 0#1 1#1 0#1 2#6 1#6 0#1 1#1 vD1 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 1#1 0#1 0x20000000#32 0x20000000#32
    | 7  => mkS 0#1 0#1 0#1 1#1 0#1 2#6 1#6 0#1 1#1 vD1 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 1#1 0#1 0x20000000#32 0x20000000#32
    | 8  => mkS 1#1 0#1 1#1 0#1 1#1 2#6 1#6 0#1 1#1 vD1 0#1 0x22222222#32 0#2
              1#6 0#6 0#1 1#1 0#1 0x40000000#32 0x40000000#32
    | 9  => mkS 1#1 0#1 1#1 0#1 0#1 3#6 1#6 0#1 1#1 vD1 0#1 0x22222222#32 0#2
              1#6 0#6 1#1 1#1 0#1 0x40000000#32 0x40000000#32
    | 10 => mkS 0#1 1#1 0#1 0#1 0#1 3#6 1#6 0#1 1#1 vD1 0#1 0x22222222#32 0#2
              2#6 0#6 0#1 0#1 1#1 0x40000000#32 0x40000000#32
    | 11 => mkS 0#1 0#1 0#1 0#1 0#1 3#6 2#6 1#1 1#1 vD1 1#1 0x22222222#32 0#2
              2#6 1#6 0#1 1#1 0#1 0x40000000#32 0x40000000#32
    | _  => mkS 0#1 0#1 0#1 0#1 0#1 3#6 3#6 0#1 1#1 vD1 1#1 0#32 axilRespDecerr
              2#6 2#6 0#1 1#1 0#1 0#32 0#32
  have hRun : ∀ k ≤ 12, crossbarRdRun crossbarRdResetState inputs k = exp k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < 12 := Nat.lt_of_succ_le hk
      change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs m) (inputs m)).1 = _
      rw [ih (Nat.le_of_lt hm)]
      match m, hm with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
      | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
        dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          rSkidSliceEco13Spec, crossbarRdResetState, crossbarRdMasterResetState,
          slaveRespFifoResetState, masterFifoResetState, exp, inputs, mkIn, mkS]
        simp only [hG, hMod0, hMod2]; rfl
  have hSt : ∀ k, stAt k = crossbarRdRun crossbarRdResetState inputs k :=
    fun k => qCrossbarRd_stateAt_eq_run crossbarRdResetState inputs k
  have hOut11 : outAt 11 =
      (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs 11) (inputs 11)).2 := by
    have hToQ : (crossbarRdRun crossbarRdResetState inputs 11).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) 11 := by
      rw [← hSt 11, CrossbarRdState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarRd_step_eq (crossbarRdRun crossbarRdResetState inputs 11) (inputs 11))
    dsimp only at hS
    change CrossbarRdOut.ofQ (qCrossbarRd.outAt _ _ 11) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  rw [hSt 11, hSt 12, hOut11, hRun 11 (by decide), hRun 12 (by decide)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
