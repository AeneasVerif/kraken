/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO AXI4-Lite Register Slices (`axil_register_rd`, `axil_register_wr`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register`)

Quartz models of all 4 parameterizations of `axil_register_rd.v` and `axil_register_wr.v`
fabricated inside `/axil_demux`:

| Module | Instance(s) in `/axil_demux` | Params | FFs |
| :--- | :--- | :--- | ---: |
| `qAxilRegRdM` | `axil_crossbar_rd_inst/m_ifaces_{0,1}__reg_inst` | `AR=1, R=0, USE_ECO=0` | `37` |
| `qAxilRegRdS` | `axil_crossbar_rd_inst/s_ifaces_0__reg_inst` | `AR=0, R=2, USE_ECO=1` | `71` |
| `qAxilRegWrS` | `axil_crossbar_wr_inst/s_ifaces_0__reg_inst` | `AW=0, W=0, B=1` | `4` |
| `qAxilRegWrM` | `axil_crossbar_wr_inst/m_ifaces_{0,1}__reg_inst` | `AW=1, W=2, B=0` | `112` |

## Reset Style
All 4 register slices use **asynchronous active-high `rst`**
(`always @(posedge clk or posedge rst)`), clearing every flip-flop to `0`. Zero RTL registers
were removed by synthesis in any of the 4 slices (`37 + 37 + 71 + 4 + 112 + 112 = 373` FF total
across the 6 instances).

## Silicon ECO #13 Note (`axil_register_rd_32_32_4_0_2`, `USE_ECO = 1`)
In the fabricated netlist for `axil_register_rd_32_32_4_0_2` (`s_ifaces_0__reg_inst` in
`axil_crossbar_rd_inst`), ECO #13 tied the clock-gate enable of `s_axil_rvalid_reg`,
`s_axil_rdata_reg`, and `s_axil_rresp_reg` high under the parent clock gate
(`m_axil_rready_reg || s_axil_rready`). Consequently:
- Whenever `¬(m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧ s_axil_rready = 0)` — in
  particular whenever `s_axil_rvalid_reg = 1 → s_axil_rready = 1`, as maintained by
  `picorv32_axi_adapter` in closed loop with `/axil_demux` — `qAxilRegRdS` is **bit-for-bit
  identical** to the clean skid buffer `qAxilRegRdSClean` (`USE_ECO = 0`) and satisfies full
  AXI4-Lite valid/ready stability and exact 1-in/1-out transfer conservation.
- Under simultaneous backpressure (`m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧
  s_axil_rready = 0`), ECO #13 zeroes `s_axil_rdata_reg`/`s_axil_rresp_reg` and overwrites
  `s_axil_rvalid_reg` with `m_axil_rvalid` (proven explicitly in `qAxilRegRdS_eco13_hazard`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Primitive Slice Steppers (`REG_TYPE = 1` Simple & `REG_TYPE = 2` Skid) -/

/-- Simple register slice (`REG_TYPE = 1`, `37` FF) for an AXI4-Lite address channel (`AR`/`AW`).
Async active-high `rst` clears all flops to `0`. -/
@[expose] def stepAddrSimpleSlice {var fn}
    (rst : QExpr var fn .bool)
    (sAddr : QExpr var fn AxilAddr.qtype)
    (mReady : QExpr var fn .bool)
    (st : QExpr var fn AxilAddrSimpleSliceState.qtype) :
    QEExpr var fn (.pair AxilAddrSimpleSliceState.qtype (.pair .bool AxilAddr.qtype)) :=
  (quartz|
    let s := $st
    let a := $sAddr
    let sRdy := s.s_axil_aready_reg
    let mValNext := if sRdy then a.valid else if $mReady then false else s.m_axil_avalid_reg
    let nxt : AxilAddrSimpleSliceState :=
      if $rst then default
      else
        { s_axil_aready_reg := !mValNext
        , m_axil_aaddr_reg  := if sRdy then a.addr else s.m_axil_aaddr_reg
        , m_axil_aprot_reg  := if sRdy then a.prot else s.m_axil_aprot_reg
        , m_axil_avalid_reg := mValNext }
    let mOut : AxilAddr :=
      { addr := s.m_axil_aaddr_reg, prot := s.m_axil_aprot_reg, valid := s.m_axil_avalid_reg }
    (nxt, (sRdy, mOut)))

/-- Simple register slice (`REG_TYPE = 1`, `4` FF) for the AXI4-Lite `B` response channel.
Async active-high `rst` clears all flops to `0`. -/
@[expose] def stepBSimpleSlice {var fn}
    (rst : QExpr var fn .bool)
    (mB : QExpr var fn AxilB.qtype)
    (sReady : QExpr var fn .bool)
    (st : QExpr var fn AxilBSimpleSliceState.qtype) :
    QEExpr var fn (.pair AxilBSimpleSliceState.qtype (.pair .bool AxilB.qtype)) :=
  (quartz|
    let s := $st
    let b := $mB
    let mRdy := s.m_axil_bready_reg
    let sValNext := if mRdy then b.valid else if $sReady then false else s.s_axil_bvalid_reg
    let nxt : AxilBSimpleSliceState :=
      if $rst then default
      else
        { m_axil_bready_reg := !sValNext
        , s_axil_bresp_reg  := if mRdy then b.resp else s.s_axil_bresp_reg
        , s_axil_bvalid_reg := sValNext }
    let sOut : AxilB := { resp := s.s_axil_bresp_reg, valid := s.s_axil_bvalid_reg }
    (nxt, (mRdy, sOut)))

/-- Full-throughput skid buffer (`REG_TYPE = 2`, `75` FF) for the AXI4-Lite `W` channel.
Async active-high `rst` clears all flops to `0`. -/
@[expose] def stepWSkidSlice {var fn}
    (rst : QExpr var fn .bool)
    (sW : QExpr var fn AxilW.qtype)
    (mReady : QExpr var fn .bool)
    (st : QExpr var fn AxilWSkidSliceState.qtype) :
    QEExpr var fn (.pair AxilWSkidSliceState.qtype (.pair .bool AxilW.qtype)) :=
  (quartz|
    let s := $st
    let w := $sW
    let sRdy := s.s_axil_wready_reg
    let mVal := s.m_axil_wvalid_reg
    let tVal := s.temp_m_axil_wvalid_reg
    let toOut  := sRdy && ($mReady || !mVal)
    let toTemp := sRdy && !$mReady && mVal
    let tmpOut := !sRdy && $mReady
    let sRdyEarly := $mReady || (!tVal && (!mVal || !w.valid))
    let mValNext  := if toOut then w.valid else if tmpOut then tVal else mVal
    let tValNext  := if toTemp then w.valid else if tmpOut then false else tVal
    let nxt : AxilWSkidSliceState :=
      if $rst then default
      else
        { s_axil_wready_reg      := sRdyEarly
        , m_axil_wdata_reg       := if toOut then w.data
                                    else if tmpOut then s.temp_m_axil_wdata_reg
                                    else s.m_axil_wdata_reg
        , m_axil_wstrb_reg       := if toOut then w.strb
                                    else if tmpOut then s.temp_m_axil_wstrb_reg
                                    else s.m_axil_wstrb_reg
        , m_axil_wvalid_reg      := mValNext
        , temp_m_axil_wdata_reg  := if toTemp then w.data else s.temp_m_axil_wdata_reg
        , temp_m_axil_wstrb_reg  := if toTemp then w.strb else s.temp_m_axil_wstrb_reg
        , temp_m_axil_wvalid_reg := tValNext }
    let mOut : AxilW :=
      { data := s.m_axil_wdata_reg, strb := s.m_axil_wstrb_reg, valid := mVal }
    (nxt, (sRdy, mOut)))

/-- Clean (`USE_ECO = 0`) skid buffer (`REG_TYPE = 2`, `71` FF) for the AXI4-Lite `R` channel.
Async active-high `rst` clears all flops to `0`. -/
@[expose] def stepRSkidSliceClean {var fn}
    (rst : QExpr var fn .bool)
    (mR : QExpr var fn AxilR.qtype)
    (sReady : QExpr var fn .bool)
    (st : QExpr var fn AxilRSkidSliceState.qtype) :
    QEExpr var fn (.pair AxilRSkidSliceState.qtype (.pair .bool AxilR.qtype)) :=
  (quartz|
    let s := $st
    let r := $mR
    let mRdy := s.m_axil_rready_reg
    let sVal := s.s_axil_rvalid_reg
    let tVal := s.temp_s_axil_rvalid_reg
    let toOut  := mRdy && ($sReady || !sVal)
    let toTemp := mRdy && !$sReady && sVal
    let tmpOut := !mRdy && $sReady
    let mRdyEarly := $sReady || (!tVal && (!sVal || !r.valid))
    let sValNext  := if toOut then r.valid else if tmpOut then tVal else sVal
    let tValNext  := if toTemp then r.valid else if tmpOut then false else tVal
    let nxt : AxilRSkidSliceState :=
      if $rst then default
      else
        { m_axil_rready_reg      := mRdyEarly
        , s_axil_rdata_reg       := if toOut then r.data
                                    else if tmpOut then s.temp_s_axil_rdata_reg
                                    else s.s_axil_rdata_reg
        , s_axil_rresp_reg       := if toOut then r.resp
                                    else if tmpOut then s.temp_s_axil_rresp_reg
                                    else s.s_axil_rresp_reg
        , s_axil_rvalid_reg      := sValNext
        , temp_s_axil_rdata_reg  := if toTemp then r.data else s.temp_s_axil_rdata_reg
        , temp_s_axil_rresp_reg  := if toTemp then r.resp else s.temp_s_axil_rresp_reg
        , temp_s_axil_rvalid_reg := tValNext }
    let sOut : AxilR :=
      { data := s.s_axil_rdata_reg, resp := s.s_axil_rresp_reg, valid := sVal }
    (nxt, (mRdy, sOut)))

/-- Silicon ECO #13 (`USE_ECO = 1`) skid buffer (`REG_TYPE = 2`, `71` FF) matching the fabricated
`axil_register_rd_32_32_4_0_2` netlist bit-for-bit.
Differs from `stepRSkidSliceClean` solely when `mRdy = 1 ∧ sReady = 0 ∧ sVal = 1` (skid under
backpressure), where the ECO #13 tied-high output clock gate updates `s_axil_rvalid_reg` to
`r.valid` and zeroes `s_axil_rdata_reg` / `s_axil_rresp_reg`. -/
@[expose] def stepRSkidSliceEco13 {var fn}
    (rst : QExpr var fn .bool)
    (mR : QExpr var fn AxilR.qtype)
    (sReady : QExpr var fn .bool)
    (st : QExpr var fn AxilRSkidSliceState.qtype) :
    QEExpr var fn (.pair AxilRSkidSliceState.qtype (.pair .bool AxilR.qtype)) :=
  (quartz|
    let s := $st
    let r := $mR
    let mRdy := s.m_axil_rready_reg
    let sVal := s.s_axil_rvalid_reg
    let tVal := s.temp_s_axil_rvalid_reg
    let toOut  := mRdy && ($sReady || !sVal)
    let toTemp := mRdy && !$sReady && sVal
    let tmpOut := !mRdy && $sReady
    let enOut  := mRdy || $sReady
    let mRdyEarly := $sReady || (!tVal && (!sVal || !r.valid))
    let sValComb  := (mRdy && r.valid) || (tmpOut && tVal)
    let sValNext  := if enOut then sValComb else sVal
    let sDataNext := if enOut then
                       (if toOut then r.data
                        else if tmpOut then s.temp_s_axil_rdata_reg
                        else 0#32)
                     else s.s_axil_rdata_reg
    let sRespNext := if enOut then
                       (if toOut then r.resp
                        else if tmpOut then s.temp_s_axil_rresp_reg
                        else 0#2)
                     else s.s_axil_rresp_reg
    let tValNext  := if toTemp then r.valid else if tmpOut then false else tVal
    let nxt : AxilRSkidSliceState :=
      if $rst then default
      else
        { m_axil_rready_reg      := mRdyEarly
        , s_axil_rdata_reg       := sDataNext
        , s_axil_rresp_reg       := sRespNext
        , s_axil_rvalid_reg      := sValNext
        , temp_s_axil_rdata_reg  := if toTemp then r.data else s.temp_s_axil_rdata_reg
        , temp_s_axil_rresp_reg  := if toTemp then r.resp else s.temp_s_axil_rresp_reg
        , temp_s_axil_rvalid_reg := tValNext }
    let sOut : AxilR :=
      { data := s.s_axil_rdata_reg, resp := s.s_axil_rresp_reg, valid := sVal }
    (nxt, (mRdy, sOut)))

/-! ## 2. Standalone Fabricated `axil_register_rd` / `axil_register_wr` Modules -/

/-- `axil_register_rd` (`AR_REG_TYPE = 1, R_REG_TYPE = 0, USE_ECO = 0`, `37` FF).
Mirrors `axil_crossbar_rd_inst/m_ifaces_{0,1}__reg_inst` (`axil_register_rd_32_32_4_1_0{0,1}`). -/
@[expose] def qAxilRegRdM :
    QSeqModule AxilRegRdIn.qtype AxilAddrSimpleSliceState.qtype AxilRegRdOut.qtype :=
  mkSeq "axil_register_rd_32_32_4_1_0" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (stNext, (sArRdy, mAr)) := $stepAddrSimpleSlice(inp.rst, inp.s.ar, inp.m.arready, st)
        let out : AxilRegRdOut :=
          { s := { arready := sArRdy, r := inp.m.r }
          , m := { ar := mAr, rready := inp.s.rready } }
        (stNext, out))

/-- `axil_register_rd` (`AR_REG_TYPE = 0, R_REG_TYPE = 2, USE_ECO = 1`, `71` FF).
Mirrors `axil_crossbar_rd_inst/s_ifaces_0__reg_inst` (`axil_register_rd_32_32_4_0_2`). -/
@[expose] def qAxilRegRdS :
    QSeqModule AxilRegRdIn.qtype AxilRSkidSliceState.qtype AxilRegRdOut.qtype :=
  mkSeq "axil_register_rd_32_32_4_0_2" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (stNext, (mRRdy, sR)) := $stepRSkidSliceEco13(inp.rst, inp.m.r, inp.s.rready, st)
        let out : AxilRegRdOut :=
          { s := { arready := inp.m.arready, r := sR }
          , m := { ar := inp.s.ar, rready := mRRdy } }
        (stNext, out))

/-- Clean (`USE_ECO = 0`) comparator for `axil_register_rd` (`AR = 0, R = 2`, `71` FF). -/
@[expose] def qAxilRegRdSClean :
    QSeqModule AxilRegRdIn.qtype AxilRSkidSliceState.qtype AxilRegRdOut.qtype :=
  mkSeq "axil_register_rd_32_32_4_0_2_clean" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (stNext, (mRRdy, sR)) := $stepRSkidSliceClean(inp.rst, inp.m.r, inp.s.rready, st)
        let out : AxilRegRdOut :=
          { s := { arready := inp.m.arready, r := sR }
          , m := { ar := inp.s.ar, rready := mRRdy } }
        (stNext, out))

/-- `axil_register_wr` (`AW_REG_TYPE = 0, W_REG_TYPE = 0, B_REG_TYPE = 1`, `4` FF).
Mirrors `axil_crossbar_wr_inst/s_ifaces_0__reg_inst` (`axil_register_wr_32_32_4_0_0_1`). -/
@[expose] def qAxilRegWrS :
    QSeqModule AxilRegWrIn.qtype AxilBSimpleSliceState.qtype AxilRegWrOut.qtype :=
  mkSeq "axil_register_wr_32_32_4_0_0_1" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (stNext, (mBRdy, sB)) := $stepBSimpleSlice(inp.rst, inp.m.b, inp.s.bready, st)
        let out : AxilRegWrOut :=
          { s := { awready := inp.m.awready, wready := inp.m.wready, b := sB }
          , m := { aw := inp.s.aw, w := inp.s.w, bready := mBRdy } }
        (stNext, out))

/-- `axil_register_wr` (`AW_REG_TYPE = 1, W_REG_TYPE = 2, B_REG_TYPE = 0`, `112` FF).
Mirrors `axil_crossbar_wr_inst/m_ifaces_{0,1}__reg_inst` (`axil_register_wr_32_32_4_1_2_0{0,1}`). -/
@[expose] def qAxilRegWrM :
    QSeqModule AxilRegWrIn.qtype AxilRegWrMState.qtype AxilRegWrOut.qtype :=
  mkSeq "axil_register_wr_32_32_4_1_2_0" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (awNext, (sAwRdy, mAw)) := $stepAddrSimpleSlice(inp.rst, inp.s.aw, inp.m.awready, st.aw)
        let (wNext, (sWRdy, mW))    := $stepWSkidSlice(inp.rst, inp.s.w, inp.m.wready, st.w)
        let out : AxilRegWrOut :=
          { s := { awready := sAwRdy, wready := sWRdy, b := inp.m.b }
          , m := { aw := mAw, w := mW, bready := inp.s.bready } }
        ({ aw := awNext, w := wNext }, out))

/-! ## 3. Well-Formedness & State-Size Certificates (`<= std3`) -/

theorem qAxilRegRdM_wf : qAxilRegRdM.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qAxilRegRdS_wf : qAxilRegRdS.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qAxilRegRdSClean_wf : qAxilRegRdSClean.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qAxilRegWrS_wf : qAxilRegWrS.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qAxilRegWrM_wf : qAxilRegWrM.Wf := QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem register_state_sizes :
    AxilAddrSimpleSliceState.qtype.size = 37 ∧
    AxilRSkidSliceState.qtype.size = 71 ∧
    AxilBSimpleSliceState.qtype.size = 4 ∧
    AxilRegWrMState.qtype.size = 112 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Algebraic Step Specifications (Zero-Simp `rfl` Equivalences) -/

/-- Functional step specification of `stepAddrSimpleSlice`. -/
@[expose] def addrSimpleSliceSpec (rst : BitVec 1) (sAddr : AxilAddr) (mReady : BitVec 1)
    (st : AxilAddrSimpleSliceState) : AxilAddrSimpleSliceState × BitVec 1 × AxilAddr :=
  let mOut : AxilAddr :=
    { addr := st.m_axil_aaddr_reg, prot := st.m_axil_aprot_reg, valid := st.m_axil_avalid_reg }
  let nxt : AxilAddrSimpleSliceState :=
    if rst == 1#1 then
      { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
        m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 }
    else
      let mv := if st.s_axil_aready_reg == 1#1 then sAddr.valid
                else if mReady == 1#1 then 0#1
                else st.m_axil_avalid_reg
      { s_axil_aready_reg := BitVec.ofBool (mv == 0#1)
      , m_axil_aaddr_reg  := if st.s_axil_aready_reg == 1#1 then sAddr.addr else st.m_axil_aaddr_reg
      , m_axil_aprot_reg  := if st.s_axil_aready_reg == 1#1 then sAddr.prot else st.m_axil_aprot_reg
      , m_axil_avalid_reg := mv }
  (nxt, st.s_axil_aready_reg, mOut)

/-- Functional step specification of `stepBSimpleSlice`. -/
@[expose] def bSimpleSliceSpec (rst : BitVec 1) (mB : AxilB) (sReady : BitVec 1)
    (st : AxilBSimpleSliceState) : AxilBSimpleSliceState × BitVec 1 × AxilB :=
  let sOut : AxilB := { resp := st.s_axil_bresp_reg, valid := st.s_axil_bvalid_reg }
  let nxt : AxilBSimpleSliceState :=
    if rst == 1#1 then
      { m_axil_bready_reg := 0#1, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := 0#1 }
    else
      let sv := if st.m_axil_bready_reg == 1#1 then mB.valid
                else if sReady == 1#1 then 0#1
                else st.s_axil_bvalid_reg
      { m_axil_bready_reg := BitVec.ofBool (sv == 0#1)
      , s_axil_bresp_reg  := if st.m_axil_bready_reg == 1#1 then mB.resp else st.s_axil_bresp_reg
      , s_axil_bvalid_reg := sv }
  (nxt, st.m_axil_bready_reg, sOut)

/-- Functional step specification of `stepWSkidSlice`. -/
@[expose] def wSkidSliceSpec (rst : BitVec 1) (sW : AxilW) (mReady : BitVec 1)
    (st : AxilWSkidSliceState) : AxilWSkidSliceState × BitVec 1 × AxilW :=
  let mOut : AxilW :=
    { data := st.m_axil_wdata_reg, strb := st.m_axil_wstrb_reg, valid := st.m_axil_wvalid_reg }
  let nxt : AxilWSkidSliceState :=
    if rst == 1#1 then
      { s_axil_wready_reg := 0#1, m_axil_wdata_reg := 0#32, m_axil_wstrb_reg := 0#4,
        m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
        temp_m_axil_wvalid_reg := 0#1 }
    else
      let sr := st.s_axil_wready_reg == 1#1
      let mr := mReady == 1#1
      let mv := st.m_axil_wvalid_reg == 1#1
      let tv := st.temp_m_axil_wvalid_reg == 1#1
      let sv := sW.valid == 1#1
      let toOut  := sr && (mr || !mv)
      let toTemp := sr && !mr && mv
      let tmpOut := !sr && mr
      { s_axil_wready_reg := BitVec.ofBool (mr || (!tv && (!mv || !sv)))
      , m_axil_wdata_reg  := if toOut then sW.data
                             else if tmpOut then st.temp_m_axil_wdata_reg
                             else st.m_axil_wdata_reg
      , m_axil_wstrb_reg  := if toOut then sW.strb
                             else if tmpOut then st.temp_m_axil_wstrb_reg
                             else st.m_axil_wstrb_reg
      , m_axil_wvalid_reg := if toOut then sW.valid
                             else if tmpOut then st.temp_m_axil_wvalid_reg
                             else st.m_axil_wvalid_reg
      , temp_m_axil_wdata_reg  := if toTemp then sW.data else st.temp_m_axil_wdata_reg
      , temp_m_axil_wstrb_reg  := if toTemp then sW.strb else st.temp_m_axil_wstrb_reg
      , temp_m_axil_wvalid_reg := if toTemp then sW.valid
                                  else if tmpOut then 0#1
                                  else st.temp_m_axil_wvalid_reg }
  (nxt, st.s_axil_wready_reg, mOut)

/-- Functional step specification of `stepRSkidSliceClean`. -/
@[expose] def rSkidSliceCleanSpec (rst : BitVec 1) (mR : AxilR) (sReady : BitVec 1)
    (st : AxilRSkidSliceState) : AxilRSkidSliceState × BitVec 1 × AxilR :=
  let sOut : AxilR :=
    { data := st.s_axil_rdata_reg, resp := st.s_axil_rresp_reg, valid := st.s_axil_rvalid_reg }
  let nxt : AxilRSkidSliceState :=
    if rst == 1#1 then
      { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
        s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 }
    else
      let mr := st.m_axil_rready_reg == 1#1
      let sr := sReady == 1#1
      let sv := st.s_axil_rvalid_reg == 1#1
      let tv := st.temp_s_axil_rvalid_reg == 1#1
      let mv := mR.valid == 1#1
      let toOut  := mr && (sr || !sv)
      let toTemp := mr && !sr && sv
      let tmpOut := !mr && sr
      { m_axil_rready_reg := BitVec.ofBool (sr || (!tv && (!sv || !mv)))
      , s_axil_rdata_reg  := if toOut then mR.data
                             else if tmpOut then st.temp_s_axil_rdata_reg
                             else st.s_axil_rdata_reg
      , s_axil_rresp_reg  := if toOut then mR.resp
                             else if tmpOut then st.temp_s_axil_rresp_reg
                             else st.s_axil_rresp_reg
      , s_axil_rvalid_reg := if toOut then mR.valid
                             else if tmpOut then st.temp_s_axil_rvalid_reg
                             else st.s_axil_rvalid_reg
      , temp_s_axil_rdata_reg  := if toTemp then mR.data else st.temp_s_axil_rdata_reg
      , temp_s_axil_rresp_reg  := if toTemp then mR.resp else st.temp_s_axil_rresp_reg
      , temp_s_axil_rvalid_reg := if toTemp then mR.valid
                                  else if tmpOut then 0#1
                                  else st.temp_s_axil_rvalid_reg }
  (nxt, st.m_axil_rready_reg, sOut)

/-- Functional step specification of `stepRSkidSliceEco13`. -/
@[expose] def rSkidSliceEco13Spec (rst : BitVec 1) (mR : AxilR) (sReady : BitVec 1)
    (st : AxilRSkidSliceState) : AxilRSkidSliceState × BitVec 1 × AxilR :=
  let sOut : AxilR :=
    { data := st.s_axil_rdata_reg, resp := st.s_axil_rresp_reg, valid := st.s_axil_rvalid_reg }
  let nxt : AxilRSkidSliceState :=
    if rst == 1#1 then
      { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
        s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 }
    else
      let mr := st.m_axil_rready_reg == 1#1
      let sr := sReady == 1#1
      let sv := st.s_axil_rvalid_reg == 1#1
      let tv := st.temp_s_axil_rvalid_reg == 1#1
      let mv := mR.valid == 1#1
      let toOut  := mr && (sr || !sv)
      let toTemp := mr && !sr && sv
      let tmpOut := !mr && sr
      let enOut  := mr || sr
      { m_axil_rready_reg := BitVec.ofBool (sr || (!tv && (!sv || !mv)))
      , s_axil_rdata_reg  := if enOut then
                               (if toOut then mR.data
                                else if tmpOut then st.temp_s_axil_rdata_reg
                                else 0#32)
                             else st.s_axil_rdata_reg
      , s_axil_rresp_reg  := if enOut then
                               (if toOut then mR.resp
                                else if tmpOut then st.temp_s_axil_rresp_reg
                                else 0#2)
                             else st.s_axil_rresp_reg
      , s_axil_rvalid_reg := if enOut then
                               BitVec.ofBool ((mr && mv) || (tmpOut && tv))
                             else st.s_axil_rvalid_reg
      , temp_s_axil_rdata_reg  := if toTemp then mR.data else st.temp_s_axil_rdata_reg
      , temp_s_axil_rresp_reg  := if toTemp then mR.resp else st.temp_s_axil_rresp_reg
      , temp_s_axil_rvalid_reg := if toTemp then mR.valid
                                  else if tmpOut then 0#1
                                  else st.temp_s_axil_rvalid_reg }
  (nxt, st.m_axil_rready_reg, sOut)

theorem stepAddrSimpleSlice_eq (rst : BitVec 1) (sAddr : AxilAddr) (mReady : BitVec 1)
    (st : AxilAddrSimpleSliceState) :
    let res := (stepAddrSimpleSlice (.const rst) (.const sAddr.toQ) (.const mReady)
                 (.const st.toQ)).interp
    (AxilAddrSimpleSliceState.ofQ res.1, res.2.1, AxilAddr.ofQ res.2.2) =
      addrSimpleSliceSpec rst sAddr mReady st := by
  rcases st with ⟨sr, ma, mp, mv⟩
  rcases sAddr with ⟨sa, sp, sv⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases sr with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
      rcases bv1_cases sv with rfl | rfl <;> rcases bv1_cases mReady with rfl | rfl <;> rfl
  · rfl

theorem stepBSimpleSlice_eq (rst : BitVec 1) (mB : AxilB) (sReady : BitVec 1)
    (st : AxilBSimpleSliceState) :
    let res :=
      (stepBSimpleSlice (.const rst) (.const mB.toQ) (.const sReady) (.const st.toQ)).interp
    (AxilBSimpleSliceState.ofQ res.1, res.2.1, AxilB.ofQ res.2.2) =
      bSimpleSliceSpec rst mB sReady st := by
  rcases st with ⟨mr, sb, sv⟩
  rcases mB with ⟨mb, mv⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
      rcases bv1_cases mv with rfl | rfl <;> rcases bv1_cases sReady with rfl | rfl <;> rfl
  · rfl

theorem stepWSkidSlice_eq (rst : BitVec 1) (sW : AxilW) (mReady : BitVec 1)
    (st : AxilWSkidSliceState) :
    let res := (stepWSkidSlice (.const rst) (.const sW.toQ) (.const mReady) (.const st.toQ)).interp
    (AxilWSkidSliceState.ofQ res.1, res.2.1, AxilW.ofQ res.2.2) =
      wSkidSliceSpec rst sW mReady st := by
  have hQ : (stepWSkidSlice (.const rst) (.const sW.toQ) (.const mReady) (.const st.toQ)).interp =
      let p := wSkidSliceSpec rst sW mReady st; (p.1.toQ, p.2.1, p.2.2.toQ) := by
    rcases st with ⟨sr, md, ms, mv, td, ts, tv⟩
    rcases sW with ⟨sd, ss, sv⟩
    dsimp only [stepWSkidSlice]
    refine qLet (P := fun x => x = _) (fun s hs =>
      qLet (P := fun x => x = _) (fun w hw =>
      qLet (P := fun x => x = _) (fun sRdy hsRdy =>
      qLet (P := fun x => x = _) (fun mVal hmVal =>
      qLet (P := fun x => x = _) (fun tVal htVal =>
      qLet (P := fun x => x = _) (fun toOut htoOut =>
      qLet (P := fun x => x = _) (fun toTemp htoTemp =>
      qLet (P := fun x => x = _) (fun tmpOut htmpOut =>
      qLet (P := fun x => x = _) (fun sRdyEarly hsRdyEarly =>
      qLet (P := fun x => x = _) (fun mValNext hmValNext =>
      qLet (P := fun x => x = _) (fun tValNext htValNext =>
      qBind (P := fun x => x = _) (fun nxt hnxt =>
      qBind (P := fun x => x = _) (fun mOut hmOut => ?_)))))))))))))
    subst hs; subst hw
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt,
      AxilWSkidSliceState.toQ, AxilW.toQ] at hsRdy hmVal htVal
    subst hsRdy; subst hmVal; subst htVal
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases sRdy with rfl | rfl <;> rcases bv1_cases mVal with rfl | rfl <;>
        rcases bv1_cases tVal with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
        rcases bv1_cases mReady with rfl | rfl <;>
        (dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
          AxilW.toQ] at htoOut htoTemp htmpOut hsRdyEarly hmValNext htValNext;
         simp only [quartz_simp] at htoOut htoTemp htmpOut hsRdyEarly hmValNext htValNext;
         subst htoOut; subst htoTemp; subst htmpOut; subst hsRdyEarly; subst hmValNext;
         subst htValNext; subst hnxt; subst hmOut; rfl)
    · subst hnxt; subst hmOut; rfl
  dsimp only
  rw [hQ]
  simp only [AxilWSkidSliceState.ofQ_toQ, AxilW.ofQ_toQ]

theorem stepRSkidSliceClean_eq (rst : BitVec 1) (mR : AxilR) (sReady : BitVec 1)
    (st : AxilRSkidSliceState) :
    let res := (stepRSkidSliceClean (.const rst) (.const mR.toQ) (.const sReady)
                 (.const st.toQ)).interp
    (AxilRSkidSliceState.ofQ res.1, res.2.1, AxilR.ofQ res.2.2) =
      rSkidSliceCleanSpec rst mR sReady st := by
  have hQ : (stepRSkidSliceClean (.const rst) (.const mR.toQ) (.const sReady)
              (.const st.toQ)).interp =
      let p := rSkidSliceCleanSpec rst mR sReady st; (p.1.toQ, p.2.1, p.2.2.toQ) := by
    rcases st with ⟨mr, sd, sr, sv, td, tr, tv⟩
    rcases mR with ⟨md, mrsp, mv⟩
    dsimp only [stepRSkidSliceClean]
    refine qLet (P := fun x => x = _) (fun s hs =>
      qLet (P := fun x => x = _) (fun r hr =>
      qLet (P := fun x => x = _) (fun mRdy hmRdy =>
      qLet (P := fun x => x = _) (fun sVal hsVal =>
      qLet (P := fun x => x = _) (fun tVal htVal =>
      qLet (P := fun x => x = _) (fun toOut htoOut =>
      qLet (P := fun x => x = _) (fun toTemp htoTemp =>
      qLet (P := fun x => x = _) (fun tmpOut htmpOut =>
      qLet (P := fun x => x = _) (fun mRdyEarly hmRdyEarly =>
      qLet (P := fun x => x = _) (fun sValNext hsValNext =>
      qLet (P := fun x => x = _) (fun tValNext htValNext =>
      qBind (P := fun x => x = _) (fun nxt hnxt =>
      qBind (P := fun x => x = _) (fun sOut hsOut => ?_)))))))))))))
    subst hs; subst hr
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt,
      AxilRSkidSliceState.toQ, AxilR.toQ] at hmRdy hsVal htVal
    subst hmRdy; subst hsVal; subst htVal
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases mRdy with rfl | rfl <;> rcases bv1_cases sVal with rfl | rfl <;>
        rcases bv1_cases tVal with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
        rcases bv1_cases sReady with rfl | rfl <;>
        (dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
          AxilR.toQ] at htoOut htoTemp htmpOut hmRdyEarly hsValNext htValNext;
         simp only [quartz_simp] at htoOut htoTemp htmpOut hmRdyEarly hsValNext htValNext;
         subst htoOut; subst htoTemp; subst htmpOut; subst hmRdyEarly; subst hsValNext;
         subst htValNext; subst hnxt; subst hsOut; rfl)
    · subst hnxt; subst hsOut; rfl
  dsimp only
  rw [hQ]
  simp only [AxilRSkidSliceState.ofQ_toQ, AxilR.ofQ_toQ]

theorem stepRSkidSliceEco13_eq (rst : BitVec 1) (mR : AxilR) (sReady : BitVec 1)
    (st : AxilRSkidSliceState) :
    let res := (stepRSkidSliceEco13 (.const rst) (.const mR.toQ) (.const sReady)
                 (.const st.toQ)).interp
    (AxilRSkidSliceState.ofQ res.1, res.2.1, AxilR.ofQ res.2.2) =
      rSkidSliceEco13Spec rst mR sReady st := by
  have hQ : (stepRSkidSliceEco13 (.const rst) (.const mR.toQ) (.const sReady)
              (.const st.toQ)).interp =
      let p := rSkidSliceEco13Spec rst mR sReady st; (p.1.toQ, p.2.1, p.2.2.toQ) := by
    rcases st with ⟨mr, sd, sr, sv, td, tr, tv⟩
    rcases mR with ⟨md, mrsp, mv⟩
    dsimp only [stepRSkidSliceEco13]
    refine qLet (P := fun x => x = _) (fun s hs =>
      qLet (P := fun x => x = _) (fun r hr =>
      qLet (P := fun x => x = _) (fun mRdy hmRdy =>
      qLet (P := fun x => x = _) (fun sVal hsVal =>
      qLet (P := fun x => x = _) (fun tVal htVal =>
      qLet (P := fun x => x = _) (fun toOut htoOut =>
      qLet (P := fun x => x = _) (fun toTemp htoTemp =>
      qLet (P := fun x => x = _) (fun tmpOut htmpOut =>
      qLet (P := fun x => x = _) (fun enOut henOut =>
      qLet (P := fun x => x = _) (fun mRdyEarly hmRdyEarly =>
      qLet (P := fun x => x = _) (fun sValComb hsValComb =>
      qLet (P := fun x => x = _) (fun sValNext hsValNext =>
      qLet (P := fun x => x = _) (fun sDataNext hsDataNext =>
      qLet (P := fun x => x = _) (fun sRespNext hsRespNext =>
      qLet (P := fun x => x = _) (fun tValNext htValNext =>
      qBind (P := fun x => x = _) (fun nxt hnxt =>
      qBind (P := fun x => x = _) (fun sOut hsOut => ?_)))))))))))))))))
    subst hs; subst hr
    dsimp only [QExpr.interp, QPath.get, QType.structGetAt,
      AxilRSkidSliceState.toQ, AxilR.toQ] at hmRdy hsVal htVal
    subst hmRdy; subst hsVal; subst htVal
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases mRdy with rfl | rfl <;> rcases bv1_cases sVal with rfl | rfl <;>
        rcases bv1_cases tVal with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
        rcases bv1_cases sReady with rfl | rfl <;>
        (dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
           AxilR.toQ] at htoOut htoTemp htmpOut henOut hmRdyEarly;
         dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
           AxilR.toQ] at hsValComb hsValNext hsDataNext hsRespNext htValNext;
         simp only [quartz_simp] at htoOut htoTemp htmpOut henOut hmRdyEarly;
         simp only [quartz_simp] at hsValComb hsValNext hsDataNext hsRespNext htValNext;
         subst htoOut; subst htoTemp; subst htmpOut; subst henOut; subst hmRdyEarly;
         subst hsValComb; subst hsValNext; subst hsDataNext; subst hsRespNext;
         subst htValNext; subst hnxt; subst hsOut; rfl)
    · subst hnxt; subst hsOut; rfl
  dsimp only
  rw [hQ]
  simp only [AxilRSkidSliceState.ofQ_toQ, AxilR.ofQ_toQ]

theorem qAxilRegRdM_step_eq (st : AxilAddrSimpleSliceState) (inp : AxilRegRdIn) :
    let res := qAxilRegRdM.stepFn (AxilAddrSimpleSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let (nxt, sArRdy, mAr) := addrSimpleSliceSpec inp.rst inp.s.ar inp.m.arready st
    (AxilAddrSimpleSliceState.ofQ res.1, AxilRegRdOut.ofQ res.2) =
      (nxt, { s := { arready := sArRdy, r := inp.m.r }
            , m := { ar := mAr, rready := inp.s.rready } }) := by
  rcases st with ⟨sr, ma, mp, mv⟩
  rcases inp with ⟨rst, ⟨⟨sa, sp, sv⟩, srr⟩, ⟨mr, ⟨rd, rr, rv⟩⟩⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases sr with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
      rcases bv1_cases sv with rfl | rfl <;> rcases bv1_cases mr with rfl | rfl <;> rfl
  · rfl

theorem qAxilRegWrS_step_eq (st : AxilBSimpleSliceState) (inp : AxilRegWrIn) :
    let res := qAxilRegWrS.stepFn (AxilBSimpleSliceState.toQ st) (AxilRegWrIn.toQ inp)
    let (nxt, mBRdy, sB) := bSimpleSliceSpec inp.rst inp.m.b inp.s.bready st
    (AxilBSimpleSliceState.ofQ res.1, AxilRegWrOut.ofQ res.2) =
      (nxt, { s := { awready := inp.m.awready, wready := inp.m.wready, b := sB }
            , m := { aw := inp.s.aw, w := inp.s.w, bready := mBRdy } }) := by
  rcases st with ⟨mr, sb, sv⟩
  rcases inp with ⟨rst, ⟨aw, w, sr⟩, ⟨awr, wr, ⟨mb, mv⟩⟩⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
      rcases bv1_cases mv with rfl | rfl <;> rcases bv1_cases sr with rfl | rfl <;> rfl
  · rfl

theorem qAxilRegWrM_step_eq (st : AxilRegWrMState) (inp : AxilRegWrIn) :
    let res := qAxilRegWrM.stepFn (AxilRegWrMState.toQ st) (AxilRegWrIn.toQ inp)
    let (awNxt, sAwRdy, mAw) := addrSimpleSliceSpec inp.rst inp.s.aw inp.m.awready st.aw
    let (wNxt, sWRdy, mW)    := wSkidSliceSpec inp.rst inp.s.w inp.m.wready st.w
    (AxilRegWrMState.ofQ res.1, AxilRegWrOut.ofQ res.2) =
      ({ aw := awNxt, w := wNxt },
       { s := { awready := sAwRdy, wready := sWRdy, b := inp.m.b }
       , m := { aw := mAw, w := mW, bready := inp.s.bready } }) := by
  rcases st with ⟨awSt, wSt⟩
  rcases inp with ⟨rst, ⟨sAw, sW, sBr⟩, ⟨mAwR, mWR, mB⟩⟩
  have hAw := stepAddrSimpleSlice_eq rst sAw mAwR awSt
  have hW  := stepWSkidSlice_eq rst sW mWR wSt
  change (AxilRegWrMState.ofQ
      ((stepAddrSimpleSlice (.const rst) (.const sAw.toQ) (.const mAwR) (.const awSt.toQ)).interp.1,
       (stepWSkidSlice (.const rst) (.const sW.toQ) (.const mWR) (.const wSt.toQ)).interp.1, ()),
    AxilRegWrOut.ofQ
      (((stepAddrSimpleSlice (.const rst) (.const sAw.toQ) (.const mAwR)
          (.const awSt.toQ)).interp.2.1,
        (stepWSkidSlice (.const rst) (.const sW.toQ) (.const mWR) (.const wSt.toQ)).interp.2.1,
        mB.toQ, ()),
       ((stepAddrSimpleSlice (.const rst) (.const sAw.toQ) (.const mAwR)
          (.const awSt.toQ)).interp.2.2,
        (stepWSkidSlice (.const rst) (.const sW.toQ) (.const mWR) (.const wSt.toQ)).interp.2.2,
        sBr, ()), ())) = _
  simp only [AxilRegWrMState.ofQ, AxilRegWrOut.ofQ, AxilWrRsp.ofQ, AxilWrReq.ofQ, AxilB.ofQ_toQ]
  have hAw1 := congrArg Prod.fst hAw
  have hAw21 := congrArg (fun p => p.2.1) hAw
  have hAw22 := congrArg (fun p => p.2.2) hAw
  have hW1 := congrArg Prod.fst hW
  have hW21 := congrArg (fun p => p.2.1) hW
  have hW22 := congrArg (fun p => p.2.2) hW
  simp only at hAw1 hAw21 hAw22 hW1 hW21 hW22
  rw [hAw1, hAw21, hAw22, hW1, hW21, hW22]
  rfl

theorem qAxilRegRdSClean_step_eq (st : AxilRSkidSliceState) (inp : AxilRegRdIn) :
    let res := qAxilRegRdSClean.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let (nxt, mRRdy, sR) := rSkidSliceCleanSpec inp.rst inp.m.r inp.s.rready st
    (AxilRSkidSliceState.ofQ res.1, AxilRegRdOut.ofQ res.2) =
      (nxt, { s := { arready := inp.m.arready, r := sR }
            , m := { ar := inp.s.ar, rready := mRRdy } }) := by
  rcases inp with ⟨rst, ⟨sAr, sRr⟩, ⟨mArR, mR⟩⟩
  have h := stepRSkidSliceClean_eq rst mR sRr st
  change (AxilRSkidSliceState.ofQ
      (stepRSkidSliceClean (.const rst) (.const mR.toQ) (.const sRr) (.const st.toQ)).interp.1,
    AxilRegRdOut.ofQ
      ((mArR, (stepRSkidSliceClean (.const rst) (.const mR.toQ) (.const sRr)
                (.const st.toQ)).interp.2.2, ()),
       (sAr.toQ, (stepRSkidSliceClean (.const rst) (.const mR.toQ) (.const sRr)
                   (.const st.toQ)).interp.2.1, ()), ())) = _
  simp only [AxilRegRdOut.ofQ, AxilRdRsp.ofQ, AxilRdReq.ofQ, AxilAddr.ofQ_toQ]
  have h1 := congrArg Prod.fst h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => p.2.2) h
  dsimp only at h1 h21 h22 ⊢
  rw [h1, h21, h22]
  rfl

theorem qAxilRegRdS_step_eq (st : AxilRSkidSliceState) (inp : AxilRegRdIn) :
    let res := qAxilRegRdS.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let (nxt, mRRdy, sR) := rSkidSliceEco13Spec inp.rst inp.m.r inp.s.rready st
    (AxilRSkidSliceState.ofQ res.1, AxilRegRdOut.ofQ res.2) =
      (nxt, { s := { arready := inp.m.arready, r := sR }
            , m := { ar := inp.s.ar, rready := mRRdy } }) := by
  rcases inp with ⟨rst, ⟨sAr, sRr⟩, ⟨mArR, mR⟩⟩
  have h := stepRSkidSliceEco13_eq rst mR sRr st
  change (AxilRSkidSliceState.ofQ
      (stepRSkidSliceEco13 (.const rst) (.const mR.toQ) (.const sRr) (.const st.toQ)).interp.1,
    AxilRegRdOut.ofQ
      ((mArR, (stepRSkidSliceEco13 (.const rst) (.const mR.toQ) (.const sRr)
                (.const st.toQ)).interp.2.2, ()),
       (sAr.toQ, (stepRSkidSliceEco13 (.const rst) (.const mR.toQ) (.const sRr)
                   (.const st.toQ)).interp.2.1, ()), ())) = _
  simp only [AxilRegRdOut.ofQ, AxilRdRsp.ofQ, AxilRdReq.ofQ, AxilAddr.ofQ_toQ]
  have h1 := congrArg Prod.fst h
  have h21 := congrArg (fun p => p.2.1) h
  have h22 := congrArg (fun p => p.2.2) h
  dsimp only at h1 h21 h22 ⊢
  rw [h1, h21, h22]
  rfl

/-! ## 5. Protocol Theorems: Handshake Stability, FIFO Conservation & ECO #13 Equivalence -/

/-- Reachable invariant for a simple (`REG_TYPE = 1`) slice: `inReady` and `outValid` are
never simultaneously `1`. -/
@[expose] def simpleSliceInv (inReady outValid : BitVec 1) : Prop :=
  ¬(inReady = 1#1 ∧ outValid = 1#1)

/-- Abstract buffered payload queue of a simple (`REG_TYPE = 1`) slice (length 0 or 1). -/
@[expose] def simpleQueue {α : Type} (outValid : BitVec 1) (pay : α) : List α :=
  if outValid = 1#1 then [pay] else []

/-- Reachable invariant for a skid (`REG_TYPE = 2`) slice. -/
@[expose] def skidSliceInv (inReady outValid tempValid : BitVec 1) : Prop :=
  (tempValid = 1#1 → outValid = 1#1 ∧ inReady = 0#1) ∧
  (inReady = 1#1 → tempValid = 0#1)

/-- Abstract FIFO queue of a skid (`REG_TYPE = 2`) slice (head = output reg, second = temp reg). -/
@[expose] def skidQueue {α : Type} (outValid tempValid : BitVec 1) (outPay tempPay : α) : List α :=
  (if outValid = 1#1 then [outPay] else []) ++ (if tempValid = 1#1 then [tempPay] else [])

/-- Apply one cycle of FIFO delivery (dequeue if `outFire`) and acceptance (enqueue if `inFire`). -/
@[expose] def fifoStep {α : Type} (q : List α) (outFire inFire : Bool) (inPay : α) : List α :=
  (if outFire then q.tail else q) ++ (if inFire then [inPay] else [])

private theorem bv1_01 : (0#1 : BitVec 1) ≠ 1#1 := by decide
private theorem bv1_10 : (1#1 : BitVec 1) ≠ 0#1 := by decide

private theorem simpleInv_0l {b : BitVec 1} : simpleSliceInv 0#1 b := fun h => bv1_01 h.1
private theorem simpleInv_0r {a : BitVec 1} : simpleSliceInv a 0#1 := fun h => bv1_01 h.2
private theorem skidInv_t0 {r v : BitVec 1} : skidSliceInv r v 0#1 :=
  ⟨fun h => absurd h bv1_01, fun _ => rfl⟩
private theorem skidInv_r0 : skidSliceInv 0#1 1#1 1#1 :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h bv1_01⟩

private theorem addrSimpleSlice_protocol (st : AxilAddrSimpleSliceState) (a : AxilAddr)
    (mr : BitVec 1) (hInv : simpleSliceInv st.s_axil_aready_reg st.m_axil_avalid_reg) :
    let n := (addrSimpleSliceSpec 0#1 a mr st).1
    simpleSliceInv n.s_axil_aready_reg n.m_axil_avalid_reg ∧
    (st.m_axil_avalid_reg = 1#1 → mr = 0#1 →
      n.m_axil_avalid_reg = 1#1 ∧ n.m_axil_aaddr_reg = st.m_axil_aaddr_reg ∧
      n.m_axil_aprot_reg = st.m_axil_aprot_reg) ∧
    simpleQueue n.m_axil_avalid_reg (n.m_axil_aaddr_reg, n.m_axil_aprot_reg) =
      fifoStep (simpleQueue st.m_axil_avalid_reg (st.m_axil_aaddr_reg, st.m_axil_aprot_reg))
        (st.m_axil_avalid_reg == 1#1 && mr == 1#1)
        (a.valid == 1#1 && st.s_axil_aready_reg == 1#1) (a.addr, a.prot) := by
  rcases st with ⟨sr, ma, mp, mv⟩; rcases a with ⟨sa, sp, sv⟩
  rcases bv1_cases sr with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
    first | exact absurd ⟨rfl, rfl⟩ hInv |
      (rcases bv1_cases sv with rfl | rfl <;> rcases bv1_cases mr with rfl | rfl <;>
        exact ⟨by first | exact simpleInv_0l | exact simpleInv_0r,
          by first | exact fun h _ => absurd h bv1_01 | exact fun _ h => absurd h bv1_10
                   | exact fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩)

/-- One-step invariant preservation, valid/payload stability, and exact 1-in/1-out FIFO
conservation for `qAxilRegRdM` (AR simple register slice, `REG_TYPE = 1`). -/
theorem qAxilRegRdM_protocol_step (st : AxilAddrSimpleSliceState) (inp : AxilRegRdIn)
    (hRst : inp.rst = 0#1)
    (hInv : simpleSliceInv st.s_axil_aready_reg st.m_axil_avalid_reg) :
    let res := qAxilRegRdM.stepFn (AxilAddrSimpleSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let nxt := AxilAddrSimpleSliceState.ofQ res.1
    let out := AxilRegRdOut.ofQ res.2
    simpleSliceInv nxt.s_axil_aready_reg nxt.m_axil_avalid_reg ∧
    (out.m.ar.valid = 1#1 → inp.m.arready = 0#1 →
      nxt.m_axil_avalid_reg = 1#1 ∧
      nxt.m_axil_aaddr_reg = out.m.ar.addr ∧
      nxt.m_axil_aprot_reg = out.m.ar.prot) ∧
    simpleQueue nxt.m_axil_avalid_reg (nxt.m_axil_aaddr_reg, nxt.m_axil_aprot_reg) =
      fifoStep (simpleQueue st.m_axil_avalid_reg (st.m_axil_aaddr_reg, st.m_axil_aprot_reg))
        (out.m.ar.valid == 1#1 && inp.m.arready == 1#1)
        (inp.s.ar.valid == 1#1 && out.s.arready == 1#1)
        (inp.s.ar.addr, inp.s.ar.prot) := by
  have hEq := qAxilRegRdM_step_eq st inp
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
  dsimp only at h1 h2 ⊢; rw [h1, h2, hRst]; clear h1 h2 hEq
  exact addrSimpleSlice_protocol st inp.s.ar inp.m.arready hInv

/-- One-step invariant preservation, valid/payload stability, and exact 1-in/1-out FIFO
conservation for `qAxilRegWrS` (B simple register slice, `REG_TYPE = 1`). -/
theorem qAxilRegWrS_protocol_step (st : AxilBSimpleSliceState) (inp : AxilRegWrIn)
    (hRst : inp.rst = 0#1)
    (hInv : simpleSliceInv st.m_axil_bready_reg st.s_axil_bvalid_reg) :
    let res := qAxilRegWrS.stepFn (AxilBSimpleSliceState.toQ st) (AxilRegWrIn.toQ inp)
    let nxt := AxilBSimpleSliceState.ofQ res.1
    let out := AxilRegWrOut.ofQ res.2
    simpleSliceInv nxt.m_axil_bready_reg nxt.s_axil_bvalid_reg ∧
    (out.s.b.valid = 1#1 → inp.s.bready = 0#1 →
      nxt.s_axil_bvalid_reg = 1#1 ∧ nxt.s_axil_bresp_reg = out.s.b.resp) ∧
    simpleQueue nxt.s_axil_bvalid_reg nxt.s_axil_bresp_reg =
      fifoStep (simpleQueue st.s_axil_bvalid_reg st.s_axil_bresp_reg)
        (out.s.b.valid == 1#1 && inp.s.bready == 1#1)
        (inp.m.b.valid == 1#1 && out.m.bready == 1#1)
        inp.m.b.resp := by
  have hEq := qAxilRegWrS_step_eq st inp
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
  dsimp only at h1 h2 ⊢; rw [h1, h2, hRst]; clear h1 h2 hEq
  rcases st with ⟨mr, sb, sv⟩; rcases inp with ⟨_, ⟨_, _, sr⟩, ⟨_, _, ⟨mb, mv⟩⟩⟩
  dsimp only at hInv ⊢
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    first | exact absurd ⟨rfl, rfl⟩ hInv |
      (rcases bv1_cases mv with rfl | rfl <;> rcases bv1_cases sr with rfl | rfl <;>
        exact ⟨by first | exact simpleInv_0l | exact simpleInv_0r,
          by first | exact fun h _ => absurd h bv1_01 | exact fun _ h => absurd h bv1_10
                   | exact fun _ _ => ⟨rfl, rfl⟩, rfl⟩)

/-- One-step invariant preservation, valid/payload stability, and exact 1-in/1-out FIFO
conservation for BOTH the `AW` simple slice and the `W` skid slice of `qAxilRegWrM`. -/
theorem qAxilRegWrM_protocol_step (st : AxilRegWrMState) (inp : AxilRegWrIn)
    (hRst : inp.rst = 0#1)
    (hAwInv : simpleSliceInv st.aw.s_axil_aready_reg st.aw.m_axil_avalid_reg)
    (hWInv : skidSliceInv st.w.s_axil_wready_reg st.w.m_axil_wvalid_reg
              st.w.temp_m_axil_wvalid_reg) :
    let res := qAxilRegWrM.stepFn (AxilRegWrMState.toQ st) (AxilRegWrIn.toQ inp)
    let nxt := AxilRegWrMState.ofQ res.1
    let out := AxilRegWrOut.ofQ res.2
    simpleSliceInv nxt.aw.s_axil_aready_reg nxt.aw.m_axil_avalid_reg ∧
    skidSliceInv nxt.w.s_axil_wready_reg nxt.w.m_axil_wvalid_reg nxt.w.temp_m_axil_wvalid_reg ∧
    (out.m.aw.valid = 1#1 → inp.m.awready = 0#1 →
      nxt.aw.m_axil_avalid_reg = 1#1 ∧
      nxt.aw.m_axil_aaddr_reg = out.m.aw.addr ∧
      nxt.aw.m_axil_aprot_reg = out.m.aw.prot) ∧
    (out.m.w.valid = 1#1 → inp.m.wready = 0#1 →
      nxt.w.m_axil_wvalid_reg = 1#1 ∧
      nxt.w.m_axil_wdata_reg = out.m.w.data ∧
      nxt.w.m_axil_wstrb_reg = out.m.w.strb) ∧
    simpleQueue nxt.aw.m_axil_avalid_reg (nxt.aw.m_axil_aaddr_reg, nxt.aw.m_axil_aprot_reg) =
      fifoStep
        (simpleQueue st.aw.m_axil_avalid_reg (st.aw.m_axil_aaddr_reg, st.aw.m_axil_aprot_reg))
        (out.m.aw.valid == 1#1 && inp.m.awready == 1#1)
        (inp.s.aw.valid == 1#1 && out.s.awready == 1#1)
        (inp.s.aw.addr, inp.s.aw.prot) ∧
    skidQueue nxt.w.m_axil_wvalid_reg nxt.w.temp_m_axil_wvalid_reg
      (nxt.w.m_axil_wdata_reg, nxt.w.m_axil_wstrb_reg)
      (nxt.w.temp_m_axil_wdata_reg, nxt.w.temp_m_axil_wstrb_reg) =
      fifoStep
        (skidQueue st.w.m_axil_wvalid_reg st.w.temp_m_axil_wvalid_reg
          (st.w.m_axil_wdata_reg, st.w.m_axil_wstrb_reg)
          (st.w.temp_m_axil_wdata_reg, st.w.temp_m_axil_wstrb_reg))
        (out.m.w.valid == 1#1 && inp.m.wready == 1#1)
        (inp.s.w.valid == 1#1 && out.s.wready == 1#1)
        (inp.s.w.data, inp.s.w.strb) := by
  have hEq := qAxilRegWrM_step_eq st inp
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
  dsimp only at h1 h2 ⊢; rw [h1, h2, hRst]; clear h1 h2 hEq
  have hAw := addrSimpleSlice_protocol st.aw inp.s.aw inp.m.awready hAwInv
  rcases st with ⟨_, ⟨wsr, wmd, wms, wmv, wtd, wts, wtv⟩⟩
  rcases inp with ⟨_, ⟨_, ⟨swd, sws, swv⟩, _⟩, ⟨_, mwr, _⟩⟩
  dsimp only at hWInv ⊢
  refine ⟨hAw.1, ?_, hAw.2.1, ?_, hAw.2.2, ?_⟩ <;>
    (rcases bv1_cases wsr with rfl | rfl <;> rcases bv1_cases wmv with rfl | rfl <;>
      rcases bv1_cases wtv with rfl | rfl <;>
      first | exact absurd (hWInv.1 rfl) (by decide) | exact absurd (hWInv.2 rfl) (by decide) |
        (rcases bv1_cases swv with rfl | rfl <;> rcases bv1_cases mwr with rfl | rfl <;>
          first | exact skidInv_t0 | exact skidInv_r0
                | exact fun h _ => absurd h bv1_01 | exact fun _ h => absurd h bv1_10
                | exact fun _ _ => ⟨rfl, rfl, rfl⟩ | rfl))

/-- One-step invariant preservation, valid/payload stability, and exact 1-in/1-out FIFO
conservation for the clean (`USE_ECO = 0`) R-channel skid slice `qAxilRegRdSClean`. -/
theorem qAxilRegRdSClean_protocol_step (st : AxilRSkidSliceState) (inp : AxilRegRdIn)
    (hRst : inp.rst = 0#1)
    (hInv : skidSliceInv st.m_axil_rready_reg st.s_axil_rvalid_reg st.temp_s_axil_rvalid_reg) :
    let res := qAxilRegRdSClean.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let nxt := AxilRSkidSliceState.ofQ res.1
    let out := AxilRegRdOut.ofQ res.2
    skidSliceInv nxt.m_axil_rready_reg nxt.s_axil_rvalid_reg nxt.temp_s_axil_rvalid_reg ∧
    (out.s.r.valid = 1#1 → inp.s.rready = 0#1 →
      nxt.s_axil_rvalid_reg = 1#1 ∧
      nxt.s_axil_rdata_reg = out.s.r.data ∧
      nxt.s_axil_rresp_reg = out.s.r.resp) ∧
    skidQueue nxt.s_axil_rvalid_reg nxt.temp_s_axil_rvalid_reg
      (nxt.s_axil_rdata_reg, nxt.s_axil_rresp_reg)
      (nxt.temp_s_axil_rdata_reg, nxt.temp_s_axil_rresp_reg) =
      fifoStep
        (skidQueue st.s_axil_rvalid_reg st.temp_s_axil_rvalid_reg
          (st.s_axil_rdata_reg, st.s_axil_rresp_reg)
          (st.temp_s_axil_rdata_reg, st.temp_s_axil_rresp_reg))
        (out.s.r.valid == 1#1 && inp.s.rready == 1#1)
        (inp.m.r.valid == 1#1 && out.m.rready == 1#1)
        (inp.m.r.data, inp.m.r.resp) := by
  have hEq := qAxilRegRdSClean_step_eq st inp
  have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
  dsimp only at h1 h2 ⊢; rw [h1, h2, hRst]; clear h1 h2 hEq
  rcases st with ⟨mr, sd, sr, sv, td, tr, tv⟩; rcases inp with ⟨_, ⟨_, srr⟩, ⟨_, ⟨md, mrsp, mv⟩⟩⟩
  dsimp only at hInv ⊢
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    rcases bv1_cases tv with rfl | rfl <;>
    first | exact absurd (hInv.1 rfl) (by decide) | exact absurd (hInv.2 rfl) (by decide) |
      (rcases bv1_cases mv with rfl | rfl <;> rcases bv1_cases srr with rfl | rfl <;>
        exact ⟨by first | exact skidInv_t0 | exact skidInv_r0,
          by first | exact fun h _ => absurd h bv1_01 | exact fun _ h => absurd h bv1_10
                   | exact fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩)

/-- **ECO #13 Conditional Equivalence**: silicon `qAxilRegRdS` (`USE_ECO = 1`) agrees bit-for-bit
with clean `qAxilRegRdSClean` (`USE_ECO = 0`) whenever the simultaneous backpressure condition
`m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧ s_axil_rready = 0` does not hold (in particular
whenever `s_axil_rready = 1`, as held by `picorv32_axi_adapter` during every read transaction). -/
theorem qAxilRegRdS_eq_clean_when_no_eco13_backpressure
    (st : AxilRSkidSliceState) (inp : AxilRegRdIn)
    (hNoEco : ¬(st.m_axil_rready_reg = 1#1 ∧ st.s_axil_rvalid_reg = 1#1 ∧ inp.s.rready = 0#1)) :
    qAxilRegRdS.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp) =
    qAxilRegRdSClean.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp) := by
  have hE := qAxilRegRdS_step_eq st inp
  have hC := qAxilRegRdSClean_step_eq st inp
  have hSpec : rSkidSliceEco13Spec inp.rst inp.m.r inp.s.rready st =
               rSkidSliceCleanSpec inp.rst inp.m.r inp.s.rready st := by
    rcases st with ⟨mr, sd, sr, sv, td, tr, tv⟩
    rcases inp with ⟨rst, ⟨sar, srr⟩, ⟨mar, ⟨md, mrsp, mv⟩⟩⟩
    simp only at hNoEco
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
        rcases bv1_cases srr with rfl | rfl <;>
        first | exact absurd ⟨rfl, rfl, rfl⟩ hNoEco |
          (rcases bv1_cases tv with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;> rfl)
    · rfl
  have hOf : (AxilRSkidSliceState.ofQ
      (qAxilRegRdS.stepFn st.toQ inp.toQ).1,
      AxilRegRdOut.ofQ (qAxilRegRdS.stepFn st.toQ inp.toQ).2) =
      (AxilRSkidSliceState.ofQ (qAxilRegRdSClean.stepFn st.toQ inp.toQ).1,
       AxilRegRdOut.ofQ (qAxilRegRdSClean.stepFn st.toQ inp.toQ).2) := by
    dsimp only at hE hC
    rw [hE, hC, hSpec]
  apply Prod.ext
  · have h1 := congrArg (fun p => AxilRSkidSliceState.toQ p.1) hOf
    simpa [AxilRSkidSliceState.toQ_ofQ] using h1
  · have h2 := congrArg (fun p => AxilRegRdOut.toQ p.2) hOf
    simpa [AxilRegRdOut.toQ_ofQ] using h2

/-- **ECO #13 Protocol Corollary**: under `¬(m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧
s_axil_rready = 0)`, silicon `qAxilRegRdS` preserves the skid invariant and exact 1-in/1-out
FIFO queue semantics with zero dropped or duplicated responses. -/
theorem qAxilRegRdS_protocol_step_safe (st : AxilRSkidSliceState) (inp : AxilRegRdIn)
    (hRst : inp.rst = 0#1)
    (hInv : skidSliceInv st.m_axil_rready_reg st.s_axil_rvalid_reg st.temp_s_axil_rvalid_reg)
    (hNoEco : ¬(st.m_axil_rready_reg = 1#1 ∧ st.s_axil_rvalid_reg = 1#1 ∧ inp.s.rready = 0#1)) :
    let res := qAxilRegRdS.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp)
    let nxt := AxilRSkidSliceState.ofQ res.1
    let out := AxilRegRdOut.ofQ res.2
    skidSliceInv nxt.m_axil_rready_reg nxt.s_axil_rvalid_reg nxt.temp_s_axil_rvalid_reg ∧
    skidQueue nxt.s_axil_rvalid_reg nxt.temp_s_axil_rvalid_reg
      (nxt.s_axil_rdata_reg, nxt.s_axil_rresp_reg)
      (nxt.temp_s_axil_rdata_reg, nxt.temp_s_axil_rresp_reg) =
      fifoStep
        (skidQueue st.s_axil_rvalid_reg st.temp_s_axil_rvalid_reg
          (st.s_axil_rdata_reg, st.s_axil_rresp_reg)
          (st.temp_s_axil_rdata_reg, st.temp_s_axil_rresp_reg))
        (out.s.r.valid == 1#1 && inp.s.rready == 1#1)
        (inp.m.r.valid == 1#1 && out.m.rready == 1#1)
        (inp.m.r.data, inp.m.r.resp) := by
  dsimp only
  rw [qAxilRegRdS_eq_clean_when_no_eco13_backpressure st inp hNoEco]
  have h := qAxilRegRdSClean_protocol_step st inp hRst hInv
  exact ⟨h.1, h.2.2⟩

/-- **Explicit Silicon ECO #13 Counterexample**: when `m_axil_rready_reg = 1`,
`s_axil_rvalid_reg = 1`, `s_axil_rready = 0`, and `m_axil_rvalid = 0`, ECO #13 drops the buffered R
beat (`s_axil_rvalid_reg` becomes `0` and `s_axil_rdata_reg` is cleared to `0`). -/
theorem qAxilRegRdS_eco13_hazard :
    let st : AxilRSkidSliceState :=
      { m_axil_rready_reg := 1#1, s_axil_rdata_reg := 0xDEADBEEF#32, s_axil_rresp_reg := 0#2,
        s_axil_rvalid_reg := 1#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 }
    let inp : AxilRegRdIn :=
      { rst := 0#1
      , s := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 0#1 }
      , m := { arready := 0#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let nxt := AxilRSkidSliceState.ofQ
      (qAxilRegRdS.stepFn (AxilRSkidSliceState.toQ st) (AxilRegRdIn.toQ inp)).1
    nxt.s_axil_rvalid_reg = 0#1 ∧ nxt.s_axil_rdata_reg = 0#32 := by
  decide

/-! ## 6. Multi-Cycle Trace Conservation Theorems (Arbitrary Input Sequences) -/

/-- Exact abstract queue trace of a slice over `n` cycles starting from queue `q0`. -/
@[expose] def fifoTrace {α : Type} (q0 : List α)
    (outFire inFire : Nat → Bool) (inPay : Nat → α) : Nat → List α
  | 0 => q0
  | n + 1 => fifoStep (fifoTrace q0 outFire inFire inPay n) (outFire n) (inFire n) (inPay n)

/-- Multi-cycle FIFO conservation for `qAxilRegWrS` (`B` simple slice) over arbitrary input
sequences starting from reset. -/
theorem qAxilRegWrS_trace_fifo_conservation (inputs : Nat → AxilRegWrIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1) (t : Nat) :
    let s0 : AxilBSimpleSliceState :=
      { m_axil_bready_reg := 0#1, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := 0#1 }
    let st (k : Nat) := AxilBSimpleSliceState.ofQ
      (qAxilRegWrS.stateAt (AxilBSimpleSliceState.toQ s0)
        (fun i => AxilRegWrIn.toQ (inputs i)) k)
    let out (k : Nat) := AxilRegWrOut.ofQ
      (qAxilRegWrS.outAt (AxilBSimpleSliceState.toQ s0)
        (fun i => AxilRegWrIn.toQ (inputs i)) k)
    simpleSliceInv (st t).m_axil_bready_reg (st t).s_axil_bvalid_reg ∧
    simpleQueue (st t).s_axil_bvalid_reg (st t).s_axil_bresp_reg =
      fifoTrace []
        (fun k => (out k).s.b.valid == 1#1 && (inputs k).s.bready == 1#1)
        (fun k => (inputs k).m.b.valid == 1#1 && (out k).m.bready == 1#1)
        (fun k => (inputs k).m.b.resp) t := by
  induction t with
  | zero =>
    simp only [qseq_stateAt_zero, AxilBSimpleSliceState.ofQ_toQ, simpleSliceInv, simpleQueue,
      fifoTrace]
    exact ⟨fun h => absurd h.1 (by decide), rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ, fifoTrace]
    have hst := qAxilRegWrS_protocol_step
      (AxilBSimpleSliceState.ofQ (qAxilRegWrS.stateAt
        (AxilBSimpleSliceState.toQ
          { m_axil_bready_reg := 0#1, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := 0#1 })
        (fun i => AxilRegWrIn.toQ (inputs i)) k))
      (inputs k) (hNoRst k) ih.1
    rw [AxilBSimpleSliceState.toQ_ofQ] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2.2, ih.2]
    rfl

/-- Multi-cycle FIFO conservation for `qAxilRegRdM` (`AR` simple slice) over arbitrary input
sequences starting from reset. -/
theorem qAxilRegRdM_trace_fifo_conservation (inputs : Nat → AxilRegRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1) (t : Nat) :
    let s0 : AxilAddrSimpleSliceState :=
      { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
        m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 }
    let st (k : Nat) := AxilAddrSimpleSliceState.ofQ
      (qAxilRegRdM.stateAt (AxilAddrSimpleSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    let out (k : Nat) := AxilRegRdOut.ofQ
      (qAxilRegRdM.outAt (AxilAddrSimpleSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    simpleSliceInv (st t).s_axil_aready_reg (st t).m_axil_avalid_reg ∧
    simpleQueue (st t).m_axil_avalid_reg ((st t).m_axil_aaddr_reg, (st t).m_axil_aprot_reg) =
      fifoTrace []
        (fun k => (out k).m.ar.valid == 1#1 && (inputs k).m.arready == 1#1)
        (fun k => (inputs k).s.ar.valid == 1#1 && (out k).s.arready == 1#1)
        (fun k => ((inputs k).s.ar.addr, (inputs k).s.ar.prot)) t := by
  induction t with
  | zero =>
    simp only [qseq_stateAt_zero, AxilAddrSimpleSliceState.ofQ_toQ, simpleSliceInv, simpleQueue,
      fifoTrace]
    exact ⟨fun h => absurd h.1 (by decide), rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ, fifoTrace]
    have hst := qAxilRegRdM_protocol_step
      (AxilAddrSimpleSliceState.ofQ (qAxilRegRdM.stateAt
        (AxilAddrSimpleSliceState.toQ
          { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
            m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 })
        (fun i => AxilRegRdIn.toQ (inputs i)) k))
      (inputs k) (hNoRst k) ih.1
    rw [AxilAddrSimpleSliceState.toQ_ofQ] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2.2, ih.2]
    rfl

/-- Multi-cycle FIFO conservation for BOTH `AW` (simple) and `W` (skid) channels of `qAxilRegWrM`
over arbitrary input sequences starting from reset. -/
theorem qAxilRegWrM_trace_fifo_conservation (inputs : Nat → AxilRegWrIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1) (t : Nat) :
    let s0 : AxilRegWrMState :=
      { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
                m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 }
      , w  := { s_axil_wready_reg := 0#1, m_axil_wdata_reg := 0#32,
                m_axil_wstrb_reg := 0#4, m_axil_wvalid_reg := 0#1,
                temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
                temp_m_axil_wvalid_reg := 0#1 } }
    let st (k : Nat) := AxilRegWrMState.ofQ
      (qAxilRegWrM.stateAt (AxilRegWrMState.toQ s0)
        (fun i => AxilRegWrIn.toQ (inputs i)) k)
    let out (k : Nat) := AxilRegWrOut.ofQ
      (qAxilRegWrM.outAt (AxilRegWrMState.toQ s0)
        (fun i => AxilRegWrIn.toQ (inputs i)) k)
    simpleSliceInv (st t).aw.s_axil_aready_reg (st t).aw.m_axil_avalid_reg ∧
    skidSliceInv (st t).w.s_axil_wready_reg (st t).w.m_axil_wvalid_reg
      (st t).w.temp_m_axil_wvalid_reg ∧
    simpleQueue (st t).aw.m_axil_avalid_reg
      ((st t).aw.m_axil_aaddr_reg, (st t).aw.m_axil_aprot_reg) =
      fifoTrace []
        (fun k => (out k).m.aw.valid == 1#1 && (inputs k).m.awready == 1#1)
        (fun k => (inputs k).s.aw.valid == 1#1 && (out k).s.awready == 1#1)
        (fun k => ((inputs k).s.aw.addr, (inputs k).s.aw.prot)) t ∧
    skidQueue (st t).w.m_axil_wvalid_reg (st t).w.temp_m_axil_wvalid_reg
      ((st t).w.m_axil_wdata_reg, (st t).w.m_axil_wstrb_reg)
      ((st t).w.temp_m_axil_wdata_reg, (st t).w.temp_m_axil_wstrb_reg) =
      fifoTrace []
        (fun k => (out k).m.w.valid == 1#1 && (inputs k).m.wready == 1#1)
        (fun k => (inputs k).s.w.valid == 1#1 && (out k).s.wready == 1#1)
        (fun k => ((inputs k).s.w.data, (inputs k).s.w.strb)) t := by
  induction t with
  | zero =>
    simp only [qseq_stateAt_zero, AxilRegWrMState.ofQ_toQ, simpleSliceInv, skidSliceInv,
      simpleQueue, skidQueue, fifoTrace]
    refine ⟨fun h => absurd h.1 (by decide),
            ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
            rfl, rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ, fifoTrace]
    have hst := qAxilRegWrM_protocol_step
      (AxilRegWrMState.ofQ (qAxilRegWrM.stateAt
        (AxilRegWrMState.toQ
          { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := 0#32,
                    m_axil_aprot_reg := 0#3, m_axil_avalid_reg := 0#1 }
          , w  := { s_axil_wready_reg := 0#1, m_axil_wdata_reg := 0#32,
                    m_axil_wstrb_reg := 0#4, m_axil_wvalid_reg := 0#1,
                    temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4,
                    temp_m_axil_wvalid_reg := 0#1 } })
        (fun i => AxilRegWrIn.toQ (inputs i)) k))
      (inputs k) (hNoRst k) ih.1 ih.2.1
    rw [AxilRegWrMState.toQ_ofQ] at hst
    refine ⟨hst.1, hst.2.1, ?_, ?_⟩
    · rw [hst.2.2.2.2.1, ih.2.2.1]; rfl
    · rw [hst.2.2.2.2.2, ih.2.2.2]; rfl

/-- Multi-cycle FIFO conservation for clean `qAxilRegRdSClean` (`R` skid slice, `USE_ECO = 0`)
over arbitrary input sequences starting from reset. -/
theorem qAxilRegRdSClean_trace_fifo_conservation (inputs : Nat → AxilRegRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1) (t : Nat) :
    let s0 : AxilRSkidSliceState :=
      { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
        s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 }
    let st (k : Nat) := AxilRSkidSliceState.ofQ
      (qAxilRegRdSClean.stateAt (AxilRSkidSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    let out (k : Nat) := AxilRegRdOut.ofQ
      (qAxilRegRdSClean.outAt (AxilRSkidSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    skidSliceInv (st t).m_axil_rready_reg (st t).s_axil_rvalid_reg
      (st t).temp_s_axil_rvalid_reg ∧
    skidQueue (st t).s_axil_rvalid_reg (st t).temp_s_axil_rvalid_reg
      ((st t).s_axil_rdata_reg, (st t).s_axil_rresp_reg)
      ((st t).temp_s_axil_rdata_reg, (st t).temp_s_axil_rresp_reg) =
      fifoTrace []
        (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1)
        (fun k => (inputs k).m.r.valid == 1#1 && (out k).m.rready == 1#1)
        (fun k => ((inputs k).m.r.data, (inputs k).m.r.resp)) t := by
  induction t with
  | zero =>
    simp only [qseq_stateAt_zero, AxilRSkidSliceState.ofQ_toQ, skidSliceInv, skidQueue, fifoTrace]
    exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ, fifoTrace]
    have hst := qAxilRegRdSClean_protocol_step
      (AxilRSkidSliceState.ofQ (qAxilRegRdSClean.stateAt
        (AxilRSkidSliceState.toQ
          { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
            s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
            temp_s_axil_rvalid_reg := 0#1 })
        (fun i => AxilRegRdIn.toQ (inputs i)) k))
      (inputs k) (hNoRst k) ih.1
    rw [AxilRSkidSliceState.toQ_ofQ] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2.2, ih.2]
    rfl

/-- Multi-cycle FIFO conservation for silicon `qAxilRegRdS` (`R` skid slice, `USE_ECO = 1`) over
arbitrary input sequences avoiding the ECO #13 simultaneous backpressure condition
`m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧ s_axil_rready = 0` (e.g. whenever
`s_axil_rvalid_reg = 1 → s.rready = 1`, as maintained by `picorv32_axi_adapter`). -/
theorem qAxilRegRdS_trace_fifo_conservation_safe (inputs : Nat → AxilRegRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hNoEco : ∀ k,
      let s0 : AxilRSkidSliceState :=
        { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
          s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
          temp_s_axil_rvalid_reg := 0#1 }
      let st := AxilRSkidSliceState.ofQ
        (qAxilRegRdS.stateAt (AxilRSkidSliceState.toQ s0)
          (fun i => AxilRegRdIn.toQ (inputs i)) k)
      ¬(st.m_axil_rready_reg = 1#1 ∧ st.s_axil_rvalid_reg = 1#1 ∧
        (inputs k).s.rready = 0#1))
    (t : Nat) :
    let s0 : AxilRSkidSliceState :=
      { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
        s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
        temp_s_axil_rvalid_reg := 0#1 }
    let st (k : Nat) := AxilRSkidSliceState.ofQ
      (qAxilRegRdS.stateAt (AxilRSkidSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    let out (k : Nat) := AxilRegRdOut.ofQ
      (qAxilRegRdS.outAt (AxilRSkidSliceState.toQ s0)
        (fun i => AxilRegRdIn.toQ (inputs i)) k)
    skidSliceInv (st t).m_axil_rready_reg (st t).s_axil_rvalid_reg
      (st t).temp_s_axil_rvalid_reg ∧
    skidQueue (st t).s_axil_rvalid_reg (st t).temp_s_axil_rvalid_reg
      ((st t).s_axil_rdata_reg, (st t).s_axil_rresp_reg)
      ((st t).temp_s_axil_rdata_reg, (st t).temp_s_axil_rresp_reg) =
      fifoTrace []
        (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1)
        (fun k => (inputs k).m.r.valid == 1#1 && (out k).m.rready == 1#1)
        (fun k => ((inputs k).m.r.data, (inputs k).m.r.resp)) t := by
  induction t with
  | zero =>
    simp only [qseq_stateAt_zero, AxilRSkidSliceState.ofQ_toQ, skidSliceInv, skidQueue, fifoTrace]
    exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ, fifoTrace]
    have hst := qAxilRegRdS_protocol_step_safe
      (AxilRSkidSliceState.ofQ (qAxilRegRdS.stateAt
        (AxilRSkidSliceState.toQ
          { m_axil_rready_reg := 0#1, s_axil_rdata_reg := 0#32, s_axil_rresp_reg := 0#2,
            s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32, temp_s_axil_rresp_reg := 0#2,
            temp_s_axil_rvalid_reg := 0#1 })
        (fun i => AxilRegRdIn.toQ (inputs i)) k))
      (inputs k) (hNoRst k) ih.1 (hNoEco k)
    rw [AxilRSkidSliceState.toQ_ofQ] at hst
    refine ⟨hst.1, ?_⟩
    rw [hst.2, ih.2]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
