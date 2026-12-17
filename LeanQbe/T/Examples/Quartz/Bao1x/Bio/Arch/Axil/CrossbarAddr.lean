/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO AXI4-Lite Crossbar Address Decoder & Admission Controller
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr`)

Quartz models of `axil_crossbar_addr.v` specialised to the `/axil_demux` silicon parameters:
- `S = 0`, `S_COUNT = 1`, `M_COUNT = 2`, `ADDR_WIDTH = 32`, `M_REGIONS = 1`
- `M_BASE_ADDR = {32'h6000_0000, 32'h4000_0000}`
- `M_ADDR_WIDTH = {32'd29, 32'd29}`
- `M_CONNECT = 2'b11`, `M_SECURE = 2'b00`
- `WC_OUTPUT = 0` (`qCrossbarAddrRd`, `6` FF) and `WC_OUTPUT = 1` (`qCrossbarAddrWr`, `7` FF).

## Reset & Fabricated State
- Reset style: **asynchronous active-high `rst`** (`always @(posedge clk or posedge rst)`),
  clearing all flops to `0`.
- Synthesis removals:
  - `state_reg[2:1]` (`2` bits per instance): FSM only visits `STATE_IDLE = 3'd0` and
    `STATE_DECODE = 3'd1`; synthesis removes bits `[2:1]`, leaving 1-bit `state_reg`.
  - `m_wc_valid_reg` (`1` bit in `WC_OUTPUT = 0` read instance): identically `0` because
    `WC_OUTPUT = 0` and `m_wc_ready = 1'b1`; synthesis removes it (`7 → 6` FF).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Core step for `axil_crossbar_addr` (`WC_OUTPUT = 0`, `6` FF) given decoded `isPeri`/`isMem`. -/
@[expose] def stepCrossbarAddrRdCore {var fn}
    (isPeri isMem : QExpr var fn .bool)
    (st : QExpr var fn CrossbarAddrRdState.qtype)
    (inp : QExpr var fn CrossbarAddrIn.qtype) :
    QEExpr var fn (.pair CrossbarAddrRdState.qtype CrossbarAddrOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let p := $isPeri
    let m := $isMem
    let hit      := p || m
    let avalHold := s.m_axil_avalid_reg && !i.m_axil_aready
    let rcHold   := s.m_rc_valid_reg && !i.m_rc_ready
    let inDecode := s.state_reg
    let idleTrig := !inDecode && i.s_axil_a.valid && !s.s_axil_aready_reg
    let decDone  := !avalHold && !rcHold
    let selNext  := if idleTrig then
                      (if m then true else if p then false else s.m_select_reg)
                    else s.m_select_reg
    let avalNext := if idleTrig then hit else avalHold
    let decNext  := if idleTrig then !hit else s.m_decerr_reg
    let rcNext   := if idleTrig then true else rcHold
    let rdyNext  := inDecode && decDone
    let stNext   := if inDecode then !decDone else idleTrig
    let nxt : CrossbarAddrRdState :=
      if i.rst then default
      else
        { state_reg         := stNext
        , s_axil_aready_reg := rdyNext
        , m_select_reg      := selNext
        , m_axil_avalid_reg := avalNext
        , m_decerr_reg      := decNext
        , m_rc_valid_reg    := rcNext }
    let out : CrossbarAddrOut :=
      { s_axil_aready := s.s_axil_aready_reg
      , m_select      := s.m_select_reg
      , m_axil_avalid := s.m_axil_avalid_reg
      , m_wc_select   := s.m_select_reg
      , m_wc_decerr   := s.m_decerr_reg
      , m_wc_valid    := false
      , m_rc_select   := s.m_select_reg
      , m_rc_decerr   := s.m_decerr_reg
      , m_rc_valid    := s.m_rc_valid_reg }
    (nxt, out))

/-- Single-cycle step for `axil_crossbar_addr` with `WC_OUTPUT = 0` (`rd` side, `6` FF). -/
@[expose] def stepCrossbarAddrRd {var fn}
    (st : QExpr var fn CrossbarAddrRdState.qtype)
    (inp : QExpr var fn CrossbarAddrIn.qtype) :
    QEExpr var fn (.pair CrossbarAddrRdState.qtype CrossbarAddrOut.qtype) :=
  (quartz|
    let i := $inp
    let isPeri := $qInPeriWindow(i.s_axil_a.addr)
    let isMem  := $qInMemWindow(i.s_axil_a.addr)
    $stepCrossbarAddrRdCore(isPeri, isMem, $st, i))

/-- Core step for `axil_crossbar_addr` (`WC_OUTPUT = 1`, `7` FF) given decoded `isPeri`/`isMem`. -/
@[expose] def stepCrossbarAddrWrCore {var fn}
    (isPeri isMem : QExpr var fn .bool)
    (st : QExpr var fn CrossbarAddrWrState.qtype)
    (inp : QExpr var fn CrossbarAddrIn.qtype) :
    QEExpr var fn (.pair CrossbarAddrWrState.qtype CrossbarAddrOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let p := $isPeri
    let m := $isMem
    let hit      := p || m
    let avalHold := s.m_axil_avalid_reg && !i.m_axil_aready
    let wcHold   := s.m_wc_valid_reg && !i.m_wc_ready
    let rcHold   := s.m_rc_valid_reg && !i.m_rc_ready
    let inDecode := s.state_reg
    let idleTrig := !inDecode && i.s_axil_a.valid && !s.s_axil_aready_reg
    let decDone  := !avalHold && !wcHold && !rcHold
    let selNext  := if idleTrig then
                      (if m then true else if p then false else s.m_select_reg)
                    else s.m_select_reg
    let avalNext := if idleTrig then hit else avalHold
    let decNext  := if idleTrig then !hit else s.m_decerr_reg
    let wcNext   := if idleTrig then true else wcHold
    let rcNext   := if idleTrig then true else rcHold
    let rdyNext  := inDecode && decDone
    let stNext   := if inDecode then !decDone else idleTrig
    let nxt : CrossbarAddrWrState :=
      if i.rst then default
      else
        { state_reg         := stNext
        , s_axil_aready_reg := rdyNext
        , m_select_reg      := selNext
        , m_axil_avalid_reg := avalNext
        , m_decerr_reg      := decNext
        , m_wc_valid_reg    := wcNext
        , m_rc_valid_reg    := rcNext }
    let out : CrossbarAddrOut :=
      { s_axil_aready := s.s_axil_aready_reg
      , m_select      := s.m_select_reg
      , m_axil_avalid := s.m_axil_avalid_reg
      , m_wc_select   := s.m_select_reg
      , m_wc_decerr   := s.m_decerr_reg
      , m_wc_valid    := s.m_wc_valid_reg
      , m_rc_select   := s.m_select_reg
      , m_rc_decerr   := s.m_decerr_reg
      , m_rc_valid    := s.m_rc_valid_reg }
    (nxt, out))

/-- Single-cycle step for `axil_crossbar_addr` with `WC_OUTPUT = 1` (`wr` side, `7` FF). -/
@[expose] def stepCrossbarAddrWr {var fn}
    (st : QExpr var fn CrossbarAddrWrState.qtype)
    (inp : QExpr var fn CrossbarAddrIn.qtype) :
    QEExpr var fn (.pair CrossbarAddrWrState.qtype CrossbarAddrOut.qtype) :=
  (quartz|
    let i := $inp
    let isPeri := $qInPeriWindow(i.s_axil_a.addr)
    let isMem  := $qInMemWindow(i.s_axil_a.addr)
    $stepCrossbarAddrWrCore(isPeri, isMem, $st, i))

/-- Standalone `QSeqModule` for `axil_crossbar_addr` (`WC_OUTPUT = 0`, `6` FF).
Mirrors `axil_crossbar_rd_inst/s_ifaces_0__addr_inst`. -/
@[expose] def qCrossbarAddrRd :
    QSeqModule CrossbarAddrIn.qtype CrossbarAddrRdState.qtype CrossbarAddrOut.qtype :=
  mkSeq "axil_crossbar_addr_1x2_rd" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepCrossbarAddrRd(st, inp))

/-- Standalone `QSeqModule` for `axil_crossbar_addr` (`WC_OUTPUT = 1`, `7` FF).
Mirrors `axil_crossbar_wr_inst/s_ifaces_0__addr_inst`. -/
@[expose] def qCrossbarAddrWr :
    QSeqModule CrossbarAddrIn.qtype CrossbarAddrWrState.qtype CrossbarAddrOut.qtype :=
  mkSeq "axil_crossbar_addr_1x2_wr" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepCrossbarAddrWr(st, inp))

/-! ## Well-Formedness, State-Size & Algebraic Specifications (`<= std3`) -/

theorem qCrossbarAddrRd_wf : qCrossbarAddrRd.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem qCrossbarAddrWr_wf : qCrossbarAddrWr.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

theorem crossbarAddr_state_sizes :
    CrossbarAddrRdState.qtype.size = 6 ∧ CrossbarAddrWrState.qtype.size = 7 :=
  ⟨rfl, rfl⟩

/-- Functional step specification for `qCrossbarAddrRd`. -/
@[expose] def crossbarAddrRdSpec (st : CrossbarAddrRdState) (inp : CrossbarAddrIn) :
    CrossbarAddrRdState × CrossbarAddrOut :=
  let out : CrossbarAddrOut :=
    { s_axil_aready := st.s_axil_aready_reg, m_select := st.m_select_reg,
      m_axil_avalid := st.m_axil_avalid_reg, m_wc_select := st.m_select_reg,
      m_wc_decerr := st.m_decerr_reg, m_wc_valid := 0#1,
      m_rc_select := st.m_select_reg, m_rc_decerr := st.m_decerr_reg,
      m_rc_valid := st.m_rc_valid_reg }
  let nxt : CrossbarAddrRdState :=
    if inp.rst == 1#1 then
      { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
        m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    else
      let p := inPeriWindow inp.s_axil_a.addr
      let m := inMemWindow inp.s_axil_a.addr
      let hit := p || m
      let avalHold := (st.m_axil_avalid_reg == 1#1) && (inp.m_axil_aready == 0#1)
      let rcHold   := (st.m_rc_valid_reg == 1#1) && (inp.m_rc_ready == 0#1)
      let inDecode := st.state_reg == 1#1
      let idleTrig := !inDecode && (inp.s_axil_a.valid == 1#1) && (st.s_axil_aready_reg == 0#1)
      let decDone  := !avalHold && !rcHold
      { state_reg         := BitVec.ofBool (if inDecode then !decDone else idleTrig)
      , s_axil_aready_reg := BitVec.ofBool (inDecode && decDone)
      , m_select_reg      := if idleTrig then
                               (if m then 1#1 else if p then 0#1 else st.m_select_reg)
                             else st.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (if idleTrig then hit else avalHold)
      , m_decerr_reg      := if idleTrig then BitVec.ofBool (!hit) else st.m_decerr_reg
      , m_rc_valid_reg    := BitVec.ofBool (if idleTrig then true else rcHold) }
  (nxt, out)

/-- Functional step specification for `qCrossbarAddrWr`. -/
@[expose] def crossbarAddrWrSpec (st : CrossbarAddrWrState) (inp : CrossbarAddrIn) :
    CrossbarAddrWrState × CrossbarAddrOut :=
  let out : CrossbarAddrOut :=
    { s_axil_aready := st.s_axil_aready_reg, m_select := st.m_select_reg,
      m_axil_avalid := st.m_axil_avalid_reg, m_wc_select := st.m_select_reg,
      m_wc_decerr := st.m_decerr_reg, m_wc_valid := st.m_wc_valid_reg,
      m_rc_select := st.m_select_reg, m_rc_decerr := st.m_decerr_reg,
      m_rc_valid := st.m_rc_valid_reg }
  let nxt : CrossbarAddrWrState :=
    if inp.rst == 1#1 then
      { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
        m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
        m_rc_valid_reg := 0#1 }
    else
      let p := inPeriWindow inp.s_axil_a.addr
      let m := inMemWindow inp.s_axil_a.addr
      let hit := p || m
      let avalHold := (st.m_axil_avalid_reg == 1#1) && (inp.m_axil_aready == 0#1)
      let wcHold   := (st.m_wc_valid_reg == 1#1) && (inp.m_wc_ready == 0#1)
      let rcHold   := (st.m_rc_valid_reg == 1#1) && (inp.m_rc_ready == 0#1)
      let inDecode := st.state_reg == 1#1
      let idleTrig := !inDecode && (inp.s_axil_a.valid == 1#1) && (st.s_axil_aready_reg == 0#1)
      let decDone  := !avalHold && !wcHold && !rcHold
      { state_reg         := BitVec.ofBool (if inDecode then !decDone else idleTrig)
      , s_axil_aready_reg := BitVec.ofBool (inDecode && decDone)
      , m_select_reg      := if idleTrig then
                               (if m then 1#1 else if p then 0#1 else st.m_select_reg)
                             else st.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (if idleTrig then hit else avalHold)
      , m_decerr_reg      := if idleTrig then BitVec.ofBool (!hit) else st.m_decerr_reg
      , m_wc_valid_reg    := BitVec.ofBool (if idleTrig then true else wcHold)
      , m_rc_valid_reg    := BitVec.ofBool (if idleTrig then true else rcHold) }
  (nxt, out)

private def addrRdCoreSpec (pB mB : BitVec 1) (st : CrossbarAddrRdState) (inp : CrossbarAddrIn) :
    CrossbarAddrRdState × CrossbarAddrOut :=
  let out : CrossbarAddrOut :=
    { s_axil_aready := st.s_axil_aready_reg, m_select := st.m_select_reg,
      m_axil_avalid := st.m_axil_avalid_reg, m_wc_select := st.m_select_reg,
      m_wc_decerr := st.m_decerr_reg, m_wc_valid := 0#1,
      m_rc_select := st.m_select_reg, m_rc_decerr := st.m_decerr_reg,
      m_rc_valid := st.m_rc_valid_reg }
  let nxt : CrossbarAddrRdState :=
    if inp.rst == 1#1 then
      { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
        m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    else
      let p := pB == 1#1
      let m := mB == 1#1
      let hit := p || m
      let avalHold := (st.m_axil_avalid_reg == 1#1) && (inp.m_axil_aready == 0#1)
      let rcHold   := (st.m_rc_valid_reg == 1#1) && (inp.m_rc_ready == 0#1)
      let inDecode := st.state_reg == 1#1
      let idleTrig := !inDecode && (inp.s_axil_a.valid == 1#1) && (st.s_axil_aready_reg == 0#1)
      let decDone  := !avalHold && !rcHold
      { state_reg         := BitVec.ofBool (if inDecode then !decDone else idleTrig)
      , s_axil_aready_reg := BitVec.ofBool (inDecode && decDone)
      , m_select_reg      := if idleTrig then
                               (if m then 1#1 else if p then 0#1 else st.m_select_reg)
                             else st.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (if idleTrig then hit else avalHold)
      , m_decerr_reg      := if idleTrig then BitVec.ofBool (!hit) else st.m_decerr_reg
      , m_rc_valid_reg    := BitVec.ofBool (if idleTrig then true else rcHold) }
  (nxt, out)

private def addrWrCoreSpec (pB mB : BitVec 1) (st : CrossbarAddrWrState) (inp : CrossbarAddrIn) :
    CrossbarAddrWrState × CrossbarAddrOut :=
  let out : CrossbarAddrOut :=
    { s_axil_aready := st.s_axil_aready_reg, m_select := st.m_select_reg,
      m_axil_avalid := st.m_axil_avalid_reg, m_wc_select := st.m_select_reg,
      m_wc_decerr := st.m_decerr_reg, m_wc_valid := st.m_wc_valid_reg,
      m_rc_select := st.m_select_reg, m_rc_decerr := st.m_decerr_reg,
      m_rc_valid := st.m_rc_valid_reg }
  let nxt : CrossbarAddrWrState :=
    if inp.rst == 1#1 then
      { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#1,
        m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1,
        m_rc_valid_reg := 0#1 }
    else
      let p := pB == 1#1
      let m := mB == 1#1
      let hit := p || m
      let avalHold := (st.m_axil_avalid_reg == 1#1) && (inp.m_axil_aready == 0#1)
      let wcHold   := (st.m_wc_valid_reg == 1#1) && (inp.m_wc_ready == 0#1)
      let rcHold   := (st.m_rc_valid_reg == 1#1) && (inp.m_rc_ready == 0#1)
      let inDecode := st.state_reg == 1#1
      let idleTrig := !inDecode && (inp.s_axil_a.valid == 1#1) && (st.s_axil_aready_reg == 0#1)
      let decDone  := !avalHold && !wcHold && !rcHold
      { state_reg         := BitVec.ofBool (if inDecode then !decDone else idleTrig)
      , s_axil_aready_reg := BitVec.ofBool (inDecode && decDone)
      , m_select_reg      := if idleTrig then
                               (if m then 1#1 else if p then 0#1 else st.m_select_reg)
                             else st.m_select_reg
      , m_axil_avalid_reg := BitVec.ofBool (if idleTrig then hit else avalHold)
      , m_decerr_reg      := if idleTrig then BitVec.ofBool (!hit) else st.m_decerr_reg
      , m_wc_valid_reg    := BitVec.ofBool (if idleTrig then true else wcHold)
      , m_rc_valid_reg    := BitVec.ofBool (if idleTrig then true else rcHold) }
  (nxt, out)

private theorem bv1_and_spec (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_spec (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_isZero_spec (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem addrRdCore_eq (pB mB : BitVec 1) (st : CrossbarAddrRdState) (inp : CrossbarAddrIn) :
    (stepCrossbarAddrRdCore (.const pB) (.const mB) (.const st.toQ) (.const inp.toQ)).interp =
      let r := addrRdCoreSpec pB mB st inp
      (r.1.toQ, r.2.toQ) := by
  rcases st with ⟨sr, ar, ms, mav, dec, rcv⟩
  rcases inp with ⟨rst, ⟨addr, prot, aval⟩, mr, wcr, rcr⟩
  dsimp only [stepCrossbarAddrRdCore]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun i hi =>
    qLet (P := fun x => x = _) (fun p hp =>
    qLet (P := fun x => x = _) (fun m hm =>
    qLet (P := fun x => x = _) (fun hit hhit =>
    qLet (P := fun x => x = _) (fun avalHold havalHold =>
    qLet (P := fun x => x = _) (fun rcHold hrcHold =>
    qLet (P := fun x => x = _) (fun inDecode hinDecode =>
    qLet (P := fun x => x = _) (fun idleTrig hidleTrig =>
    qLet (P := fun x => x = _) (fun decDone hdecDone =>
    qLet (P := fun x => x = _) (fun selNext hselNext =>
    qLet (P := fun x => x = _) (fun avalNext havalNext =>
    qLet (P := fun x => x = _) (fun decNext hdecNext =>
    qLet (P := fun x => x = _) (fun rcNext hrcNext =>
    qLet (P := fun x => x = _) (fun rdyNext hrdyNext =>
    qLet (P := fun x => x = _) (fun stNext hstNext =>
    qBind (P := fun x => x = _) (fun nxt hnxt =>
    qBind (P := fun x => x = _) (fun out hout => ?_))))))))))))))))))
  subst s; subst i; subst p; subst m
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrRdState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hhit havalHold hrcHold
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrRdState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hinDecode hidleTrig hdecDone
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrRdState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hselNext havalNext hdecNext
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrRdState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hrcNext hrdyNext hstNext
  simp only [bv1_and_spec, bv1_or_spec, bv1_isZero_spec,
    bv1_ofBool_eq_one] at hhit havalHold hrcHold
  simp only [bv1_and_spec, bv1_isZero_spec, bv1_ofBool_eq_one] at hinDecode hidleTrig hdecDone
  simp only [bv1_ne_zero_eq_beq1, bv1_and_spec,
    bv1_isZero_spec] at hselNext havalNext hdecNext hrcNext hrdyNext hstNext
  subst inDecode
  have hAvH : avalHold = BitVec.ofBool ((mav == 1#1) && (mr == 0#1)) := by
    rw [havalHold]; rcases bv1_cases mr with rfl | rfl <;> simp
  have hRcH : rcHold = BitVec.ofBool ((rcv == 1#1) && (rcr == 0#1)) := by
    rw [hrcHold]; rcases bv1_cases rcr with rfl | rfl <;> simp
  have hTrig : idleTrig = BitVec.ofBool (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) := by
    rw [hidleTrig]; rcases bv1_cases ar with rfl | rfl <;> simp
  have hDone : decDone = BitVec.ofBool
      (!((mav == 1#1) && (mr == 0#1)) && !((rcv == 1#1) && (rcr == 0#1))) := by
    rw [hdecDone, hAvH, hRcH]; simp [bv1_ofBool_eq_one]
  subst hhit; subst hAvH; subst hRcH; subst hTrig; subst hDone
  simp only [bv1_ofBool_eq_one] at hselNext havalNext hdecNext hrcNext hrdyNext hstNext
  have hSelN : selNext = (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true then
      (if (mB == 1#1) = true then 1#1 else if (pB == 1#1) = true then 0#1 else ms) else ms) := by
    rw [hselNext]; rfl
  have hAvN : avalNext = BitVec.ofBool
      (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true
       then ((pB == 1#1) || (mB == 1#1))
       else ((mav == 1#1) && (mr == 0#1))) := by
    rw [havalNext]; split <;> rfl
  have hRcN : rcNext = BitVec.ofBool
      (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true
       then true else ((rcv == 1#1) && (rcr == 0#1))) := by
    rw [hrcNext]; split <;> rfl
  have hStN : stNext = BitVec.ofBool
      (if (sr == 1#1) = true
       then !(!((mav == 1#1) && (mr == 0#1)) && !((rcv == 1#1) && (rcr == 0#1)))
       else (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1))) := by
    rw [hstNext]; split <;> rfl
  subst hSelN; subst hAvN; subst hdecNext; subst hRcN; subst hrdyNext; subst hStN
  rcases bv1_cases rst with rfl | rfl <;> (subst hnxt; subst hout; rfl)

private theorem addrWrCore_eq (pB mB : BitVec 1) (st : CrossbarAddrWrState) (inp : CrossbarAddrIn) :
    (stepCrossbarAddrWrCore (.const pB) (.const mB) (.const st.toQ) (.const inp.toQ)).interp =
      let r := addrWrCoreSpec pB mB st inp
      (r.1.toQ, r.2.toQ) := by
  rcases st with ⟨sr, ar, ms, mav, dec, wcv, rcv⟩
  rcases inp with ⟨rst, ⟨addr, prot, aval⟩, mr, wcr, rcr⟩
  dsimp only [stepCrossbarAddrWrCore]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun i hi =>
    qLet (P := fun x => x = _) (fun p hp =>
    qLet (P := fun x => x = _) (fun m hm =>
    qLet (P := fun x => x = _) (fun hit hhit =>
    qLet (P := fun x => x = _) (fun avalHold havalHold =>
    qLet (P := fun x => x = _) (fun wcHold hwcHold =>
    qLet (P := fun x => x = _) (fun rcHold hrcHold =>
    qLet (P := fun x => x = _) (fun inDecode hinDecode =>
    qLet (P := fun x => x = _) (fun idleTrig hidleTrig =>
    qLet (P := fun x => x = _) (fun decDone hdecDone =>
    qLet (P := fun x => x = _) (fun selNext hselNext =>
    qLet (P := fun x => x = _) (fun avalNext havalNext =>
    qLet (P := fun x => x = _) (fun decNext hdecNext =>
    qLet (P := fun x => x = _) (fun wcNext hwcNext =>
    qLet (P := fun x => x = _) (fun rcNext hrcNext =>
    qLet (P := fun x => x = _) (fun rdyNext hrdyNext =>
    qLet (P := fun x => x = _) (fun stNext hstNext =>
    qBind (P := fun x => x = _) (fun nxt hnxt =>
    qBind (P := fun x => x = _) (fun out hout => ?_))))))))))))))))))))
  subst s; subst i; subst p; subst m
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrWrState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hhit havalHold hwcHold hrcHold
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrWrState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hinDecode hidleTrig hdecDone
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrWrState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hselNext havalNext hdecNext
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    CrossbarAddrWrState.toQ, CrossbarAddrIn.toQ, AxilAddr.toQ] at hwcNext hrcNext hrdyNext hstNext
  simp only [bv1_and_spec, bv1_or_spec, bv1_isZero_spec,
    bv1_ofBool_eq_one] at hhit havalHold hwcHold hrcHold
  simp only [bv1_and_spec, bv1_isZero_spec, bv1_ofBool_eq_one] at hinDecode hidleTrig hdecDone
  simp only [bv1_ne_zero_eq_beq1, bv1_isZero_spec] at hselNext havalNext hdecNext
  simp only [bv1_ne_zero_eq_beq1] at hwcNext hrcNext
  simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_isZero_spec] at hrdyNext hstNext
  subst inDecode
  have hAvH : avalHold = BitVec.ofBool ((mav == 1#1) && (mr == 0#1)) := by
    rw [havalHold]; rcases bv1_cases mr with rfl | rfl <;> simp
  have hWcH : wcHold = BitVec.ofBool ((wcv == 1#1) && (wcr == 0#1)) := by
    rw [hwcHold]; rcases bv1_cases wcr with rfl | rfl <;> simp
  have hRcH : rcHold = BitVec.ofBool ((rcv == 1#1) && (rcr == 0#1)) := by
    rw [hrcHold]; rcases bv1_cases rcr with rfl | rfl <;> simp
  have hTrig : idleTrig = BitVec.ofBool (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) := by
    rw [hidleTrig]; rcases bv1_cases ar with rfl | rfl <;> simp
  have hDone : decDone = BitVec.ofBool
      (!((mav == 1#1) && (mr == 0#1)) && !((wcv == 1#1) && (wcr == 0#1)) &&
       !((rcv == 1#1) && (rcr == 0#1))) := by
    rw [hdecDone, hAvH, hWcH, hRcH]; simp [bv1_ofBool_eq_one, Bool.and_assoc]
  subst hhit; subst hAvH; subst hWcH; subst hRcH; subst hTrig; subst hDone
  simp only [bv1_ofBool_eq_one] at hselNext havalNext hdecNext hwcNext hrcNext hrdyNext hstNext
  have hSelN : selNext = (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true then
      (if (mB == 1#1) = true then 1#1 else if (pB == 1#1) = true then 0#1 else ms) else ms) := by
    rw [hselNext]; rfl
  have hAvN : avalNext = BitVec.ofBool
      (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true
       then ((pB == 1#1) || (mB == 1#1))
       else ((mav == 1#1) && (mr == 0#1))) := by
    rw [havalNext]; split <;> rfl
  have hWcN : wcNext = BitVec.ofBool
      (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true
       then true else ((wcv == 1#1) && (wcr == 0#1))) := by
    rw [hwcNext]; split <;> rfl
  have hRcN : rcNext = BitVec.ofBool
      (if (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true
       then true else ((rcv == 1#1) && (rcr == 0#1))) := by
    rw [hrcNext]; split <;> rfl
  have hStN : stNext = BitVec.ofBool
      (if (sr == 1#1) = true
       then !(!((mav == 1#1) && (mr == 0#1)) && !((wcv == 1#1) && (wcr == 0#1)) &&
              !((rcv == 1#1) && (rcr == 0#1)))
       else (!(sr == 1#1) && (aval == 1#1) && (ar == 0#1))) := by
    rw [hstNext]; split <;> rfl
  subst hSelN; subst hAvN; subst hdecNext; subst hWcN; subst hRcN; subst hrdyNext; subst hStN
  rcases bv1_cases rst with rfl | rfl <;> (subst hnxt; subst hout; rfl)

theorem qCrossbarAddrRd_step_eq (st : CrossbarAddrRdState) (inp : CrossbarAddrIn) :
    let res := qCrossbarAddrRd.stepFn (CrossbarAddrRdState.toQ st) (CrossbarAddrIn.toQ inp)
    (CrossbarAddrRdState.ofQ res.1, CrossbarAddrOut.ofQ res.2) =
      crossbarAddrRdSpec st inp := by
  have h := addrRdCore_eq
    (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr))
    (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)) st inp
  change (CrossbarAddrRdState.ofQ
    (stepCrossbarAddrRdCore
      (.const (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr)))
      (.const (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)))
      (.const st.toQ) (.const inp.toQ)).interp.1,
    CrossbarAddrOut.ofQ
    (stepCrossbarAddrRdCore
      (.const (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr)))
      (.const (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)))
      (.const st.toQ) (.const inp.toQ)).interp.2) = crossbarAddrRdSpec st inp
  rw [h]
  simp only [CrossbarAddrRdState.ofQ_toQ, CrossbarAddrOut.ofQ_toQ,
    addrRdCoreSpec, crossbarAddrRdSpec, bv1_ofBool_eq_one]

theorem qCrossbarAddrWr_step_eq (st : CrossbarAddrWrState) (inp : CrossbarAddrIn) :
    let res := qCrossbarAddrWr.stepFn (CrossbarAddrWrState.toQ st) (CrossbarAddrIn.toQ inp)
    (CrossbarAddrWrState.ofQ res.1, CrossbarAddrOut.ofQ res.2) =
      crossbarAddrWrSpec st inp := by
  have h := addrWrCore_eq
    (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr))
    (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)) st inp
  change (CrossbarAddrWrState.ofQ
    (stepCrossbarAddrWrCore
      (.const (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr)))
      (.const (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)))
      (.const st.toQ) (.const inp.toQ)).interp.1,
    CrossbarAddrOut.ofQ
    (stepCrossbarAddrWrCore
      (.const (BitVec.ofBool (inPeriWindow inp.s_axil_a.addr)))
      (.const (BitVec.ofBool (inMemWindow inp.s_axil_a.addr)))
      (.const st.toQ) (.const inp.toQ)).interp.2) = crossbarAddrWrSpec st inp
  rw [h]
  simp only [CrossbarAddrWrState.ofQ_toQ, CrossbarAddrOut.ofQ_toQ,
    addrWrCoreSpec, crossbarAddrWrSpec, bv1_ofBool_eq_one]

/-! ## Routing Safety Theorems -/

/-- Idle-to-decode routing specification for `qCrossbarAddrRd`:
- `inPeriWindow addr` → `m_select = 0`, `m_axil_avalid = 1`, `m_decerr = 0`, `m_rc_valid = 1`.
- `inMemWindow addr`  → `m_select = 1`, `m_axil_avalid = 1`, `m_decerr = 0`, `m_rc_valid = 1`.
- `¬inAnyWindow addr` → `m_axil_avalid = 0`, `m_decerr = 1`, `m_rc_valid = 1`. -/
theorem qCrossbarAddrRd_decode_spec (st : CrossbarAddrRdState) (inp : CrossbarAddrIn)
    (hRst : inp.rst = 0#1) (hIdle : st.state_reg = 0#1)
    (hNoRdy : st.s_axil_aready_reg = 0#1) (hVal : inp.s_axil_a.valid = 1#1) :
    let nxt := CrossbarAddrRdState.ofQ
      (qCrossbarAddrRd.stepFn (CrossbarAddrRdState.toQ st) (CrossbarAddrIn.toQ inp)).1
    nxt.state_reg = 1#1 ∧
    nxt.m_rc_valid_reg = 1#1 ∧
    (inPeriWindow inp.s_axil_a.addr = true →
      nxt.m_select_reg = 0#1 ∧ nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 0#1) ∧
    (inMemWindow inp.s_axil_a.addr = true →
      nxt.m_select_reg = 1#1 ∧ nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 0#1) ∧
    (inAnyWindow inp.s_axil_a.addr = false →
      nxt.m_axil_avalid_reg = 0#1 ∧ nxt.m_decerr_reg = 1#1) := by
  have hEq := congrArg Prod.fst (qCrossbarAddrRd_step_eq st inp)
  dsimp only at hEq ⊢
  rw [hEq]
  dsimp only [crossbarAddrRdSpec, inPeriWindow, inMemWindow, inAnyWindow,
    periAddrPrefix, memAddrPrefix]
  rw [hRst, hIdle, hNoRdy, hVal]
  generalize inp.s_axil_a.addr.extractLsb' 29 3 = top3
  rcases bv3_cases top3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, fun h => by cases h <;> exact ⟨rfl, rfl, rfl⟩,
           fun h => by cases h <;> exact ⟨rfl, rfl, rfl⟩,
           fun h => by cases h <;> exact ⟨rfl, rfl⟩⟩

/-- Idle-to-decode routing specification for `qCrossbarAddrWr` (`WC_OUTPUT = 1`). -/
theorem qCrossbarAddrWr_decode_spec (st : CrossbarAddrWrState) (inp : CrossbarAddrIn)
    (hRst : inp.rst = 0#1) (hIdle : st.state_reg = 0#1)
    (hNoRdy : st.s_axil_aready_reg = 0#1) (hVal : inp.s_axil_a.valid = 1#1) :
    let nxt := CrossbarAddrWrState.ofQ
      (qCrossbarAddrWr.stepFn (CrossbarAddrWrState.toQ st) (CrossbarAddrIn.toQ inp)).1
    nxt.state_reg = 1#1 ∧
    nxt.m_wc_valid_reg = 1#1 ∧
    nxt.m_rc_valid_reg = 1#1 ∧
    (inPeriWindow inp.s_axil_a.addr = true →
      nxt.m_select_reg = 0#1 ∧ nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 0#1) ∧
    (inMemWindow inp.s_axil_a.addr = true →
      nxt.m_select_reg = 1#1 ∧ nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 0#1) ∧
    (inAnyWindow inp.s_axil_a.addr = false →
      nxt.m_axil_avalid_reg = 0#1 ∧ nxt.m_decerr_reg = 1#1) := by
  have hEq := congrArg Prod.fst (qCrossbarAddrWr_step_eq st inp)
  dsimp only at hEq ⊢
  rw [hEq]
  dsimp only [crossbarAddrWrSpec, inPeriWindow, inMemWindow, inAnyWindow,
    periAddrPrefix, memAddrPrefix]
  rw [hRst, hIdle, hNoRdy, hVal]
  generalize inp.s_axil_a.addr.extractLsb' 29 3 = top3
  rcases bv3_cases top3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, fun h => by cases h <;> exact ⟨rfl, rfl, rfl⟩,
           fun h => by cases h <;> exact ⟨rfl, rfl, rfl⟩,
           fun h => by cases h <;> exact ⟨rfl, rfl⟩⟩

private theorem bv1_01_addr : (0#1 : BitVec 1) ≠ 1#1 := by decide

/-- Safety invariant for `qCrossbarAddrRd`: `m_axil_avalid_reg` and `m_decerr_reg` are never
simultaneously `1` (a decode error is never forwarded to any master). -/
theorem qCrossbarAddrRd_decerr_mutex_step (st : CrossbarAddrRdState) (inp : CrossbarAddrIn)
    (hInv : ¬(st.m_axil_avalid_reg = 1#1 ∧ st.m_decerr_reg = 1#1)) :
    let nxt := CrossbarAddrRdState.ofQ
      (qCrossbarAddrRd.stepFn (CrossbarAddrRdState.toQ st) (CrossbarAddrIn.toQ inp)).1
    ¬(nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 1#1) := by
  have hEq := congrArg Prod.fst (qCrossbarAddrRd_step_eq st inp)
  dsimp only at hEq ⊢
  rw [hEq]
  rcases st with ⟨sr, ar, ms, mav, dec, rcv⟩
  rcases inp with ⟨rst, ⟨addr, prot, aval⟩, mr, wcr, rcr⟩
  simp only [crossbarAddrRdSpec] at hInv ⊢
  rcases bv1_cases rst with rfl | rfl
  · by_cases hTrig :
        ((!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true)
    · simp only [hTrig, ↓reduceIte]
      cases hHit : (inPeriWindow addr || inMemWindow addr) <;> simp
    · simp only [hTrig]
      rcases bv1_cases mav with rfl | rfl <;> rcases bv1_cases dec with rfl | rfl <;>
        first | exact absurd ⟨rfl, rfl⟩ hInv
              | (rcases bv1_cases mr with rfl | rfl <;>
                  first | exact fun h => bv1_01_addr h.1 | exact fun h => bv1_01_addr h.2)
  · simp

/-- Safety invariant for `qCrossbarAddrWr`: `m_axil_avalid_reg` and `m_decerr_reg` are never
simultaneously `1`. -/
theorem qCrossbarAddrWr_decerr_mutex_step (st : CrossbarAddrWrState) (inp : CrossbarAddrIn)
    (hInv : ¬(st.m_axil_avalid_reg = 1#1 ∧ st.m_decerr_reg = 1#1)) :
    let nxt := CrossbarAddrWrState.ofQ
      (qCrossbarAddrWr.stepFn (CrossbarAddrWrState.toQ st) (CrossbarAddrIn.toQ inp)).1
    ¬(nxt.m_axil_avalid_reg = 1#1 ∧ nxt.m_decerr_reg = 1#1) := by
  have hEq := congrArg Prod.fst (qCrossbarAddrWr_step_eq st inp)
  dsimp only at hEq ⊢
  rw [hEq]
  rcases st with ⟨sr, ar, ms, mav, dec, wcv, rcv⟩
  rcases inp with ⟨rst, ⟨addr, prot, aval⟩, mr, wcr, rcr⟩
  simp only [crossbarAddrWrSpec] at hInv ⊢
  rcases bv1_cases rst with rfl | rfl
  · by_cases hTrig :
        ((!(sr == 1#1) && (aval == 1#1) && (ar == 0#1)) = true)
    · simp only [hTrig, ↓reduceIte]
      cases hHit : (inPeriWindow addr || inMemWindow addr) <;> simp
    · simp only [hTrig]
      rcases bv1_cases mav with rfl | rfl <;> rcases bv1_cases dec with rfl | rfl <;>
        first | exact absurd ⟨rfl, rfl⟩ hInv
              | (rcases bv1_cases mr with rfl | rfl <;>
                  first | exact fun h => bv1_01_addr h.1 | exact fun h => bv1_01_addr h.2)
  · simp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
