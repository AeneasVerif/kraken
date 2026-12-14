/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarCore
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Open-Source `pxbar` Channel Decoupling & Leaf Transition Lemmas (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarLeaves`)

Re-exports all synthesized `pxbar` Quartz RTL models from `OssBus.PxbarCore`:
- `qOssPxbar1x9Bio` (`2,158` FF exact, `oss_pxbar_1x9_bio_gl.v`),
- `qOssPxbar2x9Bio` (`3,416` FF exact, `oss_pxbar_2x9_bio_gl.v`),
- `qOssPxbar2x15Full` (`4,892` FF exact, `oss_pxbar_2x15_full_gl.v`, exact `bao_common.py`),

and proves exact BIO routing, zero-crosstalk, and strict `BVALID`/`RVALID` response-ordering
conservation theorems (`<= std3`) under single-outstanding `p_axil` (`s0`) traffic with
`dma_axil` (`s1`) quiescent (`A3 SoleBioHost`):
- `decodeBioPort_pxbar_exact`: `AmbaBus.decodeBioPort addr` agrees bit-for-bit with both
  `qDecodeAddr9` (`0..8`) and `qDecodeAddr15` (`2..10`).
- `qOssPxbar2x15Full_step_decomposes`, `_stateAt_decomposes`, `_outAt_decomposes`: exact
  write/read channel decoupling of `qOssPxbar2x15Full` (`4,892` FF).
- `qOssPxbar2x15Full_bio_read_exact`: aligned BIO read routes 1:1 to `bioPortPxbar15Slot port`,
  zero crosstalk on all 14 other master ports across all cycles, `p_axil.r.valid = 0` until
  strictly after `m[k].r.valid = 1` (over arbitrary `w` wait cycles and interfering non-target
  responses), and delivers exact `(rdata, rresp)` to `p_axil`.
- `qOssPxbar2x15Full_bio_write_exact`: aligned BIO write routes `(addr, data, strb)` 1:1 to
  `bioPortPxbar15Slot port`, zero crosstalk on all 14 other ports, `p_axil.b.valid = 0` until
  strictly after `m[k].b.valid = 1`, and delivers exact `bresp` to `p_axil`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

public section

/-! ## 1. Exact `AmbaBus.decodeBioPort` ↔ `pxbar` Slot Mapping -/

/-- Exact master slot index (`0..8`) for each `AmbaBus.BioPort` in `1×9` / `2×9` crossbars. -/
@[expose] def bioPortPxbar9Slot (p : BioPort) : BitVec 4 :=
  match p with
  | .sfr    => 0#4
  | .imem c => BitVec.ofNat 4 (1 + c.val)
  | .fifo f => BitVec.ofNat 4 (5 + f.val)

/-- Exact master slot index (`2..10`) for each `AmbaBus.BioPort` in full `2×15` `pxbar`
(`M[0]=testbench, M[1]=duart, M[2..10]=BIO, M[11..14]=mbox/iox/ifram0/ifram1`). -/
@[expose] def bioPortPxbar15Slot (p : BioPort) : BitVec 4 :=
  match p with
  | .sfr    => 2#4
  | .imem c => BitVec.ofNat 4 (3 + c.val)
  | .fifo f => BitVec.ofNat 4 (7 + f.val)

theorem bioPortPxbar15Slot_eq_add2 (p : BioPort) :
    bioPortPxbar15Slot p = bioPortPxbar9Slot p + 2#4 := by
  cases p with
  | sfr => rfl
  | imem c =>
    rcases c with ⟨n, hn⟩
    apply BitVec.eq_of_toNat_eq
    simp only [bioPortPxbar15Slot, bioPortPxbar9Slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  | fifo f =>
    rcases f with ⟨n, hn⟩
    apply BitVec.eq_of_toNat_eq
    simp only [bioPortPxbar15Slot, bioPortPxbar9Slot, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bioPortPxbar15Slot_bounds (p : BioPort) :
    2 ≤ (bioPortPxbar15Slot p).toNat ∧ (bioPortPxbar15Slot p).toNat ≤ 10 := by
  cases p with
  | sfr => decide
  | imem c => rcases c with ⟨n, hn⟩; simp only [bioPortPxbar15Slot, BitVec.toNat_ofNat]; omega
  | fifo f => rcases f with ⟨n, hn⟩; simp only [bioPortPxbar15Slot, BitVec.toNat_ofNat]; omega

theorem bioPortPxbar9Slot_bounds (p : BioPort) :
    (bioPortPxbar9Slot p).toNat ≤ 8 := by
  cases p with
  | sfr => decide
  | imem c => rcases c with ⟨n, hn⟩; simp only [bioPortPxbar9Slot, BitVec.toNat_ofNat]; omega
  | fifo f => rcases f with ⟨n, hn⟩; simp only [bioPortPxbar9Slot, BitVec.toNat_ofNat]; omega

/-- Every `IsBioM0Addr addr` with `decodeBioPort addr = some (port, off)` decodes to the exact
BIO slot in BOTH `qDecodeAddr9` (`0..8`) and `qDecodeAddr15` (`2..10`). -/
theorem decodeBioPort_pxbar_exact (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) :
    (qDecodeAddr9 (.const addr)).interp = (1#1, bioPortPxbar9Slot port) ∧
    (qDecodeAddr15 (.const addr)).interp = (1#1, bioPortPxbar15Slot port) := by
  have hHi16 : addr.extractLsb' 16 16 = 0x5012#16 := by
    unfold decodeBioPort at hDec
    by_cases h : (addr.extractLsb' 16 16 == 0x5012#16) = true
    · exact eq_of_beq h
    · simp [h] at hDec
  have hSl : addr.extractLsb' 12 4 = bioPortPxbar9Slot port + 4#4 := by
    unfold decodeBioPort at hDec
    simp only [hHi16, beq_self_eq_true, ↓reduceIte] at hDec
    generalize hs : addr.extractLsb' 12 4 = sl at hDec
    rcases sl with ⟨⟨n, hn⟩⟩
    match n, hn with
    | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
      injection hDec with hPair; injection hPair with hP _; subst hP; rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 13, _ | 14, _ | 15, _ => simp at hDec
  have hP20 : addr.extractLsb' 12 20 =
      BitVec.ofNat 20 (0x50124 + (bioPortPxbar9Slot port).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have h16 := congrArg BitVec.toNat hHi16; have h4 := congrArg BitVec.toNat hSl
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h16 h4 ⊢
    have hlt := addr.isLt; have hpb := bioPortPxbar9Slot_bounds port
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at h16 h4 ⊢; omega
  have hP15 : addr.extractLsb' 17 15 = 0x2809#15 := by
    apply BitVec.eq_of_toNat_eq
    have h16 := congrArg BitVec.toNat hHi16
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h16 ⊢
    have hlt := addr.isLt; simp only [BitVec.toNat_ofNat] at h16 ⊢; omega
  cases port with
  | sfr =>
    dsimp only [qDecodeAddr9, qDecodeAddr15, bioPortPxbar9Slot, bioPortPxbar15Slot,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp] at hSl hP20 ⊢
    simp only [hHi16, hSl, hP20, hP15]; exact ⟨by decide, by decide⟩
  | imem c =>
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [qDecodeAddr9, qDecodeAddr15, bioPortPxbar9Slot, bioPortPxbar15Slot,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp] at hSl hP20 ⊢
      simp only [hHi16, hSl, hP20, hP15]; exact ⟨by decide, by decide⟩
  | fifo f =>
    rcases f with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [qDecodeAddr9, qDecodeAddr15, bioPortPxbar9Slot, bioPortPxbar15Slot,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp] at hSl hP20 ⊢
      simp only [hHi16, hSl, hP20, hP15]; exact ⟨by decide, by decide⟩

/-! ## 2. Canonical Quiescent Ready States & Exact Channel Decoupling (`4,892` FF) -/

@[expose] def slaveFifoZero : PxbarSlaveFifoState :=
  { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6
  , fifo_select := QVec.replicate 32 0#4, fifo_decerr := QVec.replicate 32 0#1
  , fifo_rd_select_reg := 0#4, fifo_rd_decerr_reg := 0#1
  , fifo_rd_valid_reg := 0#1, fifo_half_full_reg := 0#1 }

@[expose] def masterFifoS2Zero : PxbarMasterFifoS2State :=
  { fifo_wr_ptr_reg := 0#6, fifo_rd_ptr_reg := 0#6
  , fifo_select := QVec.replicate 32 0#1, fifo_half_full_reg := 0#1 }

@[expose] def arbiter2Zero : Arbiter2State :=
  { grant0 := 0#1, grant_encoded := 0#1, grant_valid := 0#1, mask_reg := 0#2 }

/-- Quiescent idle slave read state carrying arbitrary idle latches (`293` FF). -/
@[expose] def slaveRdIdle (a rd : BitVec 32) (rr : BitVec 2) : PxbarSlaveRdState :=
  { sFifo := slaveFifoZero
  , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#4
             , m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
  , sReg  :=
      { ar := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
      , r  := { m_axil_rready_reg := 1#1, s_axil_rdata_reg := rd, s_axil_rresp_reg := rr
              , s_axil_rvalid_reg := 0#1, temp_s_axil_rdata_reg := 0#32
              , temp_s_axil_rresp_reg := 0#2, temp_s_axil_rvalid_reg := 0#1 } } }

/-- Quiescent idle master read state carrying arbitrary idle address latch `a` (`84` FF). -/
@[expose] def masterRdS2Idle (a : BitVec 32) : PxbarMasterRdS2State :=
  { fifo := masterFifoS2Zero, arb := arbiter2Zero
  , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 } }

/-- Quiescent idle slave write state carrying arbitrary idle latches (`308` FF). -/
@[expose] def slaveWrIdle (a d : BitVec 32) (s : BitVec 4) (br : BitVec 2) : PxbarSlaveWrState :=
  { sFifo := slaveFifoZero
  , sAddr := { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := 0#4
             , m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1
             , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
  , sWCtl := { w_select_reg := 0#4, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }
  , sReg  :=
      { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
      , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d, m_axil_wstrb_reg := s
              , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
              , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 }
      , b  := { m_axil_bready_reg := 1#1, s_axil_bresp_reg := br, s_axil_bvalid_reg := 0#1 } } }

/-- Quiescent idle master write state carrying arbitrary idle payload latches (`162` FF). -/
@[expose] def masterWrS2Idle (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { fifo := masterFifoS2Zero
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
  , arb  := arbiter2Zero
  , reg  :=
      { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
      , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d, m_axil_wstrb_reg := s
              , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
              , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }

@[expose] def pxbar2x15RdReady : Pxbar2x15RdState :=
  { s0 := slaveRdIdle 0#32 0#32 0#2, s1 := slaveRdIdle 0#32 0#32 0#2
  , m := QVec.replicate 15 (masterRdS2Idle 0#32) }

@[expose] def pxbar2x15WrReady : Pxbar2x15WrState :=
  { s0 := slaveWrIdle 0#32 0#32 0#4 0#2, s1 := slaveWrIdle 0#32 0#32 0#4 0#2
  , m := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) }

/-- Canonical post-reset quiescent ready state of `qOssPxbar2x15Full` (`4,892` FF). -/
@[expose] def pxbar2x15ReadyState : Pxbar2x15State :=
  { wr := pxbar2x15WrReady, rd := pxbar2x15RdReady }

@[expose] def pxbar2x15InToWr (i : Pxbar2x15In) : Pxbar2x15WrIn :=
  { rst := i.rst
  , s0 := { aw := i.s0.aw, w := i.s0.w, bready := i.s0.bready }
  , s1 := { aw := i.s1.aw, w := i.s1.w, bready := i.s1.bready }
  , m := i.m.map fun r => { awready := r.awready, wready := r.wready, b := r.b } }

@[expose] def pxbar2x15InToRd (i : Pxbar2x15In) : Pxbar2x15RdIn :=
  { rst := i.rst
  , s0 := { ar := i.s0.ar, rready := i.s0.rready }
  , s1 := { ar := i.s1.ar, rready := i.s1.rready }
  , m := i.m.map fun r => { arready := r.arready, r := r.r } }

@[expose] def axilReqNPZero : AxilReqNP :=
  { aw := { addr := 0#32, valid := 0#1 }, w := { data := 0#32, strb := 0#4, valid := 0#1 }
  , bready := 0#1, ar := { addr := 0#32, valid := 0#1 }, rready := 0#1 }

@[expose] def axilRspZero : AxilRsp :=
  { awready := 0#1, wready := 0#1, b := { resp := 0#2, valid := 0#1 }
  , arready := 0#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }

@[expose] def combinePxbar2x15Out (w : Pxbar2x15WrOut) (r : Pxbar2x15RdOut) : Pxbar2x15Out :=
  { s0 := { awready := w.s0.awready, wready := w.s0.wready, b := w.s0.b
          , arready := r.s0.arready, r := r.s0.r }
  , s1 := { awready := w.s1.awready, wready := w.s1.wready, b := w.s1.b
          , arready := r.s1.arready, r := r.s1.r }
  , m := QVec.ofFn fun j : Fin 15 =>
      let wm := w.m.getD
        { aw := { addr := 0#32, valid := 0#1 }, w := { data := 0#32, strb := 0#4, valid := 0#1 }
        , bready := 0#1 } j.val
      let rm := r.m.getD { ar := { addr := 0#32, valid := 0#1 }, rready := 0#1 } j.val
      { aw := wm.aw, w := wm.w, bready := wm.bready, ar := rm.ar, rready := rm.rready } }

private theorem bv4_toNat_small :
    (0#4).toNat = 0 ∧ (1#4).toNat = 1 ∧ (2#4).toNat = 2 ∧ (3#4).toNat = 3 ∧
    (4#4).toNat = 4 ∧ (5#4).toNat = 5 ∧ (6#4).toNat = 6 ∧ (7#4).toNat = 7 ∧
    (8#4).toNat = 8 ∧ (9#4).toNat = 9 ∧ (10#4).toNat = 10 ∧ (11#4).toNat = 11 ∧
    (12#4).toNat = 12 ∧ (13#4).toNat = 13 ∧ (14#4).toNat = 14 := by decide

/-- Exact single-step channel decoupling of `qOssPxbar2x15Full` (`4,892` FF). -/
theorem qOssPxbar2x15Full_step_decomposes (st : Pxbar2x15State) (inp : Pxbar2x15In) :
    let res := qOssPxbar2x15Full.stepFn st.toQ inp.toQ
    let wrRes := qOssPxbar2x15FullWr.stepFn st.wr.toQ (pxbar2x15InToWr inp).toQ
    let rdRes := qOssPxbar2x15FullRd.stepFn st.rd.toQ (pxbar2x15InToRd inp).toQ
    Pxbar2x15State.ofQ res.1 =
      { wr := Pxbar2x15WrState.ofQ wrRes.1, rd := Pxbar2x15RdState.ofQ rdRes.1 } ∧
    Pxbar2x15Out.ofQ res.2 =
      combinePxbar2x15Out (Pxbar2x15WrOut.ofQ wrRes.2) (Pxbar2x15RdOut.ofQ rdRes.2) := by
  simp only [qOssPxbar2x15Full, mkSeq, qseq_stepFn_eq, bindQFns_interp, qfns_interp_retFn]
  generalize (qOssPxbar2x15FullWr.step QType.interp QType.interpFn).interp = fWr
  generalize (qOssPxbar2x15FullRd.step QType.interp QType.interpFn).interp = fRd
  rcases st with ⟨wrSt, rdSt⟩
  rcases inp with ⟨rst, ⟨s0Aw, s0W, s0Br, s0Ar, s0Rr⟩, ⟨s1Aw, s1W, s1Br, s1Ar, s1Rr⟩, ms⟩
  match ms with
  | .cons m0 (.cons m1 (.cons m2 (.cons m3 (.cons m4 (.cons m5 (.cons m6 (.cons m7
    (.cons m8 (.cons m9 (.cons m10 (.cons m11 (.cons m12 (.cons m13 (.cons m14 .nil))))))))))))))
    =>
    dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QExpr.bfalse, QExpr.btrue,
      QPath.get, QPath.upd, QPath.plug, QType.interp, QType.interpStruct,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QVec.getD, QVec.map, QVec.ofFn, QVec.qvecMap, QVec.modify, QVec.replicate, Fin.succ,
      qProjWrRsp, qProjRdRsp, qCombSRsp, qCombMReq,
      Pxbar2x15State.qtype, Pxbar2x15In.qtype, Pxbar2x15Out.qtype,
      Pxbar2x15WrIn.qtype, Pxbar2x15RdIn.qtype, Pxbar2x15WrOut.qtype, Pxbar2x15RdOut.qtype,
      AxilReqNP.qtype, AxilRsp.qtype, AxilWrReqNP.qtype, AxilWrRsp.qtype,
      AxilRdReqNP.qtype, AxilRdRsp.qtype,
      Pxbar2x15State.toQ, Pxbar2x15State.ofQ, Pxbar2x15In.toQ, Pxbar2x15Out.ofQ,
      Pxbar2x15WrIn.toQ, Pxbar2x15RdIn.toQ, Pxbar2x15WrOut.ofQ, Pxbar2x15RdOut.ofQ,
      AxilReqNP.toQ, AxilRsp.toQ, AxilWrReqNP.toQ, AxilWrRsp.toQ, AxilRdReqNP.toQ, AxilRdRsp.toQ,
      AxilReqNP.ofQ, AxilRsp.ofQ, AxilWrReqNP.ofQ, AxilWrRsp.ofQ, AxilRdReqNP.ofQ, AxilRdRsp.ofQ,
      pxbar2x15InToWr, pxbar2x15InToRd, combinePxbar2x15Out] at fWr fRd ⊢
    simp only [bv4_toNat_small, QVec.qvecMap]
    dsimp only [QVec.getD, QVec.modify, QVec.replicate, QVec.map, QVec.ofFn,
      Fin.succ, QType.structGetAt, QType.structUpdAt]
    generalize fWr _ = wR
    generalize fRd _ = rR
    rcases wR with ⟨wS, ws0, ws1, wm, ⟨⟩⟩
    rcases rR with ⟨rS, rs0, rs1, rm, ⟨⟩⟩
    match wm, rm with
    | .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 (.cons w6 (.cons w7
      (.cons w8 (.cons w9 (.cons w10 (.cons w11 (.cons w12 (.cons w13 (.cons w14 .nil)))))))))))))),
      .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 (.cons r6 (.cons r7
      (.cons r8 (.cons r9 (.cons r10 (.cons r11 (.cons r12 (.cons r13 (.cons r14 .nil))))))))))))))
      =>
      simp only [QVec.qvecMap]
      dsimp only [QVec.getD, QVec.modify, QVec.replicate, QVec.ofFn, Fin.succ,
        QType.structGetAt, QType.structUpdAt]
      exact ⟨trivial, rfl⟩

/-- Multi-cycle state decoupling for `qOssPxbar2x15Full` (`4,892` FF). -/
theorem qOssPxbar2x15Full_stateAt_decomposes (s0 : Pxbar2x15State) (inputs : Nat → Pxbar2x15In)
    (t : Nat) :
    Pxbar2x15State.ofQ (qOssPxbar2x15Full.stateAt s0.toQ (fun i => (inputs i).toQ) t) =
      { wr := Pxbar2x15WrState.ofQ
          (qOssPxbar2x15FullWr.stateAt s0.wr.toQ (fun i => (pxbar2x15InToWr (inputs i)).toQ) t)
      , rd := Pxbar2x15RdState.ofQ
          (qOssPxbar2x15FullRd.stateAt s0.rd.toQ (fun i => (pxbar2x15InToRd (inputs i)).toQ) t) }
    := by
  induction t with
  | zero =>
    simp [qseq_stateAt_zero, Pxbar2x15State.ofQ_toQ, Pxbar2x15WrState.ofQ_toQ,
      Pxbar2x15RdState.ofQ_toQ]
  | succ k ih =>
    simp only [qseq_stateAt_succ]
    let cur : Pxbar2x15State :=
      { wr := Pxbar2x15WrState.ofQ
          (qOssPxbar2x15FullWr.stateAt s0.wr.toQ (fun i => (pxbar2x15InToWr (inputs i)).toQ) k)
      , rd := Pxbar2x15RdState.ofQ
          (qOssPxbar2x15FullRd.stateAt s0.rd.toQ (fun i => (pxbar2x15InToRd (inputs i)).toQ) k) }
    have hCur : cur.toQ = qOssPxbar2x15Full.stateAt s0.toQ (fun i => (inputs i).toQ) k := by
      dsimp only [cur]; rw [← ih, Pxbar2x15State.toQ_ofQ]
    have hDec := (qOssPxbar2x15Full_step_decomposes cur (inputs k)).1
    rw [← hCur]
    simpa [cur, Pxbar2x15WrState.toQ_ofQ, Pxbar2x15RdState.toQ_ofQ] using hDec

/-- Multi-cycle output decoupling for `qOssPxbar2x15Full` (`4,892` FF). -/
theorem qOssPxbar2x15Full_outAt_decomposes (s0 : Pxbar2x15State) (inputs : Nat → Pxbar2x15In)
    (t : Nat) :
    Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt s0.toQ (fun i => (inputs i).toQ) t) =
      combinePxbar2x15Out
        (Pxbar2x15WrOut.ofQ
          (qOssPxbar2x15FullWr.outAt s0.wr.toQ (fun i => (pxbar2x15InToWr (inputs i)).toQ) t))
        (Pxbar2x15RdOut.ofQ
          (qOssPxbar2x15FullRd.outAt s0.rd.toQ (fun i => (pxbar2x15InToRd (inputs i)).toQ) t)) := by
  simp only [qseq_outAt_eq]
  let cur : Pxbar2x15State :=
    { wr := Pxbar2x15WrState.ofQ
        (qOssPxbar2x15FullWr.stateAt s0.wr.toQ (fun i => (pxbar2x15InToWr (inputs i)).toQ) t)
    , rd := Pxbar2x15RdState.ofQ
        (qOssPxbar2x15FullRd.stateAt s0.rd.toQ (fun i => (pxbar2x15InToRd (inputs i)).toQ) t) }
  have hCur : cur.toQ = qOssPxbar2x15Full.stateAt s0.toQ (fun i => (inputs i).toQ) t := by
    dsimp only [cur]
    rw [← qOssPxbar2x15Full_stateAt_decomposes s0 inputs t, Pxbar2x15State.toQ_ofQ]
  have hDec := (qOssPxbar2x15Full_step_decomposes cur (inputs t)).2
  rw [← hCur]
  simpa [cur, Pxbar2x15WrState.toQ_ofQ, Pxbar2x15RdState.toQ_ofQ] using hDec

/-! ## 3. Leaf-Call Step Decomposition & Leaf Lemmas -/

@[expose] def mux15Spec {α : Type} (sel : BitVec 4) (v : QVec α 15) (d : α) : α :=
  v.getD d (if sel.toNat < 15 then sel.toNat else 14)

@[expose] def dfltRdRsp : AxilRdRsp :=
  { arready := 0#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
@[expose] def dfltWrRsp : AxilWrRsp :=
  { awready := 0#1, wready := 0#1, b := { resp := 0#2, valid := 0#1 } }
@[expose] def dfltRdReq : AxilRdReqNP := { ar := { addr := 0#32, valid := 0#1 }, rready := 0#1 }
@[expose] def dfltWrReq : AxilWrReqNP :=
  { aw := { addr := 0#32, valid := 0#1 }, w := { data := 0#32, strb := 0#4, valid := 0#1 }
  , bready := 0#1 }

private theorem bv4_cases (s : BitVec 4) :
    s = 0#4 ∨ s = 1#4 ∨ s = 2#4 ∨ s = 3#4 ∨ s = 4#4 ∨ s = 5#4 ∨ s = 6#4 ∨ s = 7#4 ∨
    s = 8#4 ∨ s = 9#4 ∨ s = 10#4 ∨ s = 11#4 ∨ s = 12#4 ∨ s = 13#4 ∨ s = 14#4 ∨ s = 15#4 := by
  revert s; decide

theorem bv1_zero_eq_one_f : (0#1 = 1#1) = False := by decide

theorem qvec_getD_ofFn {α : Type} {n : Nat} (d : α) (f : Fin n → α) (j : Fin n) :
    (QVec.ofFn f).getD d j.val = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' => exact ih (fun i => f i.succ) ⟨k', Nat.lt_of_succ_lt_succ hk⟩

theorem qvec_getD_replicate {α : Type} {n : Nat} (d x : α) (j : Nat) (hj : j < n) :
    (QVec.replicate n x).getD d j = x := by
  induction n generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)

theorem qvec_replicate_eq_ofFn {α : Type} {n : Nat} (x : α) :
    QVec.replicate n x = QVec.ofFn (fun _ : Fin n => x) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [QVec.replicate, QVec.ofFn, ih]

theorem qvec_ofFn_ext {α : Type} {n : Nat} (f g : Fin n → α) (h : ∀ j, f j = g j) :
    QVec.ofFn f = QVec.ofFn g := by
  have hfg : f = g := funext h; rw [hfg]

theorem mux15Spec_ofFn {α : Type} (sel : BitVec 4) (hLt : sel.toNat < 15)
    (f : Fin 15 → α) (d : α) :
    mux15Spec sel (QVec.ofFn f) d = f ⟨sel.toNat, hLt⟩ := by
  unfold mux15Spec; simp only [hLt, ↓reduceIte]; exact qvec_getD_ofFn d f ⟨sel.toNat, hLt⟩

theorem mux15Spec_lt {α : Type} (sel : BitVec 4) (hLt : sel.toNat < 15)
    (v : QVec α 15) (d : α) :
    mux15Spec sel v d = v.getD d sel.toNat := by
  unfold mux15Spec; simp [hLt]

theorem bv4_eq_ofNat_iff (k : BitVec 4) (j : Fin 15) :
    (k == BitVec.ofNat 4 j.val) = decide (j.val = k.toNat) := by
  cases h : (k == BitVec.ofNat 4 j.val)
  · symm; rw [decide_eq_false_iff_not]; intro heq
    have hbv : k = BitVec.ofNat 4 j.val := by
      apply BitVec.eq_of_toNat_eq; simp [heq]
    rw [hbv, beq_self_eq_true] at h; exact Bool.noConfusion h
  · symm; rw [decide_eq_true_eq]
    have hn := congrArg BitVec.toNat (eq_of_beq h)
    simp only [BitVec.toNat_ofNat] at hn; omega

theorem bv4_eq_one_or_zero (k : BitVec 4) (j : Fin 15) :
    BitVec.ofBool (k == BitVec.ofNat 4 j.val) = if j.val = k.toNat then 1#1 else 0#1 := by
  rw [bv4_eq_ofNat_iff]; by_cases h : j.val = k.toNat <;> simp [h]

private theorem qMux15_eq_spec {t : QType} (sel : BitVec 4) (v : QVec t.interp 15) :
    (qMux15 (var := QType.interp) (fn := QType.interpFn) (.const sel) (.const v)).interp =
      mux15Spec sel v t.default := by
  match v with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7
    (.cons v8 (.cons v9 (.cons v10 (.cons v11 (.cons v12 (.cons v13 (.cons v14 .nil))))))))))))))
    =>
    rcases bv4_cases sel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mux15Spec_qvecMap {α β : Type} (f : α → β) (sel : BitVec 4) (v : QVec α 15)
    (da : α) (db : β) :
    mux15Spec sel (QVec.qvecMap f v) db = f (mux15Spec sel v da) := by
  match v with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons v6 (.cons v7
    (.cons v8 (.cons v9 (.cons v10 (.cons v11 (.cons v12 (.cons v13 (.cons v14 .nil))))))))))))))
    =>
    rcases bv4_cases sel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem qvec_getD_map {α β : Type} {n : Nat} (f : α → β) (v : QVec α n)
    (da : α) (db : β) (j : Nat) (hj : j < n) :
    (v.map f).getD db j = f (v.getD da j) := by
  induction n generalizing j with
  | zero => omega
  | succ m ih =>
    cases v with
    | cons hd tl =>
      cases j with
      | zero => rfl
      | succ j' => exact ih tl j' (Nat.lt_of_succ_lt_succ hj)

@[expose] def mkMasterRdS2In (rst : BitVec 1) (s0 s1 : PxbarSlaveRdState) (k : BitVec 4)
    (mr : AxilRdRsp) : PxbarMasterRdS2In :=
  { rst := rst, s0_araddr := s0.sReg.ar.m_axil_aaddr_reg, s1_araddr := s1.sReg.ar.m_axil_aaddr_reg
  , int_arval0 := s0.sAddr.m_axil_avalid_reg &&& BitVec.ofBool (s0.sAddr.m_select_reg == k)
  , int_arval1 := s1.sAddr.m_axil_avalid_reg &&& BitVec.ofBool (s1.sAddr.m_select_reg == k)
  , int_rrdy0 := s0.sFifo.fifo_rd_valid_reg &&& (s0.sReg.r.m_axil_rready_reg &&&
                 BitVec.ofBool (s0.sFifo.fifo_rd_select_reg == k))
  , int_rrdy1 := s1.sFifo.fifo_rd_valid_reg &&& (s1.sReg.r.m_axil_rready_reg &&&
                 BitVec.ofBool (s1.sFifo.fifo_rd_select_reg == k))
  , m_rsp := mr }

@[expose] def stepSlaveRd15Spec (rst : BitVec 1) (mRsps : QVec AxilRdRsp 15)
    (ss : PxbarSlaveRdState) (sIn : AxilRdReqNP)
    (arrV rvV : QVec (BitVec 1) 15) : PxbarSlaveRdState × AxilRdRsp :=
  let aS := ss.sAddr.m_select_reg
  let rS := ss.sFifo.fifo_rd_select_reg
  let rD := ss.sFifo.fifo_rd_decerr_reg
  let rV := ss.sFifo.fifo_rd_valid_reg
  let rr := ss.sReg.r.m_axil_rready_reg
  let mArRdy := mux15Spec aS arrV 0#1
  let mRSel  := mux15Spec rS mRsps dfltRdRsp
  let rDataM := if rD == 1#1 then 0#32 else mRSel.r.data
  let rRespM := if rD == 1#1 then 3#2 else mRSel.r.resp
  let rValM  := (if rD == 1#1 then 1#1 else mux15Spec rS rvV 0#1) &&& rV
  let saRes := qPxbarAddr15Rd.stepFn ss.sAddr.toQ (PxbarAddrIn.toQ
    { rst := rst
    , s_axil_a := { addr := ss.sReg.ar.m_axil_aaddr_reg, valid := ss.sReg.ar.m_axil_avalid_reg }
    , m_axil_aready := mArRdy, m_wc_ready := 1#1
    , m_rc_ready := BitVec.ofBool (ss.sFifo.fifo_half_full_reg == 0#1) })
  let sfRes := qPxbarSlaveFifo.stepFn ss.sFifo.toQ (PxbarSlaveFifoIn.toQ
    { rst := rst
    , wr_en := ss.sAddr.m_rc_valid_reg &&& BitVec.ofBool (ss.sFifo.fifo_half_full_reg == 0#1)
    , wr_sel := ss.sAddr.m_select_reg, wr_dec := ss.sAddr.m_decerr_reg
    , rd_en := rValM &&& (rr &&& rV) })
  let srRes := qPxbarSlaveRegRd.stepFn ss.sReg.toQ (PxbarSlaveRegRdIn.toQ
    { rst := rst, s := sIn
    , m := { arready := (PxbarAddrOut.ofQ saRes.2).s_axil_aready
           , r := { data := rDataM, resp := rRespM, valid := rValM } } })
  ({ sFifo := PxbarSlaveFifoState.ofQ sfRes.1, sAddr := PxbarAddrRdState.ofQ saRes.1
   , sReg := PxbarSlaveRegRdState.ofQ srRes.1 }, (PxbarSlaveRegRdOut.ofQ srRes.2).s)

@[expose] def pxbar2x15RdStepCore (st : Pxbar2x15RdState) (inp : Pxbar2x15RdIn) :
    Pxbar2x15RdState × Pxbar2x15RdOut :=
  let mStep (j : Fin 15) : PxbarMasterRdS2State × PxbarMasterRdS2Out :=
    let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
      (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
        (inp.m.getD dfltRdRsp j.val)).toQ
    (PxbarMasterRdS2State.ofQ r.1, PxbarMasterRdS2Out.ofQ r.2)
  let arr0 := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_arrdy0
  let arr1 := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_arrdy1
  let rv0  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_rval0
  let rv1  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_rval1
  let (s0', s0O) := stepSlaveRd15Spec inp.rst inp.m st.s0 inp.s0 arr0 rv0
  let (s1', s1O) := stepSlaveRd15Spec inp.rst inp.m st.s1 inp.s1 arr1 rv1
  ({ s0 := s0', s1 := s1', m := QVec.ofFn fun j => (mStep j).1 }
  ,{ s0 := s0O, s1 := s1O, m := QVec.ofFn fun j => (mStep j).2.m_req })

private theorem stepSlaveRdHelper15_eq
    (eRst : QExpr QType.interp QType.interpFn .bool)
    (eM : QExpr QType.interp QType.interpFn (.array AxilRdRsp.qtype 15))
    (eSs : QExpr QType.interp QType.interpFn PxbarSlaveRdState.qtype)
    (eSIn : QExpr QType.interp QType.interpFn AxilRdReqNP.qtype)
    (eArr eRv : QExpr QType.interp QType.interpFn (.array .bool 15))
    (mRsps : QVec AxilRdRsp 15) (hM : eM.interp = mRsps.qvecMap AxilRdRsp.toQ) :
    (stepSlaveRdHelper qMux15 qMux15
      (qPxbarSlaveFifo.step QType.interp QType.interpFn).interp
      (qPxbarAddr15Rd.step QType.interp QType.interpFn).interp
      (qPxbarSlaveRegRd.step QType.interp QType.interpFn).interp
      eRst eM eSs eSIn eArr eRv).interp =
      let r := stepSlaveRd15Spec eRst.interp mRsps (PxbarSlaveRdState.ofQ eSs.interp)
        (AxilRdReqNP.ofQ eSIn.interp) eArr.interp eRv.interp
      (r.1.toQ, r.2.toQ) := by
  dsimp only [stepSlaveRdHelper, stepSlaveRd15Spec, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug, qseq_stepFn_eq]
  rw [hM]
  generalize hMQ : mRsps.qvecMap AxilRdRsp.toQ = mQ
  have hMap : ∀ sel, mux15Spec sel mQ AxilRdRsp.qtype.default =
      (mux15Spec sel mRsps dfltRdRsp).toQ := fun sel => by
    rw [← hMQ]; exact mux15Spec_qvecMap AxilRdRsp.toQ sel mRsps dfltRdRsp AxilRdRsp.qtype.default
  clear hMQ
  generalize (qPxbarSlaveFifo.step QType.interp QType.interpFn).interp = fFifo
  generalize (qPxbarAddr15Rd.step QType.interp QType.interpFn).interp = fAddr
  generalize (qPxbarSlaveRegRd.step QType.interp QType.interpFn).interp = fSReg
  generalize eRst.interp = rst; generalize eSs.interp = ssQ; generalize eSIn.interp = sInQ
  generalize eArr.interp = arrV; generalize eRv.interp = rvV
  rw [← PxbarSlaveRdState.toQ_ofQ ssQ, ← AxilRdReqNP.toQ_ofQ sInQ]
  generalize PxbarSlaveRdState.ofQ ssQ = ss; generalize AxilRdReqNP.ofQ sInQ = sIn
  simp only [PxbarSlaveRdState.ofQ_toQ, AxilRdReqNP.ofQ_toQ]
  dsimp only [QType.interp, QType.interpStruct, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct,
    PxbarSlaveRdState.qtype, PxbarSlaveFifoState.qtype, PxbarSlaveFifoIn.qtype,
    PxbarAddrRdState.qtype, PxbarAddrIn.qtype, PxbarAddrOut.qtype,
    PxbarSlaveRegRdState.qtype, PxbarSlaveRegRdIn.qtype, PxbarSlaveRegRdOut.qtype,
    AxilAddrNPSliceState.qtype, AxilRSkidSliceState.qtype,
    AxilRdReqNP.qtype, AxilRdRsp.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarSlaveRdState.toQ, PxbarSlaveFifoState.toQ, PxbarSlaveFifoState.ofQ, PxbarSlaveFifoIn.toQ,
    PxbarAddrRdState.toQ, PxbarAddrRdState.ofQ, PxbarAddrIn.toQ, PxbarAddrOut.ofQ,
    PxbarSlaveRegRdState.toQ, PxbarSlaveRegRdState.ofQ, PxbarSlaveRegRdIn.toQ,
    PxbarSlaveRegRdOut.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRSkidSliceState.toQ, AxilRSkidSliceState.ofQ,
    AxilRdReqNP.toQ, AxilRdRsp.toQ, AxilRdRsp.ofQ,
    AxilAddrNP.toQ, AxilAddrNP.ofQ, AxilR.toQ, AxilR.ofQ]
    at fFifo fAddr fSReg mQ arrV rvV hMap ⊢
  have hMB := fun (sel : BitVec 4) (v : QVec (BitVec 1) 15) => qMux15_eq_spec (t := .bool) sel v
  have hMR := fun (sel : BitVec 4) (v : QVec AxilRdRsp.qtype.interp 15) =>
    qMux15_eq_spec (t := AxilRdRsp.qtype) sel v
  dsimp only [qMux15, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.plug,
    QVec.getD, QType.interp, QType.interpStruct, QType.default, QType.defaultStruct,
    AxilRdRsp.qtype, AxilR.qtype] at hMB hMR
  simp only [bv4_toNat_small, bv1_ne_zero_eq_beq1] at hMB hMR ⊢
  simp only [hMB, hMR, hMap]
  rcases ss with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨⟨_, _, _⟩, ⟨_, _, _, _, _, _, _⟩⟩⟩
  rcases sIn with ⟨⟨_, _⟩, _⟩
  rfl

theorem qOssPxbar2x15FullRd_step_eq (st : Pxbar2x15RdState) (inp : Pxbar2x15RdIn) :
    let res := qOssPxbar2x15FullRd.stepFn st.toQ inp.toQ
    (Pxbar2x15RdState.ofQ res.1, Pxbar2x15RdOut.ofQ res.2) = pxbar2x15RdStepCore st inp := by
  simp only [qOssPxbar2x15FullRd, mkSeq, qseq_stepFn_eq, bindQFns_interp, qfns_interp_retFn,
    pxbar2x15RdStepCore, mkMasterRdS2In]
  rcases st with ⟨s0, s1, ms⟩
  rcases inp with ⟨rst, is0, is1, im⟩
  match ms, im with
  | .cons m0 (.cons m1 (.cons m2 (.cons m3 (.cons m4 (.cons m5 (.cons m6 (.cons m7
    (.cons m8 (.cons m9 (.cons m10 (.cons m11 (.cons m12 (.cons m13 (.cons m14 .nil)))))))))))))),
    .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4 (.cons i5 (.cons i6 (.cons i7
    (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12 (.cons i13 (.cons i14 .nil))))))))))))))
    =>
    dsimp only [QEExpr.interp]
    rw [stepSlaveRdHelper15_eq (mRsps := .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4
      (.cons i5 (.cons i6 (.cons i7 (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12
      (.cons i13 (.cons i14 .nil))))))))))))))) (hM := rfl),
        stepSlaveRdHelper15_eq (mRsps := .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4
      (.cons i5 (.cons i6 (.cons i7 (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12
      (.cons i13 (.cons i14 .nil))))))))))))))) (hM := rfl)]
    generalize (qPxbarMasterRdS2.step QType.interp QType.interpFn).interp = fM
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QExpr.bfalse, QExpr.btrue,
      QPath.get, QPath.upd, QPath.plug, QType.interp, QType.interpStruct,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QVec.getD, QVec.ofFn, QVec.qvecMap, QVec.modify, QVec.replicate, Fin.succ,
      callMasterRdS2,
      Pxbar2x15RdState.qtype, Pxbar2x15RdIn.qtype, Pxbar2x15RdOut.qtype,
      PxbarMasterRdS2In.qtype, PxbarMasterRdS2Out.qtype,
      Pxbar2x15RdState.toQ, Pxbar2x15RdState.ofQ, Pxbar2x15RdIn.toQ, Pxbar2x15RdOut.ofQ,
      PxbarMasterRdS2In.toQ, PxbarMasterRdS2Out.ofQ] at fM ⊢
    simp only [bv4_toNat_small, QVec.qvecMap,
      PxbarSlaveRdState.ofQ_toQ, AxilRdReqNP.ofQ_toQ, AxilRdRsp.ofQ_toQ]
    dsimp only [QVec.getD, QVec.modify, QVec.replicate, QVec.ofFn, Fin.succ, QType.structGetAt,
      PxbarSlaveRdState.toQ, PxbarSlaveFifoState.toQ, PxbarAddrRdState.toQ,
      PxbarSlaveRegRdState.toQ, AxilAddrNPSliceState.toQ, AxilRSkidSliceState.toQ]
    rfl

@[expose] def mkMasterWrS2In (rst : BitVec 1) (s0 s1 : PxbarSlaveWrState) (k : BitVec 4)
    (mr : AxilWrRsp) : PxbarMasterWrS2In :=
  let wf0 := s0.sReg.w.m_axil_wvalid_reg &&& (s0.sWCtl.w_select_valid_reg &&&
             BitVec.ofBool (s0.sWCtl.w_drop_reg == 0#1))
  let wf1 := s1.sReg.w.m_axil_wvalid_reg &&& (s1.sWCtl.w_select_valid_reg &&&
             BitVec.ofBool (s1.sWCtl.w_drop_reg == 0#1))
  { rst := rst
  , s0_awaddr := s0.sReg.aw.m_axil_aaddr_reg, s1_awaddr := s1.sReg.aw.m_axil_aaddr_reg
  , s0_wdata := s0.sReg.w.m_axil_wdata_reg, s1_wdata := s1.sReg.w.m_axil_wdata_reg
  , s0_wstrb := s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := s1.sReg.w.m_axil_wstrb_reg
  , int_awval0 := s0.sAddr.m_axil_avalid_reg &&& BitVec.ofBool (s0.sAddr.m_select_reg == k)
  , int_awval1 := s1.sAddr.m_axil_avalid_reg &&& BitVec.ofBool (s1.sAddr.m_select_reg == k)
  , int_wval0 := wf0 &&& BitVec.ofBool (s0.sWCtl.w_select_reg == k)
  , int_wval1 := wf1 &&& BitVec.ofBool (s1.sWCtl.w_select_reg == k)
  , int_brdy0 := s0.sFifo.fifo_rd_valid_reg &&& (s0.sReg.b.m_axil_bready_reg &&&
                 BitVec.ofBool (s0.sFifo.fifo_rd_select_reg == k))
  , int_brdy1 := s1.sFifo.fifo_rd_valid_reg &&& (s1.sReg.b.m_axil_bready_reg &&&
                 BitVec.ofBool (s1.sFifo.fifo_rd_select_reg == k))
  , m_rsp := mr }

@[expose] def stepSlaveWr15Spec (rst : BitVec 1) (mRsps : QVec AxilWrRsp 15)
    (ss : PxbarSlaveWrState) (sIn : AxilWrReqNP)
    (awrV wrV bvV : QVec (BitVec 1) 15) : PxbarSlaveWrState × AxilWrRsp :=
  let aS := ss.sAddr.m_select_reg
  let wS := ss.sWCtl.w_select_reg
  let wD := ss.sWCtl.w_drop_reg
  let wV := ss.sWCtl.w_select_valid_reg
  let bS := ss.sFifo.fifo_rd_select_reg
  let bD := ss.sFifo.fifo_rd_decerr_reg
  let bV := ss.sFifo.fifo_rd_valid_reg
  let br := ss.sReg.b.m_axil_bready_reg
  let mAwRdy := mux15Spec aS awrV 0#1
  let intSWRdy := mux15Spec wS wrV 0#1 ||| wD
  let mBSel := mux15Spec bS mRsps dfltWrRsp
  let bRespM := if bD == 1#1 then 3#2 else mBSel.b.resp
  let bValM  := (if bD == 1#1 then 1#1 else mux15Spec bS bvV 0#1) &&& bV
  let wHs := ss.sReg.w.m_axil_wvalid_reg &&& intSWRdy
  let wcLd := ss.sAddr.m_wc_valid_reg &&& BitVec.ofBool (wV == 0#1)
  let swc' : PxbarWrSlaveWState :=
    if rst == 1#1 then { w_select_reg := 0#4, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }
    else
      { w_select_reg := if wcLd == 1#1 then ss.sAddr.m_select_reg else wS
      , w_drop_reg := if wcLd == 1#1 then ss.sAddr.m_decerr_reg
                      else wD &&& BitVec.ofBool (wHs == 0#1)
      , w_select_valid_reg := if wcLd == 1#1 then 1#1
                              else wV &&& BitVec.ofBool (wHs == 0#1) }
  let saRes := qPxbarAddr15Wr.stepFn ss.sAddr.toQ (PxbarAddrIn.toQ
    { rst := rst
    , s_axil_a := { addr := ss.sReg.aw.m_axil_aaddr_reg, valid := ss.sReg.aw.m_axil_avalid_reg }
    , m_axil_aready := mAwRdy, m_wc_ready := BitVec.ofBool (wV == 0#1)
    , m_rc_ready := BitVec.ofBool (ss.sFifo.fifo_half_full_reg == 0#1) })
  let sfRes := qPxbarSlaveFifo.stepFn ss.sFifo.toQ (PxbarSlaveFifoIn.toQ
    { rst := rst
    , wr_en := ss.sAddr.m_rc_valid_reg &&& BitVec.ofBool (ss.sFifo.fifo_half_full_reg == 0#1)
    , wr_sel := ss.sAddr.m_select_reg, wr_dec := ss.sAddr.m_decerr_reg
    , rd_en := bValM &&& (br &&& bV) })
  let srRes := qPxbarSlaveRegWr.stepFn ss.sReg.toQ (PxbarSlaveRegWrIn.toQ
    { rst := rst, s := sIn
    , m := { awready := (PxbarAddrOut.ofQ saRes.2).s_axil_aready, wready := intSWRdy
           , b := { resp := bRespM, valid := bValM } } })
  ({ sFifo := PxbarSlaveFifoState.ofQ sfRes.1, sAddr := PxbarAddrWrState.ofQ saRes.1
   , sWCtl := swc', sReg := PxbarSlaveRegWrState.ofQ srRes.1 }, (PxbarSlaveRegWrOut.ofQ srRes.2).s)

@[expose] def pxbar2x15WrStepCore (st : Pxbar2x15WrState) (inp : Pxbar2x15WrIn) :
    Pxbar2x15WrState × Pxbar2x15WrOut :=
  let mStep (j : Fin 15) : PxbarMasterWrS2State × PxbarMasterWrS2Out :=
    let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
      (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
        (inp.m.getD dfltWrRsp j.val)).toQ
    (PxbarMasterWrS2State.ofQ r.1, PxbarMasterWrS2Out.ofQ r.2)
  let awr0 := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_awrdy0
  let awr1 := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_awrdy1
  let wr0  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_wrdy0
  let wr1  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_wrdy1
  let bv0  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_bval0
  let bv1  := QVec.ofFn fun j : Fin 15 => (mStep j).2.int_bval1
  let (s0', s0O) := stepSlaveWr15Spec inp.rst inp.m st.s0 inp.s0 awr0 wr0 bv0
  let (s1', s1O) := stepSlaveWr15Spec inp.rst inp.m st.s1 inp.s1 awr1 wr1 bv1
  ({ s0 := s0', s1 := s1', m := QVec.ofFn fun j => (mStep j).1 }
  ,{ s0 := s0O, s1 := s1O, m := QVec.ofFn fun j => (mStep j).2.m_req })

private theorem stepSlaveWrHelper15_eq
    (eRst : QExpr QType.interp QType.interpFn .bool)
    (eM : QExpr QType.interp QType.interpFn (.array AxilWrRsp.qtype 15))
    (eSs : QExpr QType.interp QType.interpFn PxbarSlaveWrState.qtype)
    (eSIn : QExpr QType.interp QType.interpFn AxilWrReqNP.qtype)
    (eAwr eWr eBv : QExpr QType.interp QType.interpFn (.array .bool 15))
    (mRsps : QVec AxilWrRsp 15) (hM : eM.interp = mRsps.qvecMap AxilWrRsp.toQ) :
    (stepSlaveWrHelper qMux15 qMux15
      (qPxbarSlaveFifo.step QType.interp QType.interpFn).interp
      (qPxbarAddr15Wr.step QType.interp QType.interpFn).interp
      (qPxbarSlaveRegWr.step QType.interp QType.interpFn).interp
      eRst eM eSs eSIn eAwr eWr eBv).interp =
      let r := stepSlaveWr15Spec eRst.interp mRsps (PxbarSlaveWrState.ofQ eSs.interp)
        (AxilWrReqNP.ofQ eSIn.interp) eAwr.interp eWr.interp eBv.interp
      (r.1.toQ, r.2.toQ) := by
  dsimp only [stepSlaveWrHelper, stepSlaveWr15Spec, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug, qseq_stepFn_eq]
  rw [hM]
  generalize hMQ : mRsps.qvecMap AxilWrRsp.toQ = mQ
  have hMap : ∀ sel, mux15Spec sel mQ AxilWrRsp.qtype.default =
      (mux15Spec sel mRsps dfltWrRsp).toQ := fun sel => by
    rw [← hMQ]; exact mux15Spec_qvecMap AxilWrRsp.toQ sel mRsps dfltWrRsp AxilWrRsp.qtype.default
  clear hMQ
  generalize (qPxbarSlaveFifo.step QType.interp QType.interpFn).interp = fFifo
  generalize (qPxbarAddr15Wr.step QType.interp QType.interpFn).interp = fAddr
  generalize (qPxbarSlaveRegWr.step QType.interp QType.interpFn).interp = fSReg
  generalize eRst.interp = rst; generalize eSs.interp = ssQ; generalize eSIn.interp = sInQ
  generalize eAwr.interp = awrV; generalize eWr.interp = wrV; generalize eBv.interp = bvV
  rw [← PxbarSlaveWrState.toQ_ofQ ssQ, ← AxilWrReqNP.toQ_ofQ sInQ]
  generalize PxbarSlaveWrState.ofQ ssQ = ss; generalize AxilWrReqNP.ofQ sInQ = sIn
  simp only [PxbarSlaveWrState.ofQ_toQ, AxilWrReqNP.ofQ_toQ]
  dsimp only [QType.interp, QType.interpStruct, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct,
    PxbarSlaveWrState.qtype, PxbarSlaveFifoState.qtype, PxbarSlaveFifoIn.qtype,
    PxbarAddrWrState.qtype, PxbarAddrIn.qtype, PxbarAddrOut.qtype, PxbarWrSlaveWState.qtype,
    PxbarSlaveRegWrState.qtype, PxbarSlaveRegWrIn.qtype, PxbarSlaveRegWrOut.qtype,
    AxilAddrNPSliceState.qtype, AxilWSkidSliceState.qtype, AxilBSimpleSliceState.qtype,
    AxilWrReqNP.qtype, AxilWrRsp.qtype, AxilAddrNP.qtype, AxilW.qtype, AxilB.qtype,
    PxbarSlaveWrState.toQ, PxbarSlaveFifoState.toQ, PxbarSlaveFifoState.ofQ, PxbarSlaveFifoIn.toQ,
    PxbarAddrWrState.toQ, PxbarAddrWrState.ofQ, PxbarAddrIn.toQ, PxbarAddrOut.ofQ,
    PxbarWrSlaveWState.toQ, PxbarWrSlaveWState.ofQ,
    PxbarSlaveRegWrState.toQ, PxbarSlaveRegWrState.ofQ, PxbarSlaveRegWrIn.toQ,
    PxbarSlaveRegWrOut.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilWSkidSliceState.toQ, AxilWSkidSliceState.ofQ,
    AxilBSimpleSliceState.toQ, AxilBSimpleSliceState.ofQ,
    AxilWrReqNP.toQ, AxilWrRsp.toQ, AxilWrRsp.ofQ,
    AxilAddrNP.toQ, AxilAddrNP.ofQ, AxilW.toQ, AxilW.ofQ, AxilB.toQ, AxilB.ofQ]
    at fFifo fAddr fSReg mQ awrV wrV bvV hMap ⊢
  have hMB := fun (sel : BitVec 4) (v : QVec (BitVec 1) 15) => qMux15_eq_spec (t := .bool) sel v
  have hMW := fun (sel : BitVec 4) (v : QVec AxilWrRsp.qtype.interp 15) =>
    qMux15_eq_spec (t := AxilWrRsp.qtype) sel v
  dsimp only [qMux15, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.plug,
    QVec.getD, QType.interp, QType.interpStruct, QType.default, QType.defaultStruct,
    AxilWrRsp.qtype, AxilB.qtype] at hMB hMW
  simp only [bv4_toNat_small, bv1_ne_zero_eq_beq1] at hMB hMW ⊢
  simp only [hMB, hMW, hMap]
  rcases ss with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _⟩,
    ⟨⟨_, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _⟩⟩⟩
  rcases sIn with ⟨⟨_, _⟩, ⟨_, _, _⟩, _⟩
  rcases bv1_cases rst with rfl | rfl <;>
    (simp only [show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false]; rfl)

theorem qOssPxbar2x15FullWr_step_eq (st : Pxbar2x15WrState) (inp : Pxbar2x15WrIn) :
    let res := qOssPxbar2x15FullWr.stepFn st.toQ inp.toQ
    (Pxbar2x15WrState.ofQ res.1, Pxbar2x15WrOut.ofQ res.2) = pxbar2x15WrStepCore st inp := by
  simp only [qOssPxbar2x15FullWr, mkSeq, qseq_stepFn_eq, bindQFns_interp, qfns_interp_retFn,
    pxbar2x15WrStepCore, mkMasterWrS2In]
  rcases st with ⟨s0, s1, ms⟩
  rcases inp with ⟨rst, is0, is1, im⟩
  match ms, im with
  | .cons m0 (.cons m1 (.cons m2 (.cons m3 (.cons m4 (.cons m5 (.cons m6 (.cons m7
    (.cons m8 (.cons m9 (.cons m10 (.cons m11 (.cons m12 (.cons m13 (.cons m14 .nil)))))))))))))),
    .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4 (.cons i5 (.cons i6 (.cons i7
    (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12 (.cons i13 (.cons i14 .nil))))))))))))))
    =>
    dsimp only [QEExpr.interp]
    rw [stepSlaveWrHelper15_eq (mRsps := .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4
      (.cons i5 (.cons i6 (.cons i7 (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12
      (.cons i13 (.cons i14 .nil))))))))))))))) (hM := rfl),
        stepSlaveWrHelper15_eq (mRsps := .cons i0 (.cons i1 (.cons i2 (.cons i3 (.cons i4
      (.cons i5 (.cons i6 (.cons i7 (.cons i8 (.cons i9 (.cons i10 (.cons i11 (.cons i12
      (.cons i13 (.cons i14 .nil))))))))))))))) (hM := rfl)]
    generalize (qPxbarMasterWrS2.step QType.interp QType.interpFn).interp = fM
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QExpr.bfalse, QExpr.btrue,
      QPath.get, QPath.upd, QPath.plug, QType.interp, QType.interpStruct,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QVec.getD, QVec.ofFn, QVec.qvecMap, QVec.modify, QVec.replicate, Fin.succ,
      callMasterWrS2,
      Pxbar2x15WrState.qtype, Pxbar2x15WrIn.qtype, Pxbar2x15WrOut.qtype,
      PxbarMasterWrS2In.qtype, PxbarMasterWrS2Out.qtype,
      Pxbar2x15WrState.toQ, Pxbar2x15WrState.ofQ, Pxbar2x15WrIn.toQ, Pxbar2x15WrOut.ofQ,
      PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ] at fM ⊢
    simp only [bv4_toNat_small, QVec.qvecMap,
      PxbarSlaveWrState.ofQ_toQ, AxilWrReqNP.ofQ_toQ, AxilWrRsp.ofQ_toQ]
    dsimp only [QVec.getD, QVec.modify, QVec.replicate, QVec.ofFn, Fin.succ, QType.structGetAt,
      PxbarSlaveWrState.toQ, PxbarSlaveFifoState.toQ, PxbarAddrWrState.toQ,
      PxbarWrSlaveWState.toQ, PxbarSlaveRegWrState.toQ,
      AxilAddrNPSliceState.toQ, AxilWSkidSliceState.toQ, AxilBSimpleSliceState.toQ]
    rfl

/-! ### Exact Leaf Transition Lemmas -/

theorem leaf_sFifo_step (s : PxbarSlaveFifoState) (i : PxbarSlaveFifoIn)
    (hRst : i.rst = 0#1) :
    let wrIdx := (s.fifo_wr_ptr_reg.extractLsb' 0 5).toNat
    let rdIdx := (s.fifo_rd_ptr_reg.extractLsb' 0 5).toNat
    let notE := s.fifo_rd_ptr_reg != s.fifo_wr_ptr_reg
    let doPop := notE && (s.fifo_rd_valid_reg == 0#1 || i.rd_en == 1#1)
    let diff := s.fifo_wr_ptr_reg - s.fifo_rd_ptr_reg
    PxbarSlaveFifoState.ofQ (qPxbarSlaveFifo.stepFn s.toQ i.toQ).1 =
      { fifo_wr_ptr_reg := if i.wr_en == 1#1 then s.fifo_wr_ptr_reg + 1#6 else s.fifo_wr_ptr_reg
      , fifo_rd_ptr_reg := if doPop then s.fifo_rd_ptr_reg + 1#6 else s.fifo_rd_ptr_reg
      , fifo_select := if i.wr_en == 1#1 then s.fifo_select.set wrIdx i.wr_sel else s.fifo_select
      , fifo_decerr := if i.wr_en == 1#1 then s.fifo_decerr.set wrIdx i.wr_dec else s.fifo_decerr
      , fifo_rd_select_reg := if doPop then s.fifo_select.getD 0#4 rdIdx else s.fifo_rd_select_reg
      , fifo_rd_decerr_reg := if doPop then s.fifo_decerr.getD 0#1 rdIdx else s.fifo_rd_decerr_reg
      , fifo_rd_valid_reg := if doPop then 1#1
                             else s.fifo_rd_valid_reg &&& BitVec.ofBool (i.rd_en == 0#1)
      , fifo_half_full_reg := diff.extractLsb' 5 1 ||| diff.extractLsb' 4 1 } := by
  rcases s with ⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩
  rcases i with ⟨rst, we, ws, wd, re⟩
  simp only at hRst; subst hRst
  dsimp only [qPxbarSlaveFifo, mkSeq, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarSlaveFifoState.qtype, PxbarSlaveFifoIn.qtype,
    PxbarSlaveFifoState.toQ, PxbarSlaveFifoState.ofQ, PxbarSlaveFifoIn.toQ]
  have hSet : ∀ {α : Type} {n : Nat} (v : QVec α n) (k : Nat) (x : α),
      v.modify k (fun _ => x) = v.set k x := fun _ _ _ => rfl
  simp only [hSet, quartz_simp, bv1_zero_eq_one_f, ite_false]
  rcases bv1_cases we with rfl | rfl <;> rcases bv1_cases rdv with rfl | rfl <;>
    rcases bv1_cases re with rfl | rfl <;>
    (cases hne : (rp == wp) <;> simp [bne, hne, quartz_simp]; try rfl)

theorem leaf_sRegRd_step (s : PxbarSlaveRegRdState) (i : PxbarSlaveRegRdIn)
    (hRst : i.rst = 0#1) :
    let res := qPxbarSlaveRegRd.stepFn s.toQ i.toQ
    let mv := if s.ar.s_axil_aready_reg == 1#1 then i.s.ar.valid
              else if i.m.arready == 1#1 then 0#1 else s.ar.m_axil_avalid_reg
    let ar' : AxilAddrNPSliceState :=
      { s_axil_aready_reg := BitVec.ofBool (mv == 0#1)
      , m_axil_aaddr_reg := if s.ar.s_axil_aready_reg == 1#1 then i.s.ar.addr
                            else s.ar.m_axil_aaddr_reg
      , m_axil_avalid_reg := mv }
    let (r', mRRdy, sR) := rSkidSliceCleanSpec 0#1 i.m.r i.s.rready s.r
    PxbarSlaveRegRdState.ofQ res.1 = { ar := ar', r := r' } ∧
    PxbarSlaveRegRdOut.ofQ res.2 =
      { s := { arready := s.ar.s_axil_aready_reg, r := sR }
      , m := { ar := { addr := s.ar.m_axil_aaddr_reg, valid := s.ar.m_axil_avalid_reg }
             , rready := mRRdy } } := by
  rcases s with ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩
  rcases i with ⟨rst, ⟨⟨sA, sV⟩, sRr⟩, ⟨mAr, ⟨mRd, mRr, mRv⟩⟩⟩
  simp only at hRst; subst hRst
  dsimp only [qPxbarSlaveRegRd, mkSeq, stepAddrNPSlice, stepRSkidSliceClean, rSkidSliceCleanSpec,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QExpr.bfalse, QExpr.btrue,
    QPath.get, QPath.upd, QPath.plug, QType.interp, QType.interpStruct,
    QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp, PxbarSlaveRegRdState.qtype,
    PxbarSlaveRegRdIn.qtype, PxbarSlaveRegRdOut.qtype, AxilAddrNPSliceState.qtype,
    AxilRSkidSliceState.qtype, AxilRdReqNP.qtype, AxilRdRsp.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarSlaveRegRdState.toQ, PxbarSlaveRegRdState.ofQ, PxbarSlaveRegRdIn.toQ,
    PxbarSlaveRegRdOut.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRSkidSliceState.toQ, AxilRSkidSliceState.ofQ, AxilRdReqNP.toQ, AxilRdReqNP.ofQ,
    AxilRdRsp.toQ, AxilRdRsp.ofQ, AxilAddrNP.toQ, AxilAddrNP.ofQ, AxilR.toQ, AxilR.ofQ]
  constructor
  · congr 1
    · rcases bv1_cases arR with rfl | rfl <;> rcases bv1_cases sV with rfl | rfl <;>
        rcases bv1_cases mAr with rfl | rfl <;> rcases bv1_cases arV with rfl | rfl <;>
        (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; try rfl)
    · rcases bv1_cases rMr with rfl | rfl <;> rcases bv1_cases rV with rfl | rfl <;>
        rcases bv1_cases rTv with rfl | rfl <;> rcases bv1_cases sRr with rfl | rfl <;>
        rcases bv1_cases mRv with rfl | rfl <;>
        (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; try rfl)
  · rfl

theorem leaf_sRegWr_step (s : PxbarSlaveRegWrState) (i : PxbarSlaveRegWrIn)
    (hRst : i.rst = 0#1) :
    let res := qPxbarSlaveRegWr.stepFn s.toQ i.toQ
    let mv := if s.aw.s_axil_aready_reg == 1#1 then i.s.aw.valid
              else if i.m.awready == 1#1 then 0#1 else s.aw.m_axil_avalid_reg
    let aw' : AxilAddrNPSliceState :=
      { s_axil_aready_reg := BitVec.ofBool (mv == 0#1)
      , m_axil_aaddr_reg := if s.aw.s_axil_aready_reg == 1#1 then i.s.aw.addr
                            else s.aw.m_axil_aaddr_reg
      , m_axil_avalid_reg := mv }
    let (w', sWRdy, mW) := wSkidSliceSpec 0#1 i.s.w i.m.wready s.w
    let (b', mBRdy, sB) := bSimpleSliceSpec 0#1 i.m.b i.s.bready s.b
    PxbarSlaveRegWrState.ofQ res.1 = { aw := aw', w := w', b := b' } ∧
    PxbarSlaveRegWrOut.ofQ res.2 =
      { s := { awready := s.aw.s_axil_aready_reg, wready := sWRdy, b := sB }
      , m := { aw := { addr := s.aw.m_axil_aaddr_reg, valid := s.aw.m_axil_avalid_reg }
             , w := mW, bready := mBRdy } } := by
  rcases s with ⟨⟨awR, awA, awV⟩, ⟨wSr, wD, wS, wV, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩
  rcases i with ⟨rst, ⟨⟨sA, sV⟩, ⟨sWd, sWs, sWv⟩, sBr⟩, ⟨mAw, mWr, ⟨mBr, mBv⟩⟩⟩
  simp only at hRst; subst hRst
  dsimp only [qPxbarSlaveRegWr, mkSeq, stepAddrNPSlice, stepWSkidSlice, stepBSimpleSlice,
    wSkidSliceSpec, bSimpleSliceSpec, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug, QType.interp, QType.interpStruct,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarSlaveRegWrState.qtype, PxbarSlaveRegWrIn.qtype,
    PxbarSlaveRegWrOut.qtype, AxilAddrNPSliceState.qtype, AxilWSkidSliceState.qtype,
    AxilBSimpleSliceState.qtype, AxilWrReqNP.qtype, AxilWrRsp.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarSlaveRegWrState.toQ, PxbarSlaveRegWrState.ofQ,
    PxbarSlaveRegWrIn.toQ, PxbarSlaveRegWrOut.ofQ, AxilAddrNPSliceState.toQ,
    AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ, AxilWSkidSliceState.ofQ,
    AxilBSimpleSliceState.toQ, AxilBSimpleSliceState.ofQ, AxilWrReqNP.toQ, AxilWrReqNP.ofQ,
    AxilWrRsp.toQ, AxilWrRsp.ofQ, AxilAddrNP.toQ, AxilAddrNP.ofQ,
    AxilW.toQ, AxilW.ofQ, AxilB.toQ, AxilB.ofQ]
  constructor
  · congr 1
    · rcases bv1_cases awR with rfl | rfl <;> rcases bv1_cases sV with rfl | rfl <;>
        rcases bv1_cases mAw with rfl | rfl <;> rcases bv1_cases awV with rfl | rfl <;>
        (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; try rfl)
    · rcases bv1_cases wSr with rfl | rfl <;> rcases bv1_cases wV with rfl | rfl <;>
        rcases bv1_cases wTv with rfl | rfl <;> rcases bv1_cases mWr with rfl | rfl <;>
        rcases bv1_cases sWv with rfl | rfl <;>
        (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; try rfl)
    · rcases bv1_cases bMr with rfl | rfl <;> rcases bv1_cases mBv with rfl | rfl <;>
        rcases bv1_cases sBr with rfl | rfl <;> rcases bv1_cases bV with rfl | rfl <;>
        (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; try rfl)
  · rfl

theorem leaf_addr15Rd_step (s : PxbarAddrRdState) (i : PxbarAddrIn)
    (hRst : i.rst = 0#1) (hit : BitVec 1) (idx : BitVec 4)
    (hDec : (qDecodeAddr15 (.const i.s_axil_a.addr)).interp = (hit, idx)) :
    let res := qPxbarAddr15Rd.stepFn s.toQ i.toQ
    let avalHold := s.m_axil_avalid_reg &&& BitVec.ofBool (i.m_axil_aready == 0#1)
    let rcHold   := s.m_rc_valid_reg &&& BitVec.ofBool (i.m_rc_ready == 0#1)
    let idleTrig := BitVec.ofBool (s.state_reg == 0#1) &&& i.s_axil_a.valid &&&
                    BitVec.ofBool (s.s_axil_aready_reg == 0#1)
    let decDone  := BitVec.ofBool (avalHold == 0#1) &&& BitVec.ofBool (rcHold == 0#1)
    PxbarAddrRdState.ofQ res.1 =
      { state_reg := if s.state_reg == 1#1 then BitVec.ofBool (decDone == 0#1) else idleTrig
      , s_axil_aready_reg := s.state_reg &&& decDone
      , m_select_reg := if idleTrig == 1#1 then (if hit == 1#1 then idx else s.m_select_reg)
                        else s.m_select_reg
      , m_axil_avalid_reg := if idleTrig == 1#1 then hit else avalHold
      , m_decerr_reg := if idleTrig == 1#1 then BitVec.ofBool (hit == 0#1) else s.m_decerr_reg
      , m_rc_valid_reg := if idleTrig == 1#1 then 1#1 else rcHold } ∧
    (PxbarAddrOut.ofQ res.2).s_axil_aready = s.s_axil_aready_reg := by
  rcases s with ⟨sr, ar, ms, mav, dec, rcv⟩
  rcases i with ⟨rst, ⟨addr, aval⟩, mAr, mWc, mRc⟩
  simp only at hRst hDec; subst hRst
  have hStep : qPxbarAddr15Rd.stepFn
      (PxbarAddrRdState.toQ ⟨sr, ar, ms, mav, dec, rcv⟩)
      (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩) =
      (stepPxbarAddrRdCore (.const hit) (.const idx)
        (.const (PxbarAddrRdState.toQ ⟨sr, ar, ms, mav, dec, rcv⟩))
        (.const (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩))).interp := by
    dsimp only [qPxbarAddr15Rd, mkSeq, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp]
    change (let x := (qDecodeAddr15 (.const addr)).interp;
      (stepPxbarAddrRdCore (.const x.1) (.const x.2)
        (.const (PxbarAddrRdState.toQ ⟨sr, ar, ms, mav, dec, rcv⟩))
        (.const (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩))).interp) = _
    rw [hDec]
  dsimp only
  rw [hStep]
  dsimp only [stepPxbarAddrRdCore, QEExpr.interp, QExpr.interp, QExpr.bfalse, QExpr.btrue,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QUnop.interp, QBinop.interp, PxbarAddrRdState.qtype, PxbarAddrIn.qtype,
    PxbarAddrOut.qtype, AxilAddrNP.qtype, PxbarAddrRdState.toQ, PxbarAddrRdState.ofQ,
    PxbarAddrIn.toQ, PxbarAddrOut.ofQ, AxilAddrNP.toQ, QType.interp, QType.interpStruct]
  rcases bv1_cases sr with rfl | rfl
  · rcases bv1_cases ar with rfl | rfl <;> rcases bv1_cases aval with rfl | rfl <;>
      rcases bv1_cases hit with rfl | rfl <;>
      simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, and_self]
  · rcases bv1_cases mav with rfl | rfl <;> rcases bv1_cases rcv with rfl | rfl <;>
      rcases bv1_cases mAr with rfl | rfl <;> rcases bv1_cases mRc with rfl | rfl <;>
      simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, and_self]

theorem leaf_addr15Wr_step (s : PxbarAddrWrState) (i : PxbarAddrIn)
    (hRst : i.rst = 0#1) (hit : BitVec 1) (idx : BitVec 4)
    (hDec : (qDecodeAddr15 (.const i.s_axil_a.addr)).interp = (hit, idx)) :
    let res := qPxbarAddr15Wr.stepFn s.toQ i.toQ
    let avalHold := s.m_axil_avalid_reg &&& BitVec.ofBool (i.m_axil_aready == 0#1)
    let wcHold   := s.m_wc_valid_reg &&& BitVec.ofBool (i.m_wc_ready == 0#1)
    let rcHold   := s.m_rc_valid_reg &&& BitVec.ofBool (i.m_rc_ready == 0#1)
    let idleTrig := BitVec.ofBool (s.state_reg == 0#1) &&& i.s_axil_a.valid &&&
                    BitVec.ofBool (s.s_axil_aready_reg == 0#1)
    let decDone  := BitVec.ofBool (avalHold == 0#1) &&& BitVec.ofBool (wcHold == 0#1) &&&
                    BitVec.ofBool (rcHold == 0#1)
    PxbarAddrWrState.ofQ res.1 =
      { state_reg := if s.state_reg == 1#1 then BitVec.ofBool (decDone == 0#1) else idleTrig
      , s_axil_aready_reg := s.state_reg &&& decDone
      , m_select_reg := if idleTrig == 1#1 then (if hit == 1#1 then idx else s.m_select_reg)
                        else s.m_select_reg
      , m_axil_avalid_reg := if idleTrig == 1#1 then hit else avalHold
      , m_decerr_reg := if idleTrig == 1#1 then BitVec.ofBool (hit == 0#1) else s.m_decerr_reg
      , m_wc_valid_reg := if idleTrig == 1#1 then 1#1 else wcHold
      , m_rc_valid_reg := if idleTrig == 1#1 then 1#1 else rcHold } ∧
    (PxbarAddrOut.ofQ res.2).s_axil_aready = s.s_axil_aready_reg := by
  rcases s with ⟨sr, ar, ms, mav, dec, wcv, rcv⟩
  rcases i with ⟨rst, ⟨addr, aval⟩, mAr, mWc, mRc⟩
  simp only at hRst hDec; subst hRst
  have hStep : qPxbarAddr15Wr.stepFn
      (PxbarAddrWrState.toQ ⟨sr, ar, ms, mav, dec, wcv, rcv⟩)
      (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩) =
      (stepPxbarAddrWrCore (.const hit) (.const idx)
        (.const (PxbarAddrWrState.toQ ⟨sr, ar, ms, mav, dec, wcv, rcv⟩))
        (.const (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩))).interp := by
    dsimp only [qPxbarAddr15Wr, mkSeq, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp]
    change (let x := (qDecodeAddr15 (.const addr)).interp;
      (stepPxbarAddrWrCore (.const x.1) (.const x.2)
        (.const (PxbarAddrWrState.toQ ⟨sr, ar, ms, mav, dec, wcv, rcv⟩))
        (.const (PxbarAddrIn.toQ ⟨0#1, ⟨addr, aval⟩, mAr, mWc, mRc⟩))).interp) = _
    rw [hDec]
  dsimp only
  rw [hStep]
  dsimp only [stepPxbarAddrWrCore, QEExpr.interp, QExpr.interp, QExpr.bfalse, QExpr.btrue,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QUnop.interp, QBinop.interp, PxbarAddrWrState.qtype, PxbarAddrIn.qtype,
    PxbarAddrOut.qtype, AxilAddrNP.qtype, PxbarAddrWrState.toQ, PxbarAddrWrState.ofQ,
    PxbarAddrIn.toQ, PxbarAddrOut.ofQ, AxilAddrNP.toQ, QType.interp, QType.interpStruct]
  rcases bv1_cases sr with rfl | rfl
  · rcases bv1_cases ar with rfl | rfl <;> rcases bv1_cases aval with rfl | rfl <;>
      rcases bv1_cases hit with rfl | rfl <;>
      simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, and_self]
  · rcases bv1_cases mav with rfl | rfl <;> rcases bv1_cases wcv with rfl | rfl <;>
      rcases bv1_cases rcv with rfl | rfl <;> rcases bv1_cases mAr with rfl | rfl <;>
      rcases bv1_cases mWc with rfl | rfl <;> rcases bv1_cases mRc with rfl | rfl <;>
      simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, and_self]

theorem leaf_mRdS2_idle (a0 s0A s1A : BitVec 32) (mr : AxilRdRsp) :
    let res := qPxbarMasterRdS2.stepFn (masterRdS2Idle a0).toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := s0A, s1_araddr := s1A
      , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := mr })
    PxbarMasterRdS2State.ofQ res.1 = masterRdS2Idle s0A ∧
    PxbarMasterRdS2Out.ofQ res.2 =
      { int_arrdy0 := 0#1, int_arrdy1 := 0#1, int_rval0 := mr.r.valid, int_rval1 := 0#1
      , m_req := { ar := { addr := a0, valid := 0#1 }, rready := 0#1 } } := by
  rcases mr with ⟨mAr, ⟨mRd, mRr, mRv⟩⟩
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice, masterRdS2Idle,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2State.ofQ, PxbarMasterRdS2In.toQ,
    PxbarMasterRdS2Out.ofQ, PxbarMasterFifoS2State.toQ, PxbarMasterFifoS2State.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  rcases bv1_cases mRv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mRdS2_grant (a0 addr s1A : BitVec 32) (mr : AxilRdRsp) :
    let res := qPxbarMasterRdS2.stepFn (masterRdS2Idle a0).toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := addr, s1_araddr := s1A
      , int_arval0 := 1#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := mr })
    PxbarMasterRdS2State.ofQ res.1 =
      { masterRdS2Idle addr with
        arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } } ∧
    PxbarMasterRdS2Out.ofQ res.2 =
      { int_arrdy0 := 0#1, int_arrdy1 := 0#1, int_rval0 := mr.r.valid, int_rval1 := 0#1
      , m_req := { ar := { addr := a0, valid := 0#1 }, rready := 0#1 } } := by
  rcases mr with ⟨mAr, ⟨mRd, mRr, mRv⟩⟩
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice, masterRdS2Idle,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2State.ofQ, PxbarMasterRdS2In.toQ,
    PxbarMasterRdS2Out.ofQ, PxbarMasterFifoS2State.toQ, PxbarMasterFifoS2State.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  rcases bv1_cases mRv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mRdS2_launch (addr s1A : BitVec 32) (mr : AxilRdRsp) :
    let st := { masterRdS2Idle addr with
      arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } }
    let res := qPxbarMasterRdS2.stepFn st.toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := addr, s1_araddr := s1A
      , int_arval0 := 1#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := mr })
    PxbarMasterRdS2State.ofQ res.1 =
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr, m_axil_avalid_reg := 1#1 } } ∧
    PxbarMasterRdS2Out.ofQ res.2 =
      { int_arrdy0 := 1#1, int_arrdy1 := 0#1, int_rval0 := mr.r.valid, int_rval1 := 0#1
      , m_req := { ar := { addr := addr, valid := 0#1 }, rready := 0#1 } } := by
  rcases mr with ⟨mAr, ⟨mRd, mRr, mRv⟩⟩
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice, masterRdS2Idle,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2State.ofQ, PxbarMasterRdS2In.toQ,
    PxbarMasterRdS2Out.ofQ, PxbarMasterFifoS2State.toQ, PxbarMasterFifoS2State.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  rcases bv1_cases mRv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mRdS2_emit_ar (addr s0A s1A : BitVec 32) (mRd : BitVec 32) (mRr : BitVec 2) :
    let st : PxbarMasterRdS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr, m_axil_avalid_reg := 1#1 } }
    let res := qPxbarMasterRdS2.stepFn st.toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := s0A, s1_araddr := s1A
      , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 1#1, int_rrdy1 := 0#1
      , m_rsp := { arready := 1#1, r := { data := mRd, resp := mRr, valid := 0#1 } } })
    PxbarMasterRdS2State.ofQ res.1 =
      { st with reg := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr
                       , m_axil_avalid_reg := 0#1 } } ∧
    PxbarMasterRdS2Out.ofQ res.2 =
      { int_arrdy0 := 0#1, int_arrdy1 := 0#1, int_rval0 := 0#1, int_rval1 := 0#1
      , m_req := { ar := { addr := addr, valid := 1#1 }, rready := 1#1 } } := by
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2State.ofQ, PxbarMasterRdS2In.toQ,
    PxbarMasterRdS2Out.ofQ, PxbarMasterFifoS2State.toQ, PxbarMasterFifoS2State.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]
  exact ⟨rfl, rfl⟩

theorem leaf_mRdS2_wait_or_ret (ma s0A s1A : BitVec 32) (mr : AxilRdRsp) :
    let st : PxbarMasterRdS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := ma, m_axil_avalid_reg := 0#1 } }
    let res := qPxbarMasterRdS2.stepFn st.toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := s0A, s1_araddr := s1A
      , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 1#1, int_rrdy1 := 0#1, m_rsp := mr })
    PxbarMasterRdS2State.ofQ res.1 =
      { fifo := { masterFifoS2Zero with
                  fifo_wr_ptr_reg := 1#6,
                  fifo_rd_ptr_reg := if mr.r.valid == 1#1 then 1#6 else 0#6 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := s0A, m_axil_avalid_reg := 0#1 } } ∧
    PxbarMasterRdS2Out.ofQ res.2 =
      { int_arrdy0 := 0#1, int_arrdy1 := 0#1, int_rval0 := mr.r.valid, int_rval1 := 0#1
      , m_req := { ar := { addr := ma, valid := 0#1 }, rready := 1#1 } } := by
  rcases mr with ⟨mAr, ⟨mRd, mRr, mRv⟩⟩
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2State.ofQ, PxbarMasterRdS2In.toQ,
    PxbarMasterRdS2Out.ofQ, PxbarMasterFifoS2State.toQ, PxbarMasterFifoS2State.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  rcases bv1_cases mRv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mWrS2_idle (a0 d0 s0A s1A s0D s1D : BitVec 32) (st0 s0S s1S : BitVec 4)
    (mr : AxilWrRsp) :
    let res := qPxbarMasterWrS2.stepFn (masterWrS2Idle a0 d0 st0).toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := s0A, s1_awaddr := s1A, s0_wdata := s0D, s1_wdata := s1D
      , s0_wstrb := s0S, s1_wstrb := s1S, int_awval0 := 0#1, int_awval1 := 0#1
      , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := mr })
    PxbarMasterWrS2State.ofQ res.1 = masterWrS2Idle s0A s0D s0S ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
      , int_bval0 := mr.b.valid, int_bval1 := 0#1
      , m_req := { aw := { addr := a0, valid := 0#1 }
                 , w := { data := d0, strb := st0, valid := 0#1 }, bready := 0#1 } } := by
  rcases mr with ⟨mAw, mWr, ⟨mBr, mBv⟩⟩
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterWrS2Idle, masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  rcases bv1_cases mWr with rfl | rfl <;> rcases bv1_cases mBv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mWrS2_grant (a0 d0 addr wdata s1A s1D : BitVec 32)
    (st0 wstrb s1S : BitVec 4) (mr : AxilWrRsp) :
    let res := qPxbarMasterWrS2.stepFn (masterWrS2Idle a0 d0 st0).toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := addr, s1_awaddr := s1A, s0_wdata := wdata, s1_wdata := s1D
      , s0_wstrb := wstrb, s1_wstrb := s1S, int_awval0 := 1#1, int_awval1 := 0#1
      , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := mr })
    PxbarMasterWrS2State.ofQ res.1 =
      { masterWrS2Idle addr wdata wstrb with
        arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } } ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
      , int_bval0 := mr.b.valid, int_bval1 := 0#1
      , m_req := { aw := { addr := a0, valid := 0#1 }
                 , w := { data := d0, strb := st0, valid := 0#1 }, bready := 0#1 } } := by
  rcases mr with ⟨mAw, mWr, ⟨mBr, mBv⟩⟩
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterWrS2Idle, masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  rcases bv1_cases mWr with rfl | rfl <;> rcases bv1_cases mBv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mWrS2_launch_aw (addr wdata s1A s1D : BitVec 32) (wstrb s1S : BitVec 4)
    (mr : AxilWrRsp) :
    let st := { masterWrS2Idle addr wdata wstrb with
      arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } }
    let res := qPxbarMasterWrS2.stepFn st.toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := addr, s1_awaddr := s1A, s0_wdata := wdata, s1_wdata := s1D
      , s0_wstrb := wstrb, s1_wstrb := s1S, int_awval0 := 1#1, int_awval1 := 0#1
      , int_wval0 := 1#1, int_wval1 := 0#1, int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := mr })
    PxbarMasterWrS2State.ofQ res.1 =
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 1#1, w_select_new_reg := 0#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr
                        , m_axil_avalid_reg := 1#1 }
                , w := (masterWrS2Idle addr wdata wstrb).reg.w } } ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 1#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
      , int_bval0 := mr.b.valid, int_bval1 := 0#1
      , m_req := { aw := { addr := addr, valid := 0#1 }
                 , w := { data := wdata, strb := wstrb, valid := 0#1 }, bready := 0#1 } } := by
  rcases mr with ⟨mAw, mWr, ⟨mBr, mBv⟩⟩
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterWrS2Idle, masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  rcases bv1_cases mWr with rfl | rfl <;> rcases bv1_cases mBv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mWrS2_emit_aw_latch_w (addr wdata s0A s1A s1D : BitVec 32)
    (wstrb s1S : BitVec 4) (mWr : BitVec 1) (mBr : BitVec 2) :
    let st : PxbarMasterWrS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 1#1, w_select_new_reg := 0#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := addr
                        , m_axil_avalid_reg := 1#1 }
                , w := (masterWrS2Idle addr wdata wstrb).reg.w } }
    let res := qPxbarMasterWrS2.stepFn st.toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := s0A, s1_awaddr := s1A, s0_wdata := wdata, s1_wdata := s1D
      , s0_wstrb := wstrb, s1_wstrb := s1S, int_awval0 := 0#1, int_awval1 := 0#1
      , int_wval0 := 1#1, int_wval1 := 0#1, int_brdy0 := 1#1, int_brdy1 := 0#1
      , m_rsp := { awready := 1#1, wready := mWr, b := { resp := mBr, valid := 0#1 } } })
    PxbarMasterWrS2State.ofQ res.1 =
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr
                        , m_axil_avalid_reg := 0#1 }
                , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata
                        , m_axil_wstrb_reg := wstrb, m_axil_wvalid_reg := 1#1
                        , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                        , temp_m_axil_wvalid_reg := 0#1 } } } ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 1#1, int_wrdy1 := 0#1
      , int_bval0 := 0#1, int_bval1 := 0#1
      , m_req := { aw := { addr := addr, valid := 1#1 }
                 , w := { data := wdata, strb := wstrb, valid := 0#1 }, bready := 1#1 } } := by
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterWrS2Idle, masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  rcases bv1_cases mWr with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem leaf_mWrS2_emit_w (addr wdata s0A s1A s0D s1D : BitVec 32)
    (wstrb s0S s1S : BitVec 4) (mAw : BitVec 1) (mBr : BitVec 2) :
    let st : PxbarMasterWrS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := addr
                        , m_axil_avalid_reg := 0#1 }
                , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wdata
                        , m_axil_wstrb_reg := wstrb, m_axil_wvalid_reg := 1#1
                        , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                        , temp_m_axil_wvalid_reg := 0#1 } } }
    let res := qPxbarMasterWrS2.stepFn st.toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := s0A, s1_awaddr := s1A, s0_wdata := s0D, s1_wdata := s1D
      , s0_wstrb := s0S, s1_wstrb := s1S, int_awval0 := 0#1, int_awval1 := 0#1
      , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 1#1, int_brdy1 := 0#1
      , m_rsp := { awready := mAw, wready := 1#1, b := { resp := mBr, valid := 0#1 } } })
    PxbarMasterWrS2State.ofQ res.1 =
      { st with reg := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := s0A
                               , m_axil_avalid_reg := 0#1 }
                       , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := s0D
                               , m_axil_wstrb_reg := s0S, m_axil_wvalid_reg := 0#1
                               , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                               , temp_m_axil_wvalid_reg := 0#1 } } } ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
      , int_bval0 := 0#1, int_bval1 := 0#1
      , m_req := { aw := { addr := addr, valid := 0#1 }
                 , w := { data := wdata, strb := wstrb, valid := 1#1 }, bready := 1#1 } } := by
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]
  exact ⟨rfl, rfl⟩

theorem leaf_mWrS2_wait_or_ret (a0 d0 s0A s1A s0D s1D : BitVec 32)
    (st0 s0S s1S : BitVec 4) (mr : AxilWrRsp) :
    let st : PxbarMasterWrS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a0
                        , m_axil_avalid_reg := 0#1 }
                , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d0
                        , m_axil_wstrb_reg := st0, m_axil_wvalid_reg := 0#1
                        , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                        , temp_m_axil_wvalid_reg := 0#1 } } }
    let res := qPxbarMasterWrS2.stepFn st.toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := s0A, s1_awaddr := s1A, s0_wdata := s0D, s1_wdata := s1D
      , s0_wstrb := s0S, s1_wstrb := s1S, int_awval0 := 0#1, int_awval1 := 0#1
      , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 1#1, int_brdy1 := 0#1, m_rsp := mr })
    PxbarMasterWrS2State.ofQ res.1 =
      { st with
        fifo := { masterFifoS2Zero with
                  fifo_wr_ptr_reg := 1#6,
                  fifo_rd_ptr_reg := if mr.b.valid == 1#1 then 1#6 else 0#6 },
        reg := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := s0A
                       , m_axil_avalid_reg := 0#1 }
               , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := s0D
                       , m_axil_wstrb_reg := s0S, m_axil_wvalid_reg := 0#1
                       , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                       , temp_m_axil_wvalid_reg := 0#1 } } } ∧
    PxbarMasterWrS2Out.ofQ res.2 =
      { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
      , int_bval0 := mr.b.valid, int_bval1 := 0#1
      , m_req := { aw := { addr := a0, valid := 0#1 }
                 , w := { data := d0, strb := st0, valid := 0#1 }, bready := 1#1 } } := by
  rcases mr with ⟨mAw, mWr, ⟨mBr, mBv⟩⟩
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2State.ofQ,
    PxbarMasterWrS2In.toQ, PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ,
    PxbarMasterFifoS2State.ofQ, CrossbarWrMasterWState.toQ, CrossbarWrMasterWState.ofQ,
    Arbiter2State.toQ, Arbiter2State.ofQ, PxbarMasterRegWrState.toQ, PxbarMasterRegWrState.ofQ,
    AxilAddrNPSliceState.toQ, AxilAddrNPSliceState.ofQ, AxilWSkidSliceState.toQ,
    AxilWSkidSliceState.ofQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  rcases bv1_cases mWr with rfl | rfl <;> rcases bv1_cases mBv with rfl | rfl <;>
    (simp only [quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false]; exact ⟨rfl, rfl⟩)

theorem rd_s1_quiescent_step (a1 rd1 : BitVec 32) (rr1 : BitVec 2)
    (mRsps : QVec AxilRdRsp 15) (sIn : AxilRdReqNP) (arrV rvV : QVec (BitVec 1) 15)
    (hVal : sIn.ar.valid = 0#1) (hRr : sIn.rready = 1#1) :
    let m0 := mux15Spec 0#4 mRsps dfltRdRsp
    stepSlaveRd15Spec 0#1 mRsps (slaveRdIdle a1 rd1 rr1) sIn arrV rvV =
      (slaveRdIdle sIn.ar.addr m0.r.data m0.r.resp,
       { arready := 1#1, r := { data := rd1, resp := rr1, valid := 0#1 } }) := by
  unfold stepSlaveRd15Spec slaveRdIdle
  dsimp only
  have hAddr := leaf_addr15Rd_step (slaveRdIdle a1 rd1 rr1).sAddr
    { rst := 0#1, s_axil_a := { addr := a1, valid := 0#1 }
    , m_axil_aready := mux15Spec 0#4 arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
    rfl (qDecodeAddr15 (.const a1)).interp.1 (qDecodeAddr15 (.const a1)).interp.2 rfl
  have hFifo := leaf_sFifo_step slaveFifoZero
    { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
  have hReg := leaf_sRegRd_step (slaveRdIdle a1 rd1 rr1).sReg
    { rst := 0#1, s := sIn
    , m := { arready := 0#1
           , r := { data := (mux15Spec 0#4 mRsps dfltRdRsp).r.data
                  , resp := (mux15Spec 0#4 mRsps dfltRdRsp).r.resp, valid := 0#1 } } } rfl
  simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
    show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
    show BitVec.ofBool true = 1#1 from rfl, slaveRdIdle, slaveFifoZero] at hAddr hFifo hReg ⊢
  rw [hAddr.1, hAddr.2, hFifo, hReg.1, hReg.2]
  simp only [hVal, hRr, rSkidSliceCleanSpec, show (0#6 != 0#6) = false from rfl,
    show (0#6 - 0#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
    show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
    ite_true, ite_false, Bool.and_true, Bool.or_false]
  rfl

theorem wr_s1_quiescent_step (a1 d1 : BitVec 32) (st1 : BitVec 4) (br1 : BitVec 2)
    (mRsps : QVec AxilWrRsp 15) (sIn : AxilWrReqNP) (awrV wrV bvV : QVec (BitVec 1) 15)
    (hAw : sIn.aw.valid = 0#1) (hW : sIn.w.valid = 0#1) (hBr : sIn.bready = 1#1) :
    let m0 := mux15Spec 0#4 mRsps dfltWrRsp
    stepSlaveWr15Spec 0#1 mRsps (slaveWrIdle a1 d1 st1 br1) sIn awrV wrV bvV =
      (slaveWrIdle sIn.aw.addr sIn.w.data sIn.w.strb m0.b.resp,
       { awready := 1#1, wready := 1#1, b := { resp := br1, valid := 0#1 } }) := by
  unfold stepSlaveWr15Spec slaveWrIdle
  dsimp only
  have hAddr := leaf_addr15Wr_step (slaveWrIdle a1 d1 st1 br1).sAddr
    { rst := 0#1, s_axil_a := { addr := a1, valid := 0#1 }
    , m_axil_aready := mux15Spec 0#4 awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
    rfl (qDecodeAddr15 (.const a1)).interp.1 (qDecodeAddr15 (.const a1)).interp.2 rfl
  have hFifo := leaf_sFifo_step slaveFifoZero
    { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
  have hReg := leaf_sRegWr_step (slaveWrIdle a1 d1 st1 br1).sReg
    { rst := 0#1, s := sIn
    , m := { awready := 0#1, wready := mux15Spec 0#4 wrV 0#1 ||| 0#1
           , b := { resp := (mux15Spec 0#4 mRsps dfltWrRsp).b.resp, valid := 0#1 } } } rfl
  simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
    show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
    show BitVec.ofBool true = 1#1 from rfl, slaveWrIdle, slaveFifoZero] at hAddr hFifo hReg ⊢
  rw [hAddr.1, hAddr.2, hFifo, hReg.1, hReg.2]
  have hWSt : wSkidSliceSpec 0#1 sIn.w (mux15Spec 0#4 wrV 0#1)
      (slaveWrIdle a1 d1 st1 br1).sReg.w =
      ((slaveWrIdle sIn.aw.addr sIn.w.data sIn.w.strb br1).sReg.w, 1#1,
       { data := d1, strb := st1, valid := 0#1 }) := by
    rcases sIn with ⟨_, ⟨wd, ws, wv⟩, _⟩; simp only at hW; subst hW
    rcases bv1_cases (mux15Spec 0#4 wrV 0#1) with hM | hM <;>
      simp [wSkidSliceSpec, slaveWrIdle, hM]
  simp only [hAw, hBr, bSimpleSliceSpec, show (0#6 != 0#6) = false from rfl, Bool.false_and,
    show (0#6 - 0#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
    show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
    ite_true, ite_false]
  rw [show wSkidSliceSpec 0#1 sIn.w (mux15Spec 0#4 wrV 0#1)
        { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d1, m_axil_wstrb_reg := st1
        , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
        , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } =
      ({ s_axil_wready_reg := 1#1, m_axil_wdata_reg := sIn.w.data, m_axil_wstrb_reg := sIn.w.strb
       , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
       , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 }, 1#1,
       { data := d1, strb := st1, valid := 0#1 }) from hWSt]
  rfl

theorem leaf_mRdS2_done (ma s0A s1A : BitVec 32) (mr : AxilRdRsp) :
    let st : PxbarMasterRdS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := ma, m_axil_avalid_reg := 0#1 } }
    let res := qPxbarMasterRdS2.stepFn st.toQ (PxbarMasterRdS2In.toQ
      { rst := 0#1, s0_araddr := s0A, s1_araddr := s1A
      , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := mr })
    (PxbarMasterRdS2Out.ofQ res.2).m_req = { ar := { addr := ma, valid := 0#1 }, rready := 0#1 } :=
  by
  rcases mr with ⟨mAr, ⟨mRd, mRr, mRv⟩⟩
  dsimp only [qPxbarMasterRdS2, mkSeq, stepArbiter2, stepAddrNPSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterRdS2State.qtype, PxbarMasterRdS2In.qtype,
    PxbarMasterRdS2Out.qtype, PxbarMasterFifoS2State.qtype, Arbiter2State.qtype,
    AxilAddrNPSliceState.qtype, AxilRdRsp.qtype, AxilRdReqNP.qtype, AxilAddrNP.qtype, AxilR.qtype,
    PxbarMasterRdS2State.toQ, PxbarMasterRdS2In.toQ, PxbarMasterRdS2Out.ofQ,
    PxbarMasterFifoS2State.toQ, Arbiter2State.toQ, AxilAddrNPSliceState.toQ,
    AxilRdRsp.toQ, AxilRdReqNP.ofQ, AxilAddrNP.ofQ, AxilR.toQ]
  simp only [quartz_simp]; rfl

theorem leaf_mWrS2_done (a0 d0 s0A s1A s0D s1D : BitVec 32)
    (st0 s0S s1S : BitVec 4) (mr : AxilWrRsp) :
    let st : PxbarMasterWrS2State :=
      { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6 }
      , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
      , arb  := { arbiter2Zero with mask_reg := 2#2 }
      , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a0
                        , m_axil_avalid_reg := 0#1 }
                , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d0
                        , m_axil_wstrb_reg := st0, m_axil_wvalid_reg := 0#1
                        , temp_m_axil_wdata_reg := 0#32, temp_m_axil_wstrb_reg := 0#4
                        , temp_m_axil_wvalid_reg := 0#1 } } }
    let res := qPxbarMasterWrS2.stepFn st.toQ (PxbarMasterWrS2In.toQ
      { rst := 0#1, s0_awaddr := s0A, s1_awaddr := s1A, s0_wdata := s0D, s1_wdata := s1D
      , s0_wstrb := s0S, s1_wstrb := s1S, int_awval0 := 0#1, int_awval1 := 0#1
      , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := mr })
    (PxbarMasterWrS2Out.ofQ res.2).m_req =
      { aw := { addr := a0, valid := 0#1 }
      , w := { data := d0, strb := st0, valid := 0#1 }, bready := 0#1 } := by
  rcases mr with ⟨mAw, mWr, ⟨mBr, mBv⟩⟩
  dsimp only [qPxbarMasterWrS2, mkSeq, stepArbiter2, stepAddrNPSlice, stepWSkidSlice,
    masterFifoS2Zero, arbiter2Zero, QSeqModule.stepFn, QFns.interp, QEExpr.interp,
    QExpr.interp, QExpr.bfalse, QExpr.btrue, QPath.get, QPath.upd, QPath.plug,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp, PxbarMasterWrS2State.qtype, PxbarMasterWrS2In.qtype,
    PxbarMasterWrS2Out.qtype, PxbarMasterFifoS2State.qtype, CrossbarWrMasterWState.qtype,
    Arbiter2State.qtype, PxbarMasterRegWrState.qtype, AxilAddrNPSliceState.qtype,
    AxilWSkidSliceState.qtype, AxilWrRsp.qtype, AxilWrReqNP.qtype, AxilAddrNP.qtype,
    AxilW.qtype, AxilB.qtype, PxbarMasterWrS2State.toQ, PxbarMasterWrS2In.toQ,
    PxbarMasterWrS2Out.ofQ, PxbarMasterFifoS2State.toQ, CrossbarWrMasterWState.toQ,
    Arbiter2State.toQ, PxbarMasterRegWrState.toQ, AxilAddrNPSliceState.toQ,
    AxilWSkidSliceState.toQ, AxilWrRsp.toQ, AxilWrReqNP.ofQ, AxilAddrNP.ofQ, AxilW.ofQ, AxilB.toQ]
  simp only [quartz_simp]; rfl

theorem rd_stateAt_succ (s0 : Pxbar2x15RdState) (ins : Nat → Pxbar2x15RdIn) (t : Nat) :
    Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt s0.toQ (fun i => (ins i).toQ) (t + 1)) =
      (pxbar2x15RdStepCore
        (Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt s0.toQ (fun i => (ins i).toQ) t))
        (ins t)).1 := by
  simp only [qseq_stateAt_succ]
  have h := congrArg Prod.fst (qOssPxbar2x15FullRd_step_eq
    (Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt s0.toQ (fun i => (ins i).toQ) t)) (ins t))
  simpa [Pxbar2x15RdState.toQ_ofQ] using h

theorem rd_outAt_eq (s0 : Pxbar2x15RdState) (ins : Nat → Pxbar2x15RdIn) (t : Nat) :
    Pxbar2x15RdOut.ofQ (qOssPxbar2x15FullRd.outAt s0.toQ (fun i => (ins i).toQ) t) =
      (pxbar2x15RdStepCore
        (Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt s0.toQ (fun i => (ins i).toQ) t))
        (ins t)).2 := by
  simp only [qseq_outAt_eq]
  have h := congrArg Prod.snd (qOssPxbar2x15FullRd_step_eq
    (Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt s0.toQ (fun i => (ins i).toQ) t)) (ins t))
  simpa [Pxbar2x15RdState.toQ_ofQ] using h

theorem wr_stateAt_succ (s0 : Pxbar2x15WrState) (ins : Nat → Pxbar2x15WrIn) (t : Nat) :
    Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt s0.toQ (fun i => (ins i).toQ) (t + 1)) =
      (pxbar2x15WrStepCore
        (Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt s0.toQ (fun i => (ins i).toQ) t))
        (ins t)).1 := by
  simp only [qseq_stateAt_succ]
  have h := congrArg Prod.fst (qOssPxbar2x15FullWr_step_eq
    (Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt s0.toQ (fun i => (ins i).toQ) t)) (ins t))
  simpa [Pxbar2x15WrState.toQ_ofQ] using h

theorem wr_outAt_eq (s0 : Pxbar2x15WrState) (ins : Nat → Pxbar2x15WrIn) (t : Nat) :
    Pxbar2x15WrOut.ofQ (qOssPxbar2x15FullWr.outAt s0.toQ (fun i => (ins i).toQ) t) =
      (pxbar2x15WrStepCore
        (Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt s0.toQ (fun i => (ins i).toQ) t))
        (ins t)).2 := by
  simp only [qseq_outAt_eq]
  have h := congrArg Prod.snd (qOssPxbar2x15FullWr_step_eq
    (Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt s0.toQ (fun i => (ins i).toQ) t)) (ins t))
  simpa [Pxbar2x15WrState.toQ_ofQ] using h

theorem pxbar2x15RdStepCore_step (st : Pxbar2x15RdState) (inp : Pxbar2x15RdIn)
    (mNext : Fin 15 → PxbarMasterRdS2State) (mOut : Fin 15 → PxbarMasterRdS2Out)
    (hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j) :
    pxbar2x15RdStepCore st inp =
      let (s0', s0O) := stepSlaveRd15Spec inp.rst inp.m st.s0 inp.s0
        (QVec.ofFn fun j => (mOut j).int_arrdy0) (QVec.ofFn fun j => (mOut j).int_rval0)
      let (s1', s1O) := stepSlaveRd15Spec inp.rst inp.m st.s1 inp.s1
        (QVec.ofFn fun j => (mOut j).int_arrdy1) (QVec.ofFn fun j => (mOut j).int_rval1)
      ({ s0 := s0', s1 := s1', m := QVec.ofFn mNext },
       { s0 := s0O, s1 := s1O, m := QVec.ofFn fun j => (mOut j).m_req }) := by
  unfold pxbar2x15RdStepCore
  dsimp only
  have hM1 : ∀ j : Fin 15, PxbarMasterRdS2State.ofQ
      (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).1 = mNext j := fun j => (hM j).1
  have hM2 : ∀ j : Fin 15, PxbarMasterRdS2Out.ofQ
      (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2 = mOut j := fun j => (hM j).2
  simp only [hM1, hM2]

theorem pxbar2x15WrStepCore_step (st : Pxbar2x15WrState) (inp : Pxbar2x15WrIn)
    (mNext : Fin 15 → PxbarMasterWrS2State) (mOut : Fin 15 → PxbarMasterWrS2Out)
    (hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j) :
    pxbar2x15WrStepCore st inp =
      let (s0', s0O) := stepSlaveWr15Spec inp.rst inp.m st.s0 inp.s0
        (QVec.ofFn fun j => (mOut j).int_awrdy0) (QVec.ofFn fun j => (mOut j).int_wrdy0)
        (QVec.ofFn fun j => (mOut j).int_bval0)
      let (s1', s1O) := stepSlaveWr15Spec inp.rst inp.m st.s1 inp.s1
        (QVec.ofFn fun j => (mOut j).int_awrdy1) (QVec.ofFn fun j => (mOut j).int_wrdy1)
        (QVec.ofFn fun j => (mOut j).int_bval1)
      ({ s0 := s0', s1 := s1', m := QVec.ofFn mNext },
       { s0 := s0O, s1 := s1O, m := QVec.ofFn fun j => (mOut j).m_req }) := by
  unfold pxbar2x15WrStepCore
  dsimp only
  have hM1 : ∀ j : Fin 15, PxbarMasterWrS2State.ofQ
      (qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).1 = mNext j := fun j => (hM j).1
  have hM2 : ∀ j : Fin 15, PxbarMasterWrS2Out.ofQ
      (qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2 = mOut j := fun j => (hM j).2
  simp only [hM1, hM2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
