/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarLeaves
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Open-Source `pxbar` BIO Routing, Zero-Crosstalk & Inductive Idle Preservation (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Pxbar`)

Re-exports all synthesized `pxbar` Quartz RTL models (`qOssPxbar1x9Bio` `2,158` FF,
`qOssPxbar2x9Bio` `3,416` FF, `qOssPxbar2x15Full` `4,892` FF), exact `AmbaBus.decodeBioPort`
slot proofs (`decodeBioPort_pxbar_exact`), channel decoupling theorems, and the inductive idle
invariant `Pxbar2x15IdleInv` from `OssBus.PxbarLeaves`.

Proves generalized exact BIO routing, zero-crosstalk, strict `RVALID`/`BVALID` response-ordering
conservation, AND post-transaction `Pxbar2x15IdleInv` preservation (`<= std3`) on `4,892`-FF
`qOssPxbar2x15Full` starting from **ANY** `st0 : Pxbar2x15State` satisfying `Pxbar2x15IdleInv st0`
(covering arbitrary 6-bit FIFO wraparound pointers `wr_ptr = rd_ptr`, arbitrary round-robin
`arb.mask_reg`, arbitrary `m_select_reg`/`w_select_reg`, and arbitrary idle latches):
- `qOssPxbar2x15Full_bio_read_exact` (returns to `Pxbar2x15IdleInv` at cycle `7 + w`),
- `qOssPxbar2x15Full_bio_write_exact` (returns to `Pxbar2x15IdleInv` at cycle `8 + w`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

/-! ## 1. Shared Slave-FIFO Phase Predicates & `2×15` BIO Read Trajectory -/

private def SFifoPushed (k : BitVec 4) (sf : PxbarSlaveFifoState) : Prop :=
  sf.fifo_wr_ptr_reg = sf.fifo_rd_ptr_reg + 1#6 ∧
  sf.fifo_select.getD 0#4 (sf.fifo_rd_ptr_reg.extractLsb' 0 5).toNat = k ∧
  sf.fifo_decerr.getD 0#1 (sf.fifo_rd_ptr_reg.extractLsb' 0 5).toNat = 0#1 ∧
  sf.fifo_rd_valid_reg = 0#1 ∧
  sf.fifo_half_full_reg = 0#1

private def SFifoPopped (k : BitVec 4) (sf : PxbarSlaveFifoState) : Prop :=
  sf.fifo_wr_ptr_reg = sf.fifo_rd_ptr_reg ∧
  sf.fifo_rd_select_reg = k ∧
  sf.fifo_rd_decerr_reg = 0#1 ∧
  sf.fifo_rd_valid_reg = 1#1 ∧
  sf.fifo_half_full_reg = 0#1

private def RdS0Latched (addr : BitVec 32) (s : PxbarSlaveRdState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧ PxbarAddrRdIdleInv s.sAddr ∧
  s.sReg.ar.s_axil_aready_reg = 0#1 ∧ s.sReg.ar.m_axil_avalid_reg = 1#1 ∧
  s.sReg.ar.m_axil_aaddr_reg = addr ∧
  s.sReg.r.m_axil_rready_reg = 1#1 ∧ s.sReg.r.s_axil_rvalid_reg = 0#1 ∧
  s.sReg.r.temp_s_axil_rvalid_reg = 0#1

private def RdS0Decoded (addr : BitVec 32) (k : BitVec 4) (s : PxbarSlaveRdState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧
  s.sAddr = { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
            , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 } ∧
  s.sReg.ar.s_axil_aready_reg = 0#1 ∧ s.sReg.ar.m_axil_avalid_reg = 1#1 ∧
  s.sReg.ar.m_axil_aaddr_reg = addr ∧
  s.sReg.r.m_axil_rready_reg = 1#1 ∧ s.sReg.r.s_axil_rvalid_reg = 0#1 ∧
  s.sReg.r.temp_s_axil_rvalid_reg = 0#1

private def RdS0Pushed (addr : BitVec 32) (k : BitVec 4) (s : PxbarSlaveRdState) : Prop :=
  SFifoPushed k s.sFifo ∧
  s.sAddr = { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
            , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 } ∧
  s.sReg.ar.s_axil_aready_reg = 0#1 ∧ s.sReg.ar.m_axil_avalid_reg = 1#1 ∧
  s.sReg.ar.m_axil_aaddr_reg = addr ∧
  s.sReg.r.m_axil_rready_reg = 1#1 ∧ s.sReg.r.s_axil_rvalid_reg = 0#1 ∧
  s.sReg.r.temp_s_axil_rvalid_reg = 0#1

private def RdS0Popped (addr : BitVec 32) (k : BitVec 4) (s : PxbarSlaveRdState) : Prop :=
  SFifoPopped k s.sFifo ∧
  (s.sAddr.state_reg = 0#1 ∧ s.sAddr.s_axil_aready_reg = 1#1 ∧
   s.sAddr.m_axil_avalid_reg = 0#1 ∧ s.sAddr.m_rc_valid_reg = 0#1) ∧
  s.sReg.ar.s_axil_aready_reg = 0#1 ∧ s.sReg.ar.m_axil_avalid_reg = 1#1 ∧
  s.sReg.ar.m_axil_aaddr_reg = addr ∧
  s.sReg.r.m_axil_rready_reg = 1#1 ∧ s.sReg.r.s_axil_rvalid_reg = 0#1 ∧
  s.sReg.r.temp_s_axil_rvalid_reg = 0#1

private def RdS0Waiting (k : BitVec 4) (s : PxbarSlaveRdState) : Prop :=
  SFifoPopped k s.sFifo ∧ PxbarAddrRdIdleInv s.sAddr ∧ PxbarSlaveRegRdIdleInv s.sReg

private def RdS0Delivering (rdata : BitVec 32) (rresp : BitVec 2) (s : PxbarSlaveRdState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧ PxbarAddrRdIdleInv s.sAddr ∧
  s.sReg.ar.s_axil_aready_reg = 1#1 ∧ s.sReg.ar.m_axil_avalid_reg = 0#1 ∧
  s.sReg.r.m_axil_rready_reg = 1#1 ∧ s.sReg.r.s_axil_rvalid_reg = 1#1 ∧
  s.sReg.r.s_axil_rdata_reg = rdata ∧ s.sReg.r.s_axil_rresp_reg = rresp ∧
  s.sReg.r.temp_s_axil_rvalid_reg = 0#1

private def RdOtherMIdle (k : BitVec 4) (m : QVec PxbarMasterRdS2State 15) : Prop :=
  ∀ j : Fin 15, j.val ≠ k.toNat → PxbarMasterRdS2IdleInv (m.getD (masterRdS2Idle 0#32) j.val)

private def RdPhase1 (addr : BitVec 32) (st : Pxbar2x15RdState) : Prop :=
  RdS0Latched addr st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterRdS2IdleInv (st.m.getD (masterRdS2Idle 0#32) j.val)

private def RdPhase2 (addr : BitVec 32) (k : BitVec 4) (st : Pxbar2x15RdState) : Prop :=
  RdS0Decoded addr k st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterRdS2IdleInv (st.m.getD (masterRdS2Idle 0#32) j.val)

private def RdPhase3 (addr : BitVec 32) (k : BitVec 4) (st : Pxbar2x15RdState) : Prop :=
  RdS0Pushed addr k st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  PxbarMasterRdS2Granted (st.m.getD (masterRdS2Idle 0#32) k.toNat) ∧ RdOtherMIdle k st.m

private def RdPhase4 (addr : BitVec 32) (k : BitVec 4) (st : Pxbar2x15RdState) : Prop :=
  RdS0Popped addr k st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  PxbarMasterRdS2Launched addr (st.m.getD (masterRdS2Idle 0#32) k.toNat) ∧ RdOtherMIdle k st.m

private def RdPhaseWait (k : BitVec 4) (st : Pxbar2x15RdState) : Prop :=
  RdS0Waiting k st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  PxbarMasterRdS2Waiting (st.m.getD (masterRdS2Idle 0#32) k.toNat) ∧ RdOtherMIdle k st.m

private def RdPhaseDeliv (rdata : BitVec 32) (rresp : BitVec 2) (st : Pxbar2x15RdState) : Prop :=
  RdS0Delivering rdata rresp st.s0 ∧ PxbarSlaveRdIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterRdS2IdleInv (st.m.getD (masterRdS2Idle 0#32) j.val)

private theorem rd2x15_step_c0 (st : Pxbar2x15RdState) (hIdle : Pxbar2x15RdIdleInv st)
    (addr : BitVec 32) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar = { addr := addr, valid := 1#1 }) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhase1 addr res.1 ∧ res.2.s0.arready = 1#1 ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1 := fun j => by
    have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hIdle.2.2 j)
      st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := st.s0.sReg.ar.m_axil_aaddr_reg
        , s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hIdle.1.1.2.1, hIdle.1.2.1.2.2.1, hIdle.2.1.1.2.1,
        hIdle.2.1.2.1.2.2.1, BitVec.zero_and]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hIdle.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), PxbarSlaveRdIdleInv s0 → ∀ arrV rvV,
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Latched addr r.1 ∧ r.2.arready = 1#1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩, ⟨hArR, hArV, hRMr, hRV, hRTv⟩⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    subst hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := arA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const arA)).interp.1 (qDecodeAddr15 (.const arA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨1#1, arA, 0#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := if rdd == 1#1 then 0#32 else (mux15Spec rds inp.m dfltRdRsp).r.data
                    , resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltRdRsp).r.resp
                    , valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Latched, PxbarSlaveFifoIdleInv, PxbarAddrRdIdleInv, hS0Ar, hS0Rr,
      rSkidSliceCleanSpec, hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hIdle.1 _ _).1, (hS1 _ _).1, fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hIdle.1 _ _).2.1, (hS0 st.s0 hIdle.1 _ _).2.2, (hS1 _ _).2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2⟩

private theorem rd2x15_step_c1 (st : Pxbar2x15RdState) (addr : BitVec 32)
    (hPh : RdPhase1 addr st) (k : BitVec 4) (hDec : (qDecodeAddr15 (.const addr)).interp = (1#1, k))
    (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhase2 addr k res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1 := fun j => by
    have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2 j)
      st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := st.s0.sReg.ar.m_axil_aaddr_reg
        , s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.2.1.2.2.1, hPh.2.1.1.2.1,
        hPh.2.1.2.1.2.2.1, BitVec.zero_and]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Latched addr s0 → ∀ arrV rvV,
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Decoded addr k r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩,
      hArR, hArV, hArA, hRMr, hRV, hRTv⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hArA hRMr hRV hRTv
    subst arA; subst hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl 1#1 k hDec
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨0#1, addr, 1#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := if rdd == 1#1 then 0#32 else (mux15Spec rds inp.m dfltRdRsp).r.data
                    , resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltRdRsp).r.resp
                    , valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Decoded, PxbarSlaveFifoIdleInv, hS0Rr, rSkidSliceCleanSpec,
      hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _).1, (hS1 _ _).1, fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _).2, (hS1 _ _).2.2, fun j => by rw [qvec_getD_ofFn]; exact (hM j).2⟩

private theorem rd2x15_step_c2 (st : Pxbar2x15RdState) (addr : BitVec 32) (k : BitVec 4)
    (hK : k.toNat < 15) (hPh : RdPhase2 addr k st) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhase3 addr k res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      (if j.val = k.toNat then PxbarMasterRdS2Granted (PxbarMasterRdS2State.ofQ r.1)
       else PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1)) ∧
      (PxbarMasterRdS2Out.ofQ r.2).int_arrdy0 = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1 := fun j => by
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := addr, s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := if j.val = k.toNat then 1#1 else 0#1, int_arval1 := 0#1
        , int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.2.1, hPh.1.2.2.2.2.1, hPh.2.1.1.2.1,
        hPh.2.1.2.1.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_grant (st.m.getD (masterRdS2Idle 0#32) k.toNat)
        (hPh.2.2 ⟨k.toNat, hK⟩) addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp k.toNat)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2 j)
        addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hArrK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_arrdy0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]; exact (hM ⟨k.toNat, hK⟩).2.1
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Decoded addr k s0 →
      ∀ arrV rvV, mux15Spec k arrV 0#1 = 0#1 →
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Pushed addr k r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV hA0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, sa,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, hSa, hArR, hArV, hArA, hRMr, hRV, hRTv⟩
    simp only at hPtr hRdv hHf hSa hArR hArV hArA hRMr hRV hRTv
    subst arA; subst hPtr hRdv hHf hSa hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    have hGetFs := qvec_getD_set_eq fs 0#4 k (wp.extractLsb' 0 5).toNat (wp.extractLsb' 0 5).isLt
    have hGetFd := qvec_getD_set_eq fd 0#1 0#1 (wp.extractLsb' 0 5).toNat (wp.extractLsb' 0 5).isLt
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 1#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨0#1, addr, 1#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := if rdd == 1#1 then 0#32 else (mux15Spec rds inp.m dfltRdRsp).r.data
                    , resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltRdRsp).r.resp
                    , valid := 0#1 } } } rfl
    simp only [hA0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Pushed, SFifoPushed, hS0Rr, rSkidSliceCleanSpec, hGetFs, hGetFd,
      hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ hArrK).1, (hS1 _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ hArrK).2, (hS1 _ _).2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.2⟩
  · rw [qvec_getD_ofFn (masterRdS2Idle 0#32) _ ⟨k.toNat, hK⟩]
    simpa using (hM ⟨k.toNat, hK⟩).1
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).1

private theorem rd2x15_step_c3 (st : Pxbar2x15RdState) (addr : BitVec 32) (k : BitVec 4)
    (hK : k.toNat < 15) (hPh : RdPhase3 addr k st) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhase4 addr k res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      (if j.val = k.toNat then PxbarMasterRdS2Launched addr (PxbarMasterRdS2State.ofQ r.1)
       else PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1)) ∧
      (PxbarMasterRdS2Out.ofQ r.2).int_arrdy0 = (if j.val = k.toNat then 1#1 else 0#1) ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1 := fun j => by
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := addr, s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := if j.val = k.toNat then 1#1 else 0#1, int_arval1 := 0#1
        , int_rrdy0 := 0#1, int_rrdy1 := 0#1, m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.2.2.1, hPh.1.2.1, hPh.1.2.2.2.2.1, hPh.2.1.1.2.1,
        hPh.2.1.2.1.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_launch (st.m.getD (masterRdS2Idle 0#32) k.toNat) hPh.2.2.1
        addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp k.toNat)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2.2 j hj)
        addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hArrK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_arrdy0) 0#1 = 1#1 := by
    rw [mux15Spec_ofFn k hK]; simpa using (hM ⟨k.toNat, hK⟩).2.1
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Pushed addr k s0 →
      ∀ arrV rvV, mux15Spec k arrV 0#1 = 1#1 →
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Popped addr k r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV hA1 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, sa,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hSel, hDecF, hRdv, hHf⟩, hSa, hArR, hArV, hArA, hRMr, hRV, hRTv⟩
    simp only at hPtr hSel hDecF hRdv hHf hSa hArR hArV hArA hRMr hRV hRTv
    subst arA; subst hPtr hRdv hHf hSa hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props rp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 1#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨rp + 1#6, rp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨0#1, addr, 1#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := if rdd == 1#1 then 0#32 else (mux15Spec rds inp.m dfltRdRsp).r.data
                    , resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltRdRsp).r.resp
                    , valid := 0#1 } } } rfl
    simp only [hA1, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Popped, SFifoPopped, hS0Rr, rSkidSliceCleanSpec, hSel, hDecF,
      hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ hArrK).1, (hS1 _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ hArrK).2, (hS1 _ _).2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.2⟩
  · rw [qvec_getD_ofFn (masterRdS2Idle 0#32) _ ⟨k.toNat, hK⟩]
    simpa using (hM ⟨k.toNat, hK⟩).1
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).1

private theorem rd2x15_step_c4 (st : Pxbar2x15RdState) (addr : BitVec 32) (k : BitVec 4)
    (hK : k.toNat < 15) (hPh : RdPhase4 addr k st) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkAr : (inp.m.getD dfltRdRsp k.toNat).arready = 1#1)
    (hMkNoR : (inp.m.getD dfltRdRsp k.toNat).r.valid = 0#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhaseWait k res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (res.2.m.getD dfltRdReq k.toNat).ar = { addr := addr, valid := 1#1 } ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
      (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      (if j.val = k.toNat then
        PxbarMasterRdS2Waiting (PxbarMasterRdS2State.ofQ r.1) ∧
        (PxbarMasterRdS2Out.ofQ r.2).int_rval0 = 0#1 ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.ar = { addr := addr, valid := 1#1 }
       else
        PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1) := fun j => by
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := addr, s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1
        , int_rrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1, hPh.1.2.2.2.2.1,
        hPh.1.2.2.2.2.2.1, hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_emit_ar (st.m.getD (masterRdS2Idle 0#32) k.toNat) addr hPh.2.2.1
        addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp k.toNat) hMkAr hMkNoR
      exact ⟨hL.1, by rw [hL.2], by rw [hL.2]⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2.2 j hj)
        addr st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
      exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hRvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_rval0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.1
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Popped addr k s0 →
      ∀ arrV rvV, mux15Spec k rvV 0#1 = 0#1 →
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Waiting k r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV hR0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩,
      hArR, hArV, hArA, hRMr, hRV, hRTv⟩
    simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hArA hRMr hRV hRTv
    subst rds arA; subst hPtr hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 1#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨0#1, addr, 1#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 1#1
             , r := { data := (mux15Spec k inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec k inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hR0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Waiting, SFifoPopped, PxbarAddrRdIdleInv, PxbarSlaveRegRdIdleInv,
      hS0Rr, rSkidSliceCleanSpec, hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ hRvK).1, (hS1 _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ hRvK).2, (hS1 _ _).2.2, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn (masterRdS2Idle 0#32) _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.1
  · rw [qvec_getD_ofFn dfltRdReq _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.2

private theorem rd2x15_step_wait (st : Pxbar2x15RdState) (k : BitVec 4) (hK : k.toNat < 15)
    (hPh : RdPhaseWait k st) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar.valid = 0#1) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkNoR : (inp.m.getD dfltRdRsp k.toNat).r.valid = 0#1) :
    let res := pxbar2x15RdStepCore st inp
    RdPhaseWait k res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      (if j.val = k.toNat then
        PxbarMasterRdS2Waiting (PxbarMasterRdS2State.ofQ r.1) ∧
        (PxbarMasterRdS2Out.ofQ r.2).int_rval0 = 0#1 ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1
       else
        PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1) := fun j => by
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := st.s0.sReg.ar.m_axil_aaddr_reg
        , s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1
        , int_rrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1,
        hPh.1.2.2.2.2.1, hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_wait_or_ret (st.m.getD (masterRdS2Idle 0#32) k.toNat) hPh.2.2.1
        st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg
        (inp.m.getD dfltRdRsp k.toNat)
      exact ⟨hL.1 hMkNoR, by rw [hL.2.2.2.2.1, hMkNoR], hL.2.2.2.2.2.1⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2.2 j hj)
        st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
      exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hRvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_rval0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.1
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Waiting k s0 →
      ∀ arrV rvV, mux15Spec k rvV 0#1 = 0#1 →
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Waiting k r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV hR0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩,
      ⟨hArR, hArV, hRMr, hRV, hRTv⟩⟩
    simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    subst rds; subst hPtr hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := arA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const arA)).interp.1 (qDecodeAddr15 (.const arA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨1#1, arA, 0#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec k inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec k inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hR0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Waiting, SFifoPopped, PxbarAddrRdIdleInv, PxbarSlaveRegRdIdleInv,
      hS0Ar, hS0Rr, rSkidSliceCleanSpec, hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ hRvK).1, (hS1 _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ hRvK).2, (hS1 _ _).2.2, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn (masterRdS2Idle 0#32) _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.1
  · rw [qvec_getD_ofFn]
    by_cases hj : j.val = k.toNat
    · have h := hM j; simp only [ite_eq_left hj] at h; exact h.2.2
    · have h := hM j; simp only [ite_eq_right hj] at h; exact h.2.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.2.2

private theorem rd2x15_step_resp (st : Pxbar2x15RdState) (k : BitVec 4) (hK : k.toNat < 15)
    (hPh : RdPhaseWait k st) (rdata : BitVec 32) (rresp : BitVec 2)
    (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar.valid = 0#1) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkR : (inp.m.getD dfltRdRsp k.toNat).r = { data := rdata, resp := rresp, valid := 1#1 }) :
    let res := pxbar2x15RdStepCore st inp
    RdPhaseDeliv rdata rresp res.1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (res.2.m.getD dfltRdReq k.toNat).rready = 1#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hMkRv : (inp.m.getD dfltRdRsp k.toNat).r.valid = 1#1 := by rw [hMkR]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (if j.val = k.toNat then
        (PxbarMasterRdS2Out.ofQ r.2).int_rval0 = 1#1 ∧
        (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 1#1
       else (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1) := fun j => by
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := st.s0.sReg.ar.m_axil_aaddr_reg
        , s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1
        , int_rrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1,
        hPh.1.2.2.2.2.1, hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_wait_or_ret (st.m.getD (masterRdS2Idle 0#32) k.toNat) hPh.2.2.1
        st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg
        (inp.m.getD dfltRdRsp k.toNat)
      exact ⟨hL.2.1 hMkRv, hL.2.2.2.2.2.1, by rw [hL.2.2.2.2.1, hMkRv], hL.2.2.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2.2 j hj)
        st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
      exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hRvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_rval0) 0#1 = 1#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := (hM ⟨k.toNat, hK⟩).2.2; simp only [↓reduceIte] at hk; exact hk.1
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Waiting k s0 →
      ∀ arrV rvV, mux15Spec k rvV 0#1 = 1#1 →
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      RdS0Delivering rdata rresp r.1 ∧ r.2.r.valid = 0#1 := fun s0 h0 arrV rvV hR1 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩,
      ⟨hArR, hArV, hRMr, hRV, hRTv⟩⟩
    simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    subst rds; subst hPtr hRdd hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    have hMuxR : (mux15Spec k inp.m dfltRdRsp).r = { data := rdata, resp := rresp, valid := 1#1 } :=
      by rw [mux15Spec_lt k hK]; exact hMkR
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := arA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const arA)).interp.1 (qDecodeAddr15 (.const arA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 1#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨1#1, arA, 0#1⟩, r := ⟨1#1, rD, rRs, 0#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1, r := { data := rdata, resp := rresp, valid := 1#1 } } } rfl
    simp only [hR1, hMuxR, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [RdS0Delivering, PxbarSlaveFifoIdleInv, PxbarAddrRdIdleInv,
      hS0Ar, hS0Rr, rSkidSliceCleanSpec, hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ hRvK).1, (hS1 _ _).1,
      fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _ hRvK).2, (hS1 _ _).2.2, ?_,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.1, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltRdReq _ ⟨k.toNat, hK⟩]
    have hk := (hM ⟨k.toNat, hK⟩).2.2; simp only [↓reduceIte] at hk; exact hk.2
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).2.2

private theorem rd2x15_step_deliv (st : Pxbar2x15RdState) (rdata : BitVec 32) (rresp : BitVec 2)
    (hPh : RdPhaseDeliv rdata rresp st) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar.valid = 0#1) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore st inp
    Pxbar2x15RdIdleInv res.1 ∧
    res.2.s0.r = { data := rdata, resp := rresp, valid := 1#1 } ∧
    res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2IdleInv (PxbarMasterRdS2State.ofQ r.1) ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.ar.valid = 0#1 ∧
      (PxbarMasterRdS2Out.ofQ r.2).m_req.rready = 0#1 := fun j => by
    have hL := leaf_mRdS2_idle (st.m.getD (masterRdS2Idle 0#32) j.val) (hPh.2.2 j)
      st.s0.sReg.ar.m_axil_aaddr_reg st.s1.sReg.ar.m_axil_aaddr_reg (inp.m.getD dfltRdRsp j.val)
    have hEq : mkMasterRdS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val) =
        { rst := 0#1, s0_araddr := st.s0.sReg.ar.m_axil_aaddr_reg
        , s1_araddr := st.s1.sReg.ar.m_axil_aaddr_reg
        , int_arval0 := 0#1, int_arval1 := 0#1, int_rrdy0 := 0#1, int_rrdy1 := 0#1
        , m_rsp := inp.m.getD dfltRdRsp j.val } := by
      simp [mkMasterRdS2In, hPh.1.1.2.1, hPh.1.2.1.2.2.1, hPh.2.1.1.2.1,
        hPh.2.1.2.1.2.2.1, BitVec.zero_and]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2⟩
  have hS1 := fun a r => rd_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a r hS1Ar hS1Rr
  have hS0 : ∀ (s0 : PxbarSlaveRdState), RdS0Delivering rdata rresp s0 → ∀ arrV rvV,
      let r := stepSlaveRd15Spec 0#1 inp.m s0 inp.s0 arrV rvV
      PxbarSlaveRdIdleInv r.1 ∧ r.2.r = { data := rdata, resp := rresp, valid := 1#1 } :=
    fun s0 h0 arrV rvV => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, rcv⟩,
      ⟨⟨arR, arA, arV⟩, ⟨rMr, rD, rRs, rV, rTd, rTr, rTv⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hRcv⟩,
      hArR, hArV, hRMr, hRV, hRD, hRRs, hRTv⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRD hRRs hRTv
    subst rD rRs; subst hPtr hRdv hHf hSr hAr hMav hRcv hArR hArV hRMr hRV hRTv
    have hW := bv6_wrap_props wp
    unfold stepSlaveRd15Spec; dsimp only
    have hA := leaf_addr15Rd_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := arA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms arrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const arA)).interp.1 (qDecodeAddr15 (.const arA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      { ar := ⟨1#1, arA, 0#1⟩, r := ⟨1#1, rdata, rresp, 1#1, rTd, rTr, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := if rdd == 1#1 then 0#32 else (mux15Spec rds inp.m dfltRdRsp).r.data
                    , resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltRdRsp).r.resp
                    , valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [PxbarSlaveRdIdleInv, PxbarSlaveFifoIdleInv, PxbarAddrRdIdleInv,
      PxbarSlaveRegRdIdleInv, hS0Ar, hS0Rr, rSkidSliceCleanSpec,
      hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.true_or, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _).1, (hS1 _ _).1, fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _).2, (hS1 _ _).2.2, fun j => by rw [qvec_getD_ofFn]; exact (hM j).2⟩

public section

/-- **Exact `4,892`-FF `qOssPxbar2x15Full` BIO Read Routing, Zero-Crosstalk, Ordering & Inductive
Idle Preservation Theorem (`<= std3`):** Starting from **ANY** idle state `st0 : Pxbar2x15State`
satisfying `Pxbar2x15IdleInv st0` (arbitrary 6-bit wraparound FIFO pointers, arbitrary round-robin
`mask_reg`, arbitrary idle latches), under single-outstanding `p_axil` (`s0`) read traffic with
`dma_axil` (`s1`) and the write channel quiescent (`A3 SoleBioHost`), for any BIO read `addr`
decoding to `port` (`k = bioPortPxbar15Slot port ∈ [2..10]`), any wait count `w : Nat`, and
arbitrary interfering responses on all 14 other master ports:
1. `s0.arready = 1` at cycle 0.
2. `m[k].ar = { addr := addr, valid := 1 }` at cycle 4, and `m[k].ar.valid = 0` at all other cycles
   `t ≤ 6 + w`.
3. Zero crosstalk: all 14 other master ports `j ≠ k` have `m[j].ar.valid = 0` and `m[j].rready = 0`
   at EVERY cycle `t ≤ 6 + w`.
4. Strict response ordering: `s0.r.valid = 0` at EVERY cycle `t < 6 + w` (strictly after `m[k].r`
   is accepted at cycle `5 + w` with `m[k].rready = 1`), and `s0.r = { rdata, rresp, 1 }` at cycle
   `6 + w`.
5. `s1.r.valid = 0` at every cycle `t ≤ 6 + w`.
6. **Inductive idle return:** post-transaction state at cycle `7 + w` satisfies `Pxbar2x15IdleInv`
   (with advanced 6-bit wraparound pointers on `s0` and `m[k]` and updated `m[k].arb.mask_reg`). -/
theorem qOssPxbar2x15Full_bio_read_exact
    (st0 : Pxbar2x15State) (hIdle0 : Pxbar2x15IdleInv st0)
    (addr rdata : BitVec 32) (rresp : BitVec 2) (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off))
    (inputs : Nat → Pxbar2x15In)
    (hRst : ∀ t, t ≤ 6 + w → (inputs t).rst = 0#1)
    (hS1 : ∀ t, t ≤ 6 + w → (inputs t).s1.ar.valid = 0#1 ∧ (inputs t).s1.rready = 1#1)
    (hS0C0 : (inputs 0).s0.ar = { addr := addr, valid := 1#1 } ∧ (inputs 0).s0.rready = 1#1)
    (hS0Idle : ∀ t, 1 ≤ t → t ≤ 6 + w → (inputs t).s0.ar.valid = 0#1 ∧ (inputs t).s0.rready = 1#1)
    (hWrQ : ∀ t, t ≤ 6 + w →
      (inputs t).s0.aw.valid = 0#1 ∧ (inputs t).s0.w.valid = 0#1 ∧ (inputs t).s0.bready = 1#1 ∧
      (inputs t).s1.aw.valid = 0#1 ∧ (inputs t).s1.w.valid = 0#1 ∧ (inputs t).s1.bready = 1#1)
    (hMkAr : ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).arready = 1#1)
    (hMkNoR : ∀ t, 4 ≤ t → t < 5 + w →
      ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r.valid = 0#1)
    (hMkR : ((inputs (5 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r =
      { data := rdata, resp := rresp, valid := 1#1 }) :
    let k := bioPortPxbar15Slot port
    let outAt (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt st0.toQ (fun i => (inputs i).toQ) t)
    (outAt 0).s0.arready = 1#1 ∧
    ((outAt 4).m.getD axilReqNPZero k.toNat).ar = { addr := addr, valid := 1#1 } ∧
    (∀ t, t ≤ 6 + w → t ≠ 4 → ((outAt t).m.getD axilReqNPZero k.toNat).ar.valid = 0#1) ∧
    (∀ t, t ≤ 6 + w → ∀ j : Fin 15, j.val ≠ k.toNat →
      ((outAt t).m.getD axilReqNPZero j.val).ar.valid = 0#1 ∧
      ((outAt t).m.getD axilReqNPZero j.val).rready = 0#1) ∧
    (∀ t, t < 6 + w → (outAt t).s0.r.valid = 0#1) ∧
    ((outAt (5 + w)).m.getD axilReqNPZero k.toNat).rready = 1#1 ∧
    (outAt (6 + w)).s0.r = { data := rdata, resp := rresp, valid := 1#1 } ∧
    (∀ t, t ≤ 6 + w → (outAt t).s1.r.valid = 0#1) ∧
    Pxbar2x15IdleInv (Pxbar2x15State.ofQ
      (qOssPxbar2x15Full.stateAt st0.toQ (fun i => (inputs i).toQ) (7 + w))) := by
  intro k outAt
  have hK : k.toNat < 15 := by
    have hb := bioPortPxbar15Slot_bounds port; change (bioPortPxbar15Slot port).toNat < 15; omega
  have hDec15 : (qDecodeAddr15 (.const addr)).interp = (1#1, k) :=
    (decodeBioPort_pxbar_exact addr port off hDec).2
  let rdIns (t : Nat) : Pxbar2x15RdIn := pxbar2x15InToRd (inputs t)
  let rdSt (t : Nat) : Pxbar2x15RdState :=
    Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt st0.rd.toQ (fun i => (rdIns i).toQ) t)
  let rdOut (t : Nat) : Pxbar2x15RdOut :=
    Pxbar2x15RdOut.ofQ (qOssPxbar2x15FullRd.outAt st0.rd.toQ (fun i => (rdIns i).toQ) t)
  have hOutEq : ∀ t, (outAt t).s0.arready = (rdOut t).s0.arready ∧
      (outAt t).s0.r = (rdOut t).s0.r ∧ (outAt t).s1.r = (rdOut t).s1.r ∧
      (∀ j : Fin 15, ((outAt t).m.getD axilReqNPZero j.val).ar =
                       ((rdOut t).m.getD dfltRdReq j.val).ar ∧
                     ((outAt t).m.getD axilReqNPZero j.val).rready =
                       ((rdOut t).m.getD dfltRdReq j.val).rready) := fun t => by
    have hD := qOssPxbar2x15Full_outAt_decomposes st0 inputs t
    change outAt t = combinePxbar2x15Out _ (rdOut t) at hD
    rw [hD]; unfold combinePxbar2x15Out; refine ⟨rfl, rfl, rfl, fun j => ?_⟩
    rw [qvec_getD_ofFn]; dsimp only [dfltRdReq]; exact ⟨rfl, rfl⟩
  have hMGet : ∀ t (j : Nat), j < 15 →
      (rdIns t).m.getD dfltRdRsp j =
        { arready := ((inputs t).m.getD axilRspZero j).arready
        , r := ((inputs t).m.getD axilRspZero j).r } := fun t j hj => by
    unfold rdIns pxbar2x15InToRd; dsimp only
    rw [qvec_getD_map _ _ axilRspZero dfltRdRsp j hj]
  have hStSucc (t : Nat) : rdSt (t + 1) = (pxbar2x15RdStepCore (rdSt t) (rdIns t)).1 :=
    rd_stateAt_succ _ _ t
  have hOutAt (t : Nat) : rdOut t = (pxbar2x15RdStepCore (rdSt t) (rdIns t)).2 :=
    rd_outAt_eq _ _ t
  have hSt0 : Pxbar2x15RdIdleInv (rdSt 0) := by
    simpa [rdSt, qseq_stateAt_zero, Pxbar2x15RdState.ofQ_toQ] using hIdle0.2
  have hC0 := rd2x15_step_c0 (rdSt 0) hSt0 addr (rdIns 0) (hRst 0 (by omega)) hS0C0.1 hS0C0.2
    (hS1 0 (by omega)).1 (hS1 0 (by omega)).2
  have hSt1 : RdPhase1 addr (rdSt 1) := by rw [hStSucc 0]; exact hC0.1
  have hO0 := hOutAt 0
  have hC1 := rd2x15_step_c1 (rdSt 1) addr hSt1 k hDec15 (rdIns 1) (hRst 1 (by omega))
    (hS0Idle 1 (by omega) (by omega)).2 (hS1 1 (by omega)).1 (hS1 1 (by omega)).2
  have hSt2 : RdPhase2 addr k (rdSt 2) := by rw [hStSucc 1]; exact hC1.1
  have hO1 := hOutAt 1
  have hC2 := rd2x15_step_c2 (rdSt 2) addr k hK hSt2 (rdIns 2) (hRst 2 (by omega))
    (hS0Idle 2 (by omega) (by omega)).2 (hS1 2 (by omega)).1 (hS1 2 (by omega)).2
  have hSt3 : RdPhase3 addr k (rdSt 3) := by rw [hStSucc 2]; exact hC2.1
  have hO2 := hOutAt 2
  have hC3 := rd2x15_step_c3 (rdSt 3) addr k hK hSt3 (rdIns 3) (hRst 3 (by omega))
    (hS0Idle 3 (by omega) (by omega)).2 (hS1 3 (by omega)).1 (hS1 3 (by omega)).2
  have hSt4 : RdPhase4 addr k (rdSt 4) := by rw [hStSucc 3]; exact hC3.1
  have hO3 := hOutAt 3
  have hMk4Ar : ((rdIns 4).m.getD dfltRdRsp k.toNat).arready = 1#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkAr
  have hMk4NoR : ((rdIns 4).m.getD dfltRdRsp k.toNat).r.valid = 0#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkNoR 4 (by omega) (by omega)
  have hC4 := rd2x15_step_c4 (rdSt 4) addr k hK hSt4 (rdIns 4) (hRst 4 (by omega))
    (hS0Idle 4 (by omega) (by omega)).2 (hS1 4 (by omega)).1 (hS1 4 (by omega)).2 hMk4Ar hMk4NoR
  have hSt5 : RdPhaseWait k (rdSt 5) := by rw [hStSucc 4]; exact hC4.1
  have hO4 := hOutAt 4
  have hWait : ∀ i, i ≤ w →
      RdPhaseWait k (rdSt (5 + i)) ∧
      (∀ t, 5 ≤ t → t < 5 + i →
        (rdOut t).s0.r.valid = 0#1 ∧ (rdOut t).s1.r.valid = 0#1 ∧
        (∀ j : Fin 15, ((rdOut t).m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
        (∀ j : Fin 15, j.val ≠ k.toNat → ((rdOut t).m.getD dfltRdReq j.val).rready = 0#1)) := by
    intro i; induction i with
    | zero => intro _; exact ⟨hSt5, fun _ _ h2 => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hStM, hPrev⟩
      have hNoRm : ((rdIns (5 + m)).m.getD dfltRdRsp k.toNat).r.valid = 0#1 := by
        rw [hMGet (5 + m) k.toNat hK]; exact hMkNoR (5 + m) (by omega) (by omega)
      have hStep := rd2x15_step_wait (rdSt (5 + m)) k hK hStM (rdIns (5 + m))
        (hRst (5 + m) (by omega)) (hS0Idle (5 + m) (by omega) (by omega)).1
        (hS0Idle (5 + m) (by omega) (by omega)).2
        (hS1 (5 + m) (by omega)).1 (hS1 (5 + m) (by omega)).2 hNoRm
      refine ⟨by rw [show 5 + (m + 1) = (5 + m) + 1 from by omega, hStSucc (5 + m)]; exact hStep.1,
        fun t ht1 ht2 => ?_⟩
      by_cases hEq : t = 5 + m
      · subst hEq; rw [hOutAt (5 + m)]; exact hStep.2
      · exact hPrev t ht1 (by omega)
  rcases hWait w (Nat.le_refl w) with ⟨hStW, hOW⟩
  have hMkRW : ((rdIns (5 + w)).m.getD dfltRdRsp k.toNat).r =
      { data := rdata, resp := rresp, valid := 1#1 } := by
    rw [hMGet (5 + w) k.toNat hK]; exact hMkR
  have hCResp := rd2x15_step_resp (rdSt (5 + w)) k hK hStW rdata rresp (rdIns (5 + w))
    (hRst (5 + w) (by omega)) (hS0Idle (5 + w) (by omega) (by omega)).1
    (hS0Idle (5 + w) (by omega) (by omega)).2
    (hS1 (5 + w) (by omega)).1 (hS1 (5 + w) (by omega)).2 hMkRW
  have hStD : RdPhaseDeliv rdata rresp (rdSt (6 + w)) := by
    rw [show 6 + w = (5 + w) + 1 from by omega, hStSucc (5 + w)]; exact hCResp.1
  have hORespEq := hOutAt (5 + w)
  have hCDeliv := rd2x15_step_deliv (rdSt (6 + w)) rdata rresp hStD (rdIns (6 + w))
    (hRst (6 + w) (by omega)) (hS0Idle (6 + w) (by omega) (by omega)).1
    (hS0Idle (6 + w) (by omega) (by omega)).2
    (hS1 (6 + w) (by omega)).1 (hS1 (6 + w) (by omega)).2
  have hStFinalRd : Pxbar2x15RdIdleInv (rdSt (7 + w)) := by
    rw [show 7 + w = (6 + w) + 1 from by omega, hStSucc (6 + w)]; exact hCDeliv.1
  have hODelivEq := hOutAt (6 + w)
  have hStFinalWr : Pxbar2x15WrIdleInv (Pxbar2x15WrState.ofQ
      (qOssPxbar2x15FullWr.stateAt st0.wr.toQ (fun i => (pxbar2x15InToWr (inputs i)).toQ) (7 + w)))
      := pxbar2x15Wr_quiescent_stateAt st0.wr hIdle0.1 (fun i => pxbar2x15InToWr (inputs i)) (7 + w)
        fun t ht => ⟨hRst t (by omega), hWrQ t (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hOutEq 0).1, hO0]; exact hC0.2.1
  · rw [((hOutEq 4).2.2.2 ⟨k.toNat, hK⟩).1, hO4]; exact hC4.2.2.2.1
  · intro t ht hne
    rw [((hOutEq t).2.2.2 ⟨k.toNat, hK⟩).1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hC0.2.2.2.2 ⟨k.toNat, hK⟩).1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hC1.2.2.2 ⟨k.toNat, hK⟩).1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hC2.2.2.2 ⟨k.toNat, hK⟩).1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hC3.2.2.2 ⟨k.toNat, hK⟩).1
          · by_cases hR : t = 5 + w
            · subst hR; rw [hORespEq]; exact hCResp.2.2.2.2.1 ⟨k.toNat, hK⟩
            · by_cases hD : t = 6 + w
              · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2.2 ⟨k.toNat, hK⟩).1
              · exact (hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩
  · intro t ht j hj
    rw [((hOutEq t).2.2.2 j).1, ((hOutEq t).2.2.2 j).2]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.2.2 j
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.2.2 j
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.2.2 j
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.2.2 j
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.2.2.2 j hj
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact ⟨hCResp.2.2.2.2.1 j, hCResp.2.2.2.2.2 j hj⟩
              · by_cases hD : t = 6 + w
                · subst hD; rw [hODelivEq]; exact hCDeliv.2.2.2 j
                · exact ⟨(hOW t (by omega) (by omega)).2.2.1 j,
                         (hOW t (by omega) (by omega)).2.2.2 j hj⟩
  · intro t ht
    rw [(hOutEq t).2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.1
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact hCResp.2.1
              · exact (hOW t (by omega) (by omega)).1
  · rw [((hOutEq (5 + w)).2.2.2 ⟨k.toNat, hK⟩).2, hORespEq]; exact hCResp.2.2.2.1
  · rw [(hOutEq (6 + w)).2.1, hODelivEq]; exact hCDeliv.2.1
  · intro t ht
    rw [(hOutEq t).2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.2.1
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact hCResp.2.2.1
              · by_cases hD : t = 6 + w
                · subst hD; rw [hODelivEq]; exact hCDeliv.2.2.1
                · exact (hOW t (by omega) (by omega)).2.1
  · rw [qOssPxbar2x15Full_stateAt_decomposes st0 inputs (7 + w)]
    exact ⟨hStFinalWr, hStFinalRd⟩

end

/-! ## 2. Exact `2×15` BIO Write Trajectory, Conservation & Inductive Idle Preservation -/

private def WrS0RegLatched (addr data : BitVec 32) (strb : BitVec 4)
    (sr : PxbarSlaveRegWrState) : Prop :=
  sr.aw.s_axil_aready_reg = 0#1 ∧ sr.aw.m_axil_avalid_reg = 1#1 ∧ sr.aw.m_axil_aaddr_reg = addr ∧
  sr.w.s_axil_wready_reg = 1#1 ∧ sr.w.m_axil_wvalid_reg = 1#1 ∧
  sr.w.m_axil_wdata_reg = data ∧ sr.w.m_axil_wstrb_reg = strb ∧
  sr.w.temp_m_axil_wvalid_reg = 0#1 ∧
  sr.b.m_axil_bready_reg = 1#1 ∧ sr.b.s_axil_bvalid_reg = 0#1

private def WrS0Latched (addr data : BitVec 32) (strb : BitVec 4) (s : PxbarSlaveWrState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧ PxbarAddrWrIdleInv s.sAddr ∧ PxbarWrSlaveWIdleInv s.sWCtl ∧
  WrS0RegLatched addr data strb s.sReg

private def WrS0Decoded (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (s : PxbarSlaveWrState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧
  s.sAddr = { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
            , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
            , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 } ∧
  PxbarWrSlaveWIdleInv s.sWCtl ∧ WrS0RegLatched addr data strb s.sReg

private def WrS0Pushed (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (s : PxbarSlaveWrState) : Prop :=
  SFifoPushed k s.sFifo ∧
  s.sAddr = { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
            , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
            , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 } ∧
  s.sWCtl = { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 } ∧
  WrS0RegLatched addr data strb s.sReg

private def WrS0Popped (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (s : PxbarSlaveWrState) : Prop :=
  SFifoPopped k s.sFifo ∧
  (s.sAddr.state_reg = 0#1 ∧ s.sAddr.s_axil_aready_reg = 1#1 ∧
   s.sAddr.m_axil_avalid_reg = 0#1 ∧ s.sAddr.m_wc_valid_reg = 0#1 ∧
   s.sAddr.m_rc_valid_reg = 0#1) ∧
  s.sWCtl = { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 } ∧
  WrS0RegLatched addr data strb s.sReg

private def WrS0Waiting (k : BitVec 4) (s : PxbarSlaveWrState) : Prop :=
  SFifoPopped k s.sFifo ∧ PxbarAddrWrIdleInv s.sAddr ∧ PxbarWrSlaveWIdleInv s.sWCtl ∧
  PxbarSlaveRegWrIdleInv s.sReg

private def WrS0Delivering (bresp : BitVec 2) (s : PxbarSlaveWrState) : Prop :=
  PxbarSlaveFifoIdleInv s.sFifo ∧ PxbarAddrWrIdleInv s.sAddr ∧ PxbarWrSlaveWIdleInv s.sWCtl ∧
  s.sReg.aw.s_axil_aready_reg = 1#1 ∧ s.sReg.aw.m_axil_avalid_reg = 0#1 ∧
  s.sReg.w.s_axil_wready_reg = 1#1 ∧ s.sReg.w.m_axil_wvalid_reg = 0#1 ∧
  s.sReg.w.temp_m_axil_wvalid_reg = 0#1 ∧
  s.sReg.b.m_axil_bready_reg = 0#1 ∧ s.sReg.b.s_axil_bvalid_reg = 1#1 ∧
  s.sReg.b.s_axil_bresp_reg = bresp

private def WrOtherMIdle (k : BitVec 4) (m : QVec PxbarMasterWrS2State 15) : Prop :=
  ∀ j : Fin 15, j.val ≠ k.toNat →
    PxbarMasterWrS2IdleInv (m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)

private def WrPhase1 (addr data : BitVec 32) (strb : BitVec 4) (st : Pxbar2x15WrState) : Prop :=
  WrS0Latched addr data strb st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterWrS2IdleInv (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)

private def WrPhase2 (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (st : Pxbar2x15WrState) : Prop :=
  WrS0Decoded addr data strb k st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterWrS2IdleInv (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)

private def WrPhase3 (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (st : Pxbar2x15WrState) : Prop :=
  WrS0Pushed addr data strb k st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  PxbarMasterWrS2Granted (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat) ∧ WrOtherMIdle k st.m

private def WrPhase4 (addr data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (st : Pxbar2x15WrState) : Prop :=
  WrS0Popped addr data strb k st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  PxbarMasterWrS2LaunchedAw addr (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat) ∧
  WrOtherMIdle k st.m

private def WrPhase5 (data : BitVec 32) (strb : BitVec 4) (k : BitVec 4)
    (st : Pxbar2x15WrState) : Prop :=
  WrS0Waiting k st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  PxbarMasterWrS2LaunchedW data strb (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat) ∧
  WrOtherMIdle k st.m

private def WrPhaseWait (k : BitVec 4) (st : Pxbar2x15WrState) : Prop :=
  WrS0Waiting k st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  PxbarMasterWrS2Waiting (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat) ∧ WrOtherMIdle k st.m

private def WrPhaseDeliv (bresp : BitVec 2) (st : Pxbar2x15WrState) : Prop :=
  WrS0Delivering bresp st.s0 ∧ PxbarSlaveWrIdleInv st.s1 ∧
  ∀ j : Fin 15, PxbarMasterWrS2IdleInv (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)

private theorem wr2x15_step_c0 (st : Pxbar2x15WrState) (hIdle : Pxbar2x15WrIdleInv st)
    (addr data : BitVec 32) (strb : BitVec 4) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw = { addr := addr, valid := 1#1 })
    (hS0W : inp.s0.w = { data := data, strb := strb, valid := 1#1 })
    (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhase1 addr data strb res.1 ∧
    res.2.s0.awready = 1#1 ∧ res.2.s0.wready = 1#1 ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1 := fun j => by
    have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val) (hIdle.2.2 j)
      st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
      st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
      st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hIdle.1.1.2.1, hIdle.1.2.1.2.2.1, hIdle.1.2.2.2.2.2.2.1,
        hIdle.2.1.1.2.1, hIdle.2.1.2.1.2.2.1, hIdle.2.1.2.2.2.2.2.2.1, BitVec.zero_and]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hS1 := fun a w b =>
    wr_slave_quiescent_step st.s1 hIdle.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), PxbarSlaveWrIdleInv s0 → ∀ awrV wrV bvV,
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Latched addr data strb r.1 ∧
      r.2.awready = 1#1 ∧ r.2.wready = 1#1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩,
      ⟨ws, wd, wv⟩, ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, ⟨hWd, hWv⟩,
      ⟨hAwR, hAwV, hWR, hWVal, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    subst hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := awA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const awA)).interp.1 (qDecodeAddr15 (.const awA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨1#1, awA, 0#1⟩, w := ⟨1#1, wD, wS, 0#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := mux15Spec ws wrV 0#1 ||| 0#1
             , b := { resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltWrRsp).b.resp
                    , valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    generalize mux15Spec ws wrV 0#1 = mWr
    rcases bv1_cases mWr with rfl | rfl <;>
      simp only [WrS0Latched, WrS0RegLatched, PxbarSlaveFifoIdleInv, PxbarAddrWrIdleInv,
        PxbarWrSlaveWIdleInv, hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec,
        hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
        show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
        Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hIdle.1 _ _ _).1, (hS1 _ _ _).1,
      fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hIdle.1 _ _ _).2.1, (hS0 st.s0 hIdle.1 _ _ _).2.2.1,
    (hS0 st.s0 hIdle.1 _ _ _).2.2.2, (hS1 _ _ _).2.2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2⟩

private theorem wr2x15_step_c1 (st : Pxbar2x15WrState) (addr data : BitVec 32) (strb : BitVec 4)
    (hPh : WrPhase1 addr data strb st) (k : BitVec 4)
    (hDec : (qDecodeAddr15 (.const addr)).interp = (1#1, k)) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhase2 addr data strb k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
      (PxbarMasterWrS2Out.ofQ r.2).int_wrdy0 = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1 := fun j => by
    have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val) (hPh.2.2 j)
      st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
      st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
      st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.2.1.2.2.1, hPh.1.2.2.1.2,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1, BitVec.zero_and, BitVec.and_zero]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hWr0 : ∀ sel, mux15Spec sel (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_wrdy0) 0#1 = 0#1 := fun sel =>
    mux15Spec_ofFn_const sel _ 0#1 0#1 fun j => (hM j).2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Latched addr data strb s0 →
      ∀ awrV wrV bvV, (∀ sel, mux15Spec sel wrV 0#1 = 0#1) →
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Decoded addr data strb k r.1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV hW0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩,
      ⟨ws, wd, wv⟩, ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, ⟨hWd, hWv⟩,
      ⟨hAwR, hAwV, hAwA, hWR, hWVal, hWD, hWS, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv
    simp only at hAwR hAwV hAwA hWR hWVal hWD hWS hWTv hBMr hBV
    subst awA wD wS
    subst hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl 1#1 k hDec
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨0#1, addr, 1#1⟩, w := ⟨1#1, data, strb, 1#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltWrRsp).b.resp
                    , valid := 0#1 } } } rfl
    simp only [hW0 ws, BitVec.zero_and, BitVec.and_zero, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      Bool.false_eq_true, ite_false, show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [WrS0Decoded, WrS0RegLatched, PxbarSlaveFifoIdleInv, PxbarWrSlaveWIdleInv,
      hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _ hWr0).1, (hS1 _ _ _).1,
      fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _ _ hWr0).2, (hS1 _ _ _).2.2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.2⟩

private theorem wr2x15_step_c2 (st : Pxbar2x15WrState) (addr data : BitVec 32) (strb : BitVec 4)
    (k : BitVec 4) (hK : k.toNat < 15) (hPh : WrPhase2 addr data strb k st) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhase3 addr data strb k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      (if j.val = k.toNat then PxbarMasterWrS2Granted (PxbarMasterWrS2State.ofQ r.1)
       else PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1)) ∧
      (PxbarMasterWrS2Out.ofQ r.2).int_awrdy0 = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).int_wrdy0 = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1 := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := addr, s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := data, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := strb, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := if j.val = k.toNat then 1#1 else 0#1, int_awval1 := 0#1
        , int_wval0 := 0#1, int_wval1 := 0#1, int_brdy0 := 0#1, int_brdy1 := 0#1
        , m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.2.1, hPh.1.2.2.1.2, hPh.1.2.2.2.2.2.1,
        hPh.1.2.2.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.2.1, hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1,
        hPh.2.1.2.2.2.2.2.2.1, bv4_eq_one_or_zero, BitVec.zero_and, BitVec.and_zero]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_grant (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat)
        (hPh.2.2 ⟨k.toNat, hK⟩) addr data st.s1.sReg.aw.m_axil_aaddr_reg
        st.s1.sReg.w.m_axil_wdata_reg strb st.s1.sReg.w.m_axil_wstrb_reg
        (inp.m.getD dfltWrRsp k.toNat)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val) (hPh.2.2 j)
        addr st.s1.sReg.aw.m_axil_aaddr_reg data st.s1.sReg.w.m_axil_wdata_reg
        strb st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hAwK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_awrdy0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]; exact (hM ⟨k.toNat, hK⟩).2.1
  have hWr0 : ∀ sel, mux15Spec sel (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_wrdy0) 0#1 = 0#1 := fun sel =>
    mux15Spec_ofFn_const sel _ 0#1 0#1 fun j => (hM j).2.2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Decoded addr data strb k s0 →
      ∀ awrV wrV bvV, mux15Spec k awrV 0#1 = 0#1 → (∀ sel, mux15Spec sel wrV 0#1 = 0#1) →
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Pushed addr data strb k r.1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV hA0 hW0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, sa, ⟨ws, wd, wv⟩,
      ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, hSa, ⟨hWd, hWv⟩,
      ⟨hAwR, hAwV, hAwA, hWR, hWVal, hWD, hWS, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hRdv hHf hSa hWd hWv hAwR hAwV hAwA hWR hWVal hWD hWS hWTv hBMr hBV
    subst awA wD wS; subst hPtr hRdv hHf hSa hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    have hGetFs := qvec_getD_set_eq fs 0#4 k (wp.extractLsb' 0 5).toNat (wp.extractLsb' 0 5).isLt
    have hGetFd := qvec_getD_set_eq fd 0#1 0#1 (wp.extractLsb' 0 5).toNat (wp.extractLsb' 0 5).isLt
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
      , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 1#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨0#1, addr, 1#1⟩, w := ⟨1#1, data, strb, 1#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltWrRsp).b.resp
                    , valid := 0#1 } } } rfl
    simp only [hA0, hW0 ws, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [WrS0Pushed, WrS0RegLatched, SFifoPushed, hS0W, hS0Br, wSkidSliceSpec,
      bSimpleSliceSpec, hGetFs, hGetFd, hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _ hAwK hWr0).1, (hS1 _ _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ _ hAwK hWr0).2, (hS1 _ _ _).2.2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.2.2⟩
  · rw [qvec_getD_ofFn (masterWrS2Idle 0#32 0#32 0#4) _ ⟨k.toNat, hK⟩]
    simpa using (hM ⟨k.toNat, hK⟩).1
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).1

private theorem wr2x15_step_c3 (st : Pxbar2x15WrState) (addr data : BitVec 32) (strb : BitVec 4)
    (k : BitVec 4) (hK : k.toNat < 15) (hPh : WrPhase3 addr data strb k st) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhase4 addr data strb k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      (if j.val = k.toNat then PxbarMasterWrS2LaunchedAw addr (PxbarMasterWrS2State.ofQ r.1)
       else PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1)) ∧
      (PxbarMasterWrS2Out.ofQ r.2).int_awrdy0 = (if j.val = k.toNat then 1#1 else 0#1) ∧
      (PxbarMasterWrS2Out.ofQ r.2).int_wrdy0 = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1 := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := addr, s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := data, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := strb, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := if j.val = k.toNat then 1#1 else 0#1, int_awval1 := 0#1
        , int_wval0 := if j.val = k.toNat then 1#1 else 0#1, int_wval1 := 0#1
        , int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.2.2.1, hPh.1.2.1, hPh.1.2.2.1, hPh.1.2.2.2.2.2.1,
        hPh.1.2.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1,
        bv4_eq_one_or_zero, BitVec.zero_and, BitVec.and_self]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_launch_aw (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat)
        hPh.2.2.1 addr data st.s1.sReg.aw.m_axil_aaddr_reg st.s1.sReg.w.m_axil_wdata_reg
        strb st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp k.toNat)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)
        (hPh.2.2.2 j hj) addr st.s1.sReg.aw.m_axil_aaddr_reg data st.s1.sReg.w.m_axil_wdata_reg
        strb st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hAwK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_awrdy0) 0#1 = 1#1 := by
    rw [mux15Spec_ofFn k hK]; simpa using (hM ⟨k.toNat, hK⟩).2.1
  have hWrK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_wrdy0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]; exact (hM ⟨k.toNat, hK⟩).2.2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Pushed addr data strb k s0 →
      ∀ awrV wrV bvV, mux15Spec k awrV 0#1 = 1#1 → mux15Spec k wrV 0#1 = 0#1 →
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Popped addr data strb k r.1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV hA1 hW0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, sa, wc,
      ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hSel, hDecF, hRdv, hHf⟩, hSa, hWc,
      ⟨hAwR, hAwV, hAwA, hWR, hWVal, hWD, hWS, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hSel hDecF hRdv hHf hSa hWc hAwR hAwV hAwA hWR hWVal hWD hWS hWTv hBMr hBV
    subst awA wD wS; subst hPtr hRdv hHf hSa hWc hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props rp
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
      , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 1#1, m_wc_ready := 0#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨rp + 1#6, rp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨0#1, addr, 1#1⟩, w := ⟨1#1, data, strb, 1#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltWrRsp).b.resp
                    , valid := 0#1 } } } rfl
    simp only [hA1, hW0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [WrS0Popped, WrS0RegLatched, SFifoPopped, hS0W, hS0Br, wSkidSliceSpec,
      bSimpleSliceSpec, hSel, hDecF, hWr.2.2.1, hWr.2.2.2.1, hWr.2.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _ hAwK hWrK).1, (hS1 _ _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ _ hAwK hWrK).2, (hS1 _ _ _).2.2.2,
    fun j => by rw [qvec_getD_ofFn]; exact (hM j).2.2.2⟩
  · rw [qvec_getD_ofFn (masterWrS2Idle 0#32 0#32 0#4) _ ⟨k.toNat, hK⟩]
    simpa using (hM ⟨k.toNat, hK⟩).1
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).1

private theorem wr2x15_step_c4 (st : Pxbar2x15WrState) (addr data : BitVec 32) (strb : BitVec 4)
    (k : BitVec 4) (hK : k.toNat < 15) (hPh : WrPhase4 addr data strb k st) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkAw : (inp.m.getD dfltWrRsp k.toNat).awready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhase5 data strb k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).aw = { addr := addr, valid := 1#1 } ∧
    (res.2.m.getD dfltWrReq k.toNat).w.valid = 0#1 ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      (if j.val = k.toNat then
        PxbarMasterWrS2LaunchedW data strb (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).int_wrdy0 = 1#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).int_bval0 = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw = { addr := addr, valid := 1#1 } ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1
       else
        PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1) := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := addr, s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := data, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := strb, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1
        , int_wval0 := if j.val = k.toNat then 1#1 else 0#1, int_wval1 := 0#1
        , int_brdy0 := if j.val = k.toNat then 1#1 else 0#1, int_brdy1 := 0#1
        , m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1, hPh.1.2.2.1,
        hPh.1.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.1,
        hPh.1.2.2.2.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1,
        bv4_eq_one_or_zero, BitVec.zero_and, BitVec.and_self]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_emit_aw_latch_w (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat)
        addr hPh.2.2.1 data addr st.s1.sReg.aw.m_axil_aaddr_reg st.s1.sReg.w.m_axil_wdata_reg
        strb st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp k.toNat) hMkAw hMkNoB
      exact ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)
        (hPh.2.2.2 j hj) addr st.s1.sReg.aw.m_axil_aaddr_reg data st.s1.sReg.w.m_axil_wdata_reg
        strb st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hWrK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_wrdy0) 0#1 = 1#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.1
  have hBvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_bval0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Popped addr data strb k s0 →
      ∀ awrV wrV bvV, mux15Spec k wrV 0#1 = 1#1 → mux15Spec k bvV 0#1 = 0#1 →
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Waiting k r.1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV hW1 hB0 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩, wc,
      ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, hWc,
      ⟨hAwR, hAwV, hAwA, hWR, hWVal, hWD, hWS, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWc
    simp only at hAwR hAwV hAwA hWR hWVal hWD hWS hWTv hBMr hBV
    subst rds awA wD wS
    subst hPtr hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWc hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step ⟨0#1, 1#1, ms, 0#1, dec, 0#1, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 0#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨0#1, addr, 1#1⟩, w := ⟨1#1, data, strb, 1#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 1#1, wready := 1#1
             , b := { resp := (mux15Spec k inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hW1, hB0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [WrS0Waiting, SFifoPopped, PxbarAddrWrIdleInv, PxbarWrSlaveWIdleInv,
      PxbarSlaveRegWrIdleInv, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec,
      hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _ hWrK hBvK).1, (hS1 _ _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 st.s0 hPh.1 _ _ _ hWrK hBvK).2, (hS1 _ _ _).2.2.2, ?_, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn (masterWrS2Idle 0#32 0#32 0#4) _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.1
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2.2.1
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2.2.2
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.2

private theorem wr2x15_step_s0_wait (s : PxbarSlaveWrState) (k : BitVec 4)
    (hWt : WrS0Waiting k s) (mRsps : QVec AxilWrRsp 15) (sIn : AxilWrReqNP)
    (awrV wrV bvV : QVec (BitVec 1) 15)
    (hAw : sIn.aw.valid = 0#1) (hW : sIn.w.valid = 0#1) (hBr : sIn.bready = 1#1)
    (hB0 : mux15Spec k bvV 0#1 = 0#1) :
    let r := stepSlaveWr15Spec 0#1 mRsps s sIn awrV wrV bvV
    WrS0Waiting k r.1 ∧ r.2.b.valid = 0#1 := by
  rcases s with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩,
    ⟨ws, wd, wv⟩, ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
  rcases hWt with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, ⟨hWd, hWv⟩,
    ⟨hAwR, hAwV, hWR, hWVal, hWTv, hBMr, hBV⟩⟩
  simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv
  simp only at hAwR hAwV hWR hWVal hWTv hBMr hBV
  subst rds
  subst hPtr hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
  have hWr := bv6_wrap_props wp
  unfold stepSlaveWr15Spec; dsimp only
  have hA := leaf_addr15Wr_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1, 0#1⟩
    { rst := 0#1, s_axil_a := { addr := awA, valid := 0#1 }
    , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
    rfl (qDecodeAddr15 (.const awA)).interp.1 (qDecodeAddr15 (.const awA)).interp.2 rfl
  have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
    { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
  have hR := leaf_sRegWr_step
    { aw := ⟨1#1, awA, 0#1⟩, w := ⟨1#1, wD, wS, 0#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
    { rst := 0#1, s := sIn
    , m := { awready := 0#1, wready := mux15Spec ws wrV 0#1 ||| 0#1
           , b := { resp := (mux15Spec k mRsps dfltWrRsp).b.resp, valid := 0#1 } } } rfl
  simp only [hB0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
    show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
    show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
    Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
    show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
  rw [hA.1, hA.2, hF, hR.1, hR.2]
  rcases sIn with ⟨⟨sAwA, sAwV⟩, ⟨sWd, sWs, sWv⟩, sBr⟩
  simp only at hAw hW hBr; subst hAw hW hBr
  generalize mux15Spec ws wrV 0#1 = mWr
  rcases bv1_cases mWr with rfl | rfl <;>
    simp only [WrS0Waiting, SFifoPopped, PxbarAddrWrIdleInv, PxbarWrSlaveWIdleInv,
      PxbarSlaveRegWrIdleInv, wSkidSliceSpec, bSimpleSliceSpec,
      hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
      show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]

private theorem wr2x15_step_c5 (st : Pxbar2x15WrState) (data : BitVec 32) (strb : BitVec 4)
    (k : BitVec 4) (hK : k.toNat < 15) (hPh : WrPhase5 data strb k st) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkW : (inp.m.getD dfltWrRsp k.toNat).wready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhaseWait k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).aw.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).w = { data := data, strb := strb, valid := 1#1 } ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      (if j.val = k.toNat then
        PxbarMasterWrS2Waiting (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).int_bval0 = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w = { data := data, strb := strb, valid := 1#1 }
       else
        PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1) := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := if j.val = k.toNat then 1#1 else 0#1, int_brdy1 := 0#1
        , m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1,
        hPh.1.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1,
        bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_emit_w (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat) data strb
        hPh.2.2.1 st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg
        (inp.m.getD dfltWrRsp k.toNat) hMkW hMkNoB
      exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)
        (hPh.2.2.2 j hj) st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hBvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_bval0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 := fun a w => wr2x15_step_s0_wait st.s0 k hPh.1 inp.m inp.s0 a w _ hS0Aw hS0W hS0Br hBvK
  refine ⟨⟨(hS0 _ _).1, (hS1 _ _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 _ _).2, (hS1 _ _ _).2.2.2, ?_, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn (masterWrS2Idle 0#32 0#32 0#4) _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.1
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2.1
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.2.2
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.2

private theorem wr2x15_step_wait (st : Pxbar2x15WrState) (k : BitVec 4) (hK : k.toNat < 15)
    (hPh : WrPhaseWait k st) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let res := pxbar2x15WrStepCore st inp
    WrPhaseWait k res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      (if j.val = k.toNat then
        PxbarMasterWrS2Waiting (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).int_bval0 = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1
       else
        PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1) := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := if j.val = k.toNat then 1#1 else 0#1, int_brdy1 := 0#1
        , m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1,
        hPh.1.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1,
        bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_wait_or_ret (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat)
        hPh.2.2.1 st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg
        (inp.m.getD dfltWrRsp k.toNat)
      exact ⟨hL.1 hMkNoB, by rw [hL.2.2.2.2.2.2.1, hMkNoB], hL.2.2.2.2.2.2.2.1,
        hL.2.2.2.2.2.2.2.2.1⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)
        (hPh.2.2.2 j hj) st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hBvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_bval0) 0#1 = 0#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.2.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 := fun a w => wr2x15_step_s0_wait st.s0 k hPh.1 inp.m inp.s0 a w _ hS0Aw hS0W hS0Br hBvK
  refine ⟨⟨(hS0 _ _).1, (hS1 _ _ _).1, ?_, fun j hj => ?_⟩,
    (hS0 _ _).2, (hS1 _ _ _).2.2.2, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn (masterWrS2Idle 0#32 0#32 0#4) _ ⟨k.toNat, hK⟩]
    have hk := hM ⟨k.toNat, hK⟩; simp only [↓reduceIte] at hk; exact hk.1
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.1
  · rw [qvec_getD_ofFn]
    by_cases hj : j.val = k.toNat
    · have h := hM j; simp only [ite_eq_left hj] at h; exact h.2.2
    · have h := hM j; simp only [ite_eq_right hj] at h; exact ⟨h.2.1, h.2.2.1⟩
  · rw [qvec_getD_ofFn]; have h := hM j; simp only [hj, ↓reduceIte] at h; exact h.2.2.2

private theorem wr2x15_step_resp (st : Pxbar2x15WrState) (k : BitVec 4) (hK : k.toNat < 15)
    (hPh : WrPhaseWait k st) (bresp : BitVec 2) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkB : (inp.m.getD dfltWrRsp k.toNat).b = { resp := bresp, valid := 1#1 }) :
    let res := pxbar2x15WrStepCore st inp
    WrPhaseDeliv bresp res.1 ∧ res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).bready = 1#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hMkBv : (inp.m.getD dfltWrRsp k.toNat).b.valid = 1#1 := by rw [hMkB]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (if j.val = k.toNat then
        (PxbarMasterWrS2Out.ofQ r.2).int_bval0 = 1#1 ∧
        (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 1#1
       else (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1) := fun j => by
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := if j.val = k.toNat then 1#1 else 0#1, int_brdy1 := 0#1
        , m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.1.2.2.2.1, hPh.1.2.1.2.2.1,
        hPh.1.2.2.2.2.2.2.1, hPh.1.2.2.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1,
        bv4_eq_one_or_zero, BitVec.zero_and]
      by_cases hj : j.val = k.toNat <;> simp [hj]
    rw [hEq]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_wait_or_ret (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) k.toNat)
        hPh.2.2.1 st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg
        (inp.m.getD dfltWrRsp k.toNat)
      exact ⟨hL.2.1 hMkBv, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1,
        by rw [hL.2.2.2.2.2.2.1, hMkBv], hL.2.2.2.2.2.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val)
        (hPh.2.2.2 j hj) st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
        st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
        st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
      exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hBvK : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_bval0) 0#1 = 1#1 := by
    rw [mux15Spec_ofFn k hK]
    have hk := (hM ⟨k.toNat, hK⟩).2.2.2; simp only [↓reduceIte] at hk; exact hk.1
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Waiting k s0 →
      ∀ awrV wrV bvV, mux15Spec k bvV 0#1 = 1#1 →
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      WrS0Delivering bresp r.1 ∧ r.2.b.valid = 0#1 := fun s0 h0 awrV wrV bvV hB1 => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩,
      ⟨ws, wd, wv⟩, ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRds, hRdd, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, ⟨hWd, hWv⟩,
      ⟨hAwR, hAwV, hWR, hWVal, hWTv, hBMr, hBV⟩⟩
    simp only at hPtr hRds hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv
    simp only at hAwR hAwV hWR hWVal hWTv hBMr hBV
    subst rds
    subst hPtr hRdd hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    have hMuxB : (mux15Spec k inp.m dfltWrRsp).b = { resp := bresp, valid := 1#1 } := by
      rw [mux15Spec_lt k hK]; exact hMkB
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := awA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const awA)).interp.1 (qDecodeAddr15 (.const awA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, k, 0#1, 1#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 1#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨1#1, awA, 0#1⟩, w := ⟨1#1, wD, wS, 0#1, wTd, wTs, 0#1⟩, b := ⟨1#1, bRs, 0#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := mux15Spec ws wrV 0#1 ||| 0#1
             , b := { resp := bresp, valid := 1#1 } } } rfl
    simp only [hB1, hMuxB, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    generalize mux15Spec ws wrV 0#1 = mWr
    rcases bv1_cases mWr with rfl | rfl <;>
      simp only [WrS0Delivering, PxbarSlaveFifoIdleInv, PxbarAddrWrIdleInv, PxbarWrSlaveWIdleInv,
        hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, hWr.1, hWr.2.1, hWr.2.2.2.2.1,
        hWr.2.2.2.2.2.1, show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
        Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.and_false, Bool.or_true, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _ hBvK).1, (hS1 _ _ _).1,
      fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _ _ hBvK).2, (hS1 _ _ _).2.2.2, ?_,
    fun j => by rw [qvec_getD_ofFn]; exact ⟨(hM j).2.1, (hM j).2.2.1⟩, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
    have hk := (hM ⟨k.toNat, hK⟩).2.2.2; simp only [↓reduceIte] at hk; exact hk.2
  · rw [qvec_getD_ofFn]; simpa [hj] using (hM j).2.2.2

private theorem wr2x15_step_deliv (st : Pxbar2x15WrState) (bresp : BitVec 2)
    (hPh : WrPhaseDeliv bresp st) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore st inp
    Pxbar2x15WrIdleInv res.1 ∧
    res.2.s0.b = { resp := bresp, valid := 1#1 } ∧
    res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  rw [hRst]
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2IdleInv (PxbarMasterWrS2State.ofQ r.1) ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.aw.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.w.valid = 0#1 ∧
      (PxbarMasterWrS2Out.ofQ r.2).m_req.bready = 0#1 := fun j => by
    have hL := leaf_mWrS2_idle (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val) (hPh.2.2 j)
      st.s0.sReg.aw.m_axil_aaddr_reg st.s1.sReg.aw.m_axil_aaddr_reg
      st.s0.sReg.w.m_axil_wdata_reg st.s1.sReg.w.m_axil_wdata_reg
      st.s0.sReg.w.m_axil_wstrb_reg st.s1.sReg.w.m_axil_wstrb_reg (inp.m.getD dfltWrRsp j.val)
    have hEq : mkMasterWrS2In 0#1 st.s0 st.s1 (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val) =
        { rst := 0#1, s0_awaddr := st.s0.sReg.aw.m_axil_aaddr_reg
        , s1_awaddr := st.s1.sReg.aw.m_axil_aaddr_reg
        , s0_wdata := st.s0.sReg.w.m_axil_wdata_reg, s1_wdata := st.s1.sReg.w.m_axil_wdata_reg
        , s0_wstrb := st.s0.sReg.w.m_axil_wstrb_reg, s1_wstrb := st.s1.sReg.w.m_axil_wstrb_reg
        , int_awval0 := 0#1, int_awval1 := 0#1, int_wval0 := 0#1, int_wval1 := 0#1
        , int_brdy0 := 0#1, int_brdy1 := 0#1, m_rsp := inp.m.getD dfltWrRsp j.val } := by
      simp [mkMasterWrS2In, hPh.1.1.2.1, hPh.1.2.1.2.2.1, hPh.1.2.2.2.2.2.2.1,
        hPh.2.1.1.2.1, hPh.2.1.2.1.2.2.1, hPh.2.1.2.2.2.2.2.2.1, BitVec.zero_and]
    rw [hEq]; exact ⟨hL.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2⟩
  have hS1 := fun a w b => wr_slave_quiescent_step st.s1 hPh.2.1 inp.m inp.s1 a w b hS1Aw hS1W hS1Br
  have hS0 : ∀ (s0 : PxbarSlaveWrState), WrS0Delivering bresp s0 → ∀ awrV wrV bvV,
      let r := stepSlaveWr15Spec 0#1 inp.m s0 inp.s0 awrV wrV bvV
      PxbarSlaveWrIdleInv r.1 ∧ r.2.b = { resp := bresp, valid := 1#1 } :=
    fun s0 h0 awrV wrV bvV => by
    rcases s0 with ⟨⟨wp, rp, fs, fd, rds, rdd, rdv, hf⟩, ⟨sr, ar, ms, mav, dec, wcv, rcv⟩,
      ⟨ws, wd, wv⟩, ⟨⟨awR, awA, awV⟩, ⟨wR, wD, wS, wVal, wTd, wTs, wTv⟩, ⟨bMr, bRs, bV⟩⟩⟩
    rcases h0 with ⟨⟨hPtr, hRdv, hHf⟩, ⟨hSr, hAr, hMav, hWcv, hRcv⟩, ⟨hWd, hWv⟩,
      hAwR, hAwV, hWR, hWVal, hWTv, hBMr, hBV, hBRs⟩
    simp only at hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv
    simp only at hAwR hAwV hWR hWVal hWTv hBMr hBV hBRs
    subst bRs
    subst hPtr hRdv hHf hSr hAr hMav hWcv hRcv hWd hWv hAwR hAwV hWR hWVal hWTv hBMr hBV
    have hWr := bv6_wrap_props wp
    unfold stepSlaveWr15Spec; dsimp only
    have hA := leaf_addr15Wr_step ⟨0#1, 0#1, ms, 0#1, dec, 0#1, 0#1⟩
      { rst := 0#1, s_axil_a := { addr := awA, valid := 0#1 }
      , m_axil_aready := mux15Spec ms awrV 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const awA)).interp.1 (qDecodeAddr15 (.const awA)).interp.2 rfl
    have hF := leaf_sFifo_step ⟨wp, wp, fs, fd, rds, rdd, 0#1, 0#1⟩
      { rst := 0#1, wr_en := 0#1, wr_sel := ms, wr_dec := dec, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      { aw := ⟨1#1, awA, 0#1⟩, w := ⟨1#1, wD, wS, 0#1, wTd, wTs, 0#1⟩, b := ⟨0#1, bresp, 1#1⟩ }
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := mux15Spec ws wrV 0#1 ||| 0#1
             , b := { resp := if rdd == 1#1 then 3#2 else (mux15Spec rds inp.m dfltWrRsp).b.resp
                    , valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    generalize mux15Spec ws wrV 0#1 = mWr
    rcases bv1_cases mWr with rfl | rfl <;>
      simp only [PxbarSlaveWrIdleInv, PxbarSlaveFifoIdleInv, PxbarAddrWrIdleInv,
        PxbarWrSlaveWIdleInv, PxbarSlaveRegWrIdleInv, hS0Aw, hS0W, hS0Br, wSkidSliceSpec,
        bSimpleSliceSpec, hWr.1, hWr.2.1, hWr.2.2.2.2.1, hWr.2.2.2.2.2.1,
        show (0#1 == 1#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
        Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.and_false, Bool.or_true, Bool.or_false, quartz_simp, ite_true, ite_false, and_self]
  refine ⟨⟨(hS0 st.s0 hPh.1 _ _ _).1, (hS1 _ _ _).1,
      fun j => by rw [qvec_getD_ofFn]; exact (hM j).1⟩,
    (hS0 st.s0 hPh.1 _ _ _).2, (hS1 _ _ _).2.2.2, fun j => by rw [qvec_getD_ofFn]; exact (hM j).2⟩

public section

/-- **Exact `4,892`-FF `qOssPxbar2x15Full` BIO Write Routing, Zero-Crosstalk, Ordering & Inductive
Idle Preservation Theorem (`<= std3`):** Starting from **ANY** idle state `st0 : Pxbar2x15State`
satisfying `Pxbar2x15IdleInv st0` (arbitrary 6-bit wraparound FIFO pointers, arbitrary round-robin
`mask_reg`, arbitrary idle latches), under single-outstanding `p_axil` (`s0`) write traffic with
`dma_axil` (`s1`) and the read channel quiescent (`A3 SoleBioHost`), for any BIO write `(addr,
data, strb)` decoding to `port` (`k = bioPortPxbar15Slot port ∈ [2..10]`), any wait count `w : Nat`,
and arbitrary interfering responses on all 14 other master ports:
1. `s0.awready = 1` and `s0.wready = 1` at cycle 0.
2. `m[k].aw = { addr, 1 }` at cycle 4 (`0` at all other cycles `t ≤ 7 + w`) and
   `m[k].w = { data, strb, 1 }` at cycle 5 (`0` at all other cycles `t ≤ 7 + w`).
3. Zero crosstalk: all 14 other master ports `j ≠ k` have `m[j].aw.valid = 0`, `m[j].w.valid = 0`,
   and `m[j].bready = 0` at EVERY cycle `t ≤ 7 + w`.
4. Strict response ordering: `s0.b.valid = 0` at EVERY cycle `t < 7 + w` (strictly after `m[k].b`
   is accepted at cycle `6 + w` with `m[k].bready = 1`), and `s0.b = { bresp, 1 }` at cycle `7 + w`.
5. `s1.b.valid = 0` at every cycle `t ≤ 7 + w`.
6. **Inductive idle return:** post-transaction state at cycle `8 + w` satisfies `Pxbar2x15IdleInv`
   (with advanced 6-bit wraparound pointers on `s0` and `m[k]` and updated `m[k].arb.mask_reg`). -/
theorem qOssPxbar2x15Full_bio_write_exact
    (st0 : Pxbar2x15State) (hIdle0 : Pxbar2x15IdleInv st0)
    (addr data : BitVec 32) (strb : BitVec 4) (bresp : BitVec 2)
    (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off))
    (inputs : Nat → Pxbar2x15In)
    (hRst : ∀ t, t ≤ 7 + w → (inputs t).rst = 0#1)
    (hS1 : ∀ t, t ≤ 7 + w →
      (inputs t).s1.aw.valid = 0#1 ∧ (inputs t).s1.w.valid = 0#1 ∧ (inputs t).s1.bready = 1#1)
    (hS0C0 : (inputs 0).s0.aw = { addr := addr, valid := 1#1 } ∧
             (inputs 0).s0.w = { data := data, strb := strb, valid := 1#1 } ∧
             (inputs 0).s0.bready = 1#1)
    (hS0Idle : ∀ t, 1 ≤ t → t ≤ 7 + w →
      (inputs t).s0.aw.valid = 0#1 ∧ (inputs t).s0.w.valid = 0#1 ∧ (inputs t).s0.bready = 1#1)
    (hRdQ : ∀ t, t ≤ 7 + w →
      (inputs t).s0.ar.valid = 0#1 ∧ (inputs t).s0.rready = 1#1 ∧
      (inputs t).s1.ar.valid = 0#1 ∧ (inputs t).s1.rready = 1#1)
    (hMkAw : ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).awready = 1#1)
    (hMkW : ((inputs 5).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).wready = 1#1)
    (hMkNoB : ∀ t, 4 ≤ t → t < 6 + w →
      ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b.valid = 0#1)
    (hMkB : ((inputs (6 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b =
      { resp := bresp, valid := 1#1 }) :
    let k := bioPortPxbar15Slot port
    let outAt (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt st0.toQ (fun i => (inputs i).toQ) t)
    (outAt 0).s0.awready = 1#1 ∧ (outAt 0).s0.wready = 1#1 ∧
    ((outAt 4).m.getD axilReqNPZero k.toNat).aw = { addr := addr, valid := 1#1 } ∧
    ((outAt 5).m.getD axilReqNPZero k.toNat).w = { data := data, strb := strb, valid := 1#1 } ∧
    (∀ t, t ≤ 7 + w → t ≠ 4 → ((outAt t).m.getD axilReqNPZero k.toNat).aw.valid = 0#1) ∧
    (∀ t, t ≤ 7 + w → t ≠ 5 → ((outAt t).m.getD axilReqNPZero k.toNat).w.valid = 0#1) ∧
    (∀ t, t ≤ 7 + w → ∀ j : Fin 15, j.val ≠ k.toNat →
      ((outAt t).m.getD axilReqNPZero j.val).aw.valid = 0#1 ∧
      ((outAt t).m.getD axilReqNPZero j.val).w.valid = 0#1 ∧
      ((outAt t).m.getD axilReqNPZero j.val).bready = 0#1) ∧
    (∀ t, t < 7 + w → (outAt t).s0.b.valid = 0#1) ∧
    ((outAt (6 + w)).m.getD axilReqNPZero k.toNat).bready = 1#1 ∧
    (outAt (7 + w)).s0.b = { resp := bresp, valid := 1#1 } ∧
    (∀ t, t ≤ 7 + w → (outAt t).s1.b.valid = 0#1) ∧
    Pxbar2x15IdleInv (Pxbar2x15State.ofQ
      (qOssPxbar2x15Full.stateAt st0.toQ (fun i => (inputs i).toQ) (8 + w))) := by
  intro k outAt
  have hK : k.toNat < 15 := by
    have hb := bioPortPxbar15Slot_bounds port; change (bioPortPxbar15Slot port).toNat < 15; omega
  have hDec15 : (qDecodeAddr15 (.const addr)).interp = (1#1, k) :=
    (decodeBioPort_pxbar_exact addr port off hDec).2
  let wrIns (t : Nat) : Pxbar2x15WrIn := pxbar2x15InToWr (inputs t)
  let wrSt (t : Nat) : Pxbar2x15WrState :=
    Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt st0.wr.toQ (fun i => (wrIns i).toQ) t)
  let wrOut (t : Nat) : Pxbar2x15WrOut :=
    Pxbar2x15WrOut.ofQ (qOssPxbar2x15FullWr.outAt st0.wr.toQ (fun i => (wrIns i).toQ) t)
  have hOutEq : ∀ t, (outAt t).s0.awready = (wrOut t).s0.awready ∧
      (outAt t).s0.wready = (wrOut t).s0.wready ∧ (outAt t).s0.b = (wrOut t).s0.b ∧
      (outAt t).s1.b = (wrOut t).s1.b ∧
      (∀ j : Fin 15, ((outAt t).m.getD axilReqNPZero j.val).aw =
                       ((wrOut t).m.getD dfltWrReq j.val).aw ∧
                     ((outAt t).m.getD axilReqNPZero j.val).w =
                       ((wrOut t).m.getD dfltWrReq j.val).w ∧
                     ((outAt t).m.getD axilReqNPZero j.val).bready =
                       ((wrOut t).m.getD dfltWrReq j.val).bready) := fun t => by
    have hD := qOssPxbar2x15Full_outAt_decomposes st0 inputs t
    change outAt t = combinePxbar2x15Out (wrOut t) _ at hD
    rw [hD]; unfold combinePxbar2x15Out; refine ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩
    rw [qvec_getD_ofFn]; dsimp only [dfltWrReq]; exact ⟨rfl, rfl, rfl⟩
  have hMGet : ∀ t (j : Nat), j < 15 →
      (wrIns t).m.getD dfltWrRsp j =
        { awready := ((inputs t).m.getD axilRspZero j).awready
        , wready := ((inputs t).m.getD axilRspZero j).wready
        , b := ((inputs t).m.getD axilRspZero j).b } := fun t j hj => by
    unfold wrIns pxbar2x15InToWr; dsimp only
    rw [qvec_getD_map _ _ axilRspZero dfltWrRsp j hj]
  have hStSucc (t : Nat) : wrSt (t + 1) = (pxbar2x15WrStepCore (wrSt t) (wrIns t)).1 :=
    wr_stateAt_succ _ _ t
  have hOutAt (t : Nat) : wrOut t = (pxbar2x15WrStepCore (wrSt t) (wrIns t)).2 :=
    wr_outAt_eq _ _ t
  have hSt0 : Pxbar2x15WrIdleInv (wrSt 0) := by
    simpa [wrSt, qseq_stateAt_zero, Pxbar2x15WrState.ofQ_toQ] using hIdle0.1
  have hC0 := wr2x15_step_c0 (wrSt 0) hSt0 addr data strb (wrIns 0) (hRst 0 (by omega))
    hS0C0.1 hS0C0.2.1 hS0C0.2.2 (hS1 0 (by omega)).1 (hS1 0 (by omega)).2.1 (hS1 0 (by omega)).2.2
  have hSt1 : WrPhase1 addr data strb (wrSt 1) := by rw [hStSucc 0]; exact hC0.1
  have hO0 := hOutAt 0
  have hC1 := wr2x15_step_c1 (wrSt 1) addr data strb hSt1 k hDec15 (wrIns 1) (hRst 1 (by omega))
    (hS0Idle 1 (by omega) (by omega)).2.1 (hS0Idle 1 (by omega) (by omega)).2.2
    (hS1 1 (by omega)).1 (hS1 1 (by omega)).2.1 (hS1 1 (by omega)).2.2
  have hSt2 : WrPhase2 addr data strb k (wrSt 2) := by rw [hStSucc 1]; exact hC1.1
  have hO1 := hOutAt 1
  have hC2 := wr2x15_step_c2 (wrSt 2) addr data strb k hK hSt2 (wrIns 2) (hRst 2 (by omega))
    (hS0Idle 2 (by omega) (by omega)).2.1 (hS0Idle 2 (by omega) (by omega)).2.2
    (hS1 2 (by omega)).1 (hS1 2 (by omega)).2.1 (hS1 2 (by omega)).2.2
  have hSt3 : WrPhase3 addr data strb k (wrSt 3) := by rw [hStSucc 2]; exact hC2.1
  have hO2 := hOutAt 2
  have hC3 := wr2x15_step_c3 (wrSt 3) addr data strb k hK hSt3 (wrIns 3) (hRst 3 (by omega))
    (hS0Idle 3 (by omega) (by omega)).2.1 (hS0Idle 3 (by omega) (by omega)).2.2
    (hS1 3 (by omega)).1 (hS1 3 (by omega)).2.1 (hS1 3 (by omega)).2.2
  have hSt4 : WrPhase4 addr data strb k (wrSt 4) := by rw [hStSucc 3]; exact hC3.1
  have hO3 := hOutAt 3
  have hMk4Aw : ((wrIns 4).m.getD dfltWrRsp k.toNat).awready = 1#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkAw
  have hMk4NoB : ((wrIns 4).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkNoB 4 (by omega) (by omega)
  have hC4 := wr2x15_step_c4 (wrSt 4) addr data strb k hK hSt4 (wrIns 4) (hRst 4 (by omega))
    (hS0Idle 4 (by omega) (by omega)).2.1 (hS0Idle 4 (by omega) (by omega)).2.2
    (hS1 4 (by omega)).1 (hS1 4 (by omega)).2.1 (hS1 4 (by omega)).2.2 hMk4Aw hMk4NoB
  have hSt5 : WrPhase5 data strb k (wrSt 5) := by rw [hStSucc 4]; exact hC4.1
  have hO4 := hOutAt 4
  have hMk5W : ((wrIns 5).m.getD dfltWrRsp k.toNat).wready = 1#1 := by
    rw [hMGet 5 k.toNat hK]; exact hMkW
  have hMk5NoB : ((wrIns 5).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
    rw [hMGet 5 k.toNat hK]; exact hMkNoB 5 (by omega) (by omega)
  have hC5 := wr2x15_step_c5 (wrSt 5) data strb k hK hSt5 (wrIns 5) (hRst 5 (by omega))
    (hS0Idle 5 (by omega) (by omega)).1 (hS0Idle 5 (by omega) (by omega)).2.1
    (hS0Idle 5 (by omega) (by omega)).2.2
    (hS1 5 (by omega)).1 (hS1 5 (by omega)).2.1 (hS1 5 (by omega)).2.2 hMk5W hMk5NoB
  have hSt6 : WrPhaseWait k (wrSt 6) := by rw [hStSucc 5]; exact hC5.1
  have hO5 := hOutAt 5
  have hWait : ∀ i, i ≤ w →
      WrPhaseWait k (wrSt (6 + i)) ∧
      (∀ t, 6 ≤ t → t < 6 + i →
        (wrOut t).s0.b.valid = 0#1 ∧ (wrOut t).s1.b.valid = 0#1 ∧
        (∀ j : Fin 15, ((wrOut t).m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                       ((wrOut t).m.getD dfltWrReq j.val).w.valid = 0#1) ∧
        (∀ j : Fin 15, j.val ≠ k.toNat → ((wrOut t).m.getD dfltWrReq j.val).bready = 0#1)) := by
    intro i; induction i with
    | zero => intro _; exact ⟨hSt6, fun _ _ h2 => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hStM, hPrev⟩
      have hNoBm : ((wrIns (6 + m)).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
        rw [hMGet (6 + m) k.toNat hK]; exact hMkNoB (6 + m) (by omega) (by omega)
      have hStep := wr2x15_step_wait (wrSt (6 + m)) k hK hStM (wrIns (6 + m))
        (hRst (6 + m) (by omega)) (hS0Idle (6 + m) (by omega) (by omega)).1
        (hS0Idle (6 + m) (by omega) (by omega)).2.1 (hS0Idle (6 + m) (by omega) (by omega)).2.2
        (hS1 (6 + m) (by omega)).1 (hS1 (6 + m) (by omega)).2.1 (hS1 (6 + m) (by omega)).2.2 hNoBm
      refine ⟨by rw [show 6 + (m + 1) = (6 + m) + 1 from by omega, hStSucc (6 + m)]; exact hStep.1,
        fun t ht1 ht2 => ?_⟩
      by_cases hEq : t = 6 + m
      · subst hEq; rw [hOutAt (6 + m)]; exact hStep.2
      · exact hPrev t ht1 (by omega)
  rcases hWait w (Nat.le_refl w) with ⟨hStW, hOW⟩
  have hMkBW : ((wrIns (6 + w)).m.getD dfltWrRsp k.toNat).b = { resp := bresp, valid := 1#1 } := by
    rw [hMGet (6 + w) k.toNat hK]; exact hMkB
  have hCResp := wr2x15_step_resp (wrSt (6 + w)) k hK hStW bresp (wrIns (6 + w))
    (hRst (6 + w) (by omega)) (hS0Idle (6 + w) (by omega) (by omega)).1
    (hS0Idle (6 + w) (by omega) (by omega)).2.1 (hS0Idle (6 + w) (by omega) (by omega)).2.2
    (hS1 (6 + w) (by omega)).1 (hS1 (6 + w) (by omega)).2.1 (hS1 (6 + w) (by omega)).2.2 hMkBW
  have hStD : WrPhaseDeliv bresp (wrSt (7 + w)) := by
    rw [show 7 + w = (6 + w) + 1 from by omega, hStSucc (6 + w)]; exact hCResp.1
  have hORespEq := hOutAt (6 + w)
  have hCDeliv := wr2x15_step_deliv (wrSt (7 + w)) bresp hStD (wrIns (7 + w))
    (hRst (7 + w) (by omega)) (hS0Idle (7 + w) (by omega) (by omega)).1
    (hS0Idle (7 + w) (by omega) (by omega)).2.1 (hS0Idle (7 + w) (by omega) (by omega)).2.2
    (hS1 (7 + w) (by omega)).1 (hS1 (7 + w) (by omega)).2.1 (hS1 (7 + w) (by omega)).2.2
  have hStFinalWr : Pxbar2x15WrIdleInv (wrSt (8 + w)) := by
    rw [show 8 + w = (7 + w) + 1 from by omega, hStSucc (7 + w)]; exact hCDeliv.1
  have hODelivEq := hOutAt (7 + w)
  have hStFinalRd : Pxbar2x15RdIdleInv (Pxbar2x15RdState.ofQ
      (qOssPxbar2x15FullRd.stateAt st0.rd.toQ (fun i => (pxbar2x15InToRd (inputs i)).toQ) (8 + w)))
      := pxbar2x15Rd_quiescent_stateAt st0.rd hIdle0.2 (fun i => pxbar2x15InToRd (inputs i)) (8 + w)
        fun t ht => ⟨hRst t (by omega), hRdQ t (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hOutEq 0).1, hO0]; exact hC0.2.1
  · rw [(hOutEq 0).2.1, hO0]; exact hC0.2.2.1
  · rw [((hOutEq 4).2.2.2.2 ⟨k.toNat, hK⟩).1, hO4]; exact hC4.2.2.2.1
  · rw [((hOutEq 5).2.2.2.2 ⟨k.toNat, hK⟩).2.1, hO5]; exact hC5.2.2.2.2.1
  · intro t ht hne
    rw [((hOutEq t).2.2.2.2 ⟨k.toNat, hK⟩).1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hC0.2.2.2.2.2 ⟨k.toNat, hK⟩).1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hC1.2.2.2 ⟨k.toNat, hK⟩).1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hC2.2.2.2 ⟨k.toNat, hK⟩).1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hC3.2.2.2 ⟨k.toNat, hK⟩).1
          · by_cases h5 : t = 5
            · subst h5; rw [hO5]; exact hC5.2.2.2.1
            · by_cases hR : t = 6 + w
              · subst hR; rw [hORespEq]; exact (hCResp.2.2.2.2.1 ⟨k.toNat, hK⟩).1
              · by_cases hD : t = 7 + w
                · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2.2 ⟨k.toNat, hK⟩).1
                · exact ((hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩).1
  · intro t ht hne
    rw [((hOutEq t).2.2.2.2 ⟨k.toNat, hK⟩).2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hC0.2.2.2.2.2 ⟨k.toNat, hK⟩).2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hC1.2.2.2 ⟨k.toNat, hK⟩).2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hC2.2.2.2 ⟨k.toNat, hK⟩).2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hC3.2.2.2 ⟨k.toNat, hK⟩).2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.2.2.2.1
            · by_cases hR : t = 6 + w
              · subst hR; rw [hORespEq]; exact (hCResp.2.2.2.2.1 ⟨k.toNat, hK⟩).2
              · by_cases hD : t = 7 + w
                · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2.2 ⟨k.toNat, hK⟩).2.1
                · exact ((hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩).2
  · intro t ht j hj
    rw [((hOutEq t).2.2.2.2 j).1, ((hOutEq t).2.2.2.2 j).2.1, ((hOutEq t).2.2.2.2 j).2.2]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.2.2.2 j
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.2.2 j
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.2.2 j
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.2.2 j
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.2.2.2.2 j hj
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hC5.2.2.2.2.2 j hj
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]
                  exact ⟨(hCResp.2.2.2.2.1 j).1, (hCResp.2.2.2.2.1 j).2, hCResp.2.2.2.2.2 j hj⟩
                · by_cases hD : t = 7 + w
                  · subst hD; rw [hODelivEq]; exact hCDeliv.2.2.2 j
                  · exact ⟨((hOW t (by omega) (by omega)).2.2.1 j).1,
                           ((hOW t (by omega) (by omega)).2.2.1 j).2,
                           (hOW t (by omega) (by omega)).2.2.2 j hj⟩
  · intro t ht
    rw [(hOutEq t).2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.1
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hC5.2.1
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]; exact hCResp.2.1
                · exact (hOW t (by omega) (by omega)).1
  · rw [((hOutEq (6 + w)).2.2.2.2 ⟨k.toNat, hK⟩).2.2, hORespEq]; exact hCResp.2.2.2.1
  · rw [(hOutEq (7 + w)).2.2.1, hODelivEq]; exact hCDeliv.2.1
  · intro t ht
    rw [(hOutEq t).2.2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hC0.2.2.2.2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hC1.2.2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hC2.2.2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hC3.2.2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hC4.2.2.1
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hC5.2.2.1
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]; exact hCResp.2.2.1
                · by_cases hD : t = 7 + w
                  · subst hD; rw [hODelivEq]; exact hCDeliv.2.2.1
                  · exact (hOW t (by omega) (by omega)).2.1
  · rw [qOssPxbar2x15Full_stateAt_decomposes st0 inputs (8 + w)]
    exact ⟨hStFinalWr, hStFinalRd⟩

end

/-! ## 3. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar1x9Bio_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar1x9Bio_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x9Bio_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x9Bio_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x15Full_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x15Full_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.pxbar2x15ReadyState_idleInv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pxbar2x15ReadyState_idleInv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.decodeBioPort_pxbar_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeBioPort_pxbar_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x15Full_bio_read_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x15Full_bio_read_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x15Full_bio_write_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x15Full_bio_write_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
