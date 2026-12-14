/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.PxbarLeaves
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Open-Source `pxbar` BIO Routing, Zero-Crosstalk & Conservation Proofs (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Pxbar`)

Re-exports all synthesized `pxbar` Quartz RTL models (`qOssPxbar1x9Bio` `2,158` FF,
`qOssPxbar2x9Bio` `3,416` FF, `qOssPxbar2x15Full` `4,892` FF), exact `AmbaBus.decodeBioPort`
slot proofs (`decodeBioPort_pxbar_exact`), and channel decoupling theorems from
`OssBus.PxbarLeaves`, and proves exact BIO routing, zero-crosstalk, and strict `RVALID`/`BVALID`
response-ordering conservation theorems (`<= std3`) on `qOssPxbar2x15Full` (`4,892` FF) under
single-outstanding `p_axil` (`s0`) traffic with `dma_axil` (`s1`) quiescent (`A3 SoleBioHost`):
- `qOssPxbar2x15Full_bio_read_exact`
- `qOssPxbar2x15Full_bio_write_exact`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

/-! ## 1. Exact `2×15` BIO Read Trajectory & Conservation Theorem -/

private def sFifoPushed (k : BitVec 4) : PxbarSlaveFifoState :=
  { slaveFifoZero with
    fifo_wr_ptr_reg := 1#6, fifo_select := (QVec.replicate 32 0#4).set 0 k }

private def sFifoPopped (k : BitVec 4) : PxbarSlaveFifoState :=
  { sFifoPushed k with
    fifo_rd_ptr_reg := 1#6, fifo_rd_select_reg := k, fifo_rd_valid_reg := 1#1 }

private def sFifoDone (k : BitVec 4) : PxbarSlaveFifoState :=
  { sFifoPopped k with fifo_rd_valid_reg := 0#1 }

private def mkRdM (k : BitVec 4) (idleA : BitVec 32) (mkSt : PxbarMasterRdS2State) :
    QVec PxbarMasterRdS2State 15 :=
  QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then mkSt else masterRdS2Idle idleA

private def rdS0 (sf : PxbarSlaveFifoState) (sa : PxbarAddrRdState) (arR arV : BitVec 1)
    (arA rd : BitVec 32) (rr : BitVec 2) (rv : BitVec 1) : PxbarSlaveRdState :=
  { sFifo := sf, sAddr := sa
  , sReg := { ar := { s_axil_aready_reg := arR, m_axil_aaddr_reg := arA, m_axil_avalid_reg := arV }
            , r := { m_axil_rready_reg := 1#1, s_axil_rdata_reg := rd, s_axil_rresp_reg := rr
                   , s_axil_rvalid_reg := rv, temp_s_axil_rdata_reg := 0#32
                   , temp_s_axil_rresp_reg := 0#2, temp_s_axil_rvalid_reg := 0#1 } } }

private def mRdGrant (a : BitVec 32) : PxbarMasterRdS2State :=
  { masterRdS2Idle a with
    arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } }

private def mRdLaunch (a : BitVec 32) : PxbarMasterRdS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 1#1 } }

private def mRdWait (a : BitVec 32) : PxbarMasterRdS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 } }

private def mRdDone (a : BitVec 32) : PxbarMasterRdS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 } }

private def rdAddrIdle (k : BitVec 4) : PxbarAddrRdState :=
  { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := k
  , m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }

private def rdWaitState (k : BitVec 4) (s0a mka s0rd s1a s1rd : BitVec 32)
    (s0rr s1rr : BitVec 2) : Pxbar2x15RdState :=
  { s0 := rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 s0a s0rd s0rr 0#1
  , s1 := slaveRdIdle s1a s1rd s1rr
  , m := mkRdM k mka (mRdWait mka) }

private theorem rd2x15_step_c0 (addr : BitVec 32) (inp : Pxbar2x15RdIn)
    (hRst : inp.rst = 0#1) (hS0Ar : inp.s0.ar = { addr := addr, valid := 1#1 })
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let res := pxbar2x15RdStepCore pxbar2x15RdReady inp
    (∃ rd1 rr1 s1a s1rd s1rr,
      res.1 = { s0 := rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1
              , s1 := slaveRdIdle s1a s1rd s1rr
              , m := QVec.replicate 15 (masterRdS2Idle 0#32) }) ∧
    res.2.s0.arready = 1#1 ∧ res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let mNext : Fin 15 → PxbarMasterRdS2State := fun _ => masterRdS2Idle 0#32
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := 0#32, valid := 0#1 }, rready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn
        (pxbar2x15RdReady.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst pxbar2x15RdReady.s0 pxbar2x15RdReady.s1
          (BitVec.ofNat 4 j.val) (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [pxbar2x15RdReady, mNext, mOut]
    rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simpa [mkMasterRdS2In, slaveRdIdle, slaveFifoZero, BitVec.zero_and] using
      leaf_mRdS2_idle 0#32 0#32 0#32 (inp.m.getD dfltRdRsp j.val)
  dsimp only; rw [pxbar2x15RdStepCore_step _ _ mNext mOut hM]
  dsimp only [pxbar2x15RdReady, mOut]
  rw [hRst, rd_s1_quiescent_step 0#32 0#32 0#2 inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m (slaveRdIdle 0#32 0#32 0#2) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr
        (mux15Spec 0#4 inp.m dfltRdRsp).r.data (mux15Spec 0#4 inp.m dfltRdRsp).r.resp 0#1,
       { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec slaveRdIdle; dsimp only
    have hA := leaf_addr15Rd_step (slaveRdIdle 0#32 0#32 0#2).sAddr
      { rst := 0#1, s_axil_a := { addr := 0#32, valid := 0#1 }
      , m_axil_aready := mux15Spec 0#4 (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const 0#32)).interp.1 (qDecodeAddr15 (.const 0#32)).interp.2 rfl
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step (slaveRdIdle 0#32 0#32 0#2).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec 0#4 inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl, slaveRdIdle, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Ar, hS0Rr, rSkidSliceCleanSpec, rdS0, rdAddrIdle,
      show (0#6 != 0#6) = false from rfl, show (0#6 - 0#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨(mux15Spec 0#4 inp.m dfltRdRsp).r.data, (mux15Spec 0#4 inp.m dfltRdRsp).r.resp,
    inp.s1.ar.addr, (mux15Spec 0#4 inp.m dfltRdRsp).r.data,
    (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, rfl⟩, rfl, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩

private theorem rd2x15_step_c1 (addr rd1 s1a s1rd : BitVec 32) (rr1 s1rr : BitVec 2)
    (k : BitVec 4) (hDec : (qDecodeAddr15 (.const addr)).interp = (1#1, k))
    (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let st : Pxbar2x15RdState :=
      { s0 := rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1
      , s1 := slaveRdIdle s1a s1rd s1rr
      , m := QVec.replicate 15 (masterRdS2Idle 0#32) }
    let res := pxbar2x15RdStepCore st inp
    (∃ rd2 rr2 s1a' s1rd' s1rr',
      res.1 = { s0 := rdS0 slaveFifoZero
                  { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
                  , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
                  0#1 1#1 addr rd2 rr2 0#1
              , s1 := slaveRdIdle s1a' s1rd' s1rr'
              , m := QVec.replicate 15 (masterRdS2Idle addr) }) ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let st : Pxbar2x15RdState :=
    { s0 := rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1
    , s1 := slaveRdIdle s1a s1rd s1rr
    , m := QVec.replicate 15 (masterRdS2Idle 0#32) }
  let mNext : Fin 15 → PxbarMasterRdS2State := fun _ => masterRdS2Idle addr
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := 0#32, valid := 0#1 }, rready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mNext, mOut]; rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simpa [mkMasterRdS2In, rdS0, rdAddrIdle, slaveRdIdle, slaveFifoZero, BitVec.zero_and] using
      leaf_mRdS2_idle 0#32 addr s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ rd2 rr2 s1a' s1rd' s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m
      (rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 slaveFifoZero
        { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
        , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
        0#1 1#1 addr (mux15Spec 0#4 inp.m dfltRdRsp).r.data
        (mux15Spec 0#4 inp.m dfltRdRsp).r.resp 0#1,
       { arready := 0#1, r := { data := rd1, resp := rr1, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0 rdAddrIdle; dsimp only
    have hA := leaf_addr15Rd_step (rdAddrIdle 0#4)
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec 0#4 (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 1#1, m_rc_ready := 1#1 } rfl 1#1 k hDec
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      (rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec 0#4 inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [BitVec.zero_and, BitVec.and_zero, show (0#1 == 0#1) = true from rfl,
      show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool true = 1#1 from rfl, rdS0, rdAddrIdle, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Rr, rSkidSliceCleanSpec, show (0#6 != 0#6) = false from rfl,
      show (0#6 - 0#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
      ite_true, ite_false, Bool.and_true, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨(mux15Spec 0#4 inp.m dfltRdRsp).r.data, (mux15Spec 0#4 inp.m dfltRdRsp).r.resp,
    inp.s1.ar.addr, (mux15Spec 0#4 inp.m dfltRdRsp).r.data,
    (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, rfl⟩, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩

private theorem rd2x15_step_c2 (addr rd2 s1a s1rd : BitVec 32) (rr2 s1rr : BitVec 2)
    (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let sa2 : PxbarAddrRdState :=
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
    let st : Pxbar2x15RdState :=
      { s0 := rdS0 slaveFifoZero sa2 0#1 1#1 addr rd2 rr2 0#1
      , s1 := slaveRdIdle s1a s1rd s1rr
      , m := QVec.replicate 15 (masterRdS2Idle addr) }
    let res := pxbar2x15RdStepCore st inp
    (∃ rd3 rr3 s1a' s1rd' s1rr',
      res.1 = { s0 := rdS0 (sFifoPushed k) { sa2 with m_rc_valid_reg := 0#1 }
                  0#1 1#1 addr rd3 rr3 0#1
              , s1 := slaveRdIdle s1a' s1rd' s1rr'
              , m := mkRdM k addr (mRdGrant addr) }) ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let sa2 : PxbarAddrRdState :=
    { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
    , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
  let st : Pxbar2x15RdState :=
    { s0 := rdS0 slaveFifoZero sa2 0#1 1#1 addr rd2 rr2 0#1
    , s1 := slaveRdIdle s1a s1rd s1rr
    , m := QVec.replicate 15 (masterRdS2Idle addr) }
  let mNext : Fin 15 → PxbarMasterRdS2State := fun j =>
    if j.val = k.toNat then mRdGrant addr else masterRdS2Idle addr
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := addr, valid := 0#1 }, rready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mNext, mOut]; rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simp only [mkMasterRdS2In, rdS0, sa2, slaveRdIdle, slaveFifoZero, BitVec.zero_and,
      bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mRdGrant]
      exact leaf_mRdS2_grant addr addr s1a (inp.m.getD dfltRdRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mRdS2_idle addr addr s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ rd3 rr3 s1a' s1rd' s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m (rdS0 slaveFifoZero sa2 0#1 1#1 addr rd2 rr2 0#1) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 (sFifoPushed k) { sa2 with m_rc_valid_reg := 0#1 } 0#1 1#1 addr
        (mux15Spec 0#4 inp.m dfltRdRsp).r.data (mux15Spec 0#4 inp.m dfltRdRsp).r.resp 0#1,
       { arready := 0#1, r := { data := rd2, resp := rr2, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0; dsimp only [sa2, slaveFifoZero]
    have hMux0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hA := leaf_addr15Rd_step sa2
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 1#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step (rdS0 slaveFifoZero sa2 0#1 1#1 addr rd2 rr2 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec 0#4 inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, rdS0, sa2, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Rr, rSkidSliceCleanSpec, sFifoPushed, slaveFifoZero,
      show (0#6 != 0#6) = false from rfl, show (0#6 + 1#6) = 1#6 from rfl,
      show (0#6 - 0#6) = 0#6 from rfl, show (0#6).extractLsb' 0 5 = 0#5 from rfl,
      show (0#5).toNat = 0 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      show (QVec.replicate 32 0#1).set 0 0#1 = QVec.replicate 32 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_false, Bool.and_true, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩

private theorem rd2x15_step_c3 (addr rd3 s1a s1rd : BitVec 32) (rr3 s1rr : BitVec 2)
    (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let sa3 : PxbarAddrRdState :=
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
    let st : Pxbar2x15RdState :=
      { s0 := rdS0 (sFifoPushed k) sa3 0#1 1#1 addr rd3 rr3 0#1
      , s1 := slaveRdIdle s1a s1rd s1rr
      , m := mkRdM k addr (mRdGrant addr) }
    let res := pxbar2x15RdStepCore st inp
    (∃ rd4 rr4 s1a' s1rd' s1rr',
      res.1 = { s0 := rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
                  0#1 1#1 addr rd4 rr4 0#1
              , s1 := slaveRdIdle s1a' s1rd' s1rr'
              , m := mkRdM k addr (mRdLaunch addr) }) ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let sa3 : PxbarAddrRdState :=
    { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
    , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
  let st : Pxbar2x15RdState :=
    { s0 := rdS0 (sFifoPushed k) sa3 0#1 1#1 addr rd3 rr3 0#1
    , s1 := slaveRdIdle s1a s1rd s1rr
    , m := mkRdM k addr (mRdGrant addr) }
  let mNext : Fin 15 → PxbarMasterRdS2State := fun j =>
    if j.val = k.toNat then mRdLaunch addr else masterRdS2Idle addr
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := addr, valid := 0#1 }, rready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mkRdM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterRdS2In, rdS0, sa3, sFifoPushed, slaveRdIdle, slaveFifoZero,
      BitVec.zero_and, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mRdGrant, mRdLaunch]
      exact leaf_mRdS2_launch addr s1a (inp.m.getD dfltRdRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mRdS2_idle addr addr s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ rd4 rr4 s1a' s1rd' s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m (rdS0 (sFifoPushed k) sa3 0#1 1#1 addr rd3 rr3 0#1) inp.s0
      (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 } 0#1 1#1 addr
        (mux15Spec 0#4 inp.m dfltRdRsp).r.data (mux15Spec 0#4 inp.m dfltRdRsp).r.resp 0#1,
       { arready := 0#1, r := { data := rd3, resp := rr3, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0; dsimp only [sa3, sFifoPushed, slaveFifoZero]
    have hMux1 : mux15Spec k (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
        0#1 = 1#1 := by rw [mux15Spec_ofFn k hK]; simp
    have hA := leaf_addr15Rd_step sa3
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 1#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPushed k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step (rdS0 (sFifoPushed k) sa3 0#1 1#1 addr rd3 rr3 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec 0#4 inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec 0#4 inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hMux1, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, rdS0, sa3, sFifoPushed, slaveFifoZero]
      at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    have hGet0 : ((QVec.replicate 32 0#4).set 0 k).getD 0#4 0 = k := rfl
    simp only [hS0Rr, rSkidSliceCleanSpec, sFifoPopped, sFifoPushed, rdAddrIdle, slaveFifoZero,
      show (0#6 != 1#6) = true from rfl, show (0#6 + 1#6) = 1#6 from rfl,
      show (1#6 - 0#6) = 1#6 from rfl, show (0#6).extractLsb' 0 5 = 0#5 from rfl,
      show (0#5).toNat = 0 from rfl, show (1#6).extractLsb' 5 1 = 0#1 from rfl,
      show (1#6).extractLsb' 4 1 = 0#1 from rfl, hGet0,
      show (QVec.replicate 32 0#1).getD 0#1 0 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.and_true, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩

private theorem rd2x15_step_c4 (addr rd4 s1a s1rd : BitVec 32) (rr4 s1rr : BitVec 2)
    (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Rr : inp.s0.rready = 1#1) (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkAr : (inp.m.getD dfltRdRsp k.toNat).arready = 1#1)
    (hMkNoR : (inp.m.getD dfltRdRsp k.toNat).r.valid = 0#1) :
    let st : Pxbar2x15RdState :=
      { s0 := rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
                0#1 1#1 addr rd4 rr4 0#1
      , s1 := slaveRdIdle s1a s1rd s1rr
      , m := mkRdM k addr (mRdLaunch addr) }
    let res := pxbar2x15RdStepCore st inp
    (∃ s0rd s1a' s1rd' s0rr s1rr', res.1 = rdWaitState k addr addr s0rd s1a' s1rd' s0rr s1rr') ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (res.2.m.getD dfltRdReq k.toNat).ar = { addr := addr, valid := 1#1 } ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
      (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let st : Pxbar2x15RdState :=
    { s0 := rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
              0#1 1#1 addr rd4 rr4 0#1
    , s1 := slaveRdIdle s1a s1rd s1rr
    , m := mkRdM k addr (mRdLaunch addr) }
  let mNext : Fin 15 → PxbarMasterRdS2State := fun j =>
    if j.val = k.toNat then mRdWait addr else masterRdS2Idle addr
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := if j.val = k.toNat then 0#1 else (inp.m.getD dfltRdRsp j.val).r.valid
    , int_rval1 := 0#1
    , m_req := { ar := { addr := addr, valid := if j.val = k.toNat then 1#1 else 0#1 }
               , rready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mkRdM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterRdS2In, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed, slaveRdIdle,
      slaveFifoZero, BitVec.zero_and, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mRdLaunch, mRdWait]
      have hMr : inp.m.getD dfltRdRsp k.toNat =
          { arready := 1#1
          , r := { data := (inp.m.getD dfltRdRsp k.toNat).r.data
                 , resp := (inp.m.getD dfltRdRsp k.toNat).r.resp, valid := 0#1 } } := by
        cases h : inp.m.getD dfltRdRsp k.toNat with
        | mk ar r =>
          cases r with | mk rd rr rv =>
          simp only [h] at hMkAr hMkNoR; subst hMkAr hMkNoR; rfl
      rw [hMr]
      exact leaf_mRdS2_emit_ar addr addr s1a (inp.m.getD dfltRdRsp k.toNat).r.data
        (inp.m.getD dfltRdRsp k.toNat).r.resp
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mRdS2_idle addr addr s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ s0rd s1a' s1rd' s0rr s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m
      (rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
        0#1 1#1 addr rd4 rr4 0#1) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 addr
        (mux15Spec k inp.m dfltRdRsp).r.data (mux15Spec k inp.m dfltRdRsp).r.resp 0#1,
       { arready := 0#1, r := { data := rd4, resp := rr4, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0; dsimp only [rdAddrIdle, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMux0 : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltRdRsp j.val).r.valid) 0#1 = 0#1 := by
      rw [mux15Spec_ofFn k hK]; simp
    have hA := leaf_addr15Rd_step { rdAddrIdle k with s_axil_aready_reg := 1#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      (rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
        0#1 1#1 addr rd4 rr4 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 1#1
             , r := { data := (mux15Spec k inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec k inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed,
      slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Rr, rSkidSliceCleanSpec, show (1#6 != 1#6) = false from rfl,
      show (1#6 - 1#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
      ite_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, rfl⟩, rfl, rfl, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltRdReq _ ⟨k.toNat, hK⟩]; simp
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem rd2x15_step_wait (k : BitVec 4) (hK : k.toNat < 15)
    (s0a mka s0rd s1a s1rd : BitVec 32) (s0rr s1rr : BitVec 2)
    (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar.valid = 0#1) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkNoR : (inp.m.getD dfltRdRsp k.toNat).r.valid = 0#1) :
    let res := pxbar2x15RdStepCore (rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr) inp
    (∃ s0a' s0rd' s1a' s1rd' s0rr' s1rr',
      res.1 = rdWaitState k s0a' s0a s0rd' s1a' s1rd' s0rr' s1rr') ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let st := rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr
  let mNext : Fin 15 → PxbarMasterRdS2State := fun j =>
    if j.val = k.toNat then mRdWait s0a else masterRdS2Idle s0a
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := mka, valid := 0#1 }
               , rready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, rdWaitState, mkRdM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterRdS2In, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed, slaveRdIdle,
      slaveFifoZero, BitVec.zero_and, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mRdWait]
      simpa [hMkNoR, masterFifoS2Zero] using
        leaf_mRdS2_wait_or_ret mka s0a s1a (inp.m.getD dfltRdRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mRdS2_idle mka s0a s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ s0a' s0rd' s1a' s1rd' s0rr' s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, rdWaitState, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 s0a s0rd s0rr 0#1) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 inp.s0.ar.addr
        (mux15Spec k inp.m dfltRdRsp).r.data (mux15Spec k inp.m dfltRdRsp).r.resp 0#1,
       { arready := 1#1, r := { data := s0rd, resp := s0rr, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0; dsimp only [rdAddrIdle, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMux0 : mux15Spec k
        (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) 0#1 = 0#1 := by
      rw [mux15Spec_ofFn k hK]; exact hMkNoR
    have hA := leaf_addr15Rd_step (rdAddrIdle k)
      { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
      , m_axil_aready := mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const s0a)).interp.1 (qDecodeAddr15 (.const s0a)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegRd_step
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 s0a s0rd s0rr 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := (mux15Spec k inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec k inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl
    simp only [hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed,
      slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Ar, hS0Rr, rSkidSliceCleanSpec, show (1#6 != 1#6) = false from rfl,
      show (1#6 - 1#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
      ite_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn]
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem rd2x15_step_resp (k : BitVec 4) (hK : k.toNat < 15)
    (s0a mka s0rd s1a s1rd rdata : BitVec 32) (s0rr s1rr rresp : BitVec 2)
    (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS0Ar : inp.s0.ar.valid = 0#1) (hS0Rr : inp.s0.rready = 1#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1)
    (hMkR : (inp.m.getD dfltRdRsp k.toNat).r = { data := rdata, resp := rresp, valid := 1#1 }) :
    let res := pxbar2x15RdStepCore (rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr) inp
    (∃ s0a' s1a' s1rd' s1rr',
      res.1 = { s0 := rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a' rdata rresp 1#1
              , s1 := slaveRdIdle s1a' s1rd' s1rr'
              , m := mkRdM k s0a (mRdDone s0a) }) ∧
    res.2.s0.r.valid = 0#1 ∧ res.2.s1.r.valid = 0#1 ∧
    (res.2.m.getD dfltRdReq k.toNat).rready = 1#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltRdReq j.val).rready = 0#1) := by
  let st := rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr
  have hMkRv : (inp.m.getD dfltRdRsp k.toNat).r.valid = 1#1 := by rw [hMkR]
  let mNext : Fin 15 → PxbarMasterRdS2State := fun j =>
    if j.val = k.toNat then mRdDone s0a else masterRdS2Idle s0a
  let mOut : Fin 15 → PxbarMasterRdS2Out := fun j =>
    { int_arrdy0 := 0#1, int_arrdy1 := 0#1
    , int_rval0 := (inp.m.getD dfltRdRsp j.val).r.valid, int_rval1 := 0#1
    , m_req := { ar := { addr := mka, valid := 0#1 }
               , rready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterRdS2.stepFn (st.m.getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ
      PxbarMasterRdS2State.ofQ r.1 = mNext j ∧ PxbarMasterRdS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, rdWaitState, mkRdM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterRdS2In, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed, slaveRdIdle,
      slaveFifoZero, BitVec.zero_and, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mRdWait, mRdDone]
      simpa [hMkRv] using leaf_mRdS2_wait_or_ret mka s0a s1a (inp.m.getD dfltRdRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mRdS2_idle mka s0a s1a (inp.m.getD dfltRdRsp j.val)
  change (∃ s0a' s1a' s1rd' s1rr', (pxbar2x15RdStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15RdStepCore_step st inp mNext mOut hM]
  dsimp only [st, rdWaitState, mOut]
  rw [hRst, rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : stepSlaveRd15Spec 0#1 inp.m
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 s0a s0rd s0rr 0#1) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) =
      (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 inp.s0.ar.addr rdata rresp 1#1,
       { arready := 1#1, r := { data := s0rd, resp := s0rr, valid := 0#1 } }) := by
    unfold stepSlaveRd15Spec rdS0; dsimp only [rdAddrIdle, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMux1 : mux15Spec k
        (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltRdRsp j.val).r.valid) 0#1 = 1#1 := by
      rw [mux15Spec_ofFn k hK]; exact hMkRv
    have hMuxR : (mux15Spec k inp.m dfltRdRsp).r =
        { data := rdata, resp := rresp, valid := 1#1 } := by
      rw [mux15Spec_lt k hK]; exact hMkR
    have hA := leaf_addr15Rd_step (rdAddrIdle k)
      { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
      , m_axil_aready := mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const s0a)).interp.1 (qDecodeAddr15 (.const s0a)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 1#1 } rfl
    have hR := leaf_sRegRd_step
      (rdS0 (sFifoPopped k) (rdAddrIdle k) 1#1 0#1 s0a s0rd s0rr 0#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := 0#1
             , r := { data := rdata, resp := rresp, valid := 1#1 } } } rfl
    simp only [hMux1, hMuxR, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, rdS0, rdAddrIdle, sFifoPopped, sFifoPushed,
      slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Ar, hS0Rr, rSkidSliceCleanSpec, sFifoDone, sFifoPopped, sFifoPushed,
      slaveFifoZero, show (1#6 != 1#6) = false from rfl, show (1#6 - 1#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, rfl⟩, rfl, rfl, ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltRdReq _ ⟨k.toNat, hK⟩]; simp
  · rw [qvec_getD_ofFn]
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem rd2x15_step_deliv (k : BitVec 4) (s0a mka s1a s1rd rdata : BitVec 32)
    (s1rr rresp : BitVec 2) (inp : Pxbar2x15RdIn) (hRst : inp.rst = 0#1)
    (hS1Ar : inp.s1.ar.valid = 0#1) (hS1Rr : inp.s1.rready = 1#1) :
    let st : Pxbar2x15RdState :=
      { s0 := rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1
      , s1 := slaveRdIdle s1a s1rd s1rr
      , m := mkRdM k mka (mRdDone mka) }
    let out := (pxbar2x15RdStepCore st inp).2
    out.s0.r = { data := rdata, resp := rresp, valid := 1#1 } ∧
    out.s1.r.valid = 0#1 ∧
    (∀ j : Fin 15, (out.m.getD dfltRdReq j.val).ar.valid = 0#1 ∧
                   (out.m.getD dfltRdReq j.val).rready = 0#1) := by
  unfold pxbar2x15RdStepCore; dsimp only
  have hM : ∀ j : Fin 15,
      (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn
        ((mkRdM k mka (mRdDone mka)).getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In inp.rst
          (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1)
          (slaveRdIdle s1a s1rd s1rr) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).m_req =
        { ar := { addr := mka, valid := 0#1 }, rready := 0#1 } := fun j => by
    unfold mkRdM; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterRdS2In, rdS0, rdAddrIdle, sFifoDone, sFifoPopped, sFifoPushed,
      slaveRdIdle, slaveFifoZero, BitVec.zero_and]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, mRdDone]
      exact leaf_mRdS2_done mka s0a s1a (inp.m.getD dfltRdRsp k.toNat)
    · simp only [hj, ↓reduceIte]
      exact congrArg PxbarMasterRdS2Out.m_req
        (leaf_mRdS2_idle mka s0a s1a (inp.m.getD dfltRdRsp j.val)).2
  have hS1 : (stepSlaveRd15Spec 0#1 inp.m (slaveRdIdle s1a s1rd s1rr) inp.s1
      (QVec.ofFn fun j : Fin 15 => (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn
        ((mkRdM k mka (mRdDone mka)).getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1)
          (slaveRdIdle s1a s1rd s1rr) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_arrdy1)
      (QVec.ofFn fun j : Fin 15 => (PxbarMasterRdS2Out.ofQ (qPxbarMasterRdS2.stepFn
        ((mkRdM k mka (mRdDone mka)).getD (masterRdS2Idle 0#32) j.val).toQ
        (mkMasterRdS2In 0#1 (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1)
          (slaveRdIdle s1a s1rd s1rr) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltRdRsp j.val)).toQ).2).int_rval1)).2.r.valid = 0#1 := by
    rw [rd_s1_quiescent_step s1a s1rd s1rr inp.m inp.s1 _ _ hS1Ar hS1Rr]
  have hS0 : ∀ arr0 rv0, (stepSlaveRd15Spec 0#1 inp.m
      (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1) inp.s0 arr0 rv0).2.r =
      { data := rdata, resp := rresp, valid := 1#1 } := fun arr0 rv0 => by
    unfold stepSlaveRd15Spec
    dsimp only [rdS0, rdAddrIdle, sFifoDone, sFifoPopped, sFifoPushed, slaveFifoZero]
    simp only [BitVec.and_zero, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ite_false,
      show BitVec.ofBool (0#1 == 0#1) = 1#1 from rfl]
    have hR := (leaf_sRegRd_step
      (rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0a rdata rresp 1#1).sReg
      { rst := 0#1, s := inp.s0
      , m := { arready := (PxbarAddrOut.ofQ (qPxbarAddr15Rd.stepFn (rdAddrIdle k).toQ
                 (PxbarAddrIn.toQ { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
                                  , m_axil_aready := mux15Spec k arr0 0#1
                                  , m_wc_ready := 1#1, m_rc_ready := 1#1 })).2).s_axil_aready
             , r := { data := (mux15Spec k inp.m dfltRdRsp).r.data
                    , resp := (mux15Spec k inp.m dfltRdRsp).r.resp, valid := 0#1 } } } rfl).2
    have hR' := congrArg (fun o => o.s.r) hR
    dsimp only [rdS0, rSkidSliceCleanSpec] at hR'
    exact hR'
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [hRst]; exact hS0 _ _
  · rw [hRst]; exact hS1
  · rw [qvec_getD_ofFn, hM j]; exact ⟨rfl, rfl⟩

public section

/-- **Exact `2×15` `bao_common.py` `pxbar` BIO Read Routing, Zero-Crosstalk & Strict `RVALID`
Ordering Theorem (`4,892` FF, `<= std3`):**
Starting from post-reset ready state `pxbar2x15ReadyState`, under single-outstanding `p_axil` (`s0`)
read traffic to any `decodeBioPort addr = some (port, off)` (`0x5012_4000..0x5012_CFFF`) with
`dma_axil` (`s1`) quiescent (`A3 SoleBioHost`) and arbitrary interfering responses on all 14 other
master ports, for any wait count `w : Nat`:
1. `qOssPxbar2x15Full` accepts `AR(addr)` on cycle `0` and emits `AR = { addr, valid = 1 }` on
   cycle `4` to the **exact** master port `k = bioPortPxbar15Slot port` (`2..10`).
2. Every other cycle `t ≠ 4` (`t ≤ 6 + w`) has `m[k].ar.valid = 0` (no duplicate request).
3. Every non-target port `j ≠ k` (`0..14`) sees `ar.valid = 0 ∧ rready = 0` on **every** cycle
   `t ≤ 6 + w` (zero crosstalk across all 14 other master ports).
4. `p_axil` (`s0`) sees `r.valid = 0` on every cycle `t ≤ 5 + w` — strictly AFTER `m[k]` presents
   `r.valid = 1` on cycle `5 + w` (while `m[k].rready = 1` handshakes it) — and receives the exact
   `(rdata, rresp, valid = 1)` on cycle `6 + w`, with `dma_axil` (`s1.r.valid = 0`) untouched. -/
theorem qOssPxbar2x15Full_bio_read_exact
    (addr rdata : BitVec 32) (rresp : BitVec 2) (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off))
    (inputs : Nat → Pxbar2x15In)
    (hRst : ∀ t, t ≤ 6 + w → (inputs t).rst = 0#1)
    (hS1 : ∀ t, t ≤ 6 + w → (inputs t).s1.ar.valid = 0#1 ∧ (inputs t).s1.rready = 1#1)
    (hS0C0 : (inputs 0).s0.ar = { addr := addr, valid := 1#1 } ∧ (inputs 0).s0.rready = 1#1)
    (hS0Idle : ∀ t, 1 ≤ t → t ≤ 6 + w → (inputs t).s0.ar.valid = 0#1 ∧ (inputs t).s0.rready = 1#1)
    (hMkAr : ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).arready = 1#1)
    (hMkNoR : ∀ t, 4 ≤ t → t < 5 + w →
      ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r.valid = 0#1)
    (hMkR : ((inputs (5 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).r =
      { data := rdata, resp := rresp, valid := 1#1 }) :
    let k := bioPortPxbar15Slot port
    let outAt (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt pxbar2x15ReadyState.toQ
        (fun i => (inputs i).toQ) t)
    (outAt 0).s0.arready = 1#1 ∧
    ((outAt 4).m.getD axilReqNPZero k.toNat).ar = { addr := addr, valid := 1#1 } ∧
    (∀ t, t ≤ 6 + w → t ≠ 4 → ((outAt t).m.getD axilReqNPZero k.toNat).ar.valid = 0#1) ∧
    (∀ t, t ≤ 6 + w → ∀ j : Fin 15, j.val ≠ k.toNat →
      ((outAt t).m.getD axilReqNPZero j.val).ar.valid = 0#1 ∧
      ((outAt t).m.getD axilReqNPZero j.val).rready = 0#1) ∧
    (∀ t, t < 6 + w → (outAt t).s0.r.valid = 0#1) ∧
    ((outAt (5 + w)).m.getD axilReqNPZero k.toNat).rready = 1#1 ∧
    (outAt (6 + w)).s0.r = { data := rdata, resp := rresp, valid := 1#1 } ∧
    (∀ t, t ≤ 6 + w → (outAt t).s1.r.valid = 0#1) := by
  intro k outAt
  have hK : k.toNat < 15 := by
    have hb := bioPortPxbar15Slot_bounds port; change (bioPortPxbar15Slot port).toNat < 15; omega
  have hDec15 : (qDecodeAddr15 (.const addr)).interp = (1#1, k) :=
    (decodeBioPort_pxbar_exact addr port off hDec).2
  let rdIns (t : Nat) : Pxbar2x15RdIn := pxbar2x15InToRd (inputs t)
  let rdSt (t : Nat) : Pxbar2x15RdState :=
    Pxbar2x15RdState.ofQ (qOssPxbar2x15FullRd.stateAt pxbar2x15RdReady.toQ
      (fun i => (rdIns i).toQ) t)
  let rdOut (t : Nat) : Pxbar2x15RdOut :=
    Pxbar2x15RdOut.ofQ (qOssPxbar2x15FullRd.outAt pxbar2x15RdReady.toQ
      (fun i => (rdIns i).toQ) t)
  have hOutEq : ∀ t, (outAt t).s0.arready = (rdOut t).s0.arready ∧
      (outAt t).s0.r = (rdOut t).s0.r ∧ (outAt t).s1.r = (rdOut t).s1.r ∧
      (∀ j : Fin 15, ((outAt t).m.getD axilReqNPZero j.val).ar =
                       ((rdOut t).m.getD dfltRdReq j.val).ar ∧
                     ((outAt t).m.getD axilReqNPZero j.val).rready =
                       ((rdOut t).m.getD dfltRdReq j.val).rready) := fun t => by
    have hD := qOssPxbar2x15Full_outAt_decomposes pxbar2x15ReadyState inputs t
    change outAt t = combinePxbar2x15Out _ (rdOut t) at hD
    rw [hD]; unfold combinePxbar2x15Out; refine ⟨rfl, rfl, rfl, fun j => ?_⟩
    rw [qvec_getD_ofFn]; dsimp only [dfltRdReq]; exact ⟨rfl, rfl⟩
  have hMGet : ∀ t (j : Nat), j < 15 →
      (rdIns t).m.getD dfltRdRsp j =
        { arready := ((inputs t).m.getD axilRspZero j).arready
        , r := ((inputs t).m.getD axilRspZero j).r } := fun t j hj => by
    unfold rdIns pxbar2x15InToRd; dsimp only
    rw [qvec_getD_map _ _ axilRspZero dfltRdRsp j hj]
  have hSt0 : rdSt 0 = pxbar2x15RdReady := by
    simp [rdSt, qseq_stateAt_zero, Pxbar2x15RdState.ofQ_toQ]
  have hC0 := rd2x15_step_c0 addr (rdIns 0) (hRst 0 (by omega)) hS0C0.1 hS0C0.2
    (hS1 0 (by omega)).1 (hS1 0 (by omega)).2
  rcases hC0 with ⟨⟨rd1, rr1, s1a1, s1rd1, s1rr1, hSt1Eq⟩, hO0Ar, hO0R, hO0S1, hO0M⟩
  have hSt1 : rdSt 1 =
      { s0 := rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1
      , s1 := slaveRdIdle s1a1 s1rd1 s1rr1, m := QVec.replicate 15 (masterRdS2Idle 0#32) } := by
    rw [show rdSt 1 = (pxbar2x15RdStepCore (rdSt 0) (rdIns 0)).1 from rd_stateAt_succ _ _ 0, hSt0]
    exact hSt1Eq
  have hO0 : rdOut 0 = (pxbar2x15RdStepCore pxbar2x15RdReady (rdIns 0)).2 := by
    rw [show rdOut 0 = (pxbar2x15RdStepCore (rdSt 0) (rdIns 0)).2 from rd_outAt_eq _ _ 0, hSt0]
  have hC1 := rd2x15_step_c1 addr rd1 s1a1 s1rd1 rr1 s1rr1 k hDec15 (rdIns 1)
    (hRst 1 (by omega)) (hS0Idle 1 (by omega) (by omega)).2
    (hS1 1 (by omega)).1 (hS1 1 (by omega)).2
  rcases hC1 with ⟨⟨rd2, rr2, s1a2, s1rd2, s1rr2, hSt2Eq⟩, hO1R, hO1S1, hO1M⟩
  have hSt2 : rdSt 2 =
      { s0 := rdS0 slaveFifoZero
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
          0#1 1#1 addr rd2 rr2 0#1
      , s1 := slaveRdIdle s1a2 s1rd2 s1rr2, m := QVec.replicate 15 (masterRdS2Idle addr) } := by
    rw [show rdSt 2 = (pxbar2x15RdStepCore (rdSt 1) (rdIns 1)).1 from rd_stateAt_succ _ _ 1, hSt1]
    exact hSt2Eq
  have hO1 : rdOut 1 = (pxbar2x15RdStepCore
      { s0 := rdS0 slaveFifoZero (rdAddrIdle 0#4) 0#1 1#1 addr rd1 rr1 0#1
      , s1 := slaveRdIdle s1a1 s1rd1 s1rr1
      , m := QVec.replicate 15 (masterRdS2Idle 0#32) } (rdIns 1)).2 := by
    rw [show rdOut 1 = (pxbar2x15RdStepCore (rdSt 1) (rdIns 1)).2 from rd_outAt_eq _ _ 1, hSt1]
  have hC2 := rd2x15_step_c2 addr rd2 s1a2 s1rd2 rr2 s1rr2 k hK (rdIns 2)
    (hRst 2 (by omega)) (hS0Idle 2 (by omega) (by omega)).2
    (hS1 2 (by omega)).1 (hS1 2 (by omega)).2
  rcases hC2 with ⟨⟨rd3, rr3, s1a3, s1rd3, s1rr3, hSt3Eq⟩, hO2R, hO2S1, hO2M⟩
  have hSt3 : rdSt 3 =
      { s0 := rdS0 (sFifoPushed k)
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
          0#1 1#1 addr rd3 rr3 0#1
      , s1 := slaveRdIdle s1a3 s1rd3 s1rr3, m := mkRdM k addr (mRdGrant addr) } := by
    rw [show rdSt 3 = (pxbar2x15RdStepCore (rdSt 2) (rdIns 2)).1 from rd_stateAt_succ _ _ 2, hSt2]
    exact hSt3Eq
  have hO2 : rdOut 2 = (pxbar2x15RdStepCore
      { s0 := rdS0 slaveFifoZero
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 1#1 }
          0#1 1#1 addr rd2 rr2 0#1
      , s1 := slaveRdIdle s1a2 s1rd2 s1rr2
      , m := QVec.replicate 15 (masterRdS2Idle addr) } (rdIns 2)).2 := by
    rw [show rdOut 2 = (pxbar2x15RdStepCore (rdSt 2) (rdIns 2)).2 from rd_outAt_eq _ _ 2, hSt2]
  have hC3 := rd2x15_step_c3 addr rd3 s1a3 s1rd3 rr3 s1rr3 k hK (rdIns 3)
    (hRst 3 (by omega)) (hS0Idle 3 (by omega) (by omega)).2
    (hS1 3 (by omega)).1 (hS1 3 (by omega)).2
  rcases hC3 with ⟨⟨rd4, rr4, s1a4, s1rd4, s1rr4, hSt4Eq⟩, hO3R, hO3S1, hO3M⟩
  have hSt4 : rdSt 4 =
      { s0 := rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
          0#1 1#1 addr rd4 rr4 0#1
      , s1 := slaveRdIdle s1a4 s1rd4 s1rr4, m := mkRdM k addr (mRdLaunch addr) } := by
    rw [show rdSt 4 = (pxbar2x15RdStepCore (rdSt 3) (rdIns 3)).1 from rd_stateAt_succ _ _ 3, hSt3]
    exact hSt4Eq
  have hO3 : rdOut 3 = (pxbar2x15RdStepCore
      { s0 := rdS0 (sFifoPushed k)
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1, m_rc_valid_reg := 0#1 }
          0#1 1#1 addr rd3 rr3 0#1
      , s1 := slaveRdIdle s1a3 s1rd3 s1rr3, m := mkRdM k addr (mRdGrant addr) } (rdIns 3)).2 := by
    rw [show rdOut 3 = (pxbar2x15RdStepCore (rdSt 3) (rdIns 3)).2 from rd_outAt_eq _ _ 3, hSt3]
  have hMk4Ar : ((rdIns 4).m.getD dfltRdRsp k.toNat).arready = 1#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkAr
  have hMk4NoR : ((rdIns 4).m.getD dfltRdRsp k.toNat).r.valid = 0#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkNoR 4 (by omega) (by omega)
  have hC4 := rd2x15_step_c4 addr rd4 s1a4 s1rd4 rr4 s1rr4 k hK (rdIns 4)
    (hRst 4 (by omega)) (hS0Idle 4 (by omega) (by omega)).2
    (hS1 4 (by omega)).1 (hS1 4 (by omega)).2 hMk4Ar hMk4NoR
  rcases hC4 with ⟨⟨s0rd5, s1a5, s1rd5, s0rr5, s1rr5, hSt5Eq⟩, hO4R, hO4S1, hO4Mk, hO4NoX⟩
  have hSt5 : rdSt 5 = rdWaitState k addr addr s0rd5 s1a5 s1rd5 s0rr5 s1rr5 := by
    rw [show rdSt 5 = (pxbar2x15RdStepCore (rdSt 4) (rdIns 4)).1 from rd_stateAt_succ _ _ 4, hSt4]
    exact hSt5Eq
  have hO4 : rdOut 4 = (pxbar2x15RdStepCore
      { s0 := rdS0 (sFifoPopped k) { rdAddrIdle k with s_axil_aready_reg := 1#1 }
          0#1 1#1 addr rd4 rr4 0#1
      , s1 := slaveRdIdle s1a4 s1rd4 s1rr4, m := mkRdM k addr (mRdLaunch addr) } (rdIns 4)).2 := by
    rw [show rdOut 4 = (pxbar2x15RdStepCore (rdSt 4) (rdIns 4)).2 from rd_outAt_eq _ _ 4, hSt4]
  have hWait : ∀ i, i ≤ w →
      (∃ s0a mka s0rd s1a s1rd s0rr s1rr,
        rdSt (5 + i) = rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr) ∧
      (∀ t, 5 ≤ t → t < 5 + i →
        (rdOut t).s0.r.valid = 0#1 ∧ (rdOut t).s1.r.valid = 0#1 ∧
        (∀ j : Fin 15, ((rdOut t).m.getD dfltRdReq j.val).ar.valid = 0#1) ∧
        (∀ j : Fin 15, j.val ≠ k.toNat → ((rdOut t).m.getD dfltRdReq j.val).rready = 0#1)) := by
    intro i; induction i with
    | zero =>
      intro _; exact ⟨⟨addr, addr, s0rd5, s1a5, s1rd5, s0rr5, s1rr5, hSt5⟩, fun _ _ h2 => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨⟨s0a, mka, s0rd, s1a, s1rd, s0rr, s1rr, hStM⟩, hPrev⟩
      have hNoRm : ((rdIns (5 + m)).m.getD dfltRdRsp k.toNat).r.valid = 0#1 := by
        rw [hMGet (5 + m) k.toNat hK]; exact hMkNoR (5 + m) (by omega) (by omega)
      have hStep := rd2x15_step_wait k hK s0a mka s0rd s1a s1rd s0rr s1rr (rdIns (5 + m))
        (hRst (5 + m) (by omega)) (hS0Idle (5 + m) (by omega) (by omega)).1
        (hS0Idle (5 + m) (by omega) (by omega)).2
        (hS1 (5 + m) (by omega)).1 (hS1 (5 + m) (by omega)).2 hNoRm
      rcases hStep with ⟨⟨s0a', s0rd', s1a', s1rd', s0rr', s1rr', hNext⟩, hOR, hOS1, hOAr, hONoX⟩
      refine ⟨⟨s0a', s0a, s0rd', s1a', s1rd', s0rr', s1rr', ?_⟩, fun t ht1 ht2 => ?_⟩
      · rw [show 5 + (m + 1) = (5 + m) + 1 from by omega,
            show rdSt ((5 + m) + 1) = (pxbar2x15RdStepCore (rdSt (5 + m)) (rdIns (5 + m))).1 from
              rd_stateAt_succ _ _ (5 + m), hStM]
        exact hNext
      · by_cases hEq : t = 5 + m
        · subst hEq
          have hOt : rdOut (5 + m) = (pxbar2x15RdStepCore
              (rdWaitState k s0a mka s0rd s1a s1rd s0rr s1rr) (rdIns (5 + m))).2 := by
            rw [show rdOut (5 + m) = (pxbar2x15RdStepCore (rdSt (5 + m)) (rdIns (5 + m))).2 from
              rd_outAt_eq _ _ (5 + m), hStM]
          rw [hOt]; exact ⟨hOR, hOS1, hOAr, hONoX⟩
        · exact hPrev t ht1 (by omega)
  rcases hWait w (Nat.le_refl w) with ⟨⟨s0aW, mkaW, s0rdW, s1aW, s1rdW, s0rrW, s1rrW, hStW⟩, hOW⟩
  have hMkRW : ((rdIns (5 + w)).m.getD dfltRdRsp k.toNat).r =
      { data := rdata, resp := rresp, valid := 1#1 } := by
    rw [hMGet (5 + w) k.toNat hK]; exact hMkR
  have hCResp := rd2x15_step_resp k hK s0aW mkaW s0rdW s1aW s1rdW rdata s0rrW s1rrW rresp
    (rdIns (5 + w)) (hRst (5 + w) (by omega))
    (hS0Idle (5 + w) (by omega) (by omega)).1 (hS0Idle (5 + w) (by omega) (by omega)).2
    (hS1 (5 + w) (by omega)).1 (hS1 (5 + w) (by omega)).2 hMkRW
  rcases hCResp with ⟨⟨s0aD, s1aD, s1rdD, s1rrD, hStDEq⟩,
    hOResp, hOS1Resp, hOMkRr, hOArResp, hONoXResp⟩
  have hStD : rdSt (6 + w) =
      { s0 := rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0aD rdata rresp 1#1
      , s1 := slaveRdIdle s1aD s1rdD s1rrD, m := mkRdM k s0aW (mRdDone s0aW) } := by
    rw [show 6 + w = (5 + w) + 1 from by omega,
        show rdSt ((5 + w) + 1) = (pxbar2x15RdStepCore (rdSt (5 + w)) (rdIns (5 + w))).1 from
          rd_stateAt_succ _ _ (5 + w), hStW]
    exact hStDEq
  have hORespEq : rdOut (5 + w) =
      (pxbar2x15RdStepCore (rdWaitState k s0aW mkaW s0rdW s1aW s1rdW s0rrW s1rrW)
        (rdIns (5 + w))).2 := by
    rw [show rdOut (5 + w) = (pxbar2x15RdStepCore (rdSt (5 + w)) (rdIns (5 + w))).2 from
      rd_outAt_eq _ _ (5 + w), hStW]
  have hCDeliv := rd2x15_step_deliv k s0aD s0aW s1aD s1rdD rdata s1rrD rresp
    (rdIns (6 + w)) (hRst (6 + w) (by omega))
    (hS1 (6 + w) (by omega)).1 (hS1 (6 + w) (by omega)).2
  have hODelivEq : rdOut (6 + w) =
      (pxbar2x15RdStepCore
        { s0 := rdS0 (sFifoDone k) (rdAddrIdle k) 1#1 0#1 s0aD rdata rresp 1#1
        , s1 := slaveRdIdle s1aD s1rdD s1rrD, m := mkRdM k s0aW (mRdDone s0aW) }
        (rdIns (6 + w))).2 := by
    rw [show rdOut (6 + w) = (pxbar2x15RdStepCore (rdSt (6 + w)) (rdIns (6 + w))).2 from
      rd_outAt_eq _ _ (6 + w), hStD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hOutEq 0).1, hO0]; exact hO0Ar
  · rw [((hOutEq 4).2.2.2 ⟨k.toNat, hK⟩).1, hO4]; exact hO4Mk
  · intro t ht hne
    rw [((hOutEq t).2.2.2 ⟨k.toNat, hK⟩).1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hO0M ⟨k.toNat, hK⟩).1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hO1M ⟨k.toNat, hK⟩).1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hO2M ⟨k.toNat, hK⟩).1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hO3M ⟨k.toNat, hK⟩).1
          · by_cases hR : t = 5 + w
            · subst hR; rw [hORespEq]; exact hOArResp ⟨k.toNat, hK⟩
            · by_cases hD : t = 6 + w
              · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2 ⟨k.toNat, hK⟩).1
              · exact (hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩
  · intro t ht j hj
    rw [((hOutEq t).2.2.2 j).1, ((hOutEq t).2.2.2 j).2]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0M j
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1M j
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2M j
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3M j
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4NoX j hj
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact ⟨hOArResp j, hONoXResp j hj⟩
              · by_cases hD : t = 6 + w
                · subst hD; rw [hODelivEq]; exact hCDeliv.2.2 j
                · exact ⟨(hOW t (by omega) (by omega)).2.2.1 j,
                         (hOW t (by omega) (by omega)).2.2.2 j hj⟩
  · intro t ht
    rw [(hOutEq t).2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0R
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1R
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2R
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3R
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4R
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact hOResp
              · exact (hOW t (by omega) (by omega)).1
  · rw [((hOutEq (5 + w)).2.2.2 ⟨k.toNat, hK⟩).2, hORespEq]; exact hOMkRr
  · rw [(hOutEq (6 + w)).2.1, hODelivEq]; exact hCDeliv.1
  · intro t ht
    rw [(hOutEq t).2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0S1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1S1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2S1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3S1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4S1
            · by_cases hR : t = 5 + w
              · subst hR; rw [hORespEq]; exact hOS1Resp
              · by_cases hD : t = 6 + w
                · subst hD; rw [hODelivEq]; exact hCDeliv.2.1
                · exact (hOW t (by omega) (by omega)).2.1

end

/-! ## 2. Exact `2×15` BIO Write Trajectory & Conservation Theorem -/

private def mkWrM (k : BitVec 4) (idleA idleD : BitVec 32) (idleS : BitVec 4)
    (mkSt : PxbarMasterWrS2State) : QVec PxbarMasterWrS2State 15 :=
  QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then mkSt else masterWrS2Idle idleA idleD idleS

private def wrS0 (sf : PxbarSlaveFifoState) (sa : PxbarAddrWrState) (wc : PxbarWrSlaveWState)
    (awR awV : BitVec 1) (awA wD td : BitVec 32) (wS ts : BitVec 4) (wV : BitVec 1)
    (bMr bV : BitVec 1) (bRs : BitVec 2) : PxbarSlaveWrState :=
  { sFifo := sf, sAddr := sa, sWCtl := wc
  , sReg :=
      { aw := { s_axil_aready_reg := awR, m_axil_aaddr_reg := awA, m_axil_avalid_reg := awV }
      , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := wD, m_axil_wstrb_reg := wS
              , m_axil_wvalid_reg := wV, temp_m_axil_wdata_reg := td
              , temp_m_axil_wstrb_reg := ts, temp_m_axil_wvalid_reg := 0#1 }
      , b  := { m_axil_bready_reg := bMr, s_axil_bresp_reg := bRs, s_axil_bvalid_reg := bV } } }

private def wrAddrIdle (k : BitVec 4) : PxbarAddrWrState :=
  { state_reg := 0#1, s_axil_aready_reg := 0#1, m_select_reg := k
  , m_axil_avalid_reg := 0#1, m_decerr_reg := 0#1, m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }

private def wrWCtlZero : PxbarWrSlaveWState :=
  { w_select_reg := 0#4, w_drop_reg := 0#1, w_select_valid_reg := 0#1 }

private def mWrGrant (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { masterWrS2Idle a d s with
    arb := { grant0 := 1#1, grant_encoded := 0#1, grant_valid := 1#1, mask_reg := 2#2 } }

private def mWrLaunchAw (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 1#1, w_select_new_reg := 0#1 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { aw := { s_axil_aready_reg := 0#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 1#1 }
            , w  := (masterWrS2Idle a d s).reg.w } }

private def mWrLaunchW (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
            , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d, m_axil_wstrb_reg := s
                    , m_axil_wvalid_reg := 1#1, temp_m_axil_wdata_reg := 0#32
                    , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }

private def mWrWait (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6 }
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
            , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d, m_axil_wstrb_reg := s
                    , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
                    , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }

private def mWrDone (a d : BitVec 32) (s : BitVec 4) : PxbarMasterWrS2State :=
  { fifo := { masterFifoS2Zero with fifo_wr_ptr_reg := 1#6, fifo_rd_ptr_reg := 1#6 }
  , wCtl := { w_select_reg := 0#1, w_select_valid_reg := 0#1, w_select_new_reg := 1#1 }
  , arb  := { arbiter2Zero with mask_reg := 2#2 }
  , reg  := { aw := { s_axil_aready_reg := 1#1, m_axil_aaddr_reg := a, m_axil_avalid_reg := 0#1 }
            , w  := { s_axil_wready_reg := 1#1, m_axil_wdata_reg := d, m_axil_wstrb_reg := s
                    , m_axil_wvalid_reg := 0#1, temp_m_axil_wdata_reg := 0#32
                    , temp_m_axil_wstrb_reg := 0#4, temp_m_axil_wvalid_reg := 0#1 } } }

private def wrWaitState (k : BitVec 4) (s0a s0d td ma md s1a s1d : BitVec 32)
    (s0s ts ms s1s : BitVec 4) (s0br s1br : BitVec 2) : Pxbar2x15WrState :=
  { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
      1#1 0#1 s0a s0d td s0s ts 0#1 1#1 0#1 s0br
  , s1 := slaveWrIdle s1a s1d s1s s1br
  , m  := mkWrM k ma md ms (mWrWait ma md ms) }

private theorem wr2x15_step_c0 (addr data : BitVec 32) (strb : BitVec 4) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0Aw : inp.s0.aw = { addr := addr, valid := 1#1 })
    (hS0W : inp.s0.w = { data := data, strb := strb, valid := 1#1 })
    (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let res := pxbar2x15WrStepCore pxbar2x15WrReady inp
    (∃ br1 s1a s1d s1s s1br,
      res.1 = { s0 := wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero
                  0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1 br1
              , s1 := slaveWrIdle s1a s1d s1s s1br
              , m  := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) }) ∧
    res.2.s0.awready = 1#1 ∧ res.2.s0.wready = 1#1 ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let mNext : Fin 15 → PxbarMasterWrS2State := fun _ => masterWrS2Idle 0#32 0#32 0#4
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := 0#32, valid := 0#1 }
               , w := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn
        (pxbar2x15WrReady.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst pxbar2x15WrReady.s0 pxbar2x15WrReady.s1
          (BitVec.ofNat 4 j.val) (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [pxbar2x15WrReady, mNext, mOut]
    rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simpa [mkMasterWrS2In, slaveWrIdle, slaveFifoZero, BitVec.zero_and] using
      leaf_mWrS2_idle 0#32 0#32 0#32 0#32 0#32 0#32 0#4 0#4 0#4 (inp.m.getD dfltWrRsp j.val)
  dsimp only; rw [pxbar2x15WrStepCore_step _ _ mNext mOut hM]
  dsimp only [pxbar2x15WrReady, mOut]
  rw [hRst, wr_s1_quiescent_step 0#32 0#32 0#4 0#2 inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m (slaveWrIdle 0#32 0#32 0#4 0#2) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero 0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1
        (mux15Spec 0#4 inp.m dfltWrRsp).b.resp,
       { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec slaveWrIdle; dsimp only
    have hM0 : mux15Spec 0#4 (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := rfl
    have hA := leaf_addr15Wr_step (slaveWrIdle 0#32 0#32 0#4 0#2).sAddr
      { rst := 0#1, s_axil_a := { addr := 0#32, valid := 0#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const 0#32)).interp.1 (qDecodeAddr15 (.const 0#32)).interp.2 rfl
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step (slaveWrIdle 0#32 0#32 0#4 0#2).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hM0, BitVec.zero_and, BitVec.and_zero, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      Bool.false_eq_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      slaveWrIdle, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, wrS0, wrAddrIdle, wrWCtlZero,
      show (0#6 != 0#6) = false from rfl, show (0#6 - 0#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨(mux15Spec 0#4 inp.m dfltWrRsp).b.resp, inp.s1.aw.addr, inp.s1.w.data, inp.s1.w.strb,
    (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, rfl⟩, rfl, rfl, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl, rfl⟩

private theorem wr2x15_step_c1 (addr data s1a s1d : BitVec 32) (strb s1s : BitVec 4)
    (br1 s1br : BitVec 2) (k : BitVec 4) (hDec : (qDecodeAddr15 (.const addr)).interp = (1#1, k))
    (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero
                0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1 br1
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) }
    let res := pxbar2x15WrStepCore st inp
    (∃ td1 ts1 br2 s1a' s1d' s1s' s1br',
      res.1 = { s0 := wrS0 slaveFifoZero
                  { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
                  , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
                  , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
                  wrWCtlZero 0#1 1#1 addr data td1 strb ts1 1#1 1#1 0#1 br2
              , s1 := slaveWrIdle s1a' s1d' s1s' s1br'
              , m  := QVec.replicate 15 (masterWrS2Idle addr data strb) }) ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let st : Pxbar2x15WrState :=
    { s0 := wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero
              0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1 br1
    , s1 := slaveWrIdle s1a s1d s1s s1br
    , m  := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) }
  let mNext : Fin 15 → PxbarMasterWrS2State := fun _ => masterWrS2Idle addr data strb
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := 0#32, valid := 0#1 }
               , w := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mNext, mOut]; rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simpa [mkMasterWrS2In, wrS0, wrAddrIdle, wrWCtlZero, slaveWrIdle, slaveFifoZero,
      BitVec.zero_and, BitVec.and_zero] using
      leaf_mWrS2_idle 0#32 0#32 addr s1a data s1d 0#4 strb s1s (inp.m.getD dfltWrRsp j.val)
  change (∃ td1 ts1 br2 s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero 0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1
        br1) inp.s0 (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 slaveFifoZero
        { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
        , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
        , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
        wrWCtlZero 0#1 1#1 addr data inp.s0.w.data strb inp.s0.w.strb 1#1 1#1 0#1
        (mux15Spec 0#4 inp.m dfltWrRsp).b.resp,
       { awready := 0#1, wready := 1#1, b := { resp := br1, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0 wrAddrIdle wrWCtlZero; dsimp only
    have hM0 : mux15Spec 0#4 (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := rfl
    have hA := leaf_addr15Wr_step (wrAddrIdle 0#4)
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 } rfl 1#1 k hDec
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 0#1, wr_sel := 0#4, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero 0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1
        br1).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hM0, BitVec.zero_and, BitVec.and_zero, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      Bool.false_eq_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      wrS0, wrAddrIdle, wrWCtlZero, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec,
      show (0#6 != 0#6) = false from rfl, show (0#6 - 0#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨inp.s0.w.data, inp.s0.w.strb, (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, inp.s1.aw.addr,
    inp.s1.w.data, inp.s1.w.strb, (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, rfl⟩,
    rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl, rfl⟩

private theorem wr2x15_step_c2 (addr data td s1a s1d : BitVec 32) (strb ts s1s : BitVec 4)
    (br2 s1br : BitVec 2) (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let sa2 : PxbarAddrWrState :=
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
      , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 slaveFifoZero sa2 wrWCtlZero 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br2
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := QVec.replicate 15 (masterWrS2Idle addr data strb) }
    let res := pxbar2x15WrStepCore st inp
    (∃ td' ts' br3 s1a' s1d' s1s' s1br',
      res.1 = { s0 := wrS0 (sFifoPushed k)
                  { sa2 with m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
                  { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
                  0#1 1#1 addr data td' strb ts' 1#1 1#1 0#1 br3
              , s1 := slaveWrIdle s1a' s1d' s1s' s1br'
              , m  := mkWrM k addr data strb (mWrGrant addr data strb) }) ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let sa2 : PxbarAddrWrState :=
    { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
    , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
    , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
  let st : Pxbar2x15WrState :=
    { s0 := wrS0 slaveFifoZero sa2 wrWCtlZero 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br2
    , s1 := slaveWrIdle s1a s1d s1s s1br
    , m  := QVec.replicate 15 (masterWrS2Idle addr data strb) }
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrGrant addr data strb else masterWrS2Idle addr data strb
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := addr, valid := 0#1 }
               , w := { data := data, strb := strb, valid := 0#1 }, bready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mNext, mOut]; rw [qvec_getD_replicate _ _ j.val j.isLt, hRst]
    simp only [mkMasterWrS2In, wrS0, sa2, wrWCtlZero, slaveWrIdle, slaveFifoZero,
      BitVec.zero_and, BitVec.and_zero, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrGrant]
      exact leaf_mWrS2_grant addr data addr data s1a s1d strb strb s1s
        (inp.m.getD dfltWrRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle addr data addr s1a data s1d strb strb s1s
        (inp.m.getD dfltWrRsp j.val)
  change (∃ td' ts' br3 s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 slaveFifoZero sa2 wrWCtlZero 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br2) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoPushed k) { sa2 with m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
        { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
        0#1 1#1 addr data inp.s0.w.data strb inp.s0.w.strb 1#1 1#1 0#1
        (mux15Spec 0#4 inp.m dfltWrRsp).b.resp,
       { awready := 0#1, wready := 1#1, b := { resp := br2, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0; dsimp only [sa2, wrWCtlZero, slaveFifoZero]
    have hMk0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hM0 : mux15Spec 0#4 (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := rfl
    have hA := leaf_addr15Wr_step sa2
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step slaveFifoZero
      { rst := 0#1, wr_en := 1#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 slaveFifoZero sa2 wrWCtlZero 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br2).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hMk0, hM0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, sa2, wrWCtlZero, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, sFifoPushed, slaveFifoZero,
      show (0#6 != 0#6) = false from rfl, show (0#6 + 1#6) = 1#6 from rfl,
      show (0#6 - 0#6) = 0#6 from rfl, show (0#6).extractLsb' 0 5 = 0#5 from rfl,
      show (0#5).toNat = 0 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      show (QVec.replicate 32 0#1).set 0 0#1 = QVec.replicate 32 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl, rfl⟩

private theorem wr2x15_step_c3 (addr data td s1a s1d : BitVec 32) (strb ts s1s : BitVec 4)
    (br3 s1br : BitVec 2) (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let sa3 : PxbarAddrWrState :=
      { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
      , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
      , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
    let wc3 : PxbarWrSlaveWState :=
      { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 (sFifoPushed k) sa3 wc3 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br3
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := mkWrM k addr data strb (mWrGrant addr data strb) }
    let res := pxbar2x15WrStepCore st inp
    (∃ td' ts' br4 s1a' s1d' s1s' s1br',
      res.1 = { s0 := wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
                  0#1 1#1 addr data td' strb ts' 1#1 1#1 0#1 br4
              , s1 := slaveWrIdle s1a' s1d' s1s' s1br'
              , m  := mkWrM k addr data strb (mWrLaunchAw addr data strb) }) ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let sa3 : PxbarAddrWrState :=
    { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
    , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
    , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
  let wc3 : PxbarWrSlaveWState :=
    { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
  let st : Pxbar2x15WrState :=
    { s0 := wrS0 (sFifoPushed k) sa3 wc3 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br3
    , s1 := slaveWrIdle s1a s1d s1s s1br
    , m  := mkWrM k addr data strb (mWrGrant addr data strb) }
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrLaunchAw addr data strb else masterWrS2Idle addr data strb
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_awrdy1 := 0#1
    , int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := addr, valid := 0#1 }
               , w := { data := data, strb := strb, valid := 0#1 }, bready := 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mkWrM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, sa3, wc3, sFifoPushed, slaveWrIdle, slaveFifoZero,
      show BitVec.ofBool (0#1 == 0#1) = 1#1 from rfl, BitVec.zero_and,
      BitVec.and_self, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrGrant, mWrLaunchAw]
      exact leaf_mWrS2_launch_aw addr data s1a s1d strb s1s (inp.m.getD dfltWrRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle addr data addr s1a data s1d strb strb s1s
        (inp.m.getD dfltWrRsp j.val)
  change (∃ td' ts' br4 s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoPushed k) sa3 wc3 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br3) inp.s0
      (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
        0#1 1#1 addr data inp.s0.w.data strb inp.s0.w.strb 1#1 1#1 0#1
        (mux15Spec 0#4 inp.m dfltWrRsp).b.resp,
       { awready := 0#1, wready := 1#1, b := { resp := br3, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0; dsimp only [sa3, wc3, sFifoPushed, slaveFifoZero]
    have hMux1 : mux15Spec k (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
        0#1 = 1#1 := by rw [mux15Spec_ofFn k hK]; simp
    have hMk0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hA := leaf_addr15Wr_step sa3
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := 1#1, m_wc_ready := 0#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPushed k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 (sFifoPushed k) sa3 wc3 0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br3).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec 0#4 inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hMux1, hMk0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, sa3, wc3, sFifoPushed, slaveFifoZero]
      at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    have hGet0 : ((QVec.replicate 32 0#4).set 0 k).getD 0#4 0 = k := rfl
    simp only [hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, sFifoPopped, sFifoPushed,
      wrAddrIdle, slaveFifoZero, show (0#6 != 1#6) = true from rfl, show (0#6 + 1#6) = 1#6 from rfl,
      show (1#6 - 0#6) = 1#6 from rfl, show (0#6).extractLsb' 0 5 = 0#5 from rfl,
      show (0#5).toNat = 0 from rfl, show (1#6).extractLsb' 5 1 = 0#1 from rfl,
      show (1#6).extractLsb' 4 1 = 0#1 from rfl, hGet0,
      show (QVec.replicate 32 0#1).getD 0#1 0 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_true, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_⟩
  rw [qvec_getD_ofFn]; exact ⟨rfl, rfl, rfl⟩

private theorem wr2x15_step_c4 (addr data td s1a s1d : BitVec 32) (strb ts s1s : BitVec 4)
    (br4 s1br : BitVec 2) (k : BitVec 4) (hK : k.toNat < 15) (inp : Pxbar2x15WrIn)
    (hRst : inp.rst = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkAw : (inp.m.getD dfltWrRsp k.toNat).awready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let wc3 : PxbarWrSlaveWState :=
      { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
                0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br4
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := mkWrM k addr data strb (mWrLaunchAw addr data strb) }
    let res := pxbar2x15WrStepCore st inp
    (∃ s0d5 s0s5 br5 s1a' s1d' s1s' s1br',
      res.1 = { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
                  1#1 0#1 addr s0d5 td s0s5 ts 0#1 1#1 0#1 br5
              , s1 := slaveWrIdle s1a' s1d' s1s' s1br'
              , m  := mkWrM k addr data strb (mWrLaunchW addr data strb) }) ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).aw = { addr := addr, valid := 1#1 } ∧
    (res.2.m.getD dfltWrReq k.toNat).w.valid = 0#1 ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let wc3 : PxbarWrSlaveWState :=
    { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
  let st : Pxbar2x15WrState :=
    { s0 := wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
              0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br4
    , s1 := slaveWrIdle s1a s1d s1s s1br
    , m  := mkWrM k addr data strb (mWrLaunchAw addr data strb) }
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrLaunchW addr data strb else masterWrS2Idle addr data strb
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1
    , int_wrdy0 := if j.val = k.toNat then 1#1 else 0#1, int_wrdy1 := 0#1
    , int_bval0 := if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid
    , int_bval1 := 0#1
    , m_req := { aw := { addr := addr, valid := if j.val = k.toNat then 1#1 else 0#1 }
               , w := { data := data, strb := strb, valid := 0#1 }
               , bready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mkWrM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, wrAddrIdle, wc3, sFifoPopped, sFifoPushed, slaveWrIdle,
      slaveFifoZero, show BitVec.ofBool (0#1 == 0#1) = 1#1 from rfl, BitVec.zero_and,
      BitVec.and_self, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrLaunchAw, mWrLaunchW]
      have hMr : inp.m.getD dfltWrRsp k.toNat =
          { awready := 1#1, wready := (inp.m.getD dfltWrRsp k.toNat).wready
          , b := { resp := (inp.m.getD dfltWrRsp k.toNat).b.resp, valid := 0#1 } } := by
        cases h : inp.m.getD dfltWrRsp k.toNat with
        | mk aw wr b =>
          cases b with | mk br bv =>
          simp only [h] at hMkAw hMkNoB; subst hMkAw hMkNoB; rfl
      rw [hMr]
      exact leaf_mWrS2_emit_aw_latch_w addr data addr s1a s1d strb s1s
        (inp.m.getD dfltWrRsp k.toNat).wready (inp.m.getD dfltWrRsp k.toNat).b.resp
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle addr data addr s1a data s1d strb strb s1s
        (inp.m.getD dfltWrRsp j.val)
  change (∃ s0d5 s0s5 br5 s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
        0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br4) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
      (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 addr inp.s0.w.data td inp.s0.w.strb ts 0#1 1#1 0#1
        (mux15Spec k inp.m dfltWrRsp).b.resp,
       { awready := 0#1, wready := 1#1, b := { resp := br4, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0
    dsimp only [wrAddrIdle, wc3, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMux1 : mux15Spec k (QVec.ofFn fun j : Fin 15 => if j.val = k.toNat then 1#1 else 0#1)
        0#1 = 1#1 := by rw [mux15Spec_ofFn k hK]; simp
    have hMux0 : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid) 0#1 = 0#1 := by
      rw [mux15Spec_ofFn k hK]; simp
    have hA := leaf_addr15Wr_step { wrAddrIdle k with s_axil_aready_reg := 1#1 }
      { rst := 0#1, s_axil_a := { addr := addr, valid := 1#1 }
      , m_axil_aready := mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1
      , m_wc_ready := 0#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 } wc3
        0#1 1#1 addr data td strb ts 1#1 1#1 0#1 br4).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 1#1, wready := 1#1
             , b := { resp := (mux15Spec k inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hMux1, hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, wrAddrIdle, wc3, wrWCtlZero,
      sFifoPopped, sFifoPushed, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, show (1#6 != 1#6) = false from rfl,
      show (1#6 - 1#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
      ite_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, rfl, rfl, ?_, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]; simp
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem wr2x15_step_c5 (addr data s0d5 td s1a s1d : BitVec 32)
    (strb s0s5 ts s1s : BitVec 4) (br5 s1br : BitVec 2) (k : BitVec 4) (hK : k.toNat < 15)
    (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkW : (inp.m.getD dfltWrRsp k.toNat).wready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
                1#1 0#1 addr s0d5 td s0s5 ts 0#1 1#1 0#1 br5
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := mkWrM k addr data strb (mWrLaunchW addr data strb) }
    let res := pxbar2x15WrStepCore st inp
    (∃ s0a' s0d' s0s' br6 s1a' s1d' s1s' s1br',
      res.1 = wrWaitState k s0a' s0d' td addr s0d5 s1a' s1d' s0s' ts s0s5 s1s' br6 s1br') ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).aw.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).w = { data := data, strb := strb, valid := 1#1 } ∧
    (∀ j : Fin 15, j.val ≠ k.toNat →
      (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
      (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let st : Pxbar2x15WrState :=
    { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
              1#1 0#1 addr s0d5 td s0s5 ts 0#1 1#1 0#1 br5
    , s1 := slaveWrIdle s1a s1d s1s s1br
    , m  := mkWrM k addr data strb (mWrLaunchW addr data strb) }
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrWait addr s0d5 s0s5 else masterWrS2Idle addr s0d5 s0s5
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid
    , int_bval1 := 0#1
    , m_req := { aw := { addr := addr, valid := 0#1 }
               , w := { data := data, strb := strb, valid := if j.val = k.toNat then 1#1 else 0#1 }
               , bready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, mkWrM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed,
      slaveWrIdle, slaveFifoZero, BitVec.zero_and, BitVec.and_zero, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrLaunchW, mWrWait]
      have hMr : inp.m.getD dfltWrRsp k.toNat =
          { awready := (inp.m.getD dfltWrRsp k.toNat).awready, wready := 1#1
          , b := { resp := (inp.m.getD dfltWrRsp k.toNat).b.resp, valid := 0#1 } } := by
        cases h : inp.m.getD dfltWrRsp k.toNat with
        | mk aw wr b =>
          cases b with | mk br bv =>
          simp only [h] at hMkW hMkNoB; subst hMkW hMkNoB; rfl
      rw [hMr]
      exact leaf_mWrS2_emit_w addr data addr s1a s0d5 s1d strb s0s5 s1s
        (inp.m.getD dfltWrRsp k.toNat).awready (inp.m.getD dfltWrRsp k.toNat).b.resp
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle addr data addr s1a s0d5 s1d strb s0s5 s1s
        (inp.m.getD dfltWrRsp j.val)
  change (∃ s0a' s0d' s0s' br6 s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 addr s0d5 td s0s5 ts 0#1 1#1 0#1 br5) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 inp.s0.aw.addr inp.s0.w.data td inp.s0.w.strb ts 0#1 1#1 0#1
        (mux15Spec k inp.m dfltWrRsp).b.resp,
       { awready := 1#1, wready := 1#1, b := { resp := br5, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0
    dsimp only [wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMk0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hMux0 : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
        if j.val = k.toNat then 0#1 else (inp.m.getD dfltWrRsp j.val).b.valid) 0#1 = 0#1 := by
      rw [mux15Spec_ofFn k hK]; simp
    have hA := leaf_addr15Wr_step (wrAddrIdle k)
      { rst := 0#1, s_axil_a := { addr := addr, valid := 0#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const addr)).interp.1 (qDecodeAddr15 (.const addr)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 addr s0d5 td s0s5 ts 0#1 1#1 0#1 br5).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec k inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hMk0, hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, wrAddrIdle, wrWCtlZero,
      sFifoPopped, sFifoPushed, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec,
      show (1#6 != 1#6) = false from rfl, show (1#6 - 1#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, ?_, ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]; simp
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem wr2x15_step_wait (k : BitVec 4) (hK : k.toNat < 15)
    (s0a s0d td ma md s1a s1d : BitVec 32) (s0s ts ms s1s : BitVec 4) (s0br s1br : BitVec 2)
    (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkNoB : (inp.m.getD dfltWrRsp k.toNat).b.valid = 0#1) :
    let res := pxbar2x15WrStepCore
      (wrWaitState k s0a s0d td ma md s1a s1d s0s ts ms s1s s0br s1br) inp
    (∃ s0a' s0d' s0s' s0br' s1a' s1d' s1s' s1br',
      res.1 = wrWaitState k s0a' s0d' td s0a s0d s1a' s1d' s0s' ts s0s s1s' s0br' s1br') ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let st := wrWaitState k s0a s0d td ma md s1a s1d s0s ts ms s1s s0br s1br
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrWait s0a s0d s0s else masterWrS2Idle s0a s0d s0s
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := ma, valid := 0#1 }
               , w := { data := md, strb := ms, valid := 0#1 }
               , bready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, wrWaitState, mkWrM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed,
      slaveWrIdle, slaveFifoZero, BitVec.zero_and, BitVec.and_zero, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrWait]
      simpa [hMkNoB, masterFifoS2Zero] using
        leaf_mWrS2_wait_or_ret ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp j.val)
  change (∃ s0a' s0d' s0s' s0br' s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, wrWaitState, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 1#1 0#1 s0br) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 inp.s0.aw.addr inp.s0.w.data td inp.s0.w.strb ts 0#1 1#1 0#1
        (mux15Spec k inp.m dfltWrRsp).b.resp,
       { awready := 1#1, wready := 1#1, b := { resp := s0br, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0
    dsimp only [wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMk0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hMux0 : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
        (inp.m.getD dfltWrRsp j.val).b.valid) 0#1 = 0#1 := by
      rw [mux15Spec_ofFn k hK]; exact hMkNoB
    have hA := leaf_addr15Wr_step (wrAddrIdle k)
      { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const s0a)).interp.1 (qDecodeAddr15 (.const s0a)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 0#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 1#1 0#1 s0br).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1
             , b := { resp := (mux15Spec k inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl
    simp only [hMk0, hMux0, BitVec.zero_and, BitVec.and_zero, BitVec.and_self, BitVec.or_zero,
      show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, wrAddrIdle, wrWCtlZero,
      sFifoPopped, sFifoPushed, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec,
      show (1#6 != 1#6) = false from rfl, show (1#6 - 1#6) = 0#6 from rfl,
      show (0#6).extractLsb' 5 1 = 0#1 from rfl, show (0#6).extractLsb' 4 1 = 0#1 from rfl,
      quartz_simp, bv1_zero_eq_one_f, ite_false, Bool.or_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem wr2x15_step_resp (k : BitVec 4) (hK : k.toNat < 15)
    (s0a s0d td ma md s1a s1d : BitVec 32) (s0s ts ms s1s : BitVec 4)
    (s0br s1br bresp : BitVec 2) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS0Aw : inp.s0.aw.valid = 0#1) (hS0W : inp.s0.w.valid = 0#1) (hS0Br : inp.s0.bready = 1#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1)
    (hMkB : (inp.m.getD dfltWrRsp k.toNat).b = { resp := bresp, valid := 1#1 }) :
    let res := pxbar2x15WrStepCore
      (wrWaitState k s0a s0d td ma md s1a s1d s0s ts ms s1s s0br s1br) inp
    (∃ s0a' s0d' s0s' s1a' s1d' s1s' s1br',
      res.1 = { s0 := wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
                  1#1 0#1 s0a' s0d' td s0s' ts 0#1 0#1 1#1 bresp
              , s1 := slaveWrIdle s1a' s1d' s1s' s1br'
              , m  := mkWrM k s0a s0d s0s (mWrDone s0a s0d s0s) }) ∧
    res.2.s0.b.valid = 0#1 ∧ res.2.s1.b.valid = 0#1 ∧
    (res.2.m.getD dfltWrReq k.toNat).bready = 1#1 ∧
    (∀ j : Fin 15, (res.2.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (res.2.m.getD dfltWrReq j.val).w.valid = 0#1) ∧
    (∀ j : Fin 15, j.val ≠ k.toNat → (res.2.m.getD dfltWrReq j.val).bready = 0#1) := by
  let st := wrWaitState k s0a s0d td ma md s1a s1d s0s ts ms s1s s0br s1br
  have hMkBv : (inp.m.getD dfltWrRsp k.toNat).b.valid = 1#1 := by rw [hMkB]
  let mNext : Fin 15 → PxbarMasterWrS2State := fun j =>
    if j.val = k.toNat then mWrDone s0a s0d s0s else masterWrS2Idle s0a s0d s0s
  let mOut : Fin 15 → PxbarMasterWrS2Out := fun j =>
    { int_awrdy0 := 0#1, int_awrdy1 := 0#1, int_wrdy0 := 0#1, int_wrdy1 := 0#1
    , int_bval0 := (inp.m.getD dfltWrRsp j.val).b.valid, int_bval1 := 0#1
    , m_req := { aw := { addr := ma, valid := 0#1 }
               , w := { data := md, strb := ms, valid := 0#1 }
               , bready := if j.val = k.toNat then 1#1 else 0#1 } }
  have hM : ∀ j : Fin 15,
      let r := qPxbarMasterWrS2.stepFn (st.m.getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst st.s0 st.s1 (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ
      PxbarMasterWrS2State.ofQ r.1 = mNext j ∧ PxbarMasterWrS2Out.ofQ r.2 = mOut j := fun j => by
    dsimp only [st, wrWaitState, mkWrM, mNext, mOut]; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed,
      slaveWrIdle, slaveFifoZero, BitVec.zero_and, BitVec.and_zero, bv4_eq_one_or_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, BitVec.and_self, mWrWait, mWrDone]
      simpa [hMkBv, masterFifoS2Zero] using
        leaf_mWrS2_wait_or_ret ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp k.toNat)
    · simp only [hj, ↓reduceIte, BitVec.and_zero]
      exact leaf_mWrS2_idle ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp j.val)
  change (∃ s0a' s0d' s0s' s1a' s1d' s1s' s1br', (pxbar2x15WrStepCore st inp).1 = _) ∧ _
  rw [pxbar2x15WrStepCore_step st inp mNext mOut hM]
  dsimp only [st, wrWaitState, mOut]
  rw [hRst, wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 1#1 0#1 s0br) inp.s0
      (QVec.ofFn fun _ : Fin 15 => 0#1) (QVec.ofFn fun _ : Fin 15 => 0#1)
      (QVec.ofFn fun j : Fin 15 => (inp.m.getD dfltWrRsp j.val).b.valid) =
      (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 inp.s0.aw.addr inp.s0.w.data td inp.s0.w.strb ts 0#1 0#1 1#1 bresp,
       { awready := 1#1, wready := 1#1, b := { resp := s0br, valid := 0#1 } }) := by
    unfold stepSlaveWr15Spec wrS0
    dsimp only [wrAddrIdle, wrWCtlZero, sFifoPopped, sFifoPushed, slaveFifoZero]
    have hMk0 : mux15Spec k (QVec.ofFn fun _ : Fin 15 => 0#1) 0#1 = 0#1 := mux15Spec_ofFn k hK _ _
    have hMux1 : mux15Spec k (QVec.ofFn fun j : Fin 15 =>
        (inp.m.getD dfltWrRsp j.val).b.valid) 0#1 = 1#1 := by
      rw [mux15Spec_ofFn k hK]; exact hMkBv
    have hMuxB : (mux15Spec k inp.m dfltWrRsp).b = { resp := bresp, valid := 1#1 } := by
      rw [mux15Spec_lt k hK]; exact hMkB
    have hA := leaf_addr15Wr_step (wrAddrIdle k)
      { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
      , m_axil_aready := 0#1, m_wc_ready := 1#1, m_rc_ready := 1#1 }
      rfl (qDecodeAddr15 (.const s0a)).interp.1 (qDecodeAddr15 (.const s0a)).interp.2 rfl
    have hF := leaf_sFifo_step (sFifoPopped k)
      { rst := 0#1, wr_en := 0#1, wr_sel := k, wr_dec := 0#1, rd_en := 1#1 } rfl
    have hR := leaf_sRegWr_step
      (wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 1#1 0#1 s0br).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := 0#1, wready := 0#1, b := { resp := bresp, valid := 1#1 } } } rfl
    simp only [hMk0, hMux1, hMuxB, BitVec.zero_and, BitVec.and_zero, BitVec.and_self,
      BitVec.or_zero, show (0#1 == 0#1) = true from rfl, show (0#1 == 1#1) = false from rfl,
      show (1#1 == 0#1) = false from rfl, show (1#1 == 1#1) = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, show BitVec.ofBool true = 1#1 from rfl,
      show BitVec.ofBool false = 0#1 from rfl, wrS0, wrAddrIdle, wrWCtlZero,
      sFifoPopped, sFifoPushed, slaveFifoZero] at hA hF hR ⊢
    rw [hA.1, hA.2, hF, hR.1, hR.2]
    simp only [hS0Aw, hS0W, hS0Br, wSkidSliceSpec, bSimpleSliceSpec, sFifoDone, sFifoPopped,
      sFifoPushed, slaveFifoZero, show (1#6 != 1#6) = false from rfl,
      show (1#6 - 1#6) = 0#6 from rfl, show (0#6).extractLsb' 5 1 = 0#1 from rfl,
      show (0#6).extractLsb' 4 1 = 0#1 from rfl, quartz_simp, bv1_zero_eq_one_f,
      ite_false]; rfl
  rw [hS0]
  refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, rfl, rfl, ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [qvec_getD_ofFn dfltWrReq _ ⟨k.toNat, hK⟩]; simp
  · rw [qvec_getD_ofFn]; exact ⟨rfl, rfl⟩
  · rw [qvec_getD_ofFn]; simp [hj]

private theorem wr2x15_step_deliv (k : BitVec 4)
    (s0a s0d td ma md s1a s1d : BitVec 32) (s0s ts ms s1s : BitVec 4)
    (s1br bresp : BitVec 2) (inp : Pxbar2x15WrIn) (hRst : inp.rst = 0#1)
    (hS1Aw : inp.s1.aw.valid = 0#1) (hS1W : inp.s1.w.valid = 0#1) (hS1Br : inp.s1.bready = 1#1) :
    let st : Pxbar2x15WrState :=
      { s0 := wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
                1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp
      , s1 := slaveWrIdle s1a s1d s1s s1br
      , m  := mkWrM k ma md ms (mWrDone ma md ms) }
    let out := (pxbar2x15WrStepCore st inp).2
    out.s0.b = { resp := bresp, valid := 1#1 } ∧ out.s1.b.valid = 0#1 ∧
    (∀ j : Fin 15, (out.m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                   (out.m.getD dfltWrReq j.val).w.valid = 0#1 ∧
                   (out.m.getD dfltWrReq j.val).bready = 0#1) := by
  unfold pxbar2x15WrStepCore; dsimp only
  have hM : ∀ j : Fin 15,
      (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        ((mkWrM k ma md ms (mWrDone ma md ms)).getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In inp.rst
          (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
            1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp)
          (slaveWrIdle s1a s1d s1s s1br) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).m_req =
        { aw := { addr := ma, valid := 0#1 }
        , w := { data := md, strb := ms, valid := 0#1 }, bready := 0#1 } := fun j => by
    unfold mkWrM; rw [qvec_getD_ofFn, hRst]
    simp only [mkMasterWrS2In, wrS0, wrAddrIdle, wrWCtlZero, sFifoDone, sFifoPopped, sFifoPushed,
      slaveWrIdle, slaveFifoZero, BitVec.zero_and, BitVec.and_zero]
    by_cases hj : j.val = k.toNat
    · simp only [hj, ↓reduceIte, mWrDone]
      exact leaf_mWrS2_done ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp k.toNat)
    · simp only [hj, ↓reduceIte]
      exact congrArg PxbarMasterWrS2Out.m_req
        (leaf_mWrS2_idle ma md s0a s1a s0d s1d ms s0s s1s (inp.m.getD dfltWrRsp j.val)).2
  have hS1 : (stepSlaveWr15Spec 0#1 inp.m (slaveWrIdle s1a s1d s1s s1br) inp.s1
      (QVec.ofFn fun j : Fin 15 => (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        ((mkWrM k ma md ms (mWrDone ma md ms)).getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1
          (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
            1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp)
          (slaveWrIdle s1a s1d s1s s1br) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_awrdy1)
      (QVec.ofFn fun j : Fin 15 => (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        ((mkWrM k ma md ms (mWrDone ma md ms)).getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1
          (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
            1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp)
          (slaveWrIdle s1a s1d s1s s1br) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_wrdy1)
      (QVec.ofFn fun j : Fin 15 => (PxbarMasterWrS2Out.ofQ (qPxbarMasterWrS2.stepFn
        ((mkWrM k ma md ms (mWrDone ma md ms)).getD (masterWrS2Idle 0#32 0#32 0#4) j.val).toQ
        (mkMasterWrS2In 0#1
          (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
            1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp)
          (slaveWrIdle s1a s1d s1s s1br) (BitVec.ofNat 4 j.val)
          (inp.m.getD dfltWrRsp j.val)).toQ).2).int_bval1)).2.b.valid = 0#1 := by
    rw [wr_s1_quiescent_step s1a s1d s1s s1br inp.m inp.s1 _ _ _ hS1Aw hS1W hS1Br]
  have hS0 : ∀ awr0 wr0 bv0, (stepSlaveWr15Spec 0#1 inp.m
      (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp) inp.s0 awr0 wr0 bv0).2.b =
      { resp := bresp, valid := 1#1 } := fun awr0 wr0 bv0 => by
    unfold stepSlaveWr15Spec
    dsimp only [wrS0, wrAddrIdle, wrWCtlZero, sFifoDone, sFifoPopped, sFifoPushed, slaveFifoZero]
    simp only [BitVec.and_zero, BitVec.or_zero, show (0#1 == 1#1) = false from rfl,
      Bool.false_eq_true, ite_false, show BitVec.ofBool (0#1 == 0#1) = 1#1 from rfl]
    have hR := (leaf_sRegWr_step
      (wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
        1#1 0#1 s0a s0d td s0s ts 0#1 0#1 1#1 bresp).sReg
      { rst := 0#1, s := inp.s0
      , m := { awready := (PxbarAddrOut.ofQ (qPxbarAddr15Wr.stepFn (wrAddrIdle k).toQ
                 (PxbarAddrIn.toQ { rst := 0#1, s_axil_a := { addr := s0a, valid := 0#1 }
                                  , m_axil_aready := mux15Spec k awr0 0#1
                                  , m_wc_ready := 1#1, m_rc_ready := 1#1 })).2).s_axil_aready
             , wready := mux15Spec k wr0 0#1
             , b := { resp := (mux15Spec k inp.m dfltWrRsp).b.resp, valid := 0#1 } } } rfl).2
    have hR' := congrArg (fun o => o.s.b) hR
    dsimp only [wrS0, bSimpleSliceSpec] at hR'
    exact hR'
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [hRst]; exact hS0 _ _ _
  · rw [hRst]; exact hS1
  · rw [qvec_getD_ofFn, hM j]; exact ⟨rfl, rfl, rfl⟩

public section

/-- **Exact `2×15` `bao_common.py` `pxbar` BIO Write Routing, Zero-Crosstalk & Strict `BVALID`
Ordering Theorem (`4,892` FF, `<= std3`):**
Starting from post-reset ready state `pxbar2x15ReadyState`, under single-outstanding `p_axil` (`s0`)
write traffic `(addr, data, strb)` to any `decodeBioPort addr = some (port, off)`
(`0x5012_4000..0x5012_CFFF`) with `dma_axil` (`s1`) quiescent (`A3 SoleBioHost`) and arbitrary
interfering responses on all 14 other master ports, for any wait count `w : Nat`:
1. `qOssPxbar2x15Full` accepts `(AW(addr), W(data, strb))` on cycle `0`, emits
   `AW = { addr, valid = 1 }` on cycle `4`, and emits `W = { data, strb, valid = 1 }` on cycle `5`
   on the **exact** master port `k = bioPortPxbar15Slot port` (`2..10`).
2. Every other cycle `t ≠ 4` (`t ≤ 7 + w`) has `m[k].aw.valid = 0`, and every cycle `t ≠ 5`
   has `m[k].w.valid = 0` (no duplicate beats).
3. Every non-target port `j ≠ k` (`0..14`) sees `aw.valid = 0 ∧ w.valid = 0 ∧ bready = 0` on
   **every** cycle `t ≤ 7 + w` (zero crosstalk across all 14 other master ports).
4. `p_axil` (`s0`) sees `b.valid = 0` on every cycle `t ≤ 6 + w` — strictly AFTER `m[k]` presents
   `b.valid = 1` on cycle `6 + w` (while `m[k].bready = 1` handshakes it) — and receives the exact
   `(bresp, valid = 1)` on cycle `7 + w`, with `dma_axil` (`s1.b.valid = 0`) untouched. -/
theorem qOssPxbar2x15Full_bio_write_exact
    (addr data : BitVec 32) (strb : BitVec 4) (bresp : BitVec 2)
    (port : BioPort) (off : BitVec 12) (w : Nat)
    (hDec : decodeBioPort addr = some (port, off))
    (inputs : Nat → Pxbar2x15In)
    (hRst : ∀ t, t ≤ 7 + w → (inputs t).rst = 0#1)
    (hS1 : ∀ t, t ≤ 7 + w → (inputs t).s1.aw.valid = 0#1 ∧
                            (inputs t).s1.w.valid = 0#1 ∧ (inputs t).s1.bready = 1#1)
    (hS0C0 : (inputs 0).s0.aw = { addr := addr, valid := 1#1 } ∧
             (inputs 0).s0.w = { data := data, strb := strb, valid := 1#1 } ∧
             (inputs 0).s0.bready = 1#1)
    (hS0Idle : ∀ t, 1 ≤ t → t ≤ 7 + w →
      (inputs t).s0.aw.valid = 0#1 ∧ (inputs t).s0.w.valid = 0#1 ∧ (inputs t).s0.bready = 1#1)
    (hMkAw : ((inputs 4).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).awready = 1#1)
    (hMkW  : ((inputs 5).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).wready = 1#1)
    (hMkNoB : ∀ t, 4 ≤ t → t < 6 + w →
      ((inputs t).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b.valid = 0#1)
    (hMkB : ((inputs (6 + w)).m.getD axilRspZero (bioPortPxbar15Slot port).toNat).b =
      { resp := bresp, valid := 1#1 }) :
    let k := bioPortPxbar15Slot port
    let outAt (t : Nat) :=
      Pxbar2x15Out.ofQ (qOssPxbar2x15Full.outAt pxbar2x15ReadyState.toQ
        (fun i => (inputs i).toQ) t)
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
    (∀ t, t ≤ 7 + w → (outAt t).s1.b.valid = 0#1) := by
  intro k outAt
  have hK : k.toNat < 15 := by
    have hb := bioPortPxbar15Slot_bounds port; change (bioPortPxbar15Slot port).toNat < 15; omega
  have hDec15 : (qDecodeAddr15 (.const addr)).interp = (1#1, k) :=
    (decodeBioPort_pxbar_exact addr port off hDec).2
  let wrIns (t : Nat) : Pxbar2x15WrIn := pxbar2x15InToWr (inputs t)
  let wrSt (t : Nat) : Pxbar2x15WrState :=
    Pxbar2x15WrState.ofQ (qOssPxbar2x15FullWr.stateAt pxbar2x15WrReady.toQ
      (fun i => (wrIns i).toQ) t)
  let wrOut (t : Nat) : Pxbar2x15WrOut :=
    Pxbar2x15WrOut.ofQ (qOssPxbar2x15FullWr.outAt pxbar2x15WrReady.toQ
      (fun i => (wrIns i).toQ) t)
  have hOutEq : ∀ t, (outAt t).s0.awready = (wrOut t).s0.awready ∧
      (outAt t).s0.wready = (wrOut t).s0.wready ∧
      (outAt t).s0.b = (wrOut t).s0.b ∧ (outAt t).s1.b = (wrOut t).s1.b ∧
      (∀ j : Fin 15, ((outAt t).m.getD axilReqNPZero j.val).aw =
                       ((wrOut t).m.getD dfltWrReq j.val).aw ∧
                     ((outAt t).m.getD axilReqNPZero j.val).w =
                       ((wrOut t).m.getD dfltWrReq j.val).w ∧
                     ((outAt t).m.getD axilReqNPZero j.val).bready =
                       ((wrOut t).m.getD dfltWrReq j.val).bready) := fun t => by
    have hD := qOssPxbar2x15Full_outAt_decomposes pxbar2x15ReadyState inputs t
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
  have hSt0 : wrSt 0 = pxbar2x15WrReady := by
    simp [wrSt, qseq_stateAt_zero, Pxbar2x15WrState.ofQ_toQ]
  have hC0 := wr2x15_step_c0 addr data strb (wrIns 0) (hRst 0 (by omega))
    hS0C0.1 hS0C0.2.1 hS0C0.2.2
    (hS1 0 (by omega)).1 (hS1 0 (by omega)).2.1 (hS1 0 (by omega)).2.2
  rcases hC0 with ⟨⟨br1, s1a1, s1d1, s1s1, s1br1, hSt1Eq⟩, hO0Aw, hO0W, hO0B, hO0S1, hO0M⟩
  have hSt1 : wrSt 1 =
      { s0 := wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero
                0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1 br1
      , s1 := slaveWrIdle s1a1 s1d1 s1s1 s1br1
      , m  := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) } := by
    rw [show wrSt 1 = (pxbar2x15WrStepCore (wrSt 0) (wrIns 0)).1 from wr_stateAt_succ _ _ 0, hSt0]
    exact hSt1Eq
  have hO0 : wrOut 0 = (pxbar2x15WrStepCore pxbar2x15WrReady (wrIns 0)).2 := by
    rw [show wrOut 0 = (pxbar2x15WrStepCore (wrSt 0) (wrIns 0)).2 from wr_outAt_eq _ _ 0, hSt0]
  have hC1 := wr2x15_step_c1 addr data s1a1 s1d1 strb s1s1 br1 s1br1 k hDec15 (wrIns 1)
    (hRst 1 (by omega)) (hS0Idle 1 (by omega) (by omega)).2.1
    (hS0Idle 1 (by omega) (by omega)).2.2
    (hS1 1 (by omega)).1 (hS1 1 (by omega)).2.1 (hS1 1 (by omega)).2.2
  rcases hC1 with ⟨⟨td1, ts1, br2, s1a2, s1d2, s1s2, s1br2, hSt2Eq⟩, hO1B, hO1S1, hO1M⟩
  have hSt2 : wrSt 2 =
      { s0 := wrS0 slaveFifoZero
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
          , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
          wrWCtlZero 0#1 1#1 addr data td1 strb ts1 1#1 1#1 0#1 br2
      , s1 := slaveWrIdle s1a2 s1d2 s1s2 s1br2
      , m  := QVec.replicate 15 (masterWrS2Idle addr data strb) } := by
    rw [show wrSt 2 = (pxbar2x15WrStepCore (wrSt 1) (wrIns 1)).1 from wr_stateAt_succ _ _ 1, hSt1]
    exact hSt2Eq
  have hO1 : wrOut 1 = (pxbar2x15WrStepCore
      { s0 := wrS0 slaveFifoZero (wrAddrIdle 0#4) wrWCtlZero
                0#1 1#1 addr data 0#32 strb 0#4 1#1 1#1 0#1 br1
      , s1 := slaveWrIdle s1a1 s1d1 s1s1 s1br1
      , m  := QVec.replicate 15 (masterWrS2Idle 0#32 0#32 0#4) } (wrIns 1)).2 := by
    rw [show wrOut 1 = (pxbar2x15WrStepCore (wrSt 1) (wrIns 1)).2 from wr_outAt_eq _ _ 1, hSt1]
  have hC2 := wr2x15_step_c2 addr data td1 s1a2 s1d2 strb ts1 s1s2 br2 s1br2 k hK (wrIns 2)
    (hRst 2 (by omega)) (hS0Idle 2 (by omega) (by omega)).2.1
    (hS0Idle 2 (by omega) (by omega)).2.2
    (hS1 2 (by omega)).1 (hS1 2 (by omega)).2.1 (hS1 2 (by omega)).2.2
  rcases hC2 with ⟨⟨td2, ts2, br3, s1a3, s1d3, s1s3, s1br3, hSt3Eq⟩, hO2B, hO2S1, hO2M⟩
  have hSt3 : wrSt 3 =
      { s0 := wrS0 (sFifoPushed k)
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
          , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
          { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
          0#1 1#1 addr data td2 strb ts2 1#1 1#1 0#1 br3
      , s1 := slaveWrIdle s1a3 s1d3 s1s3 s1br3
      , m  := mkWrM k addr data strb (mWrGrant addr data strb) } := by
    rw [show wrSt 3 = (pxbar2x15WrStepCore (wrSt 2) (wrIns 2)).1 from wr_stateAt_succ _ _ 2, hSt2]
    exact hSt3Eq
  have hO2 : wrOut 2 = (pxbar2x15WrStepCore
      { s0 := wrS0 slaveFifoZero
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
          , m_wc_valid_reg := 1#1, m_rc_valid_reg := 1#1 }
          wrWCtlZero 0#1 1#1 addr data td1 strb ts1 1#1 1#1 0#1 br2
      , s1 := slaveWrIdle s1a2 s1d2 s1s2 s1br2
      , m  := QVec.replicate 15 (masterWrS2Idle addr data strb) } (wrIns 2)).2 := by
    rw [show wrOut 2 = (pxbar2x15WrStepCore (wrSt 2) (wrIns 2)).2 from wr_outAt_eq _ _ 2, hSt2]
  have hC3 := wr2x15_step_c3 addr data td2 s1a3 s1d3 strb ts2 s1s3 br3 s1br3 k hK (wrIns 3)
    (hRst 3 (by omega)) (hS0Idle 3 (by omega) (by omega)).2.1
    (hS0Idle 3 (by omega) (by omega)).2.2
    (hS1 3 (by omega)).1 (hS1 3 (by omega)).2.1 (hS1 3 (by omega)).2.2
  rcases hC3 with ⟨⟨td3, ts3, br4, s1a4, s1d4, s1s4, s1br4, hSt4Eq⟩, hO3B, hO3S1, hO3M⟩
  have hSt4 : wrSt 4 =
      { s0 := wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 }
          { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
          0#1 1#1 addr data td3 strb ts3 1#1 1#1 0#1 br4
      , s1 := slaveWrIdle s1a4 s1d4 s1s4 s1br4
      , m  := mkWrM k addr data strb (mWrLaunchAw addr data strb) } := by
    rw [show wrSt 4 = (pxbar2x15WrStepCore (wrSt 3) (wrIns 3)).1 from wr_stateAt_succ _ _ 3, hSt3]
    exact hSt4Eq
  have hO3 : wrOut 3 = (pxbar2x15WrStepCore
      { s0 := wrS0 (sFifoPushed k)
          { state_reg := 1#1, s_axil_aready_reg := 0#1, m_select_reg := k
          , m_axil_avalid_reg := 1#1, m_decerr_reg := 0#1
          , m_wc_valid_reg := 0#1, m_rc_valid_reg := 0#1 }
          { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
          0#1 1#1 addr data td2 strb ts2 1#1 1#1 0#1 br3
      , s1 := slaveWrIdle s1a3 s1d3 s1s3 s1br3
      , m  := mkWrM k addr data strb (mWrGrant addr data strb) } (wrIns 3)).2 := by
    rw [show wrOut 3 = (pxbar2x15WrStepCore (wrSt 3) (wrIns 3)).2 from wr_outAt_eq _ _ 3, hSt3]
  have hMk4Aw : ((wrIns 4).m.getD dfltWrRsp k.toNat).awready = 1#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkAw
  have hMk4NoB : ((wrIns 4).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
    rw [hMGet 4 k.toNat hK]; exact hMkNoB 4 (by omega) (by omega)
  have hC4 := wr2x15_step_c4 addr data td3 s1a4 s1d4 strb ts3 s1s4 br4 s1br4 k hK (wrIns 4)
    (hRst 4 (by omega)) (hS0Idle 4 (by omega) (by omega)).2.1
    (hS0Idle 4 (by omega) (by omega)).2.2
    (hS1 4 (by omega)).1 (hS1 4 (by omega)).2.1 (hS1 4 (by omega)).2.2 hMk4Aw hMk4NoB
  rcases hC4 with ⟨⟨s0d5, s0s5, br5, s1a5, s1d5, s1s5, s1br5, hSt5Eq⟩,
    hO4B, hO4S1, hO4MkAw, hO4MkW, hO4NoX⟩
  have hSt5 : wrSt 5 =
      { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
          1#1 0#1 addr s0d5 td3 s0s5 ts3 0#1 1#1 0#1 br5
      , s1 := slaveWrIdle s1a5 s1d5 s1s5 s1br5
      , m  := mkWrM k addr data strb (mWrLaunchW addr data strb) } := by
    rw [show wrSt 5 = (pxbar2x15WrStepCore (wrSt 4) (wrIns 4)).1 from wr_stateAt_succ _ _ 4, hSt4]
    exact hSt5Eq
  have hO4 : wrOut 4 = (pxbar2x15WrStepCore
      { s0 := wrS0 (sFifoPopped k) { wrAddrIdle k with s_axil_aready_reg := 1#1 }
          { w_select_reg := k, w_drop_reg := 0#1, w_select_valid_reg := 1#1 }
          0#1 1#1 addr data td3 strb ts3 1#1 1#1 0#1 br4
      , s1 := slaveWrIdle s1a4 s1d4 s1s4 s1br4
      , m  := mkWrM k addr data strb (mWrLaunchAw addr data strb) } (wrIns 4)).2 := by
    rw [show wrOut 4 = (pxbar2x15WrStepCore (wrSt 4) (wrIns 4)).2 from wr_outAt_eq _ _ 4, hSt4]
  have hMk5W : ((wrIns 5).m.getD dfltWrRsp k.toNat).wready = 1#1 := by
    rw [hMGet 5 k.toNat hK]; exact hMkW
  have hMk5NoB : ((wrIns 5).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
    rw [hMGet 5 k.toNat hK]; exact hMkNoB 5 (by omega) (by omega)
  have hC5 := wr2x15_step_c5 addr data s0d5 td3 s1a5 s1d5 strb s0s5 ts3 s1s5 br5 s1br5 k hK
    (wrIns 5) (hRst 5 (by omega))
    (hS0Idle 5 (by omega) (by omega)).1 (hS0Idle 5 (by omega) (by omega)).2.1
    (hS0Idle 5 (by omega) (by omega)).2.2
    (hS1 5 (by omega)).1 (hS1 5 (by omega)).2.1 (hS1 5 (by omega)).2.2 hMk5W hMk5NoB
  rcases hC5 with ⟨⟨s0a6, s0d6, s0s6, br6, s1a6, s1d6, s1s6, s1br6, hSt6Eq⟩,
    hO5B, hO5S1, hO5MkAw, hO5MkW, hO5NoX⟩
  have hSt6 : wrSt 6 =
      wrWaitState k s0a6 s0d6 td3 addr s0d5 s1a6 s1d6 s0s6 ts3 s0s5 s1s6 br6 s1br6 := by
    rw [show wrSt 6 = (pxbar2x15WrStepCore (wrSt 5) (wrIns 5)).1 from wr_stateAt_succ _ _ 5, hSt5]
    exact hSt6Eq
  have hO5 : wrOut 5 = (pxbar2x15WrStepCore
      { s0 := wrS0 (sFifoPopped k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
          1#1 0#1 addr s0d5 td3 s0s5 ts3 0#1 1#1 0#1 br5
      , s1 := slaveWrIdle s1a5 s1d5 s1s5 s1br5
      , m  := mkWrM k addr data strb (mWrLaunchW addr data strb) } (wrIns 5)).2 := by
    rw [show wrOut 5 = (pxbar2x15WrStepCore (wrSt 5) (wrIns 5)).2 from wr_outAt_eq _ _ 5, hSt5]
  have hWait : ∀ i, i ≤ w →
      (∃ s0a s0d ma md s1a s1d s0s ms s1s s0br s1br,
        wrSt (6 + i) = wrWaitState k s0a s0d td3 ma md s1a s1d s0s ts3 ms s1s s0br s1br) ∧
      (∀ t, 6 ≤ t → t < 6 + i →
        (wrOut t).s0.b.valid = 0#1 ∧ (wrOut t).s1.b.valid = 0#1 ∧
        (∀ j : Fin 15, ((wrOut t).m.getD dfltWrReq j.val).aw.valid = 0#1 ∧
                       ((wrOut t).m.getD dfltWrReq j.val).w.valid = 0#1) ∧
        (∀ j : Fin 15, j.val ≠ k.toNat → ((wrOut t).m.getD dfltWrReq j.val).bready = 0#1)) := by
    intro i; induction i with
    | zero =>
      intro _
      exact ⟨⟨s0a6, s0d6, addr, s0d5, s1a6, s1d6, s0s6, s0s5, s1s6, br6, s1br6, hSt6⟩,
             fun _ _ h2 => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with
        ⟨⟨s0a, s0d, ma, md, s1a, s1d, s0s, ms, s1s, s0br, s1br, hStM⟩, hPrev⟩
      have hNoBm : ((wrIns (6 + m)).m.getD dfltWrRsp k.toNat).b.valid = 0#1 := by
        rw [hMGet (6 + m) k.toNat hK]; exact hMkNoB (6 + m) (by omega) (by omega)
      have hStep := wr2x15_step_wait k hK s0a s0d td3 ma md s1a s1d s0s ts3 ms s1s s0br s1br
        (wrIns (6 + m)) (hRst (6 + m) (by omega))
        (hS0Idle (6 + m) (by omega) (by omega)).1 (hS0Idle (6 + m) (by omega) (by omega)).2.1
        (hS0Idle (6 + m) (by omega) (by omega)).2.2
        (hS1 (6 + m) (by omega)).1 (hS1 (6 + m) (by omega)).2.1 (hS1 (6 + m) (by omega)).2.2 hNoBm
      rcases hStep with
        ⟨⟨s0a', s0d', s0s', s0br', s1a', s1d', s1s', s1br', hNext⟩, hOB, hOS1, hOAwW, hONoX⟩
      refine ⟨⟨s0a', s0d', s0a, s0d, s1a', s1d', s0s', s0s, s1s', s0br', s1br', ?_⟩,
              fun t ht1 ht2 => ?_⟩
      · rw [show 6 + (m + 1) = (6 + m) + 1 from by omega,
            show wrSt ((6 + m) + 1) = (pxbar2x15WrStepCore (wrSt (6 + m)) (wrIns (6 + m))).1 from
              wr_stateAt_succ _ _ (6 + m), hStM]
        exact hNext
      · by_cases hEq : t = 6 + m
        · subst hEq
          have hOt : wrOut (6 + m) = (pxbar2x15WrStepCore
              (wrWaitState k s0a s0d td3 ma md s1a s1d s0s ts3 ms s1s s0br s1br)
              (wrIns (6 + m))).2 := by
            rw [show wrOut (6 + m) = (pxbar2x15WrStepCore (wrSt (6 + m)) (wrIns (6 + m))).2 from
              wr_outAt_eq _ _ (6 + m), hStM]
          rw [hOt]; exact ⟨hOB, hOS1, hOAwW, hONoX⟩
        · exact hPrev t ht1 (by omega)
  rcases hWait w (Nat.le_refl w) with
    ⟨⟨s0aW, s0dW, maW, mdW, s1aW, s1dW, s0sW, msW, s1sW, s0brW, s1brW, hStW⟩, hOW⟩
  have hMkBW : ((wrIns (6 + w)).m.getD dfltWrRsp k.toNat).b = { resp := bresp, valid := 1#1 } := by
    rw [hMGet (6 + w) k.toNat hK]; exact hMkB
  have hCResp := wr2x15_step_resp k hK s0aW s0dW td3 maW mdW s1aW s1dW s0sW ts3 msW s1sW
    s0brW s1brW bresp (wrIns (6 + w)) (hRst (6 + w) (by omega))
    (hS0Idle (6 + w) (by omega) (by omega)).1 (hS0Idle (6 + w) (by omega) (by omega)).2.1
    (hS0Idle (6 + w) (by omega) (by omega)).2.2
    (hS1 (6 + w) (by omega)).1 (hS1 (6 + w) (by omega)).2.1 (hS1 (6 + w) (by omega)).2.2 hMkBW
  rcases hCResp with ⟨⟨s0aD, s0dD, s0sD, s1aD, s1dD, s1sD, s1brD, hStDEq⟩,
    hOResp, hOS1Resp, hOMkBr, hOAwWResp, hONoXResp⟩
  have hStD : wrSt (7 + w) =
      { s0 := wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
          1#1 0#1 s0aD s0dD td3 s0sD ts3 0#1 0#1 1#1 bresp
      , s1 := slaveWrIdle s1aD s1dD s1sD s1brD
      , m  := mkWrM k s0aW s0dW s0sW (mWrDone s0aW s0dW s0sW) } := by
    rw [show 7 + w = (6 + w) + 1 from by omega,
        show wrSt ((6 + w) + 1) = (pxbar2x15WrStepCore (wrSt (6 + w)) (wrIns (6 + w))).1 from
          wr_stateAt_succ _ _ (6 + w), hStW]
    exact hStDEq
  have hORespEq : wrOut (6 + w) =
      (pxbar2x15WrStepCore
        (wrWaitState k s0aW s0dW td3 maW mdW s1aW s1dW s0sW ts3 msW s1sW s0brW s1brW)
        (wrIns (6 + w))).2 := by
    rw [show wrOut (6 + w) = (pxbar2x15WrStepCore (wrSt (6 + w)) (wrIns (6 + w))).2 from
      wr_outAt_eq _ _ (6 + w), hStW]
  have hCDeliv := wr2x15_step_deliv k s0aD s0dD td3 s0aW s0dW s1aD s1dD s0sD ts3 s0sW s1sD
    s1brD bresp (wrIns (7 + w)) (hRst (7 + w) (by omega))
    (hS1 (7 + w) (by omega)).1 (hS1 (7 + w) (by omega)).2.1 (hS1 (7 + w) (by omega)).2.2
  have hODelivEq : wrOut (7 + w) =
      (pxbar2x15WrStepCore
        { s0 := wrS0 (sFifoDone k) (wrAddrIdle k) { wrWCtlZero with w_select_reg := k }
            1#1 0#1 s0aD s0dD td3 s0sD ts3 0#1 0#1 1#1 bresp
        , s1 := slaveWrIdle s1aD s1dD s1sD s1brD
        , m  := mkWrM k s0aW s0dW s0sW (mWrDone s0aW s0dW s0sW) }
        (wrIns (7 + w))).2 := by
    rw [show wrOut (7 + w) = (pxbar2x15WrStepCore (wrSt (7 + w)) (wrIns (7 + w))).2 from
      wr_outAt_eq _ _ (7 + w), hStD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hOutEq 0).1, hO0]; exact hO0Aw
  · rw [(hOutEq 0).2.1, hO0]; exact hO0W
  · rw [((hOutEq 4).2.2.2.2 ⟨k.toNat, hK⟩).1, hO4]; exact hO4MkAw
  · rw [((hOutEq 5).2.2.2.2 ⟨k.toNat, hK⟩).2.1, hO5]; exact hO5MkW
  · intro t ht hne
    rw [((hOutEq t).2.2.2.2 ⟨k.toNat, hK⟩).1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hO0M ⟨k.toNat, hK⟩).1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hO1M ⟨k.toNat, hK⟩).1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hO2M ⟨k.toNat, hK⟩).1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hO3M ⟨k.toNat, hK⟩).1
          · by_cases h5 : t = 5
            · subst h5; rw [hO5]; exact hO5MkAw
            · by_cases hR : t = 6 + w
              · subst hR; rw [hORespEq]; exact (hOAwWResp ⟨k.toNat, hK⟩).1
              · by_cases hD : t = 7 + w
                · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2 ⟨k.toNat, hK⟩).1
                · exact ((hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩).1
  · intro t ht hne
    rw [((hOutEq t).2.2.2.2 ⟨k.toNat, hK⟩).2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact (hO0M ⟨k.toNat, hK⟩).2.1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact (hO1M ⟨k.toNat, hK⟩).2.1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact (hO2M ⟨k.toNat, hK⟩).2.1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact (hO3M ⟨k.toNat, hK⟩).2.1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4MkW
            · by_cases hR : t = 6 + w
              · subst hR; rw [hORespEq]; exact (hOAwWResp ⟨k.toNat, hK⟩).2
              · by_cases hD : t = 7 + w
                · subst hD; rw [hODelivEq]; exact (hCDeliv.2.2 ⟨k.toNat, hK⟩).2.1
                · exact ((hOW t (by omega) (by omega)).2.2.1 ⟨k.toNat, hK⟩).2
  · intro t ht j hj
    rw [((hOutEq t).2.2.2.2 j).1, ((hOutEq t).2.2.2.2 j).2.1, ((hOutEq t).2.2.2.2 j).2.2]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0M j
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1M j
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2M j
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3M j
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4NoX j hj
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hO5NoX j hj
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]
                  exact ⟨(hOAwWResp j).1, (hOAwWResp j).2, hONoXResp j hj⟩
                · by_cases hD : t = 7 + w
                  · subst hD; rw [hODelivEq]; exact hCDeliv.2.2 j
                  · exact ⟨((hOW t (by omega) (by omega)).2.2.1 j).1,
                           ((hOW t (by omega) (by omega)).2.2.1 j).2,
                           (hOW t (by omega) (by omega)).2.2.2 j hj⟩
  · intro t ht
    rw [(hOutEq t).2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0B
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1B
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2B
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3B
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4B
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hO5B
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]; exact hOResp
                · exact (hOW t (by omega) (by omega)).1
  · rw [((hOutEq (6 + w)).2.2.2.2 ⟨k.toNat, hK⟩).2.2, hORespEq]; exact hOMkBr
  · rw [(hOutEq (7 + w)).2.2.1, hODelivEq]; exact hCDeliv.1
  · intro t ht
    rw [(hOutEq t).2.2.2.1]
    by_cases h0 : t = 0
    · subst h0; rw [hO0]; exact hO0S1
    · by_cases h1 : t = 1
      · subst h1; rw [hO1]; exact hO1S1
      · by_cases h2 : t = 2
        · subst h2; rw [hO2]; exact hO2S1
        · by_cases h3 : t = 3
          · subst h3; rw [hO3]; exact hO3S1
          · by_cases h4 : t = 4
            · subst h4; rw [hO4]; exact hO4S1
            · by_cases h5 : t = 5
              · subst h5; rw [hO5]; exact hO5S1
              · by_cases hR : t = 6 + w
                · subst hR; rw [hORespEq]; exact hOS1Resp
                · by_cases hD : t = 7 + w
                  · subst hD; rw [hODelivEq]; exact hCDeliv.2.1
                  · exact (hOW t (by omega) (by omega)).2.1

end

/-! ## 3. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar1x9Bio_wf'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar1x9Bio_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x9Bio_wf'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x9Bio_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssPxbar2x15Full_wf'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms qOssPxbar2x15Full_wf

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
