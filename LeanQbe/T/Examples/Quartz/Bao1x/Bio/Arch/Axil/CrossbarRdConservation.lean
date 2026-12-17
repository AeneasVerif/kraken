/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Crossbar Master-FIFO, `W`-Channel Conservation & Erratum Immunity (`P1-5`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation`)

Strengthens `CrossbarRd` / `CrossbarWr` / `Crossbar` conservation beyond slave-side credit
accounting (`CrossbarRd.qCrossbarRd_req_rsp_conservation_trace`,
`CrossbarWr.qCrossbarWr_req_rsp_conservation_trace`) for fabricated Baochip-1x silicon,
closing Hourly Audit R95 `P1-5` while keeping all existing exported struct/theorem signatures
unchanged:

1. **Master-FIFO-to-`sFifo` Occupancy & `P0-10` Discharge (`<= std3`):**
   - `qCrossbarRd_master_fifo_conservation_trace`: proves unconditional zero master-FIFO
     overflow (`m0.fifo`, `m1.fifo` `≤ 17 < 32`), zero spurious master-FIFO pops on `DECERR`
     under `rdDecerrMasterQuiet`, exact per-master `AR`-to-`R` FIFO conservation, and exact
     master-FIFO-to-`sFifo` occupancy agreement across `m0.fifo + m1.fifo + sAddr + sFifo`.
   - `qCrossbarWr_master_fifo_and_w_conservation_trace`: proves the write-side mirror plus
     `P0-11` discharge (`out.s.wready = 1 → sWCtl.w_select_valid_reg = 1 ∨ sWCtl.w_drop_reg = 1`)
     and exact `W`-channel beat conservation across `s.w`, `sWDrop`, `m0.reg.w`, and `m1.reg.w`.
   - `qCrossbar_master_and_w_conservation_trace`: top-level lift to `qCrossbar` (`619` FF).

2. **Single-Outstanding Immunity to Fabricated Silicon Errata R95 `P0-10` & `P0-11` (`<= std3`):**
   - `qCrossbarRd_single_outstanding_immune`: proves that single-outstanding read discipline
     (maintained by `/prv_axil` `picorv32_axi_adapter`) automatically discharges
     `rdDecerrMasterQuiet` (`P0-10`) at every cycle `t`.
   - `qCrossbarWr_single_outstanding_immune`: proves that single-outstanding write discipline
     (maintained by `/prv_axil`) automatically discharges BOTH `wrDecerrMasterQuiet` (`P0-10`)
     AND `wrWReadySafe` (`P0-11`) at every cycle `t`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Occupancy Counters & Silicon Erratum Discharge Predicates -/

/-- Number of in-flight requests tracked in a master-side FIFO (`0 .. 17`). -/
@[expose] def mFifoCount (mf : CrossbarMasterFifoState) : Nat :=
  (mf.fifo_wr_ptr_reg - mf.fifo_rd_ptr_reg).toNat

/-- Number of write-data beats buffered in a master `W` skid register slice (`0 .. 2`). -/
@[expose] def wSkidCount (ws : AxilWSkidSliceState) : Nat :=
  (if ws.m_axil_wvalid_reg = 1#1 then 1 else 0) +
  (if ws.temp_m_axil_wvalid_reg = 1#1 then 1 else 0)

/-- Decode skew (`0` or `1`): mapped read already accepted by master, pending `sFifo` push. -/
@[expose] def addrRdMasterAhead (sa : CrossbarAddrRdState) : Nat :=
  if sa.state_reg = 1#1 ∧ sa.m_decerr_reg = 0#1 ∧
     sa.m_rc_valid_reg = 1#1 ∧ sa.m_axil_avalid_reg = 0#1 then 1 else 0

/-- Decode skew (`0` or `1`): mapped read already pushed into `sFifo`, pending master AR. -/
@[expose] def addrRdFifoAhead (sa : CrossbarAddrRdState) : Nat :=
  if sa.state_reg = 1#1 ∧ sa.m_decerr_reg = 0#1 ∧
     sa.m_rc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 1#1 then 1 else 0

/-- Decode skew (`0` or `1`): mapped write already accepted by master, pending `sFifo` push. -/
@[expose] def addrWrMasterAhead (sa : CrossbarAddrWrState) : Nat :=
  if sa.state_reg = 1#1 ∧ sa.m_decerr_reg = 0#1 ∧
     sa.m_rc_valid_reg = 1#1 ∧ sa.m_axil_avalid_reg = 0#1 then 1 else 0

/-- Decode skew (`0` or `1`): mapped write already pushed into `sFifo`, pending master AW. -/
@[expose] def addrWrFifoAhead (sa : CrossbarAddrWrState) : Nat :=
  if sa.state_reg = 1#1 ∧ sa.m_decerr_reg = 0#1 ∧
     sa.m_rc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 1#1 then 1 else 0

/-- Total read transactions active inside `qCrossbarRd` (`sAddr + sFifo + sReg`). -/
@[expose] def rdActiveTxn (st : CrossbarRdState) : Nat :=
  (if st.sAddr.state_reg = 1#1 ∧ st.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) +
  sFifoCount st.sFifo + sRegRdCount st.sReg

/-- Total write transactions active inside `qCrossbarWr` (`sAddr + sFifo + sReg`). -/
@[expose] def wrActiveTxn (st : CrossbarWrState) : Nat :=
  (if st.sAddr.state_reg = 1#1 ∧ st.sAddr.m_rc_valid_reg = 1#1 then 1 else 0) +
  sFifoCount st.sFifo + sRegWrCount st.sReg

/-- Minimal silicon safety precondition discharging Read Erratum R95 P0-10: no master asserts
`r.valid = 1` while `sFifo` presents a synthetic `DECERR` response head. -/
@[expose] def rdDecerrMasterQuiet (st : CrossbarRdState) (inp : CrossbarRdIn) : Prop :=
  st.sFifo.fifo_rd_valid_reg = 1#1 → st.sFifo.fifo_rd_decerr_reg = 1#1 →
    inp.m0.r.valid = 0#1 ∧ inp.m1.r.valid = 0#1

/-- Minimal silicon safety precondition discharging Write Erratum R95 P0-10: no master asserts
`b.valid = 1` while `sFifo` presents a synthetic `DECERR` response head. -/
@[expose] def wrDecerrMasterQuiet (st : CrossbarWrState) (inp : CrossbarWrIn) : Prop :=
  st.sFifo.fifo_rd_valid_reg = 1#1 → st.sFifo.fifo_rd_decerr_reg = 1#1 →
    inp.m0.b.valid = 0#1 ∧ inp.m1.b.valid = 0#1

/-- Minimal silicon safety precondition discharging Write Erratum R95 P0-11: neither master's
`wCtl.w_select_valid_reg` is armed while `sWCtl.w_select_valid_reg = 0`. -/
@[expose] def wrWReadySafe (st : CrossbarWrState) : Prop :=
  st.sWCtl.w_select_valid_reg = 0#1 →
    st.m0.wCtl.w_select_valid_reg = 0#1 ∧ st.m1.wCtl.w_select_valid_reg = 0#1

/-! ## 2. Reusable 6-Bit Pointer, Master-FIFO, Skew & Skid-Slice Helpers -/

theorem bv6_halfFull_of_16_17_cc {d : BitVec 6} (h : d.toNat = 16 ∨ d.toNat = 17) :
    BitVec.ofBool ((d.extractLsb' 5 1 == 1#1) || (d.extractLsb' 4 1 == 1#1)) = 1#1 := by
  rcases h with h16 | h17
  · have hd : d = 16#6 := BitVec.eq_of_toNat_eq (by simpa using h16)
    subst hd; decide
  · have hd : d = 17#6 := BitVec.eq_of_toNat_eq (by simpa using h17)
    subst hd; decide

theorem bv6_halfFull_zero_of_le1 {d : BitVec 6} (h : d.toNat ≤ 1) :
    BitVec.ofBool ((d.extractLsb' 5 1 == 1#1) || (d.extractLsb' 4 1 == 1#1)) = 0#1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hd : d = 0#6 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst hd; decide
  · have hd : d = 1#6 := BitVec.eq_of_toNat_eq (by simpa using h1)
    subst hd; decide

theorem bv6_eq_of_sub_toNat_zero {a b : BitVec 6} (h : (a - b).toNat = 0) : a = b := by
  have h1 := a.isLt; have h2 := b.isLt
  rw [BitVec.toNat_sub] at h
  exact BitVec.eq_of_toNat_eq (by omega)

theorem bv6_eq_add1_of_sub_toNat_one {a b : BitVec 6} (h : (a - b).toNat = 1) :
    a = b + 1#6 := by
  have h1 := a.isLt; have h2 := b.isLt
  rw [BitVec.toNat_sub] at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem countHandshakes_congr_cc (p q : Nat → Bool) (h : ∀ k, p k = q k) (n : Nat) :
    countHandshakes p n = countHandshakes q n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [countHandshakes, h k, ih]

theorem masterFifoArb_step (mf : CrossbarMasterFifoState) (arb : Arbiter1State)
    (intAVal aRdy extraGate : Bool) (rdEn : BitVec 1)
    (hArbG : arb.grant_valid_reg = arb.grant_reg)
    (hArbE : arb.grant_encoded_reg = 0#1)
    (hBound : mFifoCount mf + (if arb.grant_reg = 1#1 then 1 else 0) ≤ 17)
    (hHf : mFifoCount mf + (if arb.grant_reg = 1#1 then 1 else 0) = 17 →
      mf.fifo_half_full_reg = 1#1)
    (hNoUnder : rdEn = 1#1 → mf.fifo_rd_ptr_reg ≠ mf.fifo_wr_ptr_reg) :
    let aReq := BitVec.ofBool
      (intAVal && !(arb.grant_reg == 1#1) && (mf.fifo_half_full_reg == 0#1) && extraGate)
    let aAck := BitVec.ofBool ((arb.grant_reg == 1#1) && intAVal && aRdy)
    let wrEn := BitVec.ofBool ((intAVal && (arb.grant_valid_reg == 1#1)) && aRdy &&
      (arb.grant_valid_reg == 1#1))
    let mf' := masterFifoSpec 0#1 wrEn rdEn mf
    let arb' := (arbiter1StepSpec arb { rst := 0#1, request := aReq, acknowledge := aAck }).1
    arb'.grant_valid_reg = arb'.grant_reg ∧
    arb'.grant_encoded_reg = 0#1 ∧
    mFifoCount mf' + (if arb'.grant_reg = 1#1 then 1 else 0) ≤ 17 ∧
    (mFifoCount mf' + (if arb'.grant_reg = 1#1 then 1 else 0) = 17 →
      mf'.fifo_half_full_reg = 1#1) ∧
    (mFifoCount mf' + (if rdEn = 1#1 then 1 else 0) =
      mFifoCount mf + (if wrEn = 1#1 then 1 else 0)) := by
  dsimp only [masterFifoSpec, arbiter1StepSpec, mFifoCount] at hBound hHf ⊢
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  simp only [h01, Bool.false_eq_true, ↓reduceIte, hArbG, hArbE]
  have hLt32 : (mf.fifo_wr_ptr_reg - mf.fifo_rd_ptr_reg).toNat < 32 := by omega
  have hInc := bv6_add1_sub_toNat hLt32
  have hBoth : ((mf.fifo_wr_ptr_reg + 1#6) - (mf.fifo_rd_ptr_reg + 1#6)).toNat =
      (mf.fifo_wr_ptr_reg - mf.fifo_rd_ptr_reg).toNat :=
    congrArg BitVec.toNat (bv6_add1_sub_add1 mf.fifo_wr_ptr_reg mf.fifo_rd_ptr_reg)
  have h10 : ((1#1 : BitVec 1) == 0#1) = false := rfl
  have hIf0 : (if (0#1 : BitVec 1) = 1#1 then 1 else 0) = 0 := rfl
  have hIf1 : (if (1#1 : BitVec 1) = 1#1 then 1 else 0) = 1 := rfl
  rcases bv1_cases arb.grant_reg with hG0 | hG1
  · rw [hG0, hIf0] at hBound hHf
    rcases bv1_cases rdEn with rfl | rfl
    · simp only [hG0, h01, Bool.and_false, Bool.false_and, Bool.not_false,
        bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte, hIf0]
      rcases bv1_cases mf.fifo_half_full_reg with hF0 | hF1
      · have hNe17 : (mf.fifo_wr_ptr_reg - mf.fifo_rd_ptr_reg).toNat ≠ 17 := fun h17 => by
          have h1 := hHf (by omega); rw [hF0] at h1; exact absurd h1 (by decide)
        cases intAVal <;> cases extraGate <;>
          (simp only [hF0, beq_self_eq_true, Bool.and_false, Bool.and_true, bv1_ofBool_true,
            bv1_ofBool_false, ↓reduceIte, hIf0];
           refine ⟨by first | trivial | rfl, by first | trivial | rfl,
             by omega, fun h17 => ?_, by first | trivial | omega⟩;
           first | omega | exact bv6_halfFull_of_16_17_cc (Or.inl (by omega)))
      · simp only [hF1, h10, Bool.and_false, Bool.false_and, bv1_ofBool_false, hIf0]
        exact ⟨trivial, trivial, by omega, fun h17 => bv6_halfFull_of_16_17_cc (Or.inr (by omega)),
          trivial⟩
    · have hNe := hNoUnder rfl
      have hDec := bv6_sub_add1_toNat hNe
      have hPos := bv6_sub_pos hNe
      simp only [hG0, h01, Bool.and_false, Bool.false_and, Bool.not_false,
        bv1_ofBool_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hDec, hIf0]
      rcases bv1_cases mf.fifo_half_full_reg with hF0 | hF1
      · cases intAVal <;> cases extraGate <;>
          (simp only [hF0, beq_self_eq_true, Bool.and_false, Bool.and_true, bv1_ofBool_true,
            bv1_ofBool_false, ↓reduceIte, hIf0];
           refine ⟨by first | trivial | rfl, by first | trivial | rfl,
             by omega, fun h17 => ?_, by first | trivial | omega⟩;
           first | omega | exact bv6_halfFull_of_16_17_cc (Or.inr (by omega)))
      · simp only [hF1, h10, Bool.and_false, Bool.false_and, bv1_ofBool_false, hIf0]
        exact ⟨trivial, trivial, by omega, fun h17 => by omega, by omega⟩
  · rw [hG1, hIf1] at hBound hHf
    rcases bv1_cases rdEn with rfl | rfl
    · cases intAVal <;> cases aRdy <;>
        (simp only [hG1, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.and_true,
          Bool.not_true, Bool.not_false, bv1_ofBool_true, bv1_ofBool_false,
          h01, Bool.false_eq_true, ↓reduceIte, hInc, hIf0];
         refine ⟨by simp [hArbG, hG1], by simp [hArbE], by omega, fun h17 => ?_,
           by first | trivial | omega⟩;
         exact bv6_halfFull_of_16_17_cc (Or.inl (by omega)))
    · have hNe := hNoUnder rfl
      have hDec := bv6_sub_add1_toNat hNe
      have hPos := bv6_sub_pos hNe
      cases intAVal <;> cases aRdy <;>
        (simp only [hG1, beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.and_true,
          Bool.not_true, Bool.not_false, bv1_ofBool_true, bv1_ofBool_false,
          h01, Bool.false_eq_true, ↓reduceIte, hDec, hBoth, hIf0];
         refine ⟨by simp [hArbG, hG1], by simp [hArbE], by omega, fun h17 => ?_,
           by first | trivial | omega⟩;
         first | omega | exact bv6_halfFull_of_16_17_cc (Or.inl (by omega)))

theorem masterFifo_count_step_lt32 (mf : CrossbarMasterFifoState) (wrEn rdEn : BitVec 1)
    (hLt32 : mFifoCount mf < 32)
    (hNoUnder : rdEn = 1#1 → mf.fifo_rd_ptr_reg ≠ mf.fifo_wr_ptr_reg) :
    mFifoCount (masterFifoSpec 0#1 wrEn rdEn mf) + (if rdEn = 1#1 then 1 else 0) =
      mFifoCount mf + (if wrEn = 1#1 then 1 else 0) := by
  dsimp only [masterFifoSpec, mFifoCount] at hLt32 ⊢
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
  have hInc := bv6_add1_sub_toNat hLt32
  have hBoth : ((mf.fifo_wr_ptr_reg + 1#6) - (mf.fifo_rd_ptr_reg + 1#6)).toNat =
      (mf.fifo_wr_ptr_reg - mf.fifo_rd_ptr_reg).toNat :=
    congrArg BitVec.toNat (bv6_add1_sub_add1 mf.fifo_wr_ptr_reg mf.fifo_rd_ptr_reg)
  rcases bv1_cases rdEn with rfl | rfl
  · rcases bv1_cases wrEn with rfl | rfl <;>
      simp only [h01, h01ne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hInc]
  · have hNe := hNoUnder rfl
    have hDec := bv6_sub_add1_toNat hNe
    have hPos := bv6_sub_pos hNe
    rcases bv1_cases wrEn with rfl | rfl
    · simp only [h01, h01ne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hDec]; omega
    · simp only [h01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hBoth]

private theorem bv1_01_cc : (0#1 : BitVec 1) ≠ 1#1 := by decide
private theorem bv1_10_cc : (1#1 : BitVec 1) ≠ 0#1 := by decide

theorem addrRdSkew_step (sa : CrossbarAddrRdState) (sAr : AxilAddr)
    (mAreRdy mRcRdy : BitVec 1)
    (hIdle : sa.state_reg = 0#1 → sa.m_rc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 0#1)
    (hMutex : sa.m_axil_avalid_reg = 1#1 → sa.m_decerr_reg = 0#1) :
    let res := crossbarAddrRdSpec sa
      { rst := 0#1, s_axil_a := sAr, m_axil_aready := mAreRdy,
        m_wc_ready := 1#1, m_rc_ready := mRcRdy }
    (res.1.state_reg = 0#1 → res.1.m_rc_valid_reg = 0#1 ∧ res.1.m_axil_avalid_reg = 0#1) ∧
    (res.1.m_axil_avalid_reg = 1#1 → res.1.m_decerr_reg = 0#1) ∧
    ((if sa.m_axil_avalid_reg = 1#1 ∧ mAreRdy = 1#1 then 1 else 0) +
      addrRdFifoAhead res.1 +
      (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 ∧ sa.m_decerr_reg = 1#1 then 1 else 0) +
      addrRdMasterAhead sa =
     (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 then 1 else 0) +
      addrRdMasterAhead res.1 + addrRdFifoAhead sa) := by
  rcases sa with ⟨st, ardy, sel, aval, dec, rcv⟩
  rcases sAr with ⟨addr, prot, av⟩
  rcases bv1_cases st with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := hIdle rfl
    rcases bv1_cases ardy with rfl | rfl <;> rcases bv1_cases av with rfl | rfl <;>
      cases hP : inPeriWindow addr <;> cases hM : inMemWindow addr <;>
      (dsimp only [crossbarAddrRdSpec, addrRdMasterAhead, addrRdFifoAhead];
       simp only [hP, hM];
       exact ⟨by first | exact fun _ => ⟨rfl, rfl⟩ | exact fun h => absurd h bv1_10_cc,
         by first | exact fun _ => rfl | exact fun h => absurd h bv1_01_cc, rfl⟩)
  · rcases bv1_cases aval with rfl | rfl <;> rcases bv1_cases dec with rfl | rfl <;>
      first | exact absurd (hMutex rfl) bv1_10_cc |
        (rcases bv1_cases rcv with rfl | rfl <;> rcases bv1_cases mAreRdy with rfl | rfl <;>
          rcases bv1_cases mRcRdy with rfl | rfl <;>
          exact ⟨by first | exact fun _ => ⟨rfl, rfl⟩ | exact fun h => absurd h bv1_10_cc,
            by first | exact fun _ => rfl | exact fun h => absurd h bv1_01_cc, rfl⟩)

theorem addrWrSkew_step (sa : CrossbarAddrWrState) (sAw : AxilAddr)
    (mAreRdy mWcRdy mRcRdy : BitVec 1)
    (hIdle : sa.state_reg = 0#1 →
      sa.m_rc_valid_reg = 0#1 ∧ sa.m_wc_valid_reg = 0#1 ∧ sa.m_axil_avalid_reg = 0#1)
    (hMutex : sa.m_axil_avalid_reg = 1#1 → sa.m_decerr_reg = 0#1) :
    let res := crossbarAddrWrSpec sa
      { rst := 0#1, s_axil_a := sAw, m_axil_aready := mAreRdy,
        m_wc_ready := mWcRdy, m_rc_ready := mRcRdy }
    (res.1.state_reg = 0#1 →
      res.1.m_rc_valid_reg = 0#1 ∧ res.1.m_wc_valid_reg = 0#1 ∧
      res.1.m_axil_avalid_reg = 0#1) ∧
    (res.1.m_axil_avalid_reg = 1#1 → res.1.m_decerr_reg = 0#1) ∧
    ((if sa.m_axil_avalid_reg = 1#1 ∧ mAreRdy = 1#1 then 1 else 0) +
      addrWrFifoAhead res.1 +
      (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 ∧ sa.m_decerr_reg = 1#1 then 1 else 0) +
      addrWrMasterAhead sa =
     (if sa.m_rc_valid_reg = 1#1 ∧ mRcRdy = 1#1 then 1 else 0) +
      addrWrMasterAhead res.1 + addrWrFifoAhead sa) := by
  rcases sa with ⟨st, ardy, sel, aval, dec, wcv, rcv⟩
  rcases sAw with ⟨addr, prot, av⟩
  rcases bv1_cases st with rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := hIdle rfl
    rcases bv1_cases ardy with rfl | rfl <;> rcases bv1_cases av with rfl | rfl <;>
      cases hP : inPeriWindow addr <;> cases hM : inMemWindow addr <;>
      (dsimp only [crossbarAddrWrSpec, addrWrMasterAhead, addrWrFifoAhead];
       simp only [hP, hM];
       exact ⟨by first | exact fun _ => ⟨rfl, rfl, rfl⟩ | exact fun h => absurd h bv1_10_cc,
         by first | exact fun _ => rfl | exact fun h => absurd h bv1_01_cc, rfl⟩)
  · rcases bv1_cases aval with rfl | rfl <;> rcases bv1_cases dec with rfl | rfl <;>
      first | exact absurd (hMutex rfl) bv1_10_cc |
        (rcases bv1_cases wcv with rfl | rfl <;> rcases bv1_cases rcv with rfl | rfl <;>
          rcases bv1_cases mAreRdy with rfl | rfl <;> rcases bv1_cases mWcRdy with rfl | rfl <;>
          rcases bv1_cases mRcRdy with rfl | rfl <;>
          exact ⟨by first | exact fun _ => ⟨rfl, rfl, rfl⟩ | exact fun h => absurd h bv1_10_cc,
            by first | exact fun _ => rfl | exact fun h => absurd h bv1_01_cc, rfl⟩)

theorem wSkidCount_step (ws : AxilWSkidSliceState) (wIn : AxilW) (mWReady : BitVec 1)
    (hInv : skidSliceInv ws.s_axil_wready_reg ws.m_axil_wvalid_reg ws.temp_m_axil_wvalid_reg) :
    let res := wSkidSliceSpec 0#1 wIn mWReady ws
    skidSliceInv res.1.s_axil_wready_reg res.1.m_axil_wvalid_reg res.1.temp_m_axil_wvalid_reg ∧
    wSkidCount res.1 + (if ws.m_axil_wvalid_reg = 1#1 ∧ mWReady = 1#1 then 1 else 0) =
      wSkidCount ws + (if wIn.valid = 1#1 ∧ ws.s_axil_wready_reg = 1#1 then 1 else 0) := by
  rcases ws with ⟨sr, md, ms, mv, td, ts, tv⟩
  rcases wIn with ⟨wd, ws', sv⟩
  simp only [skidSliceInv] at hInv
  rcases bv1_cases sr with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
    rcases bv1_cases tv with rfl | rfl <;>
    first | exact absurd (hInv.1 rfl) (by decide) | exact absurd (hInv.2 rfl) (by decide) |
      (rcases bv1_cases sv with rfl | rfl <;> rcases bv1_cases mWReady with rfl | rfl <;>
        exact ⟨by first | exact ⟨fun h => absurd h bv1_01_cc, fun _ => rfl⟩
                        | exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h bv1_01_cc⟩, rfl⟩)

theorem bSimpleSlice_count_step (sr : AxilBSimpleSliceState) (bIn : AxilB) (sBReady : BitVec 1)
    (hInv : simpleSliceInv sr.m_axil_bready_reg sr.s_axil_bvalid_reg) :
    let res := bSimpleSliceSpec 0#1 bIn sBReady sr
    simpleSliceInv res.1.m_axil_bready_reg res.1.s_axil_bvalid_reg ∧
    sRegWrCount res.1 + (if sr.s_axil_bvalid_reg = 1#1 ∧ sBReady = 1#1 then 1 else 0) =
      sRegWrCount sr + (if bIn.valid = 1#1 ∧ sr.m_axil_bready_reg = 1#1 then 1 else 0) := by
  rcases sr with ⟨mr, br, sv⟩; rcases bIn with ⟨brsp, bv⟩
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    first | exact absurd ⟨rfl, rfl⟩ hInv |
      (rcases bv1_cases bv with rfl | rfl <;> rcases bv1_cases sBReady with rfl | rfl <;>
        exact ⟨by first | exact fun h => bv1_01_cc h.1 | exact fun h => bv1_01_cc h.2, rfl⟩)

/-- `sFifo` single-entry DECERR credit counter (`0` or `1`) used in single-outstanding immunity. -/
@[expose] def sFifoDec1 (sf : CrossbarSlaveRespFifoState) : Nat :=
  (if sf.fifo_wr_ptr_reg ≠ sf.fifo_rd_ptr_reg ∧
      sf.fifo_decerr.getD 0#1 (sf.fifo_rd_ptr_reg.extractLsb' 0 5).toNat = 1#1
   then 1 else 0) +
  (if sf.fifo_rd_valid_reg = 1#1 ∧ sf.fifo_rd_decerr_reg = 1#1 then 1 else 0)

theorem sFifoDec1_step (sf : CrossbarSlaveRespFifoState)
    (wrEn wrSel wrDec rdEn : BitVec 1)
    (hLe1 : sFifoCount sf ≤ 1)
    (hWrEmp : wrEn = 1#1 → sFifoCount sf = 0)
    (hRdDec : sf.fifo_rd_valid_reg = 1#1 → sf.fifo_rd_decerr_reg = 1#1 →
      rdEn = 1#1 → True) :
    let sf' := slaveRespFifoSpec 0#1 wrEn wrSel wrDec rdEn sf
    sFifoDec1 sf' + (if sf.fifo_rd_valid_reg = 1#1 ∧ sf.fifo_rd_decerr_reg = 1#1 ∧ rdEn = 1#1
                     then 1 else 0) ≤
      sFifoDec1 sf + (if wrEn = 1#1 ∧ wrDec = 1#1 then 1 else 0) := by
  have _ := hRdDec
  dsimp only [slaveRespFifoSpec, sFifoDec1]
  have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  simp only [h01, Bool.false_eq_true, ↓reduceIte]
  rcases bv1_cases wrEn with rfl | rfl
  · by_cases hEq : sf.fifo_rd_ptr_reg = sf.fifo_wr_ptr_reg
    · have hEqB : (sf.fifo_rd_ptr_reg != sf.fifo_wr_ptr_reg) = false := by simp [hEq]
      rcases bv1_cases sf.fifo_rd_valid_reg with hrv | hrv <;>
        rcases bv1_cases sf.fifo_rd_decerr_reg with hrd | hrd <;>
        rcases bv1_cases rdEn with rfl | rfl <;>
        simp [hEq, hrv, hrd]
    · have hPos := bv6_sub_pos hEq
      have hRv0 : sf.fifo_rd_valid_reg = 0#1 := by
        dsimp only [sFifoCount] at hLe1
        rcases bv1_cases sf.fifo_rd_valid_reg with h | h
        · exact h
        · rw [h] at hLe1; simp only [↓reduceIte] at hLe1; omega
      have hWrEq : sf.fifo_wr_ptr_reg = sf.fifo_rd_ptr_reg + 1#6 := by
        dsimp only [sFifoCount] at hLe1
        exact bv6_eq_add1_of_sub_toNat_one (by omega)
      simp [hRv0, hWrEq]
  · have hSF0 := hWrEmp rfl
    have hEq : sf.fifo_rd_ptr_reg = sf.fifo_wr_ptr_reg := by
      dsimp only [sFifoCount] at hSF0
      exact (bv6_eq_of_sub_toNat_zero (by omega)).symm
    have hRv0 : sf.fifo_rd_valid_reg = 0#1 := by
      dsimp only [sFifoCount] at hSF0
      rcases bv1_cases sf.fifo_rd_valid_reg with h | h
      · exact h
      · rw [h] at hSF0; simp only [↓reduceIte] at hSF0; omega
    have hIdxLt : (sf.fifo_wr_ptr_reg.extractLsb' 0 5).toNat < 32 :=
      (sf.fifo_wr_ptr_reg.extractLsb' 0 5).isLt
    have hMod : (QVec.modify sf.fifo_decerr (sf.fifo_wr_ptr_reg.extractLsb' 0 5).toNat
        (fun _ => wrDec)).getD 0#1 (sf.fifo_wr_ptr_reg.extractLsb' 0 5).toNat = wrDec :=
      qvec_getD_modify_same 0#1 sf.fifo_decerr _ _ hIdxLt
    have hEqB : (sf.fifo_wr_ptr_reg != sf.fifo_wr_ptr_reg) = false := by simp
    rcases bv1_cases wrDec with rfl | rfl
    · simp only [hEq, hEqB, hRv0, beq_self_eq_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hMod]
      simp
    · simp only [hEq, hEqB, hRv0, beq_self_eq_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hMod]
      simp

/-! ## 3. Read-Channel `P1-5` Master-FIFO Conservation & Single-Outstanding Immunity -/

/-- **All-Trace Read Master-FIFO-to-`sFifo` Conservation & Erratum P0-10 Discharge (`<= std3`)**:
Under `rst = 0`, `rdDecerrMasterQuiet` (discharging Silicon Erratum R95 P0-10), and well-behaved
masters (no unsolicited `r.valid = 1` when idle), at EVERY cycle `t`:
1. Neither `m0.fifo` nor `m1.fifo` ever overflows (`mFifoCount ≤ 17 < 32`).
2. On any `DECERR` response head (`fifo_rd_valid_reg = 1 ∧ fifo_rd_decerr_reg = 1`), neither
   master's `fifo_rd_ptr_reg` advances (zero spurious pops).
3. Exact per-master `AR`-to-`R` FIFO conservation holds for both `m0` and `m1`.
4. Exact master-FIFO-to-`sFifo` occupancy agreement holds across `m0.fifo + m1.fifo + sAddr +
   sFifo` (modulo synthetic `DECERR` responses). -/
theorem qCrossbarRd_master_fifo_conservation_trace (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hDecerrQuiet : ∀ k,
      rdDecerrMasterQuiet
        (CrossbarRdState.ofQ
          (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k))
        (inputs k))
    (hNoUnsol0 : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.r.valid = 0#1)
    (hNoUnsol1 : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.r.valid = 0#1)
    (t : Nat) :
    let st (k : Nat) := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let m0ArEnq (k : Nat) : Bool :=
      (st k).sAddr.m_axil_avalid_reg == 1#1 && !((st k).sAddr.m_select_reg == 1#1) &&
      (st k).m0.arb.grant_valid_reg == 1#1 && (st k).m0.reg.s_axil_aready_reg == 1#1
    let m1ArEnq (k : Nat) : Bool :=
      (st k).sAddr.m_axil_avalid_reg == 1#1 && ((st k).sAddr.m_select_reg == 1#1) &&
      (st k).m1.arb.grant_valid_reg == 1#1 && (st k).m1.reg.s_axil_aready_reg == 1#1
    let m0RPop (k : Nat) : Bool := (inputs k).m0.r.valid == 1#1 && (out k).m0.rready == 1#1
    let m1RPop (k : Nat) : Bool := (inputs k).m1.r.valid == 1#1 && (out k).m1.rready == 1#1
    let sFifoWrDec (k : Nat) : Bool :=
      (st k).sAddr.m_rc_valid_reg == 1#1 && (st k).sFifo.fifo_half_full_reg == 0#1 &&
      (st k).sAddr.m_decerr_reg == 1#1
    let sFifoRdDec (k : Nat) : Bool :=
      (st k).sFifo.fifo_rd_valid_reg == 1#1 && (st k).sFifo.fifo_rd_decerr_reg == 1#1 &&
      (st k).sReg.m_axil_rready_reg == 1#1
    mFifoCount (st t).m0.fifo ≤ 17 ∧
    mFifoCount (st t).m1.fifo ≤ 17 ∧
    ((st t).sFifo.fifo_rd_valid_reg = 1#1 → (st t).sFifo.fifo_rd_decerr_reg = 1#1 →
      (st (t + 1)).m0.fifo.fifo_rd_ptr_reg = (st t).m0.fifo.fifo_rd_ptr_reg ∧
      (st (t + 1)).m1.fifo.fifo_rd_ptr_reg = (st t).m1.fifo.fifo_rd_ptr_reg) ∧
    countHandshakes m0ArEnq t = mFifoCount (st t).m0.fifo + countHandshakes m0RPop t ∧
    countHandshakes m1ArEnq t = mFifoCount (st t).m1.fifo + countHandshakes m1RPop t ∧
    mFifoCount (st t).m0.fifo + mFifoCount (st t).m1.fifo +
      addrRdFifoAhead (st t).sAddr + countHandshakes sFifoWrDec t =
      sFifoCount (st t).sFifo + addrRdMasterAhead (st t).sAddr +
      countHandshakes sFifoRdDec t := by
  let st (k : Nat) := CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
  let out (k : Nat) := CrossbarRdOut.ofQ
    (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
  let m0ArEnq (k : Nat) : Bool :=
    (st k).sAddr.m_axil_avalid_reg == 1#1 && !((st k).sAddr.m_select_reg == 1#1) &&
    (st k).m0.arb.grant_valid_reg == 1#1 && (st k).m0.reg.s_axil_aready_reg == 1#1
  let m1ArEnq (k : Nat) : Bool :=
    (st k).sAddr.m_axil_avalid_reg == 1#1 && ((st k).sAddr.m_select_reg == 1#1) &&
    (st k).m1.arb.grant_valid_reg == 1#1 && (st k).m1.reg.s_axil_aready_reg == 1#1
  let m0RPop (k : Nat) : Bool := (inputs k).m0.r.valid == 1#1 && (out k).m0.rready == 1#1
  let m1RPop (k : Nat) : Bool := (inputs k).m1.r.valid == 1#1 && (out k).m1.rready == 1#1
  let sFifoWrDec (k : Nat) : Bool :=
    (st k).sAddr.m_rc_valid_reg == 1#1 && (st k).sFifo.fifo_half_full_reg == 0#1 &&
    (st k).sAddr.m_decerr_reg == 1#1
  let sFifoRdDec (k : Nat) : Bool :=
    (st k).sFifo.fifo_rd_valid_reg == 1#1 && (st k).sFifo.fifo_rd_decerr_reg == 1#1 &&
    (st k).sReg.m_axil_rready_reg == 1#1
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.m_axil_avalid_reg = 1#1 → (st k).sAddr.m_decerr_reg = 0#1) ∧
      ((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
      (((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat = 17 →
        (st k).sFifo.fifo_half_full_reg = 1#1) ∧
      ((st k).m0.arb.grant_valid_reg = (st k).m0.arb.grant_reg ∧
       (st k).m0.arb.grant_encoded_reg = 0#1 ∧
       mFifoCount (st k).m0.fifo + (if (st k).m0.arb.grant_reg = 1#1 then 1 else 0) ≤ 17 ∧
       (mFifoCount (st k).m0.fifo + (if (st k).m0.arb.grant_reg = 1#1 then 1 else 0) = 17 →
         (st k).m0.fifo.fifo_half_full_reg = 1#1)) ∧
      ((st k).m1.arb.grant_valid_reg = (st k).m1.arb.grant_reg ∧
       (st k).m1.arb.grant_encoded_reg = 0#1 ∧
       mFifoCount (st k).m1.fifo + (if (st k).m1.arb.grant_reg = 1#1 then 1 else 0) ≤ 17 ∧
       (mFifoCount (st k).m1.fifo + (if (st k).m1.arb.grant_reg = 1#1 then 1 else 0) = 17 →
         (st k).m1.fifo.fifo_half_full_reg = 1#1)) ∧
      countHandshakes m0ArEnq k = mFifoCount (st k).m0.fifo + countHandshakes m0RPop k ∧
      countHandshakes m1ArEnq k = mFifoCount (st k).m1.fifo + countHandshakes m1RPop k ∧
      mFifoCount (st k).m0.fifo + mFifoCount (st k).m1.fifo +
        addrRdFifoAhead (st k).sAddr + countHandshakes sFifoWrDec k =
        sFifoCount (st k).sFifo + addrRdMasterAhead (st k).sAddr +
        countHandshakes sFifoRdDec k := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarRdState.ofQ_toQ, crossbarRdResetState,
        crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState,
        mFifoCount, sFifoCount, addrRdFifoAhead, addrRdMasterAhead, countHandshakes]
      refine ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd h (by decide),
        by decide, fun h => absurd h (by decide),
        ⟨trivial, trivial, by decide, fun h => absurd h (by decide)⟩,
        ⟨trivial, trivial, by decide, fun h => absurd h (by decide)⟩,
        by decide, by decide, by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hMut, hSBnd, hSHf, ⟨h0G, h0E, h0B, h0H⟩, ⟨h1G, h1E, h1B, h1H⟩,
        h0Bal, h1Bal, hOcc⟩
      have hToQ : (st m).toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarRdState.toQ_ofQ]
      have hStepAll := qCrossbarRd_step_eq (st m) (inputs m)
      have hStNext : st (m + 1) = (crossbarRdStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst hStepAll
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hOutCur : out m = (crossbarRdStepSpec (st m) (inputs m)).2 := by
        have h2 := congrArg Prod.snd hStepAll
        dsimp only [out] at h2 ⊢; simp only [qseq_outAt_eq]; rw [← hToQ]; exact h2
      have hRstM := hNoRst m
      have hWrGate : BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 →
          (st m).sFifo.fifo_half_full_reg = 0#1 := by
        intro hw; rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h | h
        · exact h
        · simp [h] at hw
      have hNoOvS := slaveRespFifo_noOverflow_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.r.valid == 1#1
          else (inputs m).m0.r.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo hSBnd hSHf hWrGate
      have hSFifoBal := slaveRespFifo_count_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.r.valid == 1#1
          else (inputs m).m0.r.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo (by omega)
      have hM0 := masterFifoArb_step (st m).m0.fifo (st m).m0.arb
        ((st m).sAddr.m_axil_avalid_reg == 1#1 && !((st m).sAddr.m_select_reg == 1#1))
        ((st m).m0.reg.s_axil_aready_reg == 1#1) true
        (BitVec.ofBool (((inputs m).m0.r.valid == 1#1) &&
          (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
            ((st m).sReg.m_axil_rready_reg == 1#1) &&
            !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
        h0G h0E h0B h0H (fun hr heq => by have := hNoUnsol0 m heq.symm; simp [this] at hr)
      have hM1 := masterFifoArb_step (st m).m1.fifo (st m).m1.arb
        ((st m).sAddr.m_axil_avalid_reg == 1#1 && ((st m).sAddr.m_select_reg == 1#1))
        ((st m).m1.reg.s_axil_aready_reg == 1#1) true
        (BitVec.ofBool (((inputs m).m1.r.valid == 1#1) &&
          (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
            ((st m).sReg.m_axil_rready_reg == 1#1) &&
            ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
        h1G h1E h1B h1H (fun hr heq => by have := hNoUnsol1 m heq.symm; simp [this] at hr)
      have hSkew := addrRdSkew_step (st m).sAddr (inputs m).s.ar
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
        hIdle hMut
      have hM0Next : (st (m + 1)).m0.fifo = masterFifoSpec 0#1
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.s_axil_aready_reg == 1#1) && ((st m).m0.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m0.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (st m).m0.fifo ∧
          (st (m + 1)).m0.arb = (arbiter1StepSpec (st m).m0.arb
            { rst := 0#1
            , request := BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1 &&
                !((st m).sAddr.m_select_reg == 1#1)) && !((st m).m0.arb.grant_reg == 1#1) &&
                ((st m).m0.fifo.fifo_half_full_reg == 0#1) && true)
            , acknowledge := BitVec.ofBool (((st m).m0.arb.grant_reg == 1#1) &&
                ((st m).sAddr.m_axil_avalid_reg == 1#1 && !((st m).sAddr.m_select_reg == 1#1)) &&
                ((st m).m0.reg.s_axil_aready_reg == 1#1)) }).1 := by
        rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]
        rw [hRstM]; simp [bv1_ofBool_eq_one]
      have hM1Next : (st (m + 1)).m1.fifo = masterFifoSpec 0#1
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.s_axil_aready_reg == 1#1) && ((st m).m1.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m1.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (st m).m1.fifo ∧
          (st (m + 1)).m1.arb = (arbiter1StepSpec (st m).m1.arb
            { rst := 0#1
            , request := BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1 &&
                ((st m).sAddr.m_select_reg == 1#1)) && !((st m).m1.arb.grant_reg == 1#1) &&
                ((st m).m1.fifo.fifo_half_full_reg == 0#1) && true)
            , acknowledge := BitVec.ofBool (((st m).m1.arb.grant_reg == 1#1) &&
                ((st m).sAddr.m_axil_avalid_reg == 1#1 && ((st m).sAddr.m_select_reg == 1#1)) &&
                ((st m).m1.reg.s_axil_aready_reg == 1#1)) }).1 := by
        rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]
        rw [hRstM]; simp [bv1_ofBool_eq_one]
      have h0Step : mFifoCount (st (m + 1)).m0.fifo + (if m0RPop m = true then 1 else 0) =
          mFifoCount (st m).m0.fifo + (if m0ArEnq m = true then 1 else 0) := by
        have hW : (if m0ArEnq m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
              ((st m).m0.reg.s_axil_aready_reg == 1#1) &&
              ((st m).m0.arb.grant_valid_reg == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m0ArEnq]
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m0.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        have hR : (if m0RPop m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((inputs m).m0.r.valid == 1#1) &&
              (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                ((st m).sReg.m_axil_rready_reg == 1#1) &&
                !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m0RPop]; simp only [hOutCur, crossbarRdStepSpec, crossbarRdMasterSpec]
          rcases bv1_cases (inputs m).m0.r.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_rready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hM0Next.1, hW, hR]; exact hM0.2.2.2.2
      have h1Step : mFifoCount (st (m + 1)).m1.fifo + (if m1RPop m = true then 1 else 0) =
          mFifoCount (st m).m1.fifo + (if m1ArEnq m = true then 1 else 0) := by
        have hW : (if m1ArEnq m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
              ((st m).m1.reg.s_axil_aready_reg == 1#1) &&
              ((st m).m1.arb.grant_valid_reg == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m1ArEnq]
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m1.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m1.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        have hR : (if m1RPop m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((inputs m).m1.r.valid == 1#1) &&
              (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                ((st m).sReg.m_axil_rready_reg == 1#1) &&
                ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m1RPop]; simp only [hOutCur, crossbarRdStepSpec, crossbarRdMasterSpec]
          rcases bv1_cases (inputs m).m1.r.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_rready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hM1Next.1, hW, hR]; exact hM1.2.2.2.2
      have hSFStep : sFifoCount (st (m + 1)).sFifo +
          ((if m0RPop m = true then 1 else 0) + (if m1RPop m = true then 1 else 0) +
           (if sFifoRdDec m = true then 1 else 0)) =
          sFifoCount (st m).sFifo +
          (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
              BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
        have hPop :
            (if BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sFifo.fifo_rd_valid_reg = 1#1 then 1 else 0) =
            (if m0RPop m = true then 1 else 0) + (if m1RPop m = true then 1 else 0) +
            (if sFifoRdDec m = true then 1 else 0) := by
          dsimp only [m0RPop, m1RPop, sFifoRdDec]
          simp only [hOutCur, crossbarRdStepSpec, crossbarRdMasterSpec]
          have hDQ := hDecerrQuiet m; dsimp only [rdDecerrMasterQuiet] at hDQ
          rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with hv | hv
          · simp [hv]
          · rcases bv1_cases (st m).sFifo.fifo_rd_decerr_reg with hd | hd
            · rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                rcases bv1_cases (st m).sReg.m_axil_rready_reg with hr | hr <;>
                rcases bv1_cases (inputs m).m0.r.valid with h0 | h0 <;>
                rcases bv1_cases (inputs m).m1.r.valid with h1 | h1 <;>
                simp [hv, hd, hs, hr, h0, h1]
            · obtain ⟨h0, h1⟩ := hDQ hv hd
              rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                rcases bv1_cases (st m).sReg.m_axil_rready_reg with hr | hr <;>
                simp [hv, hd, hs, hr, h0, h1]
        have hFw : (if BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
            ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h2 | h2 <;> simp [h1, h2]
        rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
        have hF := hSFifoBal; dsimp only [sFifoCount] at hF ⊢
        rw [hPop, hFw] at hF; exact hF
      have hSkStep :
          ((if m0ArEnq m = true then 1 else 0) + (if m1ArEnq m = true then 1 else 0)) +
          addrRdFifoAhead (st (m + 1)).sAddr + (if sFifoWrDec m = true then 1 else 0) +
          addrRdMasterAhead (st m).sAddr =
          (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
              BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) +
          addrRdMasterAhead (st (m + 1)).sAddr + addrRdFifoAhead (st m).sAddr := by
        have hEnq :
            (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧
                (if ((st m).sAddr.m_select_reg == 1#1) = true then
                  (crossbarRdMasterSpec 0#1 (inputs m).s.ar
                    (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
                      ((st m).sAddr.m_select_reg == 1#1)))
                    (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                      ((st m).sReg.m_axil_rready_reg == 1#1) &&
                      ((st m).sFifo.fifo_rd_select_reg == 1#1)))
                    (inputs m).m1 (st m).m1).2.1
                 else
                  (crossbarRdMasterSpec 0#1 (inputs m).s.ar
                    (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
                      !((st m).sAddr.m_select_reg == 1#1)))
                    (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                      ((st m).sReg.m_axil_rready_reg == 1#1) &&
                      !((st m).sFifo.fifo_rd_select_reg == 1#1)))
                    (inputs m).m0 (st m).m0).2.1) = 1#1 then 1 else 0) =
            (if m0ArEnq m = true then 1 else 0) + (if m1ArEnq m = true then 1 else 0) := by
          dsimp only [crossbarRdMasterSpec, m0ArEnq, m1ArEnq]; simp only [h0E, h1E]
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m0.reg.s_axil_aready_reg with h4 | h4 <;>
            rcases bv1_cases (st m).m1.arb.grant_valid_reg with h5 | h5 <;>
            rcases bv1_cases (st m).m1.reg.s_axil_aready_reg with h6 | h6 <;>
            simp [h1, h2, h3, h4, h5, h6]
        have hWd : (if sFifoWrDec m = true then (1 : Nat) else 0) =
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 ∧
                (st m).sAddr.m_decerr_reg = 1#1 then 1 else 0) := by
          dsimp only [sFifoWrDec]
          rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sAddr.m_decerr_reg with h3 | h3 <;> simp [h1, h2, h3]
        rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
        have hSk := hSkew.2.2; rw [hEnq, ← hWd] at hSk; exact hSk
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hSkew.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hSkew.2.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hNoOvS.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hNoOvS.2
      · rw [hM0Next.1, hM0Next.2]; exact ⟨hM0.1, hM0.2.1, hM0.2.2.1, hM0.2.2.2.1⟩
      · rw [hM1Next.1, hM1Next.2]; exact ⟨hM1.1, hM1.2.1, hM1.2.2.1, hM1.2.2.2.1⟩
      · simp only [countHandshakes]; omega
      · simp only [countHandshakes]; omega
      · simp only [countHandshakes]; omega
  have hT := hInv t
  refine ⟨?_, ?_, ?_, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2⟩
  · have h0 := hT.2.2.2.2.1.2.2.1; dsimp only [st] at h0 ⊢; omega
  · have h1 := hT.2.2.2.2.2.1.2.2.1; dsimp only [st] at h1 ⊢; omega
  · intro hv hd
    obtain ⟨hv0, hv1⟩ := hDecerrQuiet t hv hd
    have hToQ : (st t).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t := by
      simp only [st, CrossbarRdState.toQ_ofQ]
    have hStNext : st (t + 1) = (crossbarRdStepSpec (st t) (inputs t)).1 := by
      have h1 := congrArg Prod.fst (qCrossbarRd_step_eq (st t) (inputs t))
      dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
    dsimp only [st] at hStNext ⊢
    rw [hStNext]
    simp [crossbarRdStepSpec, crossbarRdMasterSpec, masterFifoSpec, hNoRst t, hv0, hv1]

/-- **Single-Outstanding Immunity to Silicon Erratum R95 P0-10 (`qCrossbarRd`, `<= std3`)**:
Whenever the slave enforces single-outstanding read discipline (no new `s.ar.valid = 1` while
`rdActiveTxn > 0` once `sAddr` has finished the current handshake `state_reg = 0 ∧
s_axil_aready_reg = 0`, as maintained by `/prv_axil` `picorv32_axi_adapter`), `rst = 0`,
`rdNoEco13Backpressure` holds (e.g. `s_axil_rvalid_reg = 1 → s.rready = 1`, satisfied by
`/prv_axil` even when `s.rready = 0` on idle/write cycles), and masters do not assert unsolicited
`r.valid` when idle:
1. `rdActiveTxn (st t) ≤ 1` at every cycle `t`.
2. Whenever `sFifo` holds a `DECERR` head (`fifo_rd_valid_reg = 1 ∧ fifo_rd_decerr_reg = 1`),
   BOTH `m0.fifo` and `m1.fifo` are empty (`mFifoCount = 0`).
3. Therefore `rdDecerrMasterQuiet (st t) (inputs t)` holds **automatically** at every cycle `t`. -/
theorem qCrossbarRd_single_outstanding_immune (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hNoEco : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      rdNoEco13Backpressure st.sReg (inputs k).s.rready)
    (hSingle : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      rdActiveTxn st > 0 → st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 →
        (inputs k).s.ar.valid = 0#1)
    (hNoUnsol0 : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.r.valid = 0#1)
    (hNoUnsol1 : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.r.valid = 0#1)
    (t : Nat) :
    let st := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
    rdActiveTxn st ≤ 1 ∧
    (st.sFifo.fifo_rd_valid_reg = 1#1 → st.sFifo.fifo_rd_decerr_reg = 1#1 →
      mFifoCount st.m0.fifo = 0 ∧ mFifoCount st.m1.fifo = 0) ∧
    rdDecerrMasterQuiet st (inputs t) := by
  let st (k : Nat) := CrossbarRdState.ofQ
    (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
  let decCnt (s : CrossbarRdState) : Nat :=
    (if s.sAddr.state_reg = 1#1 ∧ s.sAddr.m_decerr_reg = 1#1 ∧ s.sAddr.m_rc_valid_reg = 1#1
     then 1 else 0) + sFifoDec1 s.sFifo
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.m_axil_avalid_reg = 1#1 → (st k).sAddr.m_decerr_reg = 0#1) ∧
      ((st k).sFifo.fifo_half_full_reg = 0#1) ∧
      ((st k).m0.arb.grant_encoded_reg = 0#1 ∧ (st k).m1.arb.grant_encoded_reg = 0#1) ∧
      skidSliceInv (st k).sReg.m_axil_rready_reg (st k).sReg.s_axil_rvalid_reg
        (st k).sReg.temp_s_axil_rvalid_reg ∧
      rdActiveTxn (st k) ≤ 1 ∧
      mFifoCount (st k).m0.fifo + mFifoCount (st k).m1.fifo +
        (if (st k).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        decCnt (st k) + sRegRdCount (st k).sReg ≤ rdActiveTxn (st k) := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarRdState.ofQ_toQ, crossbarRdResetState,
        crossbarRdMasterResetState, slaveRespFifoResetState, masterFifoResetState,
        rdActiveTxn, mFifoCount, sFifoCount, sRegRdCount, decCnt, sFifoDec1, skidSliceInv]
      refine ⟨fun _ => ⟨trivial, trivial⟩, fun h => absurd h (by decide), trivial,
        ⟨trivial, trivial⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, by decide, by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hMut, hSHf0, ⟨h0E, h1E⟩, hSkid, hActLe, hSumLe⟩
      have hToQ : (st m).toQ =
          qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarRdState.toQ_ofQ]
      have hStNext : st (m + 1) = (crossbarRdStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst (qCrossbarRd_step_eq (st m) (inputs m))
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hRstM := hNoRst m; have hNoEM := hNoEco m
      have hDQ : rdDecerrMasterQuiet (st m) (inputs m) := by
        intro hv hd
        have hDecGe : decCnt (st m) ≥ 1 := by dsimp only [decCnt, sFifoDec1]; simp [hv, hd]; omega
        have hm0z : mFifoCount (st m).m0.fifo = 0 := by omega
        have hm1z : mFifoCount (st m).m1.fifo = 0 := by omega
        exact ⟨hNoUnsol0 m (bv6_eq_of_sub_toNat_zero hm0z),
               hNoUnsol1 m (bv6_eq_of_sub_toNat_zero hm1z)⟩
      have hSkew := addrRdSkew_step (st m).sAddr (inputs m).s.ar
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
        (BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1)) hIdle hMut
      have hRegStep :
          skidSliceInv (st (m + 1)).sReg.m_axil_rready_reg (st (m + 1)).sReg.s_axil_rvalid_reg
            (st (m + 1)).sReg.temp_s_axil_rvalid_reg ∧
          sRegRdCount (st (m + 1)).sReg +
            (if (st m).sReg.s_axil_rvalid_reg = 1#1 ∧ (inputs m).s.rready = 1#1 then 1 else 0) =
            sRegRdCount (st m).sReg +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
        exact sRegRdCount_step (st m).sReg _ (inputs m).s.rready hSkid hNoEM
      have hM0Step : mFifoCount (st (m + 1)).m0.fifo +
          (if (inputs m).m0.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
              (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
           then 1 else 0) =
          mFifoCount (st m).m0.fifo +
          (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
              (st m).m0.arb.grant_valid_reg = 1#1 ∧ (st m).m0.reg.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRstM]
        have hC := masterFifo_count_step_lt32 (st m).m0.fifo
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.s_axil_aready_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m0.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (by omega) (fun hr heq => by have := hNoUnsol0 m heq.symm; simp [this] at hr)
        have hW : (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.s_axil_aready_reg == 1#1)) &&
            ((st m).m0.arb.grant_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
                (st m).m0.arb.grant_valid_reg = 1#1 ∧ (st m).m0.reg.s_axil_aready_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m0.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        have hR : (if BitVec.ofBool (((inputs m).m0.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (inputs m).m0.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
             then 1 else 0) := by
          rcases bv1_cases (inputs m).m0.r.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_rready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
      have hM1Step : mFifoCount (st (m + 1)).m1.fifo +
          (if (inputs m).m1.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
              (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
           then 1 else 0) =
          mFifoCount (st m).m1.fifo +
          (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
              (st m).m1.arb.grant_valid_reg = 1#1 ∧ (st m).m1.reg.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRstM]
        have hC := masterFifo_count_step_lt32 (st m).m1.fifo
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.s_axil_aready_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m1.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (by omega) (fun hr heq => by have := hNoUnsol1 m heq.symm; simp [this] at hr)
        have hW : (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.s_axil_aready_reg == 1#1)) &&
            ((st m).m1.arb.grant_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
                (st m).m1.arb.grant_valid_reg = 1#1 ∧ (st m).m1.reg.s_axil_aready_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m1.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m1.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        have hR : (if BitVec.ofBool (((inputs m).m1.r.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (inputs m).m1.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (inputs m).m1.r.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_rready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
      have hActAndSum : rdActiveTxn (st (m + 1)) ≤ 1 ∧
          mFifoCount (st (m + 1)).m0.fifo + mFifoCount (st (m + 1)).m1.fifo +
            (if (st (m + 1)).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
            decCnt (st (m + 1)) + sRegRdCount (st (m + 1)).sReg ≤ rdActiveTxn (st (m + 1)) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hActLe with hZ | hOne
        · have hm0z : mFifoCount (st m).m0.fifo = 0 := by omega
          have hm1z : mFifoCount (st m).m1.fifo = 0 := by omega
          have hAv0 : (st m).sAddr.m_axil_avalid_reg = 0#1 := by
            rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h | h
            · exact h
            · simp [h] at hSumLe; omega
          have hRc0 : (st m).sAddr.m_rc_valid_reg = 0#1 := by
            rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
            · exact (hIdle hS0).1
            · rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h | h
              · exact h
              · dsimp only [rdActiveTxn] at hZ; simp [hS1, h] at hZ
          have hSFEq : (st m).sFifo.fifo_rd_ptr_reg = (st m).sFifo.fifo_wr_ptr_reg := by
            dsimp only [rdActiveTxn, sFifoCount] at hZ
            exact (bv6_eq_of_sub_toNat_zero (by omega)).symm
          have hSFRv0 : (st m).sFifo.fifo_rd_valid_reg = 0#1 := by
            dsimp only [rdActiveTxn, sFifoCount] at hZ
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h | h
            · exact h
            · simp [h] at hZ
          have hSR0 : sRegRdCount (st m).sReg = 0 := by dsimp only [rdActiveTxn] at hZ; omega
          have hSV0 : (st m).sReg.s_axil_rvalid_reg = 0#1 := by
            dsimp only [sRegRdCount] at hSR0
            rcases bv1_cases (st m).sReg.s_axil_rvalid_reg with h | h
            · exact h
            · simp [h] at hSR0
          have hM0N0 : mFifoCount (st (m + 1)).m0.fifo = 0 := by
            rw [hAv0, hSFRv0, hm0z] at hM0Step; simp at hM0Step; omega
          have hM1N0 : mFifoCount (st (m + 1)).m1.fifo = 0 := by
            rw [hAv0, hSFRv0, hm1z] at hM1Step; simp at hM1Step; omega
          have hSFN0 : sFifoCount (st (m + 1)).sFifo = 0 := by
            rw [hStNext]; dsimp only [crossbarRdStepSpec, slaveRespFifoSpec, sFifoCount]
            rw [hRstM, hRc0, hSFEq, hSFRv0]; simp
          have hSRN0 : sRegRdCount (st (m + 1)).sReg = 0 := by
            rw [hSV0, hSFRv0, hSR0] at hRegStep; simp at hRegStep; exact hRegStep.2
          have hSFDec0 : sFifoDec1 (st (m + 1)).sFifo = 0 := by
            dsimp only [sFifoCount] at hSFN0; dsimp only [sFifoDec1]
            have hEqN : (st (m + 1)).sFifo.fifo_wr_ptr_reg =
                (st (m + 1)).sFifo.fifo_rd_ptr_reg := bv6_eq_of_sub_toNat_zero (by omega)
            have hRvN : (st (m + 1)).sFifo.fifo_rd_valid_reg = 0#1 := by
              rcases bv1_cases (st (m + 1)).sFifo.fifo_rd_valid_reg with h | h
              · exact h
              · rw [h] at hSFN0; simp at hSFN0
            simp [hEqN, hRvN]
          dsimp only [rdActiveTxn, decCnt]
          rw [hSFN0, hSRN0, hM0N0, hM1N0, hSFDec0]
          simp only [hStNext, crossbarRdStepSpec, crossbarAddrRdSpec, hRstM, hRc0, hAv0]
          rcases bv1_cases (st m).sAddr.state_reg with hS | hS <;>
            rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hAr | hAr <;>
            rcases bv1_cases (inputs m).s.ar.valid with hV | hV <;>
            cases hP : inPeriWindow (inputs m).s.ar.addr <;>
            cases hM : inMemWindow (inputs m).s.ar.addr <;>
            simp [hS, hAr, hV]
        · have hNoNew : (st m).sAddr.state_reg = 0#1 → (st m).sAddr.s_axil_aready_reg = 0#1 →
              (inputs m).s.ar.valid = 0#1 :=
            hSingle m (by change rdActiveTxn (st m) > 0; omega)
          have hRcNext0 : (st (m + 1)).sAddr.m_rc_valid_reg = 0#1 := by
            rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarAddrRdSpec]
            rw [hRstM, hSHf0]
            rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
            · rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hAr0 | hAr1
              · simp [hS0, hAr0, hNoNew hS0 hAr0]
              · simp [hS0, hAr1]
            · simp [hS1]
          have hSFBal := slaveRespFifo_count_step
            (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
              ((st m).sFifo.fifo_half_full_reg == 0#1)))
            (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
            (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_rready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
            (st m).sFifo (by dsimp only [rdActiveTxn, sFifoCount] at hOne; omega)
          have hActNext : rdActiveTxn (st (m + 1)) +
              (if (st m).sReg.s_axil_rvalid_reg = 1#1 ∧ (inputs m).s.rready = 1#1
               then 1 else 0) = 1 := by
            dsimp only [rdActiveTxn] at hOne ⊢; rw [hRcNext0]
            have hWrEq : (if BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
                ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
                (if (st m).sAddr.state_reg = 1#1 ∧ (st m).sAddr.m_rc_valid_reg = 1#1
                 then 1 else 0) := by
              rw [hSHf0]
              rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
              · simp [hS0, (hIdle hS0).1]
              · rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h | h <;> simp [hS1, h]
            have hRdEq :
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
            have hSFN : sFifoCount (st (m + 1)).sFifo +
                (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                    else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                         then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                    ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                    (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) =
                sFifoCount (st m).sFifo +
                (if (st m).sAddr.state_reg = 1#1 ∧ (st m).sAddr.m_rc_valid_reg = 1#1
                 then 1 else 0) := by
              rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
              have hF := hSFBal; dsimp only [sFifoCount] at hF ⊢
              rw [hWrEq, hRdEq] at hF; exact hF
            have hR2 := hRegStep.2; simp at hR2 ⊢; omega
          have hAvStep : (if (st (m + 1)).sAddr.m_axil_avalid_reg = 1#1 then (1 : Nat) else 0) +
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
                  (st m).m0.arb.grant_valid_reg = 1#1 ∧
                  (st m).m0.reg.s_axil_aready_reg = 1#1 then 1 else 0) +
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
                  (st m).m1.arb.grant_valid_reg = 1#1 ∧
                  (st m).m1.reg.s_axil_aready_reg = 1#1 then 1 else 0) =
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) := by
            simp only [hStNext, crossbarRdStepSpec, crossbarAddrRdSpec, crossbarRdMasterSpec,
              hRstM, h0E, h1E]
            rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
            · rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hAr0 | hAr1
              · simp [hS0, hAr0, hNoNew hS0 hAr0, (hIdle hS0).2]
              · simp [hS0, hAr1, (hIdle hS0).2]
            · rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
                rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
                rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
                rcases bv1_cases (st m).m0.reg.s_axil_aready_reg with h4 | h4 <;>
                rcases bv1_cases (st m).m1.arb.grant_valid_reg with h5 | h5 <;>
                rcases bv1_cases (st m).m1.reg.s_axil_aready_reg with h6 | h6 <;>
                simp [hS1, h1, h2, h3, h4, h5, h6]
          have hDecStep : decCnt (st (m + 1)) +
              (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                  (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) ≤ decCnt (st m) := by
            have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
            dsimp only [decCnt]
            simp only [hRcNext0, h01ne, and_false, ↓reduceIte, Nat.zero_add]
            rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
            have hD := sFifoDec1_step (st m).sFifo
              (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
                ((st m).sFifo.fifo_half_full_reg == 0#1)))
              (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
              (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
                ((st m).sReg.m_axil_rready_reg == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
              (by dsimp only [rdActiveTxn] at hOne; omega)
              (fun hw => by
                dsimp only [rdActiveTxn] at hOne
                rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
                · simp [(hIdle hS0).1] at hw
                · rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h0 | h1
                  · simp [h0] at hw
                  · simp [hS1, h1] at hOne; omega)
              (fun _ _ _ => trivial)
            have hW1 : (if BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
                ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 ∧
                (st m).sAddr.m_decerr_reg = 1#1 then (1 : Nat) else 0) =
                (if (st m).sAddr.state_reg = 1#1 ∧ (st m).sAddr.m_decerr_reg = 1#1 ∧
                    (st m).sAddr.m_rc_valid_reg = 1#1 then 1 else 0) := by
              rw [hSHf0]
              rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
              · simp [hS0, (hIdle hS0).1]
              · rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
                  rcases bv1_cases (st m).sAddr.m_decerr_reg with h2 | h2 <;> simp [hS1, h1, h2]
            have hR1 : (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
                  ((st m).sReg.m_axil_rready_reg == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
                (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                    (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
              rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h1 | h1 <;>
                rcases bv1_cases (st m).sFifo.fifo_rd_decerr_reg with h2 | h2 <;>
                rcases bv1_cases (st m).sReg.m_axil_rready_reg with h3 | h3 <;>
                simp [h1, h2, h3]
            rw [hW1, hR1] at hD; omega
          have hPopSplit :
              (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                  (st m).sReg.m_axil_rready_reg = 1#1 then (1 : Nat) else 0) =
              (if (inputs m).m0.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                  (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
               then 1 else 0) +
              (if (inputs m).m1.r.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                  (st m).sReg.m_axil_rready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
               then 1 else 0) +
              (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                  (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with hv | hv
            · simp [hv]
            · rcases bv1_cases (st m).sFifo.fifo_rd_decerr_reg with hd | hd
              · rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                  rcases bv1_cases (st m).sReg.m_axil_rready_reg with hr | hr <;>
                  rcases bv1_cases (inputs m).m0.r.valid with h0 | h0 <;>
                  rcases bv1_cases (inputs m).m1.r.valid with h1 | h1 <;>
                  simp [hv, hd, hs, hr, h0, h1]
              · obtain ⟨h0, h1⟩ := hDQ hv hd
                rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                  rcases bv1_cases (st m).sReg.m_axil_rready_reg with hr | hr <;>
                  simp [hv, hd, hs, hr, h0, h1]
          have hR2 := hRegStep.2; rw [hPopSplit] at hR2; omega
      refine ⟨?_, ?_, ?_, ?_, hRegStep.1, hActAndSum.1, hActAndSum.2⟩
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hSkew.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]; exact hSkew.2.1
      · rw [hStNext]; dsimp only [crossbarRdStepSpec, slaveRespFifoSpec]; rw [hRstM]
        exact bv6_halfFull_zero_of_le1 (by dsimp only [rdActiveTxn, sFifoCount] at hActLe; omega)
      · rw [hStNext]; dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, arbiter1StepSpec]
        rw [hRstM]
        have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
        simp only [h01, Bool.false_eq_true, ↓reduceIte]
        constructor
        · split
          · exact h0E
          · rfl
        · split
          · exact h1E
          · rfl
  have hT := hInv t
  have hEmp : (st t).sFifo.fifo_rd_valid_reg = 1#1 → (st t).sFifo.fifo_rd_decerr_reg = 1#1 →
      mFifoCount (st t).m0.fifo = 0 ∧ mFifoCount (st t).m1.fifo = 0 := by
    intro hv hd
    have hDecGe : decCnt (st t) ≥ 1 := by dsimp only [decCnt, sFifoDec1]; simp [hv, hd]; omega
    have h1 := hT.2.2.2.2.2.1; have h2 := hT.2.2.2.2.2.2; omega
  refine ⟨hT.2.2.2.2.2.1, hEmp, fun hv hd => ?_⟩
  obtain ⟨hm0z, hm1z⟩ := hEmp hv hd
  exact ⟨hNoUnsol0 t (bv6_eq_of_sub_toNat_zero hm0z), hNoUnsol1 t (bv6_eq_of_sub_toNat_zero hm1z)⟩

/-- **Concrete Non-Vacuity Witness for `qCrossbarRd_single_outstanding_immune` (`<= std3`)**:
Executes a real mapped read (`0x4000_0000` → `m0`, returning `0xCAFEBABE`) from
`crossbarRdResetState` with **`s.rready = 0#1` on idle cycles (`k = 0` and `k ≥ 6`)** and
`s.rready = 1#1` only while the read is active (`1 ≤ k ≤ 5`), instantiates ALL 5 hypotheses of
`qCrossbarRd_single_outstanding_immune` (including a real `s.ar.valid = 1 ∧ s.arready = 1`
handshake on cycle `4`), and verifies both the transaction response and all-cycle immunity. -/
theorem qCrossbarRd_single_outstanding_immune_nonvacuous :
    let idleIn : CrossbarRdIn :=
      { rst := 0#1
      , s   := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 0#1 }
      , m0  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarRdIn :=
      { rst := 0#1
      , s   := { ar := { addr := 0x40000000#32, prot := 0#3, valid := 1#1 }, rready := 1#1 }
      , m0  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let hsRspIn : CrossbarRdIn :=
      { rst := 0#1
      , s   := { ar := { addr := 0x40000000#32, prot := 0#3, valid := 1#1 }, rready := 1#1 }
      , m0  := { arready := 1#1, r := { data := 0xCAFEBABE#32, resp := 0#2, valid := 1#1 } }
      , m1  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let drainIn : CrossbarRdIn :=
      { rst := 0#1
      , s   := { ar := { addr := 0#32, prot := 0#3, valid := 0#1 }, rready := 1#1 }
      , m0  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } }
      , m1  := { arready := 1#1, r := { data := 0#32, resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarRdIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 3 then reqIn
      else if k == 4 then hsRspIn
      else if k == 5 then drainIn
      else idleIn
    let stAt (k : Nat) := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    let outAt (k : Nat) := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    (inputs 0).s.rready = 0#1 ∧
    (inputs 6).s.rready = 0#1 ∧
    (inputs 4).s.ar.valid = 1#1 ∧
    (outAt 4).s.arready = 1#1 ∧
    (outAt 5).s.r = { data := 0xCAFEBABE#32, resp := 0#2, valid := 1#1 } ∧
    ∀ t, rdActiveTxn (stAt t) ≤ 1 ∧ rdDecerrMasterQuiet (stAt t) (inputs t) := by
  intro idleIn reqIn hsRspIn drainIn inputs stAt outAt
  have hStEq : ∀ k, stAt k = crossbarRdRun crossbarRdResetState inputs k :=
    fun k => qCrossbarRd_stateAt_eq_run crossbarRdResetState inputs k
  have hOutEq : ∀ k, outAt k =
      (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs k) (inputs k)).2 := by
    intro k
    have hToQ : (crossbarRdRun crossbarRdResetState inputs k).toQ =
        qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hStEq k, CrossbarRdState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarRd_step_eq (crossbarRdRun crossbarRdResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarRdOut.ofQ (qCrossbarRd.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  let v0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
  let mkS (st ardy av rcv : BitVec 1) (wr rd : BitVec 6) (rv mr sv : BitVec 1) (sd : BitVec 32)
      (w0 r0 : BitVec 6) (g0 ar0 av0 : BitVec 1) (a0 a1 : BitVec 32) : CrossbarRdState :=
    { sAddr := { state_reg := st, s_axil_aready_reg := ardy, m_select_reg := 0#1,
                 m_axil_avalid_reg := av, m_decerr_reg := 0#1, m_rc_valid_reg := rcv }
    , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := v0,
                 fifo_decerr := v0, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := 0#1,
                 fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
    , sReg  := { m_axil_rready_reg := mr, s_axil_rdata_reg := sd, s_axil_rresp_reg := 0#2,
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
  let exp : Nat → CrossbarRdState
    | 0 => crossbarRdResetState
    | 1 => mkS 0#1 0#1 0#1 0#1 0#6 0#6 0#1 1#1 0#1 0#32 0#6 0#6 0#1 1#1 0#1 0#32 0#32
    | 2 => mkS 1#1 0#1 1#1 1#1 0#6 0#6 0#1 1#1 0#1 0#32 0#6 0#6 0#1 1#1 0#1 0x40000000#32
             0x40000000#32
    | 3 => mkS 1#1 0#1 1#1 0#1 1#6 0#6 0#1 1#1 0#1 0#32 0#6 0#6 1#1 1#1 0#1 0x40000000#32
             0x40000000#32
    | 4 => mkS 0#1 1#1 0#1 0#1 1#6 1#6 1#1 1#1 0#1 0#32 1#6 0#6 0#1 0#1 1#1 0x40000000#32
             0x40000000#32
    | 5 => mkS 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 1#1 0xCAFEBABE#32 1#6 1#6 0#1 1#1 0#1
             0x40000000#32 0x40000000#32
    | _ => mkS 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0#32 1#6 1#6 0#1 1#1 0#1 0#32 0#32
  have hG :
      ((0#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((0#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 0#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 5 1 = 0#1) ∧
      ((1#6 - 1#6 : BitVec 6).extractLsb' 4 1 = 0#1) ∧
      ((0#6 : BitVec 6).extractLsb' 0 5).toNat = 0 ∧
      inPeriWindow 0x40000000#32 = true ∧ inMemWindow 0x40000000#32 = false := by decide
  have hMod0 : v0.modify 0 (fun _ => 0#1) = v0 := rfl
  have hRun : ∀ k, crossbarRdRun crossbarRdResetState inputs k = exp k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change (crossbarRdStepSpec (crossbarRdRun crossbarRdResetState inputs m) (inputs m)).1 = _
      rw [ih]; clear ih
      by_cases hm : m < 6
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
           slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
           rSkidSliceEco13Spec, crossbarRdResetState, crossbarRdMasterResetState,
           slaveRespFifoResetState, masterFifoResetState, exp, inputs, idleIn, reqIn, hsRspIn,
           drainIn, mkS];
         simp only [hG, hMod0]; rfl)
      · have hIn : inputs m = idleIn := by
          simp [inputs, show m ≠ 0 by omega, show ¬(m ≤ 3) by omega,
            show m ≠ 4 by omega, show m ≠ 5 by omega]
        have hExpM : exp m =
            mkS 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0#32 1#6 1#6 0#1 1#1 0#1 0#32 0#32 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ m by omega)
          rw [Nat.add_comm]; rfl
        have hExpS : exp (m + 1) =
            mkS 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0#32 1#6 1#6 0#1 1#1 0#1 0#32 0#32 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ m by omega)
          rw [show 6 + d + 1 = d + 7 by omega]; rfl
        rw [hIn, hExpM, hExpS]
        dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec, crossbarAddrRdSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          rSkidSliceEco13Spec, idleIn, mkS]
        simp only [hG]; rfl
  have hNoRst : ∀ k, (inputs k).rst = 0#1 := by
    intro k; dsimp only [inputs]; repeat (first | rfl | split)
  have hNoEco : ∀ k, rdNoEco13Backpressure (stAt k).sReg (inputs k).s.rready := by
    intro k; rw [hStEq k, hRun k]
    by_cases hk : k < 6
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        dsimp only [rdNoEco13Backpressure, exp, inputs, idleIn, reqIn, hsRspIn, drainIn, mkS,
          crossbarRdResetState]
        decide
    · have hExpK : exp k =
          mkS 0#1 0#1 0#1 0#1 1#6 1#6 0#1 1#1 0#1 0#32 1#6 1#6 0#1 1#1 0#1 0#32 0#32 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
        rw [Nat.add_comm]; rfl
      rw [hExpK]; intro ⟨_, hv, _⟩; exact absurd hv (by decide)
  have hSingle : ∀ k, rdActiveTxn (stAt k) > 0 → (stAt k).sAddr.state_reg = 0#1 →
      (stAt k).sAddr.s_axil_aready_reg = 0#1 → (inputs k).s.ar.valid = 0#1 := by
    intro k; rw [hStEq k, hRun k]
    by_cases hk : k < 6
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        dsimp only [rdActiveTxn, sFifoCount, sRegRdCount, exp, inputs, idleIn, reqIn, hsRspIn,
          drainIn, mkS, crossbarRdResetState, slaveRespFifoResetState]
        decide
    · have hIn : inputs k = idleIn := by
        simp [inputs, show k ≠ 0 by omega, show ¬(k ≤ 3) by omega,
          show k ≠ 4 by omega, show k ≠ 5 by omega]
      rw [hIn]; intro _ _ _; rfl
  have hNoUnsol0 : ∀ k, (stAt k).m0.fifo.fifo_wr_ptr_reg = (stAt k).m0.fifo.fifo_rd_ptr_reg →
      (inputs k).m0.r.valid = 0#1 := by
    intro k; rw [hStEq k, hRun k]
    by_cases hk : k < 6
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        dsimp only [exp, inputs, idleIn, reqIn, hsRspIn, drainIn, mkS, crossbarRdResetState,
          crossbarRdMasterResetState, masterFifoResetState]
        decide
    · have hIn : inputs k = idleIn := by
        simp [inputs, show k ≠ 0 by omega, show ¬(k ≤ 3) by omega,
          show k ≠ 4 by omega, show k ≠ 5 by omega]
      rw [hIn]; intro _; rfl
  have hNoUnsol1 : ∀ k, (stAt k).m1.fifo.fifo_wr_ptr_reg = (stAt k).m1.fifo.fifo_rd_ptr_reg →
      (inputs k).m1.r.valid = 0#1 := by
    intro k _; dsimp only [inputs]; repeat (first | rfl | split)
  refine ⟨rfl, rfl, rfl, by rw [hOutEq 4, hRun 4]; rfl, by rw [hOutEq 5, hRun 5]; rfl, fun t => ?_⟩
  have hImm := qCrossbarRd_single_outstanding_immune inputs hNoRst hNoEco hSingle
    hNoUnsol0 hNoUnsol1 t
  exact ⟨hImm.1, hImm.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
