/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Crossbar `noEco13` Read-Backpressure Lemmas
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13`)

In fabricated silicon, `picorv32_axi_adapter` (`/prv_axil`) drives
`rready = mem_valid && (mem_wstrb == 0#4)`: it holds `rready = 1#1` throughout every active read
transaction (until `mem_ready_reg` pulses 1 cycle AFTER `s.r.valid = 1#1`), and drops `rready` to
`0#1` during idle cycles, write transactions, and after `qDmaArbGlue` releases DMA ownership.
Consequently, the unconditional hypothesis `∀ k, s.rready = 1#1` is **unsatisfiable** on any
`stepBdmaSys` trace that performs writes or completes even a single read.

Because `qAxilRegRdS`'s ECO 13 backpressure hazard (`rSkidSliceEco13Spec`) can only fire when
`m_axil_rready_reg = 1 ∧ s_axil_rvalid_reg = 1 ∧ s.rready = 0`, the exact silicon-faithful
non-backpressure predicate is:
  `noEco13RdBackpressure inputs := ∀ k, (out k).s.r.valid = 1#1 → (inputs k).s.rready = 1#1`.

This module lifts S6a's read-crossbar unmapped `DECERR`, 1:1 request-response conservation, and
single-outstanding R95 P0-10 immunity theorems from `∀ k, s.rready = 1#1` to the realizable
`noEco13RdBackpressure` / `noEco13Crossbar` condition (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Exact ECO 13 non-backpressure predicate on `qCrossbarRd`: whenever `s.r.valid = 1#1`,
the slave asserts `s.rready = 1#1`. Allows `s.rready = 0#1` on all idle and write cycles! -/
@[expose] def noEco13RdBackpressure (inputs : Nat → CrossbarRdIn) : Prop :=
  ∀ k,
    (CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)).s.r.valid = 1#1 →
    (inputs k).s.rready = 1#1

/-- Exact ECO 13 non-backpressure predicate on composite `qCrossbar`. -/
@[expose] def noEco13Crossbar (inputs : Nat → CrossbarIn) : Prop :=
  ∀ k,
    (CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).s.r.valid = 1#1 →
    (inputs k).s.rready = 1#1

private theorem noEco13Crossbar_toRd (inputs : Nat → CrossbarIn)
    (h : noEco13Crossbar inputs) :
    noEco13RdBackpressure (fun i => crossbarInToRd (inputs i)) := by
  intro k hv
  apply h k
  rw [qCrossbar_outAt_decomposes crossbarResetState inputs k]
  exact hv

/-! ## 1. Unmapped Read & Composite Crossbar `DECERR` Under `noEco13` (`<= std3`) -/

/-- **All-Trace Unmapped Read `DECERR` Safety Under `noEco13RdBackpressure` (`<= std3`):**
Replaces `∀ k, s.rready = 1#1` in `qCrossbarRd_unmapped_decerr_trace` with the realizable
`noEco13RdBackpressure` condition (`s.r.valid = 1 → s.rready = 1`), preserving exact master
suppression (`m0.ar.valid = m1.ar.valid = 0`) and `DECERR` + `rdata = 0` on every read response. -/
theorem qCrossbarRd_unmapped_decerr_trace_noEco13 (inputs : Nat → CrossbarRdIn)
    (hUnmapped : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hNoEco : noEco13RdBackpressure inputs)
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
    st.sReg.temp_s_axil_rvalid_reg = 0#1
  have hP : ∀ k, P (CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)) := by
    intro k
    induction k with
    | zero =>
      simp only [qseq_stateAt_zero, CrossbarRdState.ofQ_toQ]
      refine ⟨fun h => absurd h (by decide), ?_, fun h => absurd h (by decide),
              fun h => absurd h (by decide), rfl⟩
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
      have hStepAll := qCrossbarRd_step_eq st (inputs m)
      have hStep := congrArg Prod.fst hStepAll
      have hOutM : (CrossbarRdOut.ofQ
          (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m)).s.r.valid =
          st.sReg.s_axil_rvalid_reg := by
        have hOutS := congrArg Prod.snd hStepAll
        dsimp only at hOutS
        simp only [qseq_outAt_eq]
        rw [← hToQ, hOutS]
        rfl
      dsimp only at hStep
      rw [← hToQ, hStep]
      rcases ih with ⟨hRc, hFifoArr, hRdDec, hSReg, hT0⟩
      have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hRROfV : st.sReg.s_axil_rvalid_reg = 1#1 → (inputs m).s.rready = 1#1 := fun hv =>
        hNoEco m (by rw [hOutM]; exact hv)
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
                  cases h1 : (st.sFifo.fifo_rd_ptr_reg != st.sFifo.fifo_wr_ptr_reg) <;> simp_all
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
          simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hT0, h01,
            Bool.false_eq_true, ↓reduceIte, bv1_ofBool_eq_one] at hv ⊢
          rcases bv1_cases st.sReg.s_axil_rvalid_reg with hSv | hSv
          · rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · rcases bv1_cases (inputs m).s.rready with hRr | hRr <;> simp [hSv, hMr, hRr] at hv
            · simp only [hSv, hMr, h01, beq_self_eq_true, Bool.not_false, Bool.or_true,
                Bool.true_or, Bool.true_and, ↓reduceIte] at hv ⊢
              have hRv : st.sFifo.fifo_rd_valid_reg = 1#1 := by
                rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
              have hDec := hRdDec hRv
              simp [hDec, axilRespDecerr]
          · have hRr := hRROfV hSv
            rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr
            · simp [hRr, hMr] at hv
            · simp only [hSv, hRr, hMr, beq_self_eq_true, Bool.true_or, Bool.true_and,
                Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte] at hv ⊢
              have hRv : st.sFifo.fifo_rd_valid_reg = 1#1 := by
                rcases bv1_cases st.sFifo.fifo_rd_valid_reg with h | h <;> simp_all
              have hDec := hRdDec hRv
              simp [hDec, axilRespDecerr]
        · simp only [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst, hT0, h01,
            Bool.false_eq_true, ↓reduceIte]
          rcases bv1_cases st.sReg.s_axil_rvalid_reg with hSv | hSv
          · rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr <;>
              rcases bv1_cases (inputs m).s.rready with hRr | hRr <;>
              simp [hSv, hMr, hRr]
          · have hRr := hRROfV hSv
            rcases bv1_cases st.sReg.m_axil_rready_reg with hMr | hMr <;>
              simp [hSv, hRr, hMr]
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
        · simp [crossbarRdStepSpec, rSkidSliceEco13Spec, hRst]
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

/-- **Composite `qCrossbar` Unmapped `DECERR` Under `noEco13Crossbar` (`<= std3`):**
Separates write `DECERR` (unconditional on `rready`/`bready`) and read `DECERR` (requiring only
`noEco13Crossbar`). -/
theorem qCrossbar_unmapped_decerr_trace_noEco13 (inputs : Nat → CrossbarIn) :
    ((∀ k, (inputs k).s.aw.valid = 1#1 → inAnyWindow (inputs k).s.aw.addr = false) →
     ∀ t,
      let out := CrossbarOut.ofQ
        (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) t)
      out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 ∧
      out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 ∧
      (out.s.b.valid = 1#1 → out.s.b.resp = axilRespDecerr)) ∧
    ((∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false) →
     noEco13Crossbar inputs →
     ∀ t,
      let out := CrossbarOut.ofQ
        (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) t)
      out.m0.ar.valid = 0#1 ∧ out.m1.ar.valid = 0#1 ∧
      (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32)) := by
  refine ⟨?_, ?_⟩
  · intro hUnmWr t
    have hWr := qCrossbarWr_unmapped_decerr_trace (fun i => crossbarInToWr (inputs i)) hUnmWr t
    dsimp only
    rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]
    exact hWr
  · intro hUnmRd hNoEco t
    have hRd := qCrossbarRd_unmapped_decerr_trace_noEco13 (fun i => crossbarInToRd (inputs i))
      hUnmRd (noEco13Crossbar_toRd inputs hNoEco) t
    dsimp only
    rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]
    exact hRd

/-! ## 2. 1:1 Request-Response Conservation & Single-Outstanding Immunity Under `noEco13` -/

private theorem preAcceptedRd_step_noEco (sa : CrossbarAddrRdState) (sAr : AxilAddr)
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

private theorem sRegRdCount_step_noEco (sr : AxilRSkidSliceState) (rIn : AxilR) (sRReady : BitVec 1)
    (hInv : skidSliceInv sr.m_axil_rready_reg sr.s_axil_rvalid_reg sr.temp_s_axil_rvalid_reg)
    (hNoEco : sr.s_axil_rvalid_reg = 1#1 → sRReady = 1#1) :
    let res := rSkidSliceEco13Spec 0#1 rIn sRReady sr
    skidSliceInv res.1.m_axil_rready_reg res.1.s_axil_rvalid_reg res.1.temp_s_axil_rvalid_reg ∧
    sRegRdCount res.1 + (if sr.s_axil_rvalid_reg = 1#1 ∧ sRReady = 1#1 then 1 else 0) =
      sRegRdCount sr + (if rIn.valid = 1#1 ∧ sr.m_axil_rready_reg = 1#1 then 1 else 0) := by
  rcases sr with ⟨mr, sd, srs, sv, td, tr, tv⟩
  rcases rIn with ⟨rd, rr, mv⟩
  simp only [skidSliceInv] at hInv
  rcases bv1_cases mr with rfl | rfl <;> rcases bv1_cases sv with rfl | rfl <;>
    rcases bv1_cases tv with rfl | rfl <;> rcases bv1_cases mv with rfl | rfl <;>
    rcases bv1_cases sRReady with rfl | rfl <;>
    simp_all [rSkidSliceEco13Spec, skidSliceInv, sRegRdCount]

private theorem addrRdSkew_step_noEco (sa : CrossbarAddrRdState) (sAr : AxilAddr)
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
      simp_all [crossbarAddrRdSpec, addrRdMasterAhead, addrRdFifoAhead]
  · rcases bv1_cases aval with rfl | rfl <;> rcases bv1_cases dec with rfl | rfl <;>
      rcases bv1_cases rcv with rfl | rfl <;> rcases bv1_cases mAreRdy with rfl | rfl <;>
      rcases bv1_cases mRcRdy with rfl | rfl <;>
      simp_all [crossbarAddrRdSpec, addrRdMasterAhead, addrRdFifoAhead]

/-- **All-Trace Read 1-Request-Yields-1-Response Conservation Under `noEco13RdBackpressure`
(`<= std3`):** replaces `∀ k, s.rready = 1#1` with `noEco13RdBackpressure`. -/
theorem qCrossbarRd_req_rsp_conservation_trace_noEco13 (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilRdAddrStable crossbarRdResetState inputs)
    (hNoEco : noEco13RdBackpressure inputs)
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
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hOutCur : out m = (crossbarRdStepSpec (st m) (inputs m)).2 := by
        have h2 := congrArg Prod.snd hStepAll
        dsimp only [out] at h2 ⊢; simp only [qseq_outAt_eq]; rw [← hToQ]; exact h2
      have hRstM := hNoRst m
      have hRROfV : (st m).sReg.s_axil_rvalid_reg = 1#1 → (inputs m).s.rready = 1#1 := fun hv =>
        hNoEco m (by change (out m).s.r.valid = 1#1; rw [hOutCur]; exact hv)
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
      have hAddrBal := preAcceptedRd_step_noEco (st m).sAddr (inputs m).s.ar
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
      have hRegBal := sRegRdCount_step_noEco (st m).sReg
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
        (inputs m).s.rready hSkid hRROfV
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

/-- **Composite `qCrossbar` 1:1 Request-Response Conservation Under `noEco13Crossbar` (`<= std3`):**
replaces `∀ k, s.rready = 1#1` with `noEco13Crossbar`. -/
theorem qCrossbar_req_rsp_conservation_trace_noEco13 (inputs : Nat → CrossbarIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilCrossbarAddrStable crossbarResetState inputs)
    (hNoEco : noEco13Crossbar inputs)
    (t : Nat) :
    let st (k : Nat) := CrossbarState.ofQ
      (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
    ((st t).rd.sFifo.fifo_wr_ptr_reg - (st t).rd.sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    ((st t).wr.sFifo.fifo_wr_ptr_reg - (st t).wr.sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
    countHandshakes (fun k => (inputs k).s.ar.valid == 1#1 && (out k).s.arready == 1#1) t +
      preAcceptedRd (st t).rd.sAddr =
      sFifoCount (st t).rd.sFifo + sRegRdCount (st t).rd.sReg +
      countHandshakes (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1) t ∧
    countHandshakes (fun k => (inputs k).s.aw.valid == 1#1 && (out k).s.awready == 1#1) t +
      preAcceptedWr (st t).wr.sAddr =
      sFifoCount (st t).wr.sFifo + sRegWrCount (st t).wr.sReg +
      countHandshakes (fun k => (out k).s.b.valid == 1#1 && (inputs k).s.bready == 1#1) t := by
  have hRdStab : axilRdAddrStable crossbarRdResetState (fun i => crossbarInToRd (inputs i)) := by
    intro k hr hv hrdy
    have hD := qCrossbar_outAt_decomposes crossbarResetState inputs k
    exact hStable.1 k hr hv (by rw [hD]; exact hrdy)
  have hWrStab : axilWrAddrStable crossbarWrResetState (fun i => crossbarInToWr (inputs i)) := by
    intro k hr hv hrdy
    have hD := qCrossbar_outAt_decomposes crossbarResetState inputs k
    exact hStable.2 k hr hv (by rw [hD]; exact hrdy)
  have hRd := qCrossbarRd_req_rsp_conservation_trace_noEco13 (fun i => crossbarInToRd (inputs i))
    hNoRst hRdStab (noEco13Crossbar_toRd inputs hNoEco) t
  have hWr := qCrossbarWr_req_rsp_conservation_trace (fun i => crossbarInToWr (inputs i))
    hNoRst hWrStab t
  dsimp only at hRd hWr ⊢
  have hStT := qCrossbar_stateAt_decomposes crossbarResetState inputs t
  have hOutEq : ∀ k,
      CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) k) =
      combineCrossbarOut
        (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
          (fun i => (crossbarInToWr (inputs i)).toQ) k))
        (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (inputs i)).toQ) k)) :=
    fun k => qCrossbar_outAt_decomposes crossbarResetState inputs k
  have hCntAr := countHandshakes_congr_cc
    (fun k => (inputs k).s.ar.valid == 1#1 &&
      (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.arready == 1#1)
    (fun k => (crossbarInToRd (inputs k)).s.ar.valid == 1#1 &&
      (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (inputs i)).toQ) k)).s.arready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntR := countHandshakes_congr_cc
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.r.valid == 1#1 && (inputs k).s.rready == 1#1)
    (fun k => (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (inputs i)).toQ) k)).s.r.valid == 1#1 &&
      (crossbarInToRd (inputs k)).s.rready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntAw := countHandshakes_congr_cc
    (fun k => (inputs k).s.aw.valid == 1#1 &&
      (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.awready == 1#1)
    (fun k => (crossbarInToWr (inputs k)).s.aw.valid == 1#1 &&
      (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).s.awready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntB := countHandshakes_congr_cc
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.b.valid == 1#1 && (inputs k).s.bready == 1#1)
    (fun k => (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).s.b.valid == 1#1 &&
      (crossbarInToWr (inputs k)).s.bready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  rw [hStT, hCntAr, hCntR, hCntAw, hCntB]
  exact ⟨hRd.1, hWr.1, hRd.2, hWr.2⟩

private theorem rdM0Fifo_step_noEco (s : CrossbarRdState) (inp : CrossbarRdIn)
    (hRst : inp.rst = 0#1) (hLt : mFifoCount s.m0.fifo < 32)
    (hNoUnsol : s.m0.fifo.fifo_wr_ptr_reg = s.m0.fifo.fifo_rd_ptr_reg → inp.m0.r.valid = 0#1) :
    mFifoCount (crossbarRdStepSpec s inp).1.m0.fifo +
      (if inp.m0.r.valid = 1#1 ∧ s.sFifo.fifo_rd_valid_reg = 1#1 ∧
          s.sReg.m_axil_rready_reg = 1#1 ∧ s.sFifo.fifo_rd_select_reg = 0#1
       then 1 else 0) =
    mFifoCount s.m0.fifo +
      (if s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 0#1 ∧
          s.m0.arb.grant_valid_reg = 1#1 ∧ s.m0.reg.s_axil_aready_reg = 1#1
       then 1 else 0) := by
  dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRst]
  have hC := masterFifo_count_step_lt32 s.m0.fifo
    (BitVec.ofBool (((((s.sAddr.m_axil_avalid_reg == 1#1 &&
      !(s.sAddr.m_select_reg == 1#1)) && (s.m0.arb.grant_valid_reg == 1#1)) &&
      (s.m0.reg.s_axil_aready_reg == 1#1)) && (s.m0.arb.grant_valid_reg == 1#1))))
    (BitVec.ofBool ((inp.m0.r.valid == 1#1) &&
      (BitVec.ofBool ((s.sFifo.fifo_rd_valid_reg == 1#1) &&
        (s.sReg.m_axil_rready_reg == 1#1) &&
        !(s.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
    hLt (fun hr heq => by have := hNoUnsol heq.symm; simp [this] at hr)
  have hW : (if BitVec.ofBool (((((s.sAddr.m_axil_avalid_reg == 1#1 &&
      !(s.sAddr.m_select_reg == 1#1)) && (s.m0.arb.grant_valid_reg == 1#1)) &&
      (s.m0.reg.s_axil_aready_reg == 1#1)) && (s.m0.arb.grant_valid_reg == 1#1))) = 1#1
      then (1 : Nat) else 0) =
      (if s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 0#1 ∧
          s.m0.arb.grant_valid_reg = 1#1 ∧ s.m0.reg.s_axil_aready_reg = 1#1
       then 1 else 0) := by
    rcases bv1_cases s.sAddr.m_axil_avalid_reg with h1 | h1 <;>
      rcases bv1_cases s.sAddr.m_select_reg with h2 | h2 <;>
      rcases bv1_cases s.m0.arb.grant_valid_reg with h3 | h3 <;>
      rcases bv1_cases s.m0.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
  have hR : (if BitVec.ofBool ((inp.m0.r.valid == 1#1) &&
      (BitVec.ofBool ((s.sFifo.fifo_rd_valid_reg == 1#1) &&
        (s.sReg.m_axil_rready_reg == 1#1) &&
        !(s.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
      (if inp.m0.r.valid = 1#1 ∧ s.sFifo.fifo_rd_valid_reg = 1#1 ∧
          s.sReg.m_axil_rready_reg = 1#1 ∧ s.sFifo.fifo_rd_select_reg = 0#1
       then 1 else 0) := by
    rcases bv1_cases inp.m0.r.valid with h1 | h1 <;>
      rcases bv1_cases s.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
      rcases bv1_cases s.sReg.m_axil_rready_reg with h3 | h3 <;>
      rcases bv1_cases s.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
  rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC

private theorem rdM1Fifo_step_noEco (s : CrossbarRdState) (inp : CrossbarRdIn)
    (hRst : inp.rst = 0#1) (hLt : mFifoCount s.m1.fifo < 32)
    (hNoUnsol : s.m1.fifo.fifo_wr_ptr_reg = s.m1.fifo.fifo_rd_ptr_reg → inp.m1.r.valid = 0#1) :
    mFifoCount (crossbarRdStepSpec s inp).1.m1.fifo +
      (if inp.m1.r.valid = 1#1 ∧ s.sFifo.fifo_rd_valid_reg = 1#1 ∧
          s.sReg.m_axil_rready_reg = 1#1 ∧ s.sFifo.fifo_rd_select_reg = 1#1
       then 1 else 0) =
    mFifoCount s.m1.fifo +
      (if s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 1#1 ∧
          s.m1.arb.grant_valid_reg = 1#1 ∧ s.m1.reg.s_axil_aready_reg = 1#1
       then 1 else 0) := by
  dsimp only [crossbarRdStepSpec, crossbarRdMasterSpec]; rw [hRst]
  have hC := masterFifo_count_step_lt32 s.m1.fifo
    (BitVec.ofBool (((((s.sAddr.m_axil_avalid_reg == 1#1 &&
      (s.sAddr.m_select_reg == 1#1)) && (s.m1.arb.grant_valid_reg == 1#1)) &&
      (s.m1.reg.s_axil_aready_reg == 1#1)) && (s.m1.arb.grant_valid_reg == 1#1))))
    (BitVec.ofBool ((inp.m1.r.valid == 1#1) &&
      (BitVec.ofBool ((s.sFifo.fifo_rd_valid_reg == 1#1) &&
        (s.sReg.m_axil_rready_reg == 1#1) &&
        (s.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
    hLt (fun hr heq => by have := hNoUnsol heq.symm; simp [this] at hr)
  have hW : (if BitVec.ofBool (((((s.sAddr.m_axil_avalid_reg == 1#1 &&
      (s.sAddr.m_select_reg == 1#1)) && (s.m1.arb.grant_valid_reg == 1#1)) &&
      (s.m1.reg.s_axil_aready_reg == 1#1)) && (s.m1.arb.grant_valid_reg == 1#1))) = 1#1
      then (1 : Nat) else 0) =
      (if s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 1#1 ∧
          s.m1.arb.grant_valid_reg = 1#1 ∧ s.m1.reg.s_axil_aready_reg = 1#1
       then 1 else 0) := by
    rcases bv1_cases s.sAddr.m_axil_avalid_reg with h1 | h1 <;>
      rcases bv1_cases s.sAddr.m_select_reg with h2 | h2 <;>
      rcases bv1_cases s.m1.arb.grant_valid_reg with h3 | h3 <;>
      rcases bv1_cases s.m1.reg.s_axil_aready_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
  have hR : (if BitVec.ofBool ((inp.m1.r.valid == 1#1) &&
      (BitVec.ofBool ((s.sFifo.fifo_rd_valid_reg == 1#1) &&
        (s.sReg.m_axil_rready_reg == 1#1) &&
        (s.sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
      (if inp.m1.r.valid = 1#1 ∧ s.sFifo.fifo_rd_valid_reg = 1#1 ∧
          s.sReg.m_axil_rready_reg = 1#1 ∧ s.sFifo.fifo_rd_select_reg = 1#1
       then 1 else 0) := by
    rcases bv1_cases inp.m1.r.valid with h1 | h1 <;>
      rcases bv1_cases s.sFifo.fifo_rd_valid_reg with h2 | h2 <;>
      rcases bv1_cases s.sReg.m_axil_rready_reg with h3 | h3 <;>
      rcases bv1_cases s.sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
  rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC

/-- **Single-Outstanding Immunity to Silicon Erratum R95 P0-10 Under `noEco13RdBackpressure`
(`<= std3`):** replaces `∀ k, s.rready = 1#1` in `qCrossbarRd_single_outstanding_immune` with the
realizable `noEco13RdBackpressure` predicate, automatically discharging `rdDecerrMasterQuiet`. -/
theorem qCrossbarRd_single_outstanding_immune_noEco13 (inputs : Nat → CrossbarRdIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hNoEco : noEco13RdBackpressure inputs)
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
      have hStepAll := qCrossbarRd_step_eq (st m) (inputs m)
      have hStNext : st (m + 1) = (crossbarRdStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst hStepAll
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hOutM : (CrossbarRdOut.ofQ
          (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) m)).s.r.valid =
          (st m).sReg.s_axil_rvalid_reg := by
        have hOutS := congrArg Prod.snd hStepAll
        dsimp only at hOutS
        simp only [qseq_outAt_eq]; rw [← hToQ, hOutS]; rfl
      have hRstM := hNoRst m
      have hRROfV : (st m).sReg.s_axil_rvalid_reg = 1#1 → (inputs m).s.rready = 1#1 := fun hv =>
        hNoEco m (by rw [hOutM]; exact hv)
      have hDQ : rdDecerrMasterQuiet (st m) (inputs m) := by
        intro hv hd
        have hDecGe : decCnt (st m) ≥ 1 := by dsimp only [decCnt, sFifoDec1]; simp [hv, hd]; omega
        have hm0z : mFifoCount (st m).m0.fifo = 0 := by omega
        have hm1z : mFifoCount (st m).m1.fifo = 0 := by omega
        exact ⟨hNoUnsol0 m (bv6_eq_of_sub_toNat_zero hm0z),
               hNoUnsol1 m (bv6_eq_of_sub_toNat_zero hm1z)⟩
      have hSkew := addrRdSkew_step_noEco (st m).sAddr (inputs m).s.ar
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
            (if (st m).sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) =
            sRegRdCount (st m).sReg +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.r.valid == 1#1 else (inputs m).m0.r.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_rready_reg = 1#1 then 1 else 0) := by
        have hB := sRegRdCount_step_noEco (st m).sReg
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
          (inputs m).s.rready hSkid hRROfV
        have hPopEq :
            (if (st m).sReg.s_axil_rvalid_reg = 1#1 ∧ (inputs m).s.rready = 1#1 then (1 : Nat)
             else 0) = (if (st m).sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) := by
          rcases bv1_cases (st m).sReg.s_axil_rvalid_reg with h | h
          · simp [h]
          · simp [h, hRROfV h]
        rw [hStNext]; dsimp only [crossbarRdStepSpec]; rw [hRstM]
        rw [← hPopEq]; exact hB
      have hM0Step := hStNext ▸ rdM0Fifo_step_noEco (st m) (inputs m) hRstM (by omega)
        (fun heq => hNoUnsol0 m heq)
      have hM1Step := hStNext ▸ rdM1Fifo_step_noEco (st m) (inputs m) hRstM (by omega)
        (fun heq => hNoUnsol1 m heq)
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
              (if (st m).sReg.s_axil_rvalid_reg = 1#1 then 1 else 0) = 1 := by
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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13
