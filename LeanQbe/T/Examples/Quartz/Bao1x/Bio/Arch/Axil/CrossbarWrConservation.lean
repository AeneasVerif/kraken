/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO Write & Combined Crossbar `P1-5` Conservation & Erratum Immunity
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation`)

Completes Hourly Audit R95 `P1-5` for the write channel (`qCrossbarWr`, `356` FF) and top-level
composite crossbar (`qCrossbar`, `619` FF), proving master-FIFO-to-`sFifo` occupancy agreement,
`W`-channel beat conservation across slave + both master `W` skid slices, and single-outstanding
immunity to both fabricated silicon errata R95 `P0-10` and `P0-11`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarAddr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRdConservation
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 4. Write-Channel `P1-5` Master-FIFO + `W`-Channel Conservation & Erratum Immunity -/

/-- Exact 3-way disjoint partition of accepted slave `W` beats under `wrWReadySafe` (discharging
Silicon Erratum R95 P0-11): every accepted `s.w` beat either drops on `w_drop_reg = 1` or
enqueues into `m0.reg.w` or `m1.reg.w`, and `out.s.wready = 1 → w_select_valid = 1 ∨ w_drop = 1`.
-/
private theorem wrWChannel_partition_step (st : CrossbarWrState) (inp : CrossbarWrIn)
    (hDropImp : st.sWCtl.w_drop_reg = 1#1 → st.sWCtl.w_select_valid_reg = 1#1)
    (hSel0 : st.m0.wCtl.w_select_reg = 0#1) (hSel1 : st.m1.wCtl.w_select_reg = 0#1)
    (hWSafe : wrWReadySafe st) :
    let out := (crossbarWrStepSpec st inp).2
    let sWHs := (inp.s.w.valid == 1#1) && (out.s.wready == 1#1)
    let sWDrop := (inp.s.w.valid == 1#1) && (st.sWCtl.w_drop_reg == 1#1)
    let m0WEnq :=
      (inp.s.w.valid == 1#1) && (st.sWCtl.w_select_valid_reg == 1#1) &&
      (st.sWCtl.w_drop_reg == 0#1) && (st.sWCtl.w_select_reg == 0#1) &&
      (st.m0.wCtl.w_select_valid_reg == 1#1) && (st.m0.reg.w.s_axil_wready_reg == 1#1)
    let m1WEnq :=
      (inp.s.w.valid == 1#1) && (st.sWCtl.w_select_valid_reg == 1#1) &&
      (st.sWCtl.w_drop_reg == 0#1) && (st.sWCtl.w_select_reg == 1#1) &&
      (st.m1.wCtl.w_select_valid_reg == 1#1) && (st.m1.reg.w.s_axil_wready_reg == 1#1)
    (out.s.wready = 1#1 → st.sWCtl.w_select_valid_reg = 1#1 ∨ st.sWCtl.w_drop_reg = 1#1) ∧
    ((if sWHs = true then (1 : Nat) else 0) =
      (if sWDrop = true then 1 else 0) + (if m0WEnq = true then 1 else 0) +
      (if m1WEnq = true then 1 else 0)) := by
  dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wrWReadySafe] at hWSafe ⊢
  rw [hSel0, hSel1]
  rcases bv1_cases st.sWCtl.w_select_valid_reg with hSv0 | hSv1
  · obtain ⟨h0, h1⟩ := hWSafe hSv0
    have hDr0 : st.sWCtl.w_drop_reg = 0#1 := by
      rcases bv1_cases st.sWCtl.w_drop_reg with h | h
      · exact h
      · have h1' := hDropImp h; rw [hSv0] at h1'; exact absurd h1' (by decide)
    rcases bv1_cases st.sWCtl.w_select_reg with hs | hs <;>
      simp [hSv0, h0, h1, hDr0, hs]
  · refine ⟨fun _ => Or.inl hSv1, ?_⟩
    rcases bv1_cases inp.s.w.valid with hwv | hwv <;>
      rcases bv1_cases st.sWCtl.w_drop_reg with hdr | hdr <;>
      rcases bv1_cases st.sWCtl.w_select_reg with hsel | hsel <;>
      rcases bv1_cases st.m0.wCtl.w_select_valid_reg with h0v | h0v <;>
      rcases bv1_cases st.m0.reg.w.s_axil_wready_reg with h0r | h0r <;>
      rcases bv1_cases st.m1.wCtl.w_select_valid_reg with h1v | h1v <;>
      rcases bv1_cases st.m1.reg.w.s_axil_wready_reg with h1r | h1r <;>
      simp [hSv1, hwv, hdr, hsel, h0v, h0r, h1v, h1r]

private theorem wrW01Skid_step (st : CrossbarWrState) (inp : CrossbarWrIn)
    (hRst : inp.rst = 0#1)
    (hSk0 : skidSliceInv st.m0.reg.w.s_axil_wready_reg st.m0.reg.w.m_axil_wvalid_reg
      st.m0.reg.w.temp_m_axil_wvalid_reg)
    (hSk1 : skidSliceInv st.m1.reg.w.s_axil_wready_reg st.m1.reg.w.m_axil_wvalid_reg
      st.m1.reg.w.temp_m_axil_wvalid_reg) :
    let res := crossbarWrStepSpec st inp
    skidSliceInv res.1.m0.reg.w.s_axil_wready_reg res.1.m0.reg.w.m_axil_wvalid_reg
      res.1.m0.reg.w.temp_m_axil_wvalid_reg ∧
    skidSliceInv res.1.m1.reg.w.s_axil_wready_reg res.1.m1.reg.w.m_axil_wvalid_reg
      res.1.m1.reg.w.temp_m_axil_wvalid_reg ∧
    wSkidCount res.1.m0.reg.w +
      (if (res.2.m0.w.valid == 1#1 && inp.m0.wready == 1#1) = true then 1 else 0) =
      wSkidCount st.m0.reg.w +
      (if (inp.s.w.valid == 1#1 && st.sWCtl.w_select_valid_reg == 1#1 &&
           st.sWCtl.w_drop_reg == 0#1 && st.sWCtl.w_select_reg == 0#1 &&
           st.m0.wCtl.w_select_valid_reg == 1#1 &&
           st.m0.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) ∧
    wSkidCount res.1.m1.reg.w +
      (if (res.2.m1.w.valid == 1#1 && inp.m1.wready == 1#1) = true then 1 else 0) =
      wSkidCount st.m1.reg.w +
      (if (inp.s.w.valid == 1#1 && st.sWCtl.w_select_valid_reg == 1#1 &&
           st.sWCtl.w_drop_reg == 0#1 && st.sWCtl.w_select_reg == 1#1 &&
           st.m1.wCtl.w_select_valid_reg == 1#1 &&
           st.m1.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
  let wFwdB := (inp.s.w.valid == 1#1) && (st.sWCtl.w_select_valid_reg == 1#1) &&
    (st.sWCtl.w_drop_reg == 0#1)
  have hW0 := wSkidCount_step st.m0.reg.w
    { data := inp.s.w.data, strb := inp.s.w.strb
    , valid := BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 0#1)) == 1#1) &&
        (st.m0.wCtl.w_select_valid_reg == 1#1)) }
    inp.m0.wready hSk0
  have hW1 := wSkidCount_step st.m1.reg.w
    { data := inp.s.w.data, strb := inp.s.w.strb
    , valid := BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 1#1)) == 1#1) &&
        (st.m1.wCtl.w_select_valid_reg == 1#1)) }
    inp.m1.wready hSk1
  dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRst]
  refine ⟨hW0.1, hW1.1, ?_, ?_⟩
  · have hOut0 : (if ((wSkidSliceSpec 0#1
        { data := inp.s.w.data, strb := inp.s.w.strb
        , valid := BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 0#1)) == 1#1)
            && (st.m0.wCtl.w_select_valid_reg == 1#1)) }
        inp.m0.wready st.m0.reg.w).2.2.valid == 1#1 &&
        inp.m0.wready == 1#1) = true then (1 : Nat) else 0) =
        (if st.m0.reg.w.m_axil_wvalid_reg = 1#1 ∧ inp.m0.wready = 1#1 then 1 else 0) := by
      dsimp only [wSkidSliceSpec]
      rcases bv1_cases st.m0.reg.w.m_axil_wvalid_reg with h1 | h1 <;>
        rcases bv1_cases inp.m0.wready with h2 | h2 <;> simp [h1, h2]
    have hIn0 : (if BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 0#1)) ==
          1#1) && (st.m0.wCtl.w_select_valid_reg == 1#1)) = 1#1 ∧
          st.m0.reg.w.s_axil_wready_reg = 1#1 then (1 : Nat) else 0) =
        (if (inp.s.w.valid == 1#1 && st.sWCtl.w_select_valid_reg == 1#1 &&
             st.sWCtl.w_drop_reg == 0#1 && st.sWCtl.w_select_reg == 0#1 &&
             st.m0.wCtl.w_select_valid_reg == 1#1 &&
             st.m0.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
      dsimp only [wFwdB]
      rcases bv1_cases inp.s.w.valid with h1 | h1 <;>
        rcases bv1_cases st.sWCtl.w_select_valid_reg with h2 | h2 <;>
        rcases bv1_cases st.sWCtl.w_drop_reg with h3 | h3 <;>
        rcases bv1_cases st.sWCtl.w_select_reg with h4 | h4 <;>
        rcases bv1_cases st.m0.wCtl.w_select_valid_reg with h5 | h5 <;>
        rcases bv1_cases st.m0.reg.w.s_axil_wready_reg with h6 | h6 <;>
        simp [h1, h2, h3, h4, h5, h6]
    have hW0' := hW0.2; dsimp only at hW0'; rw [hOut0, ← hIn0]; exact hW0'
  · have hOut1 : (if ((wSkidSliceSpec 0#1
        { data := inp.s.w.data, strb := inp.s.w.strb
        , valid := BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 1#1)) == 1#1)
            && (st.m1.wCtl.w_select_valid_reg == 1#1)) }
        inp.m1.wready st.m1.reg.w).2.2.valid == 1#1 &&
        inp.m1.wready == 1#1) = true then (1 : Nat) else 0) =
        (if st.m1.reg.w.m_axil_wvalid_reg = 1#1 ∧ inp.m1.wready = 1#1 then 1 else 0) := by
      dsimp only [wSkidSliceSpec]
      rcases bv1_cases st.m1.reg.w.m_axil_wvalid_reg with h1 | h1 <;>
        rcases bv1_cases inp.m1.wready with h2 | h2 <;> simp [h1, h2]
    have hIn1 : (if BitVec.ofBool ((BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 1#1)) ==
          1#1) && (st.m1.wCtl.w_select_valid_reg == 1#1)) = 1#1 ∧
          st.m1.reg.w.s_axil_wready_reg = 1#1 then (1 : Nat) else 0) =
        (if (inp.s.w.valid == 1#1 && st.sWCtl.w_select_valid_reg == 1#1 &&
             st.sWCtl.w_drop_reg == 0#1 && st.sWCtl.w_select_reg == 1#1 &&
             st.m1.wCtl.w_select_valid_reg == 1#1 &&
             st.m1.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
      dsimp only [wFwdB]
      rcases bv1_cases inp.s.w.valid with h1 | h1 <;>
        rcases bv1_cases st.sWCtl.w_select_valid_reg with h2 | h2 <;>
        rcases bv1_cases st.sWCtl.w_drop_reg with h3 | h3 <;>
        rcases bv1_cases st.sWCtl.w_select_reg with h4 | h4 <;>
        rcases bv1_cases st.m1.wCtl.w_select_valid_reg with h5 | h5 <;>
        rcases bv1_cases st.m1.reg.w.s_axil_wready_reg with h6 | h6 <;>
        simp [h1, h2, h3, h4, h5, h6]
    have hW1' := hW1.2; dsimp only at hW1'; rw [hOut1, ← hIn1]; exact hW1'

private theorem wrSFifoPop_split (st : CrossbarWrState) (inp : CrossbarWrIn)
    (hDQ : wrDecerrMasterQuiet st inp) :
    (if BitVec.ofBool (((if (st.sFifo.fifo_rd_decerr_reg == 1#1) = true then true
      else if (st.sFifo.fifo_rd_select_reg == 1#1) = true
           then inp.m1.b.valid == 1#1 else inp.m0.b.valid == 1#1) &&
      (st.sFifo.fifo_rd_valid_reg == 1#1)) &&
      (st.sReg.m_axil_bready_reg == 1#1) &&
      (st.sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
      st.sFifo.fifo_rd_valid_reg = 1#1 then (1 : Nat) else 0) =
    (if (inp.m0.b.valid == 1#1 &&
         (crossbarWrStepSpec st inp).2.m0.bready == 1#1) = true then 1 else 0) +
    (if (inp.m1.b.valid == 1#1 &&
         (crossbarWrStepSpec st inp).2.m1.bready == 1#1) = true then 1 else 0) +
    (if (st.sFifo.fifo_rd_valid_reg == 1#1 && st.sFifo.fifo_rd_decerr_reg == 1#1 &&
         st.sReg.m_axil_bready_reg == 1#1) = true then 1 else 0) := by
  dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, wrDecerrMasterQuiet] at hDQ ⊢
  rcases bv1_cases st.sFifo.fifo_rd_valid_reg with hv | hv
  · simp [hv]
  · rcases bv1_cases st.sFifo.fifo_rd_decerr_reg with hd | hd
    · rcases bv1_cases st.sFifo.fifo_rd_select_reg with hs | hs <;>
        rcases bv1_cases st.sReg.m_axil_bready_reg with hr | hr <;>
        rcases bv1_cases inp.m0.b.valid with h0 | h0 <;>
        rcases bv1_cases inp.m1.b.valid with h1 | h1 <;>
        simp [hv, hd, hs, hr, h0, h1]
    · obtain ⟨h0, h1⟩ := hDQ hv hd
      rcases bv1_cases st.sFifo.fifo_rd_select_reg with hs | hs <;>
        rcases bv1_cases st.sReg.m_axil_bready_reg with hr | hr <;>
        simp [hv, hd, hs, hr, h0, h1]

private theorem wrAwEnq_sum_eq (st : CrossbarWrState) (inp : CrossbarWrIn)
    (h0E : st.m0.arb.grant_encoded_reg = 0#1) (h1E : st.m1.arb.grant_encoded_reg = 0#1) :
    let wFwdB := (inp.s.w.valid == 1#1) && (st.sWCtl.w_select_valid_reg == 1#1) &&
      (st.sWCtl.w_drop_reg == 0#1)
    (if st.sAddr.m_axil_avalid_reg = 1#1 ∧
        (if (st.sAddr.m_select_reg == 1#1) = true then
          (crossbarWrMasterSpec 0#1 inp.s.aw inp.s.w
            (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) && (st.sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 1#1)))
            (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
              (st.sReg.m_axil_bready_reg == 1#1) && (st.sFifo.fifo_rd_select_reg == 1#1)))
            inp.m1 st.m1).2.1.1
         else
          (crossbarWrMasterSpec 0#1 inp.s.aw inp.s.w
            (BitVec.ofBool ((st.sAddr.m_axil_avalid_reg == 1#1) && !(st.sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && (st.sWCtl.w_select_reg == 0#1)))
            (BitVec.ofBool ((st.sFifo.fifo_rd_valid_reg == 1#1) &&
              (st.sReg.m_axil_bready_reg == 1#1) && !(st.sFifo.fifo_rd_select_reg == 1#1)))
            inp.m0 st.m0).2.1.1) = 1#1 then (1 : Nat) else 0) =
    (if (st.sAddr.m_axil_avalid_reg == 1#1 && !(st.sAddr.m_select_reg == 1#1) &&
         st.m0.arb.grant_valid_reg == 1#1 && st.m0.reg.aw.s_axil_aready_reg == 1#1) = true
     then 1 else 0) +
    (if (st.sAddr.m_axil_avalid_reg == 1#1 && (st.sAddr.m_select_reg == 1#1) &&
         st.m1.arb.grant_valid_reg == 1#1 && st.m1.reg.aw.s_axil_aready_reg == 1#1) = true
     then 1 else 0) := by
  dsimp only [crossbarWrMasterSpec]; simp only [h0E, h1E]
  rcases bv1_cases st.sAddr.m_axil_avalid_reg with h1 | h1 <;>
    rcases bv1_cases st.sAddr.m_select_reg with h2 | h2 <;>
    rcases bv1_cases st.m0.arb.grant_valid_reg with h3 | h3 <;>
    rcases bv1_cases st.m0.reg.aw.s_axil_aready_reg with h4 | h4 <;>
    rcases bv1_cases st.m1.arb.grant_valid_reg with h5 | h5 <;>
    rcases bv1_cases st.m1.reg.aw.s_axil_aready_reg with h6 | h6 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- **All-Trace Write Master-FIFO + `W`-Channel Conservation & Errata P0-10/P0-11 Discharge
(`<= std3`)**:
Under `rst = 0`, `wrDecerrMasterQuiet` (discharging R95 P0-10), `wrWReadySafe` (discharging
R95 P0-11), and well-behaved masters (no unsolicited `b.valid = 1` when idle), at EVERY `t`:
1. Neither `m0.fifo` nor `m1.fifo` ever overflows (`mFifoCount ≤ 17 < 32`).
2. On any `DECERR` head, neither master's `fifo_rd_ptr_reg` advances (zero spurious pops).
3. `out.s.wready = 1 → sWCtl.w_select_valid_reg = 1 ∨ sWCtl.w_drop_reg = 1` (no spurious `W`
   handshake).
4. Exact per-master `AW`-to-`B` FIFO conservation AND exact master-FIFO-to-`sFifo` occupancy
   agreement.
5. Exact `W`-channel beat conservation across slave `s.w`, unmapped `sWDrop`, and BOTH master
   `W` skid slices (`m0.reg.w` + `m1.reg.w`). -/
theorem qCrossbarWr_master_fifo_and_w_conservation_trace (inputs : Nat → CrossbarWrIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hDecerrQuiet : ∀ k,
      wrDecerrMasterQuiet
        (CrossbarWrState.ofQ
          (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k))
        (inputs k))
    (hWSafe : ∀ k,
      wrWReadySafe
        (CrossbarWrState.ofQ
          (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)))
    (hNoUnsol0 : ∀ k,
      let st := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.b.valid = 0#1)
    (hNoUnsol1 : ∀ k,
      let st := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.b.valid = 0#1)
    (t : Nat) :
    let st (k : Nat) := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let m0AwEnq (k : Nat) : Bool :=
      (st k).sAddr.m_axil_avalid_reg == 1#1 && !((st k).sAddr.m_select_reg == 1#1) &&
      (st k).m0.arb.grant_valid_reg == 1#1 && (st k).m0.reg.aw.s_axil_aready_reg == 1#1
    let m1AwEnq (k : Nat) : Bool :=
      (st k).sAddr.m_axil_avalid_reg == 1#1 && ((st k).sAddr.m_select_reg == 1#1) &&
      (st k).m1.arb.grant_valid_reg == 1#1 && (st k).m1.reg.aw.s_axil_aready_reg == 1#1
    let m0BPop (k : Nat) : Bool := (inputs k).m0.b.valid == 1#1 && (out k).m0.bready == 1#1
    let m1BPop (k : Nat) : Bool := (inputs k).m1.b.valid == 1#1 && (out k).m1.bready == 1#1
    let sFifoWrDec (k : Nat) : Bool :=
      (st k).sAddr.m_rc_valid_reg == 1#1 && (st k).sFifo.fifo_half_full_reg == 0#1 &&
      (st k).sAddr.m_decerr_reg == 1#1
    let sFifoRdDec (k : Nat) : Bool :=
      (st k).sFifo.fifo_rd_valid_reg == 1#1 && (st k).sFifo.fifo_rd_decerr_reg == 1#1 &&
      (st k).sReg.m_axil_bready_reg == 1#1
    let sWHs (k : Nat) : Bool := (inputs k).s.w.valid == 1#1 && (out k).s.wready == 1#1
    let sWDrop (k : Nat) : Bool := (inputs k).s.w.valid == 1#1 && (st k).sWCtl.w_drop_reg == 1#1
    let m0WOutHs (k : Nat) : Bool := (out k).m0.w.valid == 1#1 && (inputs k).m0.wready == 1#1
    let m1WOutHs (k : Nat) : Bool := (out k).m1.w.valid == 1#1 && (inputs k).m1.wready == 1#1
    mFifoCount (st t).m0.fifo ≤ 17 ∧
    mFifoCount (st t).m1.fifo ≤ 17 ∧
    ((st t).sFifo.fifo_rd_valid_reg = 1#1 → (st t).sFifo.fifo_rd_decerr_reg = 1#1 →
      (st (t + 1)).m0.fifo.fifo_rd_ptr_reg = (st t).m0.fifo.fifo_rd_ptr_reg ∧
      (st (t + 1)).m1.fifo.fifo_rd_ptr_reg = (st t).m1.fifo.fifo_rd_ptr_reg) ∧
    ((out t).s.wready = 1#1 →
      (st t).sWCtl.w_select_valid_reg = 1#1 ∨ (st t).sWCtl.w_drop_reg = 1#1) ∧
    countHandshakes m0AwEnq t = mFifoCount (st t).m0.fifo + countHandshakes m0BPop t ∧
    countHandshakes m1AwEnq t = mFifoCount (st t).m1.fifo + countHandshakes m1BPop t ∧
    mFifoCount (st t).m0.fifo + mFifoCount (st t).m1.fifo +
      addrWrFifoAhead (st t).sAddr + countHandshakes sFifoWrDec t =
      sFifoCount (st t).sFifo + addrWrMasterAhead (st t).sAddr +
      countHandshakes sFifoRdDec t ∧
    countHandshakes sWHs t =
      countHandshakes sWDrop t + wSkidCount (st t).m0.reg.w + countHandshakes m0WOutHs t +
      wSkidCount (st t).m1.reg.w + countHandshakes m1WOutHs t := by
  let st (k : Nat) := CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
  let out (k : Nat) := CrossbarWrOut.ofQ
    (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
  let m0AwEnq (k : Nat) : Bool :=
    (st k).sAddr.m_axil_avalid_reg == 1#1 && !((st k).sAddr.m_select_reg == 1#1) &&
    (st k).m0.arb.grant_valid_reg == 1#1 && (st k).m0.reg.aw.s_axil_aready_reg == 1#1
  let m1AwEnq (k : Nat) : Bool :=
    (st k).sAddr.m_axil_avalid_reg == 1#1 && ((st k).sAddr.m_select_reg == 1#1) &&
    (st k).m1.arb.grant_valid_reg == 1#1 && (st k).m1.reg.aw.s_axil_aready_reg == 1#1
  let m0BPop (k : Nat) : Bool := (inputs k).m0.b.valid == 1#1 && (out k).m0.bready == 1#1
  let m1BPop (k : Nat) : Bool := (inputs k).m1.b.valid == 1#1 && (out k).m1.bready == 1#1
  let sFifoWrDec (k : Nat) : Bool :=
    (st k).sAddr.m_rc_valid_reg == 1#1 && (st k).sFifo.fifo_half_full_reg == 0#1 &&
    (st k).sAddr.m_decerr_reg == 1#1
  let sFifoRdDec (k : Nat) : Bool :=
    (st k).sFifo.fifo_rd_valid_reg == 1#1 && (st k).sFifo.fifo_rd_decerr_reg == 1#1 &&
    (st k).sReg.m_axil_bready_reg == 1#1
  let sWHs (k : Nat) : Bool := (inputs k).s.w.valid == 1#1 && (out k).s.wready == 1#1
  let sWDrop (k : Nat) : Bool := (inputs k).s.w.valid == 1#1 && (st k).sWCtl.w_drop_reg == 1#1
  let m0WOutHs (k : Nat) : Bool := (out k).m0.w.valid == 1#1 && (inputs k).m0.wready == 1#1
  let m1WOutHs (k : Nat) : Bool := (out k).m1.w.valid == 1#1 && (inputs k).m1.wready == 1#1
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_wc_valid_reg = 0#1 ∧
        (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.m_axil_avalid_reg = 1#1 → (st k).sAddr.m_decerr_reg = 0#1) ∧
      ((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat ≤ 17 ∧
      (((st k).sFifo.fifo_wr_ptr_reg - (st k).sFifo.fifo_rd_ptr_reg).toNat = 17 →
        (st k).sFifo.fifo_half_full_reg = 1#1) ∧
      ((st k).sWCtl.w_drop_reg = 1#1 → (st k).sWCtl.w_select_valid_reg = 1#1) ∧
      ((st k).m0.wCtl.w_select_reg = 0#1 ∧ (st k).m1.wCtl.w_select_reg = 0#1) ∧
      skidSliceInv (st k).m0.reg.w.s_axil_wready_reg (st k).m0.reg.w.m_axil_wvalid_reg
        (st k).m0.reg.w.temp_m_axil_wvalid_reg ∧
      skidSliceInv (st k).m1.reg.w.s_axil_wready_reg (st k).m1.reg.w.m_axil_wvalid_reg
        (st k).m1.reg.w.temp_m_axil_wvalid_reg ∧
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
      countHandshakes m0AwEnq k = mFifoCount (st k).m0.fifo + countHandshakes m0BPop k ∧
      countHandshakes m1AwEnq k = mFifoCount (st k).m1.fifo + countHandshakes m1BPop k ∧
      mFifoCount (st k).m0.fifo + mFifoCount (st k).m1.fifo +
        addrWrFifoAhead (st k).sAddr + countHandshakes sFifoWrDec k =
        sFifoCount (st k).sFifo + addrWrMasterAhead (st k).sAddr +
        countHandshakes sFifoRdDec k ∧
      countHandshakes sWHs k =
        countHandshakes sWDrop k + wSkidCount (st k).m0.reg.w + countHandshakes m0WOutHs k +
        wSkidCount (st k).m1.reg.w + countHandshakes m1WOutHs k := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarWrState.ofQ_toQ, crossbarWrResetState,
        crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
        masterFifoResetState, skidSliceInv, mFifoCount, sFifoCount, wSkidCount,
        addrWrFifoAhead, addrWrMasterAhead, countHandshakes]
      refine ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun h => absurd h (by decide),
        by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
        ⟨trivial, trivial⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
        ⟨trivial, trivial, by decide, fun h => absurd h (by decide)⟩,
        ⟨trivial, trivial, by decide, fun h => absurd h (by decide)⟩,
        by decide, by decide, by decide, by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hMut, hSBnd, hSHf, hDropImp, ⟨hWS0, hWS1⟩, hSk0, hSk1,
        ⟨h0G, h0E, h0B, h0H⟩, ⟨h1G, h1E, h1B, h1H⟩, h0Bal, h1Bal, hOcc, hWBal⟩
      have hToQ : (st m).toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarWrState.toQ_ofQ]
      have hStepAll := qCrossbarWr_step_eq (st m) (inputs m)
      have hStNext : st (m + 1) = (crossbarWrStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst hStepAll
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hOutCur : out m = (crossbarWrStepSpec (st m) (inputs m)).2 := by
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
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.b.valid == 1#1
          else (inputs m).m0.b.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo hSBnd hSHf hWrGate
      have hSFifoBal := slaveRespFifo_count_step
        (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
          ((st m).sFifo.fifo_half_full_reg == 0#1)))
        (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
        (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
          else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true then (inputs m).m1.b.valid == 1#1
          else (inputs m).m0.b.valid == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
          ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
        (st m).sFifo (by omega)
      -- Extra arbiter gate (!wsValNext) for master 0 and master 1
      let wFwdB := ((inputs m).s.w.valid == 1#1) && ((st m).sWCtl.w_select_valid_reg == 1#1) &&
        ((st m).sWCtl.w_drop_reg == 0#1)
      let eg0 := !(if (((st m).m0.arb.grant_valid_reg == 1#1) &&
          ((st m).m0.wCtl.w_select_valid_reg == 0#1) &&
          ((st m).m0.wCtl.w_select_new_reg == 1#1)) then true
        else ((st m).m0.wCtl.w_select_valid_reg == 1#1) &&
          !(((wFwdB && ((st m).sWCtl.w_select_reg == 0#1)) &&
             ((st m).m0.wCtl.w_select_valid_reg == 1#1)) &&
            ((st m).m0.reg.w.s_axil_wready_reg == 1#1)))
      let eg1 := !(if (((st m).m1.arb.grant_valid_reg == 1#1) &&
          ((st m).m1.wCtl.w_select_valid_reg == 0#1) &&
          ((st m).m1.wCtl.w_select_new_reg == 1#1)) then true
        else ((st m).m1.wCtl.w_select_valid_reg == 1#1) &&
          !(((wFwdB && ((st m).sWCtl.w_select_reg == 1#1)) &&
             ((st m).m1.wCtl.w_select_valid_reg == 1#1)) &&
            ((st m).m1.reg.w.s_axil_wready_reg == 1#1)))
      have hM0 := masterFifoArb_step (st m).m0.fifo (st m).m0.arb
        ((st m).sAddr.m_axil_avalid_reg == 1#1 && !((st m).sAddr.m_select_reg == 1#1))
        ((st m).m0.reg.aw.s_axil_aready_reg == 1#1) eg0
        (BitVec.ofBool (((inputs m).m0.b.valid == 1#1) &&
          (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
            ((st m).sReg.m_axil_bready_reg == 1#1) &&
            !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
        h0G h0E h0B h0H (fun hr heq => by have := hNoUnsol0 m heq.symm; simp [this] at hr)
      have hM1 := masterFifoArb_step (st m).m1.fifo (st m).m1.arb
        ((st m).sAddr.m_axil_avalid_reg == 1#1 && ((st m).sAddr.m_select_reg == 1#1))
        ((st m).m1.reg.aw.s_axil_aready_reg == 1#1) eg1
        (BitVec.ofBool (((inputs m).m1.b.valid == 1#1) &&
          (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
            ((st m).sReg.m_axil_bready_reg == 1#1) &&
            ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
        h1G h1E h1B h1H (fun hr heq => by have := hNoUnsol1 m heq.symm; simp [this] at hr)
      have hSkew := addrWrSkew_step (st m).sAddr (inputs m).s.aw
        (if ((st m).sAddr.m_select_reg == 1#1) = true then
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && ((st m).sWCtl.w_select_reg == 1#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m1 (st m).m1).2.1.1
         else
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && ((st m).sWCtl.w_select_reg == 0#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && !((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m0 (st m).m0).2.1.1)
        (BitVec.ofBool ((st m).sWCtl.w_select_valid_reg == 0#1))
        (BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1))
        hIdle hMut
      have hWPart := wrWChannel_partition_step (st m) (inputs m) hDropImp hWS0 hWS1 (hWSafe m)
      have hWSkids := wrW01Skid_step (st m) (inputs m) hRstM hSk0 hSk1
      have hM0Next : (st (m + 1)).m0.fifo = masterFifoSpec 0#1
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.aw.s_axil_aready_reg == 1#1) && ((st m).m0.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m0.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (st m).m0.fifo ∧
          (st (m + 1)).m0.arb = (arbiter1StepSpec (st m).m0.arb
            { rst := 0#1
            , request := BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1 &&
                !((st m).sAddr.m_select_reg == 1#1)) && !((st m).m0.arb.grant_reg == 1#1) &&
                ((st m).m0.fifo.fifo_half_full_reg == 0#1) && eg0)
            , acknowledge := BitVec.ofBool (((st m).m0.arb.grant_reg == 1#1) &&
                ((st m).sAddr.m_axil_avalid_reg == 1#1 && !((st m).sAddr.m_select_reg == 1#1)) &&
                ((st m).m0.reg.aw.s_axil_aready_reg == 1#1)) }).1 := by
        rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, eg0, wFwdB]
        rw [hRstM]; simp [bv1_ofBool_eq_one]
      have hM1Next : (st (m + 1)).m1.fifo = masterFifoSpec 0#1
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.aw.s_axil_aready_reg == 1#1) && ((st m).m1.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m1.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (st m).m1.fifo ∧
          (st (m + 1)).m1.arb = (arbiter1StepSpec (st m).m1.arb
            { rst := 0#1
            , request := BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1 &&
                ((st m).sAddr.m_select_reg == 1#1)) && !((st m).m1.arb.grant_reg == 1#1) &&
                ((st m).m1.fifo.fifo_half_full_reg == 0#1) && eg1)
            , acknowledge := BitVec.ofBool (((st m).m1.arb.grant_reg == 1#1) &&
                ((st m).sAddr.m_axil_avalid_reg == 1#1 && ((st m).sAddr.m_select_reg == 1#1)) &&
                ((st m).m1.reg.aw.s_axil_aready_reg == 1#1)) }).1 := by
        rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, eg1, wFwdB]
        rw [hRstM]; simp [bv1_ofBool_eq_one]
      have h0Step : mFifoCount (st (m + 1)).m0.fifo + (if m0BPop m = true then 1 else 0) =
          mFifoCount (st m).m0.fifo + (if m0AwEnq m = true then 1 else 0) := by
        have hW : (if m0AwEnq m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
              ((st m).m0.reg.aw.s_axil_aready_reg == 1#1) &&
              ((st m).m0.arb.grant_valid_reg == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m0AwEnq]
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m0.reg.aw.s_axil_aready_reg with h4 | h4 <;>
            simp [h1, h2, h3, h4]
        have hR : (if m0BPop m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((inputs m).m0.b.valid == 1#1) &&
              (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                ((st m).sReg.m_axil_bready_reg == 1#1) &&
                !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m0BPop]; simp only [hOutCur, crossbarWrStepSpec, crossbarWrMasterSpec]
          rcases bv1_cases (inputs m).m0.b.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_bready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hM0Next.1, hW, hR]; exact hM0.2.2.2.2
      have h1Step : mFifoCount (st (m + 1)).m1.fifo + (if m1BPop m = true then 1 else 0) =
          mFifoCount (st m).m1.fifo + (if m1AwEnq m = true then 1 else 0) := by
        have hW : (if m1AwEnq m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
              ((st m).m1.reg.aw.s_axil_aready_reg == 1#1) &&
              ((st m).m1.arb.grant_valid_reg == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m1AwEnq]
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m1.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m1.reg.aw.s_axil_aready_reg with h4 | h4 <;>
            simp [h1, h2, h3, h4]
        have hR : (if m1BPop m = true then (1 : Nat) else 0) =
            (if BitVec.ofBool (((inputs m).m1.b.valid == 1#1) &&
              (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
                ((st m).sReg.m_axil_bready_reg == 1#1) &&
                ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then 1 else 0) := by
          dsimp only [m1BPop]; simp only [hOutCur, crossbarWrStepSpec, crossbarWrMasterSpec]
          rcases bv1_cases (inputs m).m1.b.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_bready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hM1Next.1, hW, hR]; exact hM1.2.2.2.2
      have hSFStep : sFifoCount (st (m + 1)).sFifo +
          ((if m0BPop m = true then 1 else 0) + (if m1BPop m = true then 1 else 0) +
           (if sFifoRdDec m = true then 1 else 0)) =
          sFifoCount (st m).sFifo +
          (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
              BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
        have hPop :
            (if BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
              else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                   then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
              (st m).sFifo.fifo_rd_valid_reg = 1#1 then 1 else 0) =
            (if m0BPop m = true then 1 else 0) + (if m1BPop m = true then 1 else 0) +
            (if sFifoRdDec m = true then 1 else 0) := by
          dsimp only [m0BPop, m1BPop, sFifoRdDec]; simp only [hOutCur]
          exact wrSFifoPop_split (st m) (inputs m) (hDecerrQuiet m)
        have hFw : (if BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
            ((st m).sFifo.fifo_half_full_reg == 0#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h2 | h2 <;> simp [h1, h2]
        rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
        have hF := hSFifoBal; dsimp only [sFifoCount] at hF ⊢
        rw [hPop, hFw] at hF; exact hF
      have hSkStep :
          ((if m0AwEnq m = true then 1 else 0) + (if m1AwEnq m = true then 1 else 0)) +
          addrWrFifoAhead (st (m + 1)).sAddr + (if sFifoWrDec m = true then 1 else 0) +
          addrWrMasterAhead (st m).sAddr =
          (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
              BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 then 1 else 0) +
          addrWrMasterAhead (st (m + 1)).sAddr + addrWrFifoAhead (st m).sAddr := by
        have hEnq := wrAwEnq_sum_eq (st m) (inputs m) h0E h1E
        dsimp only [m0AwEnq, m1AwEnq] at ⊢
        have hWd : (if sFifoWrDec m = true then (1 : Nat) else 0) =
            (if (st m).sAddr.m_rc_valid_reg = 1#1 ∧
                BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1) = 1#1 ∧
                (st m).sAddr.m_decerr_reg = 1#1 then 1 else 0) := by
          dsimp only [sFifoWrDec]
          rcases bv1_cases (st m).sAddr.m_rc_valid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_half_full_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sAddr.m_decerr_reg with h3 | h3 <;> simp [h1, h2, h3]
        rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
        have hSk := hSkew.2.2; rw [hEnq, ← hWd] at hSk; exact hSk
      have hW0Bal : wSkidCount (st (m + 1)).m0.reg.w + (if m0WOutHs m = true then 1 else 0) =
          wSkidCount (st m).m0.reg.w +
          (if ((inputs m).s.w.valid == 1#1 && (st m).sWCtl.w_select_valid_reg == 1#1 &&
               (st m).sWCtl.w_drop_reg == 0#1 && (st m).sWCtl.w_select_reg == 0#1 &&
               (st m).m0.wCtl.w_select_valid_reg == 1#1 &&
               (st m).m0.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
        dsimp only [m0WOutHs]; simp only [hStNext, hOutCur]; exact hWSkids.2.2.1
      have hW1Bal : wSkidCount (st (m + 1)).m1.reg.w + (if m1WOutHs m = true then 1 else 0) =
          wSkidCount (st m).m1.reg.w +
          (if ((inputs m).s.w.valid == 1#1 && (st m).sWCtl.w_select_valid_reg == 1#1 &&
               (st m).sWCtl.w_drop_reg == 0#1 && (st m).sWCtl.w_select_reg == 1#1 &&
               (st m).m1.wCtl.w_select_valid_reg == 1#1 &&
               (st m).m1.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
        dsimp only [m1WOutHs]; simp only [hStNext, hOutCur]; exact hWSkids.2.2.2
      have hSWPart : (if sWHs m = true then (1 : Nat) else 0) =
          (if sWDrop m = true then 1 else 0) +
          (if ((inputs m).s.w.valid == 1#1 && (st m).sWCtl.w_select_valid_reg == 1#1 &&
               (st m).sWCtl.w_drop_reg == 0#1 && (st m).sWCtl.w_select_reg == 0#1 &&
               (st m).m0.wCtl.w_select_valid_reg == 1#1 &&
               (st m).m0.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) +
          (if ((inputs m).s.w.valid == 1#1 && (st m).sWCtl.w_select_valid_reg == 1#1 &&
               (st m).sWCtl.w_drop_reg == 0#1 && (st m).sWCtl.w_select_reg == 1#1 &&
               (st m).m1.wCtl.w_select_valid_reg == 1#1 &&
               (st m).m1.reg.w.s_axil_wready_reg == 1#1) = true then 1 else 0) := by
        dsimp only [sWHs, sWDrop]; simp only [hOutCur]; exact hWPart.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hSkew.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hSkew.2.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hNoOvS.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hNoOvS.2
      · intro hd
        rw [hStNext] at hd ⊢; dsimp only [crossbarWrStepSpec] at hd ⊢; rw [hRstM] at hd ⊢
        by_cases hLd : ((st m).sAddr.m_wc_valid_reg == 1#1 &&
            (st m).sWCtl.w_select_valid_reg == 0#1) = true
        · simp [hLd]
        · simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          rcases bv1_cases (st m).sWCtl.w_drop_reg with h | h
          · simp [h] at hd
          · simp [h, hDropImp h] at hd ⊢; exact hd
      · rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRstM]
        exact ⟨by simp [h0E, hWS0], by simp [h1E, hWS1]⟩
      · rw [hStNext]; exact hWSkids.1
      · rw [hStNext]; exact hWSkids.2.1
      · rw [hM0Next.1, hM0Next.2]; exact ⟨hM0.1, hM0.2.1, hM0.2.2.1, hM0.2.2.2.1⟩
      · rw [hM1Next.1, hM1Next.2]; exact ⟨hM1.1, hM1.2.1, hM1.2.2.1, hM1.2.2.2.1⟩
      · simp only [countHandshakes]; omega
      · simp only [countHandshakes]; omega
      · simp only [countHandshakes]; omega
      · simp only [countHandshakes]; omega
  have hT := hInv t
  have hToQ : (st t).toQ =
      qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t := by
    simp only [st, CrossbarWrState.toQ_ofQ]
  have hStepAll := qCrossbarWr_step_eq (st t) (inputs t)
  have hOutT : out t = (crossbarWrStepSpec (st t) (inputs t)).2 := by
    have h2 := congrArg Prod.snd hStepAll
    dsimp only [out] at h2 ⊢; simp only [qseq_outAt_eq]; rw [← hToQ]; exact h2
  have hStNextT : st (t + 1) = (crossbarWrStepSpec (st t) (inputs t)).1 := by
    have h1 := congrArg Prod.fst hStepAll
    dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
  have hWPartT := wrWChannel_partition_step (st t) (inputs t)
    hT.2.2.2.2.1 hT.2.2.2.2.2.1.1 hT.2.2.2.2.2.1.2 (hWSafe t)
  refine ⟨?_, ?_, ?_, ?_, hT.2.2.2.2.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have h0 := hT.2.2.2.2.2.2.2.2.1.2.2.1; dsimp only [st] at h0 ⊢; omega
  · have h1 := hT.2.2.2.2.2.2.2.2.2.1.2.2.1; dsimp only [st] at h1 ⊢; omega
  · intro hv hd
    obtain ⟨hv0, hv1⟩ := hDecerrQuiet t hv hd
    dsimp only [st] at hStNextT ⊢
    rw [hStNextT]
    simp [crossbarWrStepSpec, crossbarWrMasterSpec, masterFifoSpec, hNoRst t, hv0, hv1]
  · intro hr; dsimp only [out] at hr hOutT; rw [hOutT] at hr; exact hWPartT.1 hr

/-- Pure finite-bit W-routing invariant for single-outstanding write immunity (discharges
Silicon Erratum R95 P0-11). -/
@[expose] def wrSingleWInv (s : CrossbarWrState) : Prop :=
  (s.sWCtl.w_drop_reg = 1#1 → s.sWCtl.w_select_valid_reg = 1#1) ∧
  (s.m0.arb.grant_valid_reg = s.m0.arb.grant_reg ∧ s.m0.arb.grant_encoded_reg = 0#1 ∧
   s.m1.arb.grant_valid_reg = s.m1.arb.grant_reg ∧ s.m1.arb.grant_encoded_reg = 0#1) ∧
  (s.m0.wCtl.w_select_reg = 0#1 ∧ s.m1.wCtl.w_select_reg = 0#1) ∧
  (s.m0.wCtl.w_select_valid_reg = 1#1 →
    s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 0#1 ∧
    s.m1.wCtl.w_select_valid_reg = 0#1 ∧
    (s.m0.arb.grant_reg = 1#1 → s.m0.wCtl.w_select_new_reg = 0#1)) ∧
  (s.m1.wCtl.w_select_valid_reg = 1#1 →
    s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 1#1 ∧
    s.m0.wCtl.w_select_valid_reg = 0#1 ∧
    (s.m1.arb.grant_reg = 1#1 → s.m1.wCtl.w_select_new_reg = 0#1)) ∧
  ((s.m0.arb.grant_reg = 1#1 ∧ s.m0.wCtl.w_select_new_reg = 1#1) →
    s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 0#1 ∧
    s.m0.wCtl.w_select_valid_reg = 0#1 ∧ s.m1.wCtl.w_select_valid_reg = 0#1 ∧
    s.m1.arb.grant_reg = 0#1) ∧
  ((s.m1.arb.grant_reg = 1#1 ∧ s.m1.wCtl.w_select_new_reg = 1#1) →
    s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 1#1 ∧
    s.m1.wCtl.w_select_valid_reg = 0#1 ∧ s.m0.wCtl.w_select_valid_reg = 0#1 ∧
    s.m0.arb.grant_reg = 0#1) ∧
  ((s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 0#1 ∧ s.m0.arb.grant_reg = 0#1) →
    s.m0.wCtl.w_select_valid_reg = 0#1 ∧ s.m1.wCtl.w_select_valid_reg = 0#1 ∧
    s.m1.arb.grant_reg = 0#1 ∧
    ((s.sAddr.m_wc_valid_reg = 1#1 ∧ s.sWCtl.w_select_valid_reg = 0#1 ∧
      s.sAddr.m_decerr_reg = 0#1) ∨
     (s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 0#1))) ∧
  ((s.sAddr.m_axil_avalid_reg = 1#1 ∧ s.sAddr.m_select_reg = 1#1 ∧ s.m1.arb.grant_reg = 0#1) →
    s.m0.wCtl.w_select_valid_reg = 0#1 ∧ s.m1.wCtl.w_select_valid_reg = 0#1 ∧
    s.m0.arb.grant_reg = 0#1 ∧
    ((s.sAddr.m_wc_valid_reg = 1#1 ∧ s.sWCtl.w_select_valid_reg = 0#1 ∧
      s.sAddr.m_decerr_reg = 0#1) ∨
     (s.sWCtl.w_select_valid_reg = 1#1 ∧ s.sWCtl.w_drop_reg = 0#1 ∧ s.sWCtl.w_select_reg = 1#1)))

theorem wrSingleWInv_step (s : CrossbarWrState) (inp : CrossbarWrIn)
    (hRst : inp.rst = 0#1)
    (hIdle : s.sAddr.state_reg = 0#1 →
      s.sAddr.m_rc_valid_reg = 0#1 ∧ s.sAddr.m_wc_valid_reg = 0#1 ∧
      s.sAddr.m_axil_avalid_reg = 0#1)
    (hBusyNoNew : (s.sWCtl.w_select_valid_reg = 1#1 ∨ s.sAddr.m_wc_valid_reg = 1#1 ∨
        s.sAddr.m_axil_avalid_reg = 1#1 ∨ s.m0.arb.grant_reg = 1#1 ∨ s.m1.arb.grant_reg = 1#1) →
        s.sAddr.state_reg = 0#1 → s.sAddr.s_axil_aready_reg = 0#1 → inp.s.aw.valid = 0#1)
    (hW : wrSingleWInv s) :
    wrSingleWInv (crossbarWrStepSpec s inp).1 := by
  rcases hW with ⟨hDrI, ⟨h0G, h0E, h1G, h1E⟩, ⟨hS0, hS1⟩, hM0V, hM1V, hM0A, hM1A, hA0, hA1⟩
  have hWSafe : wrWReadySafe s := fun h0 =>
    ⟨by rcases bv1_cases s.m0.wCtl.w_select_valid_reg with h | h
        · exact h
        · have h1 := (hM0V h).1; rw [h0] at h1; exact absurd h1 (by decide),
     by rcases bv1_cases s.m1.wCtl.w_select_valid_reg with h | h
        · exact h
        · have h1 := (hM1V h).1; rw [h0] at h1; exact absurd h1 (by decide)⟩
  dsimp only [wrSingleWInv, crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
    arbiter1StepSpec]
  rw [hRst, h0G, h0E, h1G, h1E, hS0, hS1]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    by_cases hLd : (s.sAddr.m_wc_valid_reg == 1#1 && s.sWCtl.w_select_valid_reg == 0#1) = true
    · simp [hLd]
    · simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      rcases bv1_cases s.sWCtl.w_drop_reg with h | h
      · simp [h] at hd
      · simp [h, hDrI h] at hd ⊢; exact hd
  · have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte]; split; exact h0G; rfl
  · have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte]; split; exact h0E; rfl
  · have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte]; split; exact h1G; rfl
  · have h01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte]; split; exact h1E; rfl
  · simp
  · simp
  · -- m0.wCtl.w_select_valid_reg' = 1
    intro hm0v'
    rcases bv1_cases s.m0.wCtl.w_select_valid_reg with h0v0 | h0v1
    · -- Newly loaded: requires m0.arb.grant_reg = 1 ∧ m0.wCtl.w_select_new_reg = 1
      rcases bv1_cases s.m0.arb.grant_reg with hg0 | hg1
      · simp [h0v0, hg0] at hm0v'
      · rcases bv1_cases s.m0.wCtl.w_select_new_reg with hn0 | hn1
        · simp [h0v0, hg1, hn0] at hm0v'
        · obtain ⟨hSv, hDr, hSel, _, h1v0, h1g0⟩ := hM0A ⟨hg1, hn1⟩
          simp [h0v0, hg1, hn1, hSv, hDr, hSel, h1v0, h1g0]
    · -- Held: requires sWCtl=(1,0,0), m1.wsv=0, and NOT cleared by wBeat!
      obtain ⟨hSv, hDr, hSel, h1v0, hGn0⟩ := hM0V h0v1
      have hnb : (!(inp.s.w.valid == 1#1) || !(s.m0.reg.w.s_axil_wready_reg == 1#1)) = true := by
        rcases bv1_cases inp.s.w.valid with hv | hv <;>
          rcases bv1_cases s.m0.reg.w.s_axil_wready_reg with hr | hr <;>
          first | (rw [hv, hr]; rfl) | simp [h0v1, hSv, hDr, hSel, hv, hr] at hm0v'
      have h1n : (s.m1.arb.grant_reg == 1#1 && s.m1.wCtl.w_select_new_reg == 1#1) = false := by
        rcases bv1_cases s.m1.arb.grant_reg with hg | hg <;>
          rcases bv1_cases s.m1.wCtl.w_select_new_reg with hn | hn <;>
          first | (rw [hg, hn]; rfl) | exact absurd (hM1A ⟨hg, hn⟩).2.2.2.2.1 (by rw [h0v1]; decide)
      simp only [h0v1, hSv, hDr, hSel, h1v0, beq_self_eq_true, Bool.true_and, Bool.and_true]
      simp [bv1_ofBool_eq_one, hnb, h1n]
      rcases bv1_cases s.m0.arb.grant_reg with hg0 | hg1
      · simp [hg0]
      · simp only [hg1, hGn0 hg1, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.or_false]
        cases hB : (s.sAddr.m_axil_avalid_reg == 1#1 && !(s.sAddr.m_select_reg == 1#1) &&
          s.m0.reg.aw.s_axil_aready_reg == 1#1)
        · intro _; rfl
        · intro h; simp [Bool.and_eq_true] at hB; simp [hB] at h
  · -- m1.wCtl.w_select_valid_reg' = 1
    intro hm1v'
    rcases bv1_cases s.m1.wCtl.w_select_valid_reg with h1v0 | h1v1
    · rcases bv1_cases s.m1.arb.grant_reg with hg0 | hg1
      · simp [h1v0, hg0] at hm1v'
      · rcases bv1_cases s.m1.wCtl.w_select_new_reg with hn0 | hn1
        · simp [h1v0, hg1, hn0] at hm1v'
        · obtain ⟨hSv, hDr, hSel, _, h0v0, h0g0⟩ := hM1A ⟨hg1, hn1⟩
          simp [h1v0, hg1, hn1, hSv, hDr, hSel, h0v0, h0g0]
    · obtain ⟨hSv, hDr, hSel, h0v0, hGn0⟩ := hM1V h1v1
      have hnb : (!(inp.s.w.valid == 1#1) || !(s.m1.reg.w.s_axil_wready_reg == 1#1)) = true := by
        rcases bv1_cases inp.s.w.valid with hv | hv <;>
          rcases bv1_cases s.m1.reg.w.s_axil_wready_reg with hr | hr <;>
          first | (rw [hv, hr]; rfl) | simp [h1v1, hSv, hDr, hSel, hv, hr] at hm1v'
      have h0n : (s.m0.arb.grant_reg == 1#1 && s.m0.wCtl.w_select_new_reg == 1#1) = false := by
        rcases bv1_cases s.m0.arb.grant_reg with hg | hg <;>
          rcases bv1_cases s.m0.wCtl.w_select_new_reg with hn | hn <;>
          first | (rw [hg, hn]; rfl) | exact absurd (hM0A ⟨hg, hn⟩).2.2.2.2.1 (by rw [h1v1]; decide)
      simp only [h1v1, hSv, hDr, hSel, h0v0, beq_self_eq_true, Bool.true_and, Bool.and_true]
      simp [bv1_ofBool_eq_one, hnb, h0n]
      rcases bv1_cases s.m1.arb.grant_reg with hg0 | hg1
      · simp [hg0]
      · simp only [hg1, hGn0 hg1, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.or_false]
        cases hB : (s.sAddr.m_axil_avalid_reg == 1#1 && s.sAddr.m_select_reg == 1#1 &&
          s.m1.reg.aw.s_axil_aready_reg == 1#1)
        · intro _; rfl
        · intro h; simp [Bool.and_eq_true] at hB; simp [hB] at h
  · -- (m0.arb.grant_reg' = 1 ∧ m0.wCtl.w_select_new_reg' = 1)
    rintro ⟨hg', hn'⟩
    rcases bv1_cases s.m0.arb.grant_reg with hg0 | hg1
    · -- Newly granted -> requires sAddr.m_axil_avalid = 1 ∧ sAddr.m_select = 0
      rcases bv1_cases s.sAddr.m_axil_avalid_reg with hav | hav
      · simp [hg0, hav] at hg'
      · rcases bv1_cases s.sAddr.m_select_reg with hms | hms
        · obtain ⟨h0v0, h1v0, h1g0, hOr⟩ := hA0 ⟨hav, hms, hg0⟩
          rcases hOr with ⟨hwc1, hsv0, hdec0⟩ | ⟨hsv1, hdr0, hsel0⟩
          · simp [hg0, hav, hms, h0v0, h1v0, h1g0, hwc1, hsv0, hdec0]
          · rcases bv1_cases inp.s.w.valid with hwv | hwv <;>
              simp [hg0, hav, hms, h0v0, h1v0, h1g0, hsv1, hdr0, hsel0, hwv]
        · simp [hg0, hav, hms] at hg'
    · -- Already granted: if wsn = 0, wsn' = 1 implies aAck = 1 which clears grant' = 0!
      rcases bv1_cases s.m0.wCtl.w_select_new_reg with hn0 | hn1
      · rcases bv1_cases s.sAddr.m_axil_avalid_reg with hav | hav <;>
          rcases bv1_cases s.sAddr.m_select_reg with hms | hms <;>
          rcases bv1_cases s.m0.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg1, hn0, hav, hms, har] at hg' hn'
      · -- wsn = 1 -> by hM0A, wsv = 0 -> loadWs = 1 -> wsn' = 0!
        obtain ⟨_, _, _, h0v0, _, _⟩ := hM0A ⟨hg1, hn1⟩
        simp [hg1, hn1, h0v0] at hn'
  · -- (m1.arb.grant_reg' = 1 ∧ m1.wCtl.w_select_new_reg' = 1)
    rintro ⟨hg', hn'⟩
    rcases bv1_cases s.m1.arb.grant_reg with hg0 | hg1
    · rcases bv1_cases s.sAddr.m_axil_avalid_reg with hav | hav
      · simp [hg0, hav] at hg'
      · rcases bv1_cases s.sAddr.m_select_reg with hms | hms
        · simp [hg0, hav, hms] at hg'
        · obtain ⟨h0v0, h1v0, h0g0, hOr⟩ := hA1 ⟨hav, hms, hg0⟩
          rcases hOr with ⟨hwc1, hsv0, hdec0⟩ | ⟨hsv1, hdr0, hsel1⟩
          · simp [hg0, hav, hms, h0v0, h1v0, h0g0, hwc1, hsv0, hdec0]
          · rcases bv1_cases inp.s.w.valid with hwv | hwv <;>
              simp [hg0, hav, hms, h0v0, h1v0, h0g0, hsv1, hdr0, hsel1, hwv]
    · rcases bv1_cases s.m1.wCtl.w_select_new_reg with hn0 | hn1
      · rcases bv1_cases s.sAddr.m_axil_avalid_reg with hav | hav <;>
          rcases bv1_cases s.sAddr.m_select_reg with hms | hms <;>
          rcases bv1_cases s.m1.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hg1, hn0, hav, hms, har] at hg' hn'
      · obtain ⟨_, _, _, h1v0, _, _⟩ := hM1A ⟨hg1, hn1⟩
        simp [hg1, hn1, h1v0] at hn'
  · -- sAddr.m_axil_avalid_reg' = 1 ∧ sAddr.m_select_reg' = 0 ∧ m0.arb.grant_reg' = 0
    rintro ⟨hav', hms', hg0'⟩
    rcases bv1_cases s.sAddr.state_reg with hS0 | hS1
    · -- Idle -> newly decoded! By hBusyNoNew, all busy flags MUST be 0!
      obtain ⟨hRc0, hWc0, hAv0⟩ := hIdle hS0
      have hAw1 : inp.s.aw.valid = 1#1 := by
        rcases bv1_cases inp.s.aw.valid with h | h
        · simp [hS0, hAv0, h] at hav'
        · exact h
      have hAr0 : s.sAddr.s_axil_aready_reg = 0#1 := by
        rcases bv1_cases s.sAddr.s_axil_aready_reg with h | h
        · exact h
        · simp [hS0, hAv0, h] at hav'
      have hSv0 : s.sWCtl.w_select_valid_reg = 0#1 := by
        rcases bv1_cases s.sWCtl.w_select_valid_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inl h) hS0 hAr0; rw [hAw1] at this; exact absurd this (by decide)
      have h0g0 : s.m0.arb.grant_reg = 0#1 := by
        rcases bv1_cases s.m0.arb.grant_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inr (Or.inr (Or.inr (Or.inl h)))) hS0 hAr0
          rw [hAw1] at this; exact absurd this (by decide)
      have h1g0 : s.m1.arb.grant_reg = 0#1 := by
        rcases bv1_cases s.m1.arb.grant_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inr (Or.inr (Or.inr (Or.inr h)))) hS0 hAr0
          rw [hAw1] at this; exact absurd this (by decide)
      obtain ⟨h0v0, h1v0⟩ := hWSafe hSv0
      have hDr0 : s.sWCtl.w_drop_reg = 0#1 := by
        rcases bv1_cases s.sWCtl.w_drop_reg with h | h
        · exact h
        · have h1 := hDrI h; rw [hSv0] at h1; exact absurd h1 (by decide)
      cases hP : inPeriWindow inp.s.aw.addr <;>
        cases hM : inMemWindow inp.s.aw.addr <;>
        simp [hS0, hAv0, hWc0, hAw1, hAr0, hSv0, h0g0, h1g0, h0v0, h1v0, hDr0,
          hP, hM] at hav' hms' ⊢
    · -- Already in STATE_DECODE -> m_axil_avalid held = 1, m_select = 0
      have hAv1 : s.sAddr.m_axil_avalid_reg = 1#1 := by
        rcases bv1_cases s.sAddr.m_axil_avalid_reg with h | h
        · simp [hS1, h] at hav'
        · exact h
      have hMs0 : s.sAddr.m_select_reg = 0#1 := by
        rcases bv1_cases s.sAddr.m_select_reg with h | h
        · exact h
        · simp [hS1, h] at hms'
      rcases bv1_cases s.m0.arb.grant_reg with hg0 | hg1
      · obtain ⟨h0v0, h1v0, h1g0, hOr⟩ := hA0 ⟨hAv1, hMs0, hg0⟩
        rcases hOr with ⟨hwc1, hsv0, hdec0⟩ | ⟨hsv1, hdr0, hsel0⟩
        · simp [hS1, hAv1, hMs0, hg0, h0v0, h1v0, h1g0, hwc1, hsv0, hdec0]
        · rcases bv1_cases inp.s.w.valid with hwv | hwv <;>
            simp [hS1, hAv1, hMs0, hg0, h0v0, h1v0, h1g0, hsv1, hdr0, hsel0, hwv]
      · -- m0.arb.grant_reg = 1 -> grant' = 0 requires aAck = 1 -> mAreRdy = 1 -> aval' = 0!
        rcases bv1_cases s.m0.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hS1, hAv1, hMs0, hg1, har] at hav' hg0'
  · -- sAddr.m_axil_avalid_reg' = 1 ∧ sAddr.m_select_reg' = 1 ∧ m1.arb.grant_reg' = 0
    rintro ⟨hav', hms', hg1'⟩
    rcases bv1_cases s.sAddr.state_reg with hS0 | hS1
    · obtain ⟨hRc0, hWc0, hAv0⟩ := hIdle hS0
      have hAw1 : inp.s.aw.valid = 1#1 := by
        rcases bv1_cases inp.s.aw.valid with h | h
        · simp [hS0, hAv0, h] at hav'
        · exact h
      have hAr0 : s.sAddr.s_axil_aready_reg = 0#1 := by
        rcases bv1_cases s.sAddr.s_axil_aready_reg with h | h
        · exact h
        · simp [hS0, hAv0, h] at hav'
      have hSv0 : s.sWCtl.w_select_valid_reg = 0#1 := by
        rcases bv1_cases s.sWCtl.w_select_valid_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inl h) hS0 hAr0; rw [hAw1] at this; exact absurd this (by decide)
      have h0g0 : s.m0.arb.grant_reg = 0#1 := by
        rcases bv1_cases s.m0.arb.grant_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inr (Or.inr (Or.inr (Or.inl h)))) hS0 hAr0
          rw [hAw1] at this; exact absurd this (by decide)
      have h1g0 : s.m1.arb.grant_reg = 0#1 := by
        rcases bv1_cases s.m1.arb.grant_reg with h | h
        · exact h
        · have := hBusyNoNew (Or.inr (Or.inr (Or.inr (Or.inr h)))) hS0 hAr0
          rw [hAw1] at this; exact absurd this (by decide)
      obtain ⟨h0v0, h1v0⟩ := hWSafe hSv0
      have hDr0 : s.sWCtl.w_drop_reg = 0#1 := by
        rcases bv1_cases s.sWCtl.w_drop_reg with h | h
        · exact h
        · have h1 := hDrI h; rw [hSv0] at h1; exact absurd h1 (by decide)
      cases hP : inPeriWindow inp.s.aw.addr <;>
        cases hM : inMemWindow inp.s.aw.addr <;>
        simp [hS0, hAv0, hWc0, hAw1, hAr0, hSv0, h0g0, h1g0, h0v0, h1v0, hDr0,
          hP, hM] at hav' hms' ⊢
    · have hAv1 : s.sAddr.m_axil_avalid_reg = 1#1 := by
        rcases bv1_cases s.sAddr.m_axil_avalid_reg with h | h
        · simp [hS1, h] at hav'
        · exact h
      have hMs1 : s.sAddr.m_select_reg = 1#1 := by
        rcases bv1_cases s.sAddr.m_select_reg with h | h
        · simp [hS1, h] at hms'
        · exact h
      rcases bv1_cases s.m1.arb.grant_reg with hg0 | hg1
      · obtain ⟨h0v0, h1v0, h0g0, hOr⟩ := hA1 ⟨hAv1, hMs1, hg0⟩
        rcases hOr with ⟨hwc1, hsv0, hdec0⟩ | ⟨hsv1, hdr0, hsel1⟩
        · simp [hS1, hAv1, hMs1, hg0, h0v0, h1v0, h0g0, hwc1, hsv0, hdec0]
        · rcases bv1_cases inp.s.w.valid with hwv | hwv <;>
            simp [hS1, hAv1, hMs1, hg0, h0v0, h1v0, h0g0, hsv1, hdr0, hsel1, hwv]
      · rcases bv1_cases s.m1.reg.aw.s_axil_aready_reg with har | har <;>
          simp [hS1, hAv1, hMs1, hg1, har] at hav' hg1'

/-- **Single-Outstanding Immunity to BOTH Silicon Errata R95 P0-10 & P0-11 (`qCrossbarWr`,
`<= std3`)**:
Whenever the slave enforces single-outstanding write discipline (no new `s.aw.valid = 1` while
any prior write transaction is still active in `sAddr`/`sWCtl`/`sFifo`/`sReg`/`m{0,1}.arb` once
`sAddr` has finished the current handshake `state_reg = 0 ∧ s_axil_aready_reg = 0`, as
maintained by `/prv_axil` `picorv32_axi_adapter`), `rst = 0`, and masters do not assert
unsolicited `b.valid` when idle (UNCONDITIONAL on `s.bready`!):
1. `wrActiveTxn (st t) ≤ 1` at every cycle `t`.
2. **`wrDecerrMasterQuiet (st t) (inputs t)`** holds **automatically** at every cycle `t`
   (discharging Silicon Erratum R95 P0-10 on writes!).
3. **`wrWReadySafe (st t)`** holds **automatically** at every cycle `t`
   (discharging Silicon Erratum R95 P0-11!). -/
theorem qCrossbarWr_single_outstanding_immune (inputs : Nat → CrossbarWrIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hSingle : ∀ k,
      let st := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
      (wrActiveTxn st > 0 ∨ st.sWCtl.w_select_valid_reg = 1#1 ∨ st.sAddr.m_wc_valid_reg = 1#1 ∨
       st.sAddr.m_axil_avalid_reg = 1#1 ∨ st.m0.arb.grant_reg = 1#1 ∨ st.m1.arb.grant_reg = 1#1) →
      st.sAddr.state_reg = 0#1 → st.sAddr.s_axil_aready_reg = 0#1 → (inputs k).s.aw.valid = 0#1)
    (hNoUnsol0 : ∀ k,
      let st := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.b.valid = 0#1)
    (hNoUnsol1 : ∀ k,
      let st := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.b.valid = 0#1)
    (t : Nat) :
    let st := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) t)
    wrActiveTxn st ≤ 1 ∧
    wrDecerrMasterQuiet st (inputs t) ∧
    wrWReadySafe st := by
  let st (k : Nat) := CrossbarWrState.ofQ
    (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
  let decCnt (s : CrossbarWrState) : Nat :=
    (if s.sAddr.state_reg = 1#1 ∧ s.sAddr.m_decerr_reg = 1#1 ∧ s.sAddr.m_rc_valid_reg = 1#1
     then 1 else 0) + sFifoDec1 s.sFifo
  have hInv : ∀ k,
      ((st k).sAddr.state_reg = 0#1 →
        (st k).sAddr.m_rc_valid_reg = 0#1 ∧ (st k).sAddr.m_wc_valid_reg = 0#1 ∧
        (st k).sAddr.m_axil_avalid_reg = 0#1) ∧
      ((st k).sAddr.m_axil_avalid_reg = 1#1 → (st k).sAddr.m_decerr_reg = 0#1) ∧
      ((st k).sFifo.fifo_half_full_reg = 0#1) ∧
      simpleSliceInv (st k).sReg.m_axil_bready_reg (st k).sReg.s_axil_bvalid_reg ∧
      wrSingleWInv (st k) ∧
      wrActiveTxn (st k) ≤ 1 ∧
      mFifoCount (st k).m0.fifo + mFifoCount (st k).m1.fifo +
        (if (st k).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
        decCnt (st k) + sRegWrCount (st k).sReg ≤ wrActiveTxn (st k) := by
    intro k
    induction k with
    | zero =>
      simp only [st, qseq_stateAt_zero, CrossbarWrState.ofQ_toQ, crossbarWrResetState,
        crossbarWrMasterResetState, wrMasterWResetState, slaveRespFifoResetState,
        masterFifoResetState, wrActiveTxn, mFifoCount, sFifoCount, sRegWrCount, decCnt, sFifoDec1,
        simpleSliceInv, wrSingleWInv]
      refine ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun h => absurd h (by decide), trivial,
        fun h => absurd h.1 (by decide),
        ⟨fun h => absurd h (by decide), ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩,
         fun h => absurd h (by decide), fun h => absurd h (by decide),
         fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide),
         fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩,
        by decide, by decide⟩
    | succ m ih =>
      rcases ih with ⟨hIdle, hMut, hSHf0, hSimp, hWInv, hActLe, hSumLe⟩
      have h0E := hWInv.2.1.2.1; have h1E := hWInv.2.1.2.2.2
      have hToQ : (st m).toQ =
          qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) m := by
        simp only [st, CrossbarWrState.toQ_ofQ]
      have hStNext : st (m + 1) = (crossbarWrStepSpec (st m) (inputs m)).1 := by
        have h1 := congrArg Prod.fst (qCrossbarWr_step_eq (st m) (inputs m))
        dsimp only [st] at h1 ⊢; simp only [qseq_stateAt_succ]; rw [← hToQ]; exact h1
      have hRstM := hNoRst m
      have hDQ : wrDecerrMasterQuiet (st m) (inputs m) := by
        intro hv hd
        have hDecGe : decCnt (st m) ≥ 1 := by dsimp only [decCnt, sFifoDec1]; simp [hv, hd]; omega
        have hm0z : mFifoCount (st m).m0.fifo = 0 := by omega
        have hm1z : mFifoCount (st m).m1.fifo = 0 := by omega
        exact ⟨hNoUnsol0 m (bv6_eq_of_sub_toNat_zero hm0z),
               hNoUnsol1 m (bv6_eq_of_sub_toNat_zero hm1z)⟩
      have hWInvNext : wrSingleWInv (st (m + 1)) := by
        rw [hStNext]
        exact wrSingleWInv_step (st m) (inputs m) hRstM hIdle
          (fun hB => hSingle m (Or.inr hB)) hWInv
      let wFwdB := ((inputs m).s.w.valid == 1#1) && ((st m).sWCtl.w_select_valid_reg == 1#1) &&
        ((st m).sWCtl.w_drop_reg == 0#1)
      have hSkew := addrWrSkew_step (st m).sAddr (inputs m).s.aw
        (if ((st m).sAddr.m_select_reg == 1#1) = true then
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              ((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && ((st m).sWCtl.w_select_reg == 1#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m1 (st m).m1).2.1.1
         else
          (crossbarWrMasterSpec 0#1 (inputs m).s.aw (inputs m).s.w
            (BitVec.ofBool (((st m).sAddr.m_axil_avalid_reg == 1#1) &&
              !((st m).sAddr.m_select_reg == 1#1)))
            (BitVec.ofBool (wFwdB && ((st m).sWCtl.w_select_reg == 0#1)))
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && !((st m).sFifo.fifo_rd_select_reg == 1#1)))
            (inputs m).m0 (st m).m0).2.1.1)
        (BitVec.ofBool ((st m).sWCtl.w_select_valid_reg == 0#1))
        (BitVec.ofBool ((st m).sFifo.fifo_half_full_reg == 0#1)) hIdle hMut
      have hRegStep :
          simpleSliceInv (st (m + 1)).sReg.m_axil_bready_reg (st (m + 1)).sReg.s_axil_bvalid_reg ∧
          sRegWrCount (st (m + 1)).sReg +
            (if (st m).sReg.s_axil_bvalid_reg = 1#1 ∧ (inputs m).s.bready = 1#1 then 1 else 0) =
            sRegWrCount (st m).sReg +
            (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
        exact bSimpleSlice_count_step (st m).sReg _ (inputs m).s.bready hSimp
      have hM0Step : mFifoCount (st (m + 1)).m0.fifo +
          (if (inputs m).m0.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
              (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
           then 1 else 0) =
          mFifoCount (st m).m0.fifo +
          (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
              (st m).m0.arb.grant_valid_reg = 1#1 ∧ (st m).m0.reg.aw.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRstM]
        have hC := masterFifo_count_step_lt32 (st m).m0.fifo
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.aw.s_axil_aready_reg == 1#1)) &&
            ((st m).m0.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m0.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (by omega) (fun hr heq => by have := hNoUnsol0 m heq.symm; simp [this] at hr)
        have hW : (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            !((st m).sAddr.m_select_reg == 1#1)) && ((st m).m0.arb.grant_valid_reg == 1#1)) &&
            ((st m).m0.reg.aw.s_axil_aready_reg == 1#1)) &&
            ((st m).m0.arb.grant_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
                (st m).m0.arb.grant_valid_reg = 1#1 ∧ (st m).m0.reg.aw.s_axil_aready_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m0.reg.aw.s_axil_aready_reg with h4 | h4 <;>
            simp [h1, h2, h3, h4]
        have hR : (if BitVec.ofBool (((inputs m).m0.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              !((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (inputs m).m0.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
             then 1 else 0) := by
          rcases bv1_cases (inputs m).m0.b.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_bready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
      have hM1Step : mFifoCount (st (m + 1)).m1.fifo +
          (if (inputs m).m1.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
              (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
           then 1 else 0) =
          mFifoCount (st m).m1.fifo +
          (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
              (st m).m1.arb.grant_valid_reg = 1#1 ∧ (st m).m1.reg.aw.s_axil_aready_reg = 1#1
           then 1 else 0) := by
        rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec]; rw [hRstM]
        have hC := masterFifo_count_step_lt32 (st m).m1.fifo
          (BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.aw.s_axil_aready_reg == 1#1)) &&
            ((st m).m1.arb.grant_valid_reg == 1#1)))
          (BitVec.ofBool (((inputs m).m1.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)))
          (by omega) (fun hr heq => by have := hNoUnsol1 m heq.symm; simp [this] at hr)
        have hW : (if BitVec.ofBool (((((st m).sAddr.m_axil_avalid_reg == 1#1 &&
            ((st m).sAddr.m_select_reg == 1#1)) && ((st m).m1.arb.grant_valid_reg == 1#1)) &&
            ((st m).m1.reg.aw.s_axil_aready_reg == 1#1)) &&
            ((st m).m1.arb.grant_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
                (st m).m1.arb.grant_valid_reg = 1#1 ∧ (st m).m1.reg.aw.s_axil_aready_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
            rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
            rcases bv1_cases (st m).m1.arb.grant_valid_reg with h3 | h3 <;>
            rcases bv1_cases (st m).m1.reg.aw.s_axil_aready_reg with h4 | h4 <;>
            simp [h1, h2, h3, h4]
        have hR : (if BitVec.ofBool (((inputs m).m1.b.valid == 1#1) &&
            (BitVec.ofBool (((st m).sFifo.fifo_rd_valid_reg == 1#1) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) &&
              ((st m).sFifo.fifo_rd_select_reg == 1#1)) == 1#1)) = 1#1 then (1 : Nat) else 0) =
            (if (inputs m).m1.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
             then 1 else 0) := by
          rcases bv1_cases (inputs m).m1.b.valid with h1 | h1 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h2 | h2 <;>
            rcases bv1_cases (st m).sReg.m_axil_bready_reg with h3 | h3 <;>
            rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with h4 | h4 <;> simp [h1, h2, h3, h4]
        rw [hW, hR] at hC; simpa [bv1_ofBool_eq_one] using hC
      have hActAndSum : wrActiveTxn (st (m + 1)) ≤ 1 ∧
          mFifoCount (st (m + 1)).m0.fifo + mFifoCount (st (m + 1)).m1.fifo +
            (if (st (m + 1)).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) +
            decCnt (st (m + 1)) + sRegWrCount (st (m + 1)).sReg ≤ wrActiveTxn (st (m + 1)) := by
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
              · dsimp only [wrActiveTxn] at hZ; simp [hS1, h] at hZ
          have hSFEq : (st m).sFifo.fifo_rd_ptr_reg = (st m).sFifo.fifo_wr_ptr_reg := by
            dsimp only [wrActiveTxn, sFifoCount] at hZ
            exact (bv6_eq_of_sub_toNat_zero (by omega)).symm
          have hSFRv0 : (st m).sFifo.fifo_rd_valid_reg = 0#1 := by
            dsimp only [wrActiveTxn, sFifoCount] at hZ
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h | h
            · exact h
            · simp [h] at hZ
          have hSR0 : sRegWrCount (st m).sReg = 0 := by dsimp only [wrActiveTxn] at hZ; omega
          have hSV0 : (st m).sReg.s_axil_bvalid_reg = 0#1 := by
            dsimp only [sRegWrCount] at hSR0
            rcases bv1_cases (st m).sReg.s_axil_bvalid_reg with h | h
            · exact h
            · simp [h] at hSR0
          have hM0N0 : mFifoCount (st (m + 1)).m0.fifo = 0 := by
            rw [hAv0, hSFRv0, hm0z] at hM0Step; simp at hM0Step; omega
          have hM1N0 : mFifoCount (st (m + 1)).m1.fifo = 0 := by
            rw [hAv0, hSFRv0, hm1z] at hM1Step; simp at hM1Step; omega
          have hSFN0 : sFifoCount (st (m + 1)).sFifo = 0 := by
            rw [hStNext]; dsimp only [crossbarWrStepSpec, slaveRespFifoSpec, sFifoCount]
            rw [hRstM, hRc0, hSFEq, hSFRv0]; simp
          have hSRN0 : sRegWrCount (st (m + 1)).sReg = 0 := by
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
          dsimp only [wrActiveTxn, decCnt]
          rw [hSFN0, hSRN0, hM0N0, hM1N0, hSFDec0]
          simp only [hStNext, crossbarWrStepSpec, crossbarAddrWrSpec, hRstM, hRc0, hAv0]
          rcases bv1_cases (st m).sAddr.state_reg with hS | hS <;>
            rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hAr | hAr <;>
            rcases bv1_cases (inputs m).s.aw.valid with hV | hV <;>
            cases hP : inPeriWindow (inputs m).s.aw.addr <;>
            cases hM : inMemWindow (inputs m).s.aw.addr <;>
            simp [hS, hAr, hV]
        · have hNoNew : (st m).sAddr.state_reg = 0#1 → (st m).sAddr.s_axil_aready_reg = 0#1 →
              (inputs m).s.aw.valid = 0#1 :=
            hSingle m (Or.inl (by change wrActiveTxn (st m) > 0; omega))
          have hRcNext0 : (st (m + 1)).sAddr.m_rc_valid_reg = 0#1 := by
            rw [hStNext]; dsimp only [crossbarWrStepSpec, crossbarAddrWrSpec]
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
                   then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
              ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
              ((st m).sReg.m_axil_bready_reg == 1#1) && ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
            (st m).sFifo (by dsimp only [wrActiveTxn, sFifoCount] at hOne; omega)
          have hActNext : wrActiveTxn (st (m + 1)) +
              (if (st m).sReg.s_axil_bvalid_reg = 1#1 ∧ (inputs m).s.bready = 1#1
               then 1 else 0) = 1 := by
            dsimp only [wrActiveTxn] at hOne ⊢; rw [hRcNext0]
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
            have hSFN : sFifoCount (st (m + 1)).sFifo +
                (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                    else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                         then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                    ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                    (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) =
                sFifoCount (st m).sFifo +
                (if (st m).sAddr.state_reg = 1#1 ∧ (st m).sAddr.m_rc_valid_reg = 1#1
                 then 1 else 0) := by
              rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
              have hF := hSFBal; dsimp only [sFifoCount] at hF ⊢
              rw [hWrEq, hRdEq] at hF; exact hF
            have hR2 := hRegStep.2; simp at hR2 ⊢; omega
          have hAvStep : (if (st (m + 1)).sAddr.m_axil_avalid_reg = 1#1 then (1 : Nat) else 0) +
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 0#1 ∧
                  (st m).m0.arb.grant_valid_reg = 1#1 ∧
                  (st m).m0.reg.aw.s_axil_aready_reg = 1#1 then 1 else 0) +
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 ∧ (st m).sAddr.m_select_reg = 1#1 ∧
                  (st m).m1.arb.grant_valid_reg = 1#1 ∧
                  (st m).m1.reg.aw.s_axil_aready_reg = 1#1 then 1 else 0) =
              (if (st m).sAddr.m_axil_avalid_reg = 1#1 then 1 else 0) := by
            simp only [hStNext, crossbarWrStepSpec, crossbarAddrWrSpec, crossbarWrMasterSpec,
              hRstM, h0E, h1E]
            rcases bv1_cases (st m).sAddr.state_reg with hS0 | hS1
            · rcases bv1_cases (st m).sAddr.s_axil_aready_reg with hAr0 | hAr1
              · simp [hS0, hAr0, hNoNew hS0 hAr0, (hIdle hS0).2.2]
              · simp [hS0, hAr1, (hIdle hS0).2.2]
            · rcases bv1_cases (st m).sAddr.m_axil_avalid_reg with h1 | h1 <;>
                rcases bv1_cases (st m).sAddr.m_select_reg with h2 | h2 <;>
                rcases bv1_cases (st m).m0.arb.grant_valid_reg with h3 | h3 <;>
                rcases bv1_cases (st m).m0.reg.aw.s_axil_aready_reg with h4 | h4 <;>
                rcases bv1_cases (st m).m1.arb.grant_valid_reg with h5 | h5 <;>
                rcases bv1_cases (st m).m1.reg.aw.s_axil_aready_reg with h6 | h6 <;>
                simp [hS1, h1, h2, h3, h4, h5, h6]
          have hDecStep : decCnt (st (m + 1)) +
              (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                  (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) ≤ decCnt (st m) := by
            have h01ne : (0#1 : BitVec 1) ≠ 1#1 := by decide
            dsimp only [decCnt]
            simp only [hRcNext0, h01ne, and_false, ↓reduceIte, Nat.zero_add]
            rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]
            have hD := sFifoDec1_step (st m).sFifo
              (BitVec.ofBool (((st m).sAddr.m_rc_valid_reg == 1#1) &&
                ((st m).sFifo.fifo_half_full_reg == 0#1)))
              (st m).sAddr.m_select_reg (st m).sAddr.m_decerr_reg
              (BitVec.ofBool (((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                     then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
                ((st m).sReg.m_axil_bready_reg == 1#1) &&
                ((st m).sFifo.fifo_rd_valid_reg == 1#1)))
              (by dsimp only [wrActiveTxn] at hOne; omega)
              (fun hw => by
                dsimp only [wrActiveTxn] at hOne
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
                       then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) &&
                  ((st m).sReg.m_axil_bready_reg == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 then (1 : Nat) else 0) =
                (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                    (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
              rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with h1 | h1 <;>
                rcases bv1_cases (st m).sFifo.fifo_rd_decerr_reg with h2 | h2 <;>
                rcases bv1_cases (st m).sReg.m_axil_bready_reg with h3 | h3 <;>
                simp [h1, h2, h3]
            rw [hW1, hR1] at hD; omega
          have hPopSplit :
              (if BitVec.ofBool ((if ((st m).sFifo.fifo_rd_decerr_reg == 1#1) = true then true
                  else if ((st m).sFifo.fifo_rd_select_reg == 1#1) = true
                       then (inputs m).m1.b.valid == 1#1 else (inputs m).m0.b.valid == 1#1) &&
                  ((st m).sFifo.fifo_rd_valid_reg == 1#1)) = 1#1 ∧
                  (st m).sReg.m_axil_bready_reg = 1#1 then (1 : Nat) else 0) =
              (if (inputs m).m0.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                  (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 0#1
               then 1 else 0) +
              (if (inputs m).m1.b.valid = 1#1 ∧ (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧
                  (st m).sReg.m_axil_bready_reg = 1#1 ∧ (st m).sFifo.fifo_rd_select_reg = 1#1
               then 1 else 0) +
              (if (st m).sFifo.fifo_rd_valid_reg = 1#1 ∧ (st m).sFifo.fifo_rd_decerr_reg = 1#1 ∧
                  (st m).sReg.m_axil_bready_reg = 1#1 then 1 else 0) := by
            rcases bv1_cases (st m).sFifo.fifo_rd_valid_reg with hv | hv
            · simp [hv]
            · rcases bv1_cases (st m).sFifo.fifo_rd_decerr_reg with hd | hd
              · rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                  rcases bv1_cases (st m).sReg.m_axil_bready_reg with hr | hr <;>
                  rcases bv1_cases (inputs m).m0.b.valid with h0 | h0 <;>
                  rcases bv1_cases (inputs m).m1.b.valid with h1 | h1 <;>
                  simp [hv, hd, hs, hr, h0, h1]
              · obtain ⟨h0, h1⟩ := hDQ hv hd
                rcases bv1_cases (st m).sFifo.fifo_rd_select_reg with hs | hs <;>
                  rcases bv1_cases (st m).sReg.m_axil_bready_reg with hr | hr <;>
                  simp [hv, hd, hs, hr, h0, h1]
          have hR2 := hRegStep.2; rw [hPopSplit] at hR2; omega
      refine ⟨?_, ?_, ?_, hRegStep.1, hWInvNext, hActAndSum.1, hActAndSum.2⟩
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hSkew.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec]; rw [hRstM]; exact hSkew.2.1
      · rw [hStNext]; dsimp only [crossbarWrStepSpec, slaveRespFifoSpec]; rw [hRstM]
        exact bv6_halfFull_zero_of_le1 (by dsimp only [wrActiveTxn, sFifoCount] at hActLe; omega)
  have hT := hInv t
  have hWInvT := hT.2.2.2.2.1
  have hWSafeT : wrWReadySafe (st t) := fun h0 =>
    ⟨by rcases bv1_cases (st t).m0.wCtl.w_select_valid_reg with h | h
        · exact h
        · have h1 := (hWInvT.2.2.2.1 h).1; rw [h0] at h1; exact absurd h1 (by decide),
     by rcases bv1_cases (st t).m1.wCtl.w_select_valid_reg with h | h
        · exact h
        · have h1 := (hWInvT.2.2.2.2.1 h).1; rw [h0] at h1; exact absurd h1 (by decide)⟩
  refine ⟨hT.2.2.2.2.2.1, fun hv hd => ?_, hWSafeT⟩
  have hDecGe : decCnt (st t) ≥ 1 := by
    change (st t).sFifo.fifo_rd_valid_reg = 1#1 at hv
    change (st t).sFifo.fifo_rd_decerr_reg = 1#1 at hd
    dsimp only [decCnt, sFifoDec1]; simp [hv, hd]; omega
  have h1 := hT.2.2.2.2.2.1; have h2 := hT.2.2.2.2.2.2
  have hm0z : mFifoCount (st t).m0.fifo = 0 := by omega
  have hm1z : mFifoCount (st t).m1.fifo = 0 := by omega
  exact ⟨hNoUnsol0 t (bv6_eq_of_sub_toNat_zero hm0z), hNoUnsol1 t (bv6_eq_of_sub_toNat_zero hm1z)⟩

/-- **Concrete Non-Vacuity Witness for `qCrossbarWr_single_outstanding_immune` (`<= std3`)**:
Executes a real mapped write (`0x4000_0000` → `m0`, `W = 0xDEADBEEF, strb = 0xF`) from
`crossbarWrResetState` with **`s.bready = 0#1` on idle cycles (`k = 0` and `k ≥ 7`)**,
instantiates ALL 4 hypotheses of `qCrossbarWr_single_outstanding_immune` (including real
`s.aw.valid = 1 ∧ s.awready = 1` and `s.w.valid = 1 ∧ s.wready = 1` handshakes on cycle `4`,
AXI4-Lite §A3.3.1-compliant `m0.b.valid = 1` on cycle `5` alongside `m0.w.valid = 1` after
`m0.aw.valid = 1` at cycle `4`), and verifies both the B response at cycle `6` and all-cycle
P0-10/P0-11 immunity. -/
theorem qCrossbarWr_single_outstanding_immune_nonvacuous :
    let idleIn : CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
               , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 0#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let reqIn : CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := 0x40000000#32, prot := 0#3, valid := 1#1 }
               , w  := { data := 0xDEADBEEF#32, strb := 0xF#4, valid := 1#1 }, bready := 1#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let rspIn : CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
               , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 1#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 1#1 } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let drainIn : CrossbarWrIn :=
      { rst := 0#1
      , s   := { aw := { addr := 0#32, prot := 0#3, valid := 0#1 }
               , w  := { data := 0#32, strb := 0#4, valid := 0#1 }, bready := 1#1 }
      , m0  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } }
      , m1  := { awready := 1#1, wready := 1#1, b := { resp := 0#2, valid := 0#1 } } }
    let inputs : Nat → CrossbarWrIn := fun k =>
      if k == 0 then idleIn
      else if k ≤ 4 then reqIn
      else if k == 5 then rspIn
      else if k == 6 then drainIn
      else idleIn
    let stAt (k : Nat) := CrossbarWrState.ofQ
      (qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    let outAt (k : Nat) := CrossbarWrOut.ofQ
      (qCrossbarWr.outAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k)
    (inputs 4).s.aw.valid = 1#1 ∧
    (outAt 4).s.awready = 1#1 ∧
    (inputs 4).s.w.valid = 1#1 ∧
    (outAt 4).s.wready = 1#1 ∧
    (outAt 4).m0.aw.valid = 1#1 ∧
    (outAt 5).m0.w.valid = 1#1 ∧
    (outAt 6).s.b = { resp := 0#2, valid := 1#1 } ∧
    ∀ t, wrActiveTxn (stAt t) ≤ 1 ∧ wrDecerrMasterQuiet (stAt t) (inputs t) ∧
      wrWReadySafe (stAt t) := by
  intro idleIn reqIn rspIn drainIn inputs stAt outAt
  have hStEq : ∀ k, stAt k = crossbarWrRun crossbarWrResetState inputs k :=
    fun k => qCrossbarWr_stateAt_eq_run crossbarWrResetState inputs k
  have hOutEq : ∀ k, outAt k =
      (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs k) (inputs k)).2 := by
    intro k
    have hToQ : (crossbarWrRun crossbarWrResetState inputs k).toQ =
        qCrossbarWr.stateAt crossbarWrResetState.toQ (fun i => (inputs i).toQ) k := by
      rw [← hStEq k, CrossbarWrState.toQ_ofQ]
    have hS := congrArg Prod.snd
      (qCrossbarWr_step_eq (crossbarWrRun crossbarWrResetState inputs k) (inputs k))
    dsimp only at hS
    change CrossbarWrOut.ofQ (qCrossbarWr.outAt _ _ k) = _
    simp only [qseq_outAt_eq]
    rw [← hToQ, hS]
  let v0 : QVec (BitVec 1) 32 := QVec.replicate 32 0#1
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
  let mkS (st ardy av wcv rcv : BitVec 1) (wr rd : BitVec 6) (rv swv bm bv : BitVec 1)
      (m0 m1 : CrossbarWrMasterState) : CrossbarWrState :=
    { sAddr := { state_reg := st, s_axil_aready_reg := ardy, m_select_reg := 0#1,
                 m_axil_avalid_reg := av, m_decerr_reg := 0#1,
                 m_wc_valid_reg := wcv, m_rc_valid_reg := rcv }
    , sFifo := { fifo_wr_ptr_reg := wr, fifo_rd_ptr_reg := rd, fifo_select := v0,
                 fifo_decerr := v0, fifo_rd_select_reg := 0#1, fifo_rd_decerr_reg := 0#1,
                 fifo_rd_valid_reg := rv, fifo_half_full_reg := 0#1 }
    , sWCtl := { w_select_reg := 0#1, w_drop_reg := 0#1, w_select_valid_reg := swv }
    , sReg  := { m_axil_bready_reg := bm, s_axil_bresp_reg := 0#2, s_axil_bvalid_reg := bv }
    , m0 := m0, m1 := m1 }
  let exp : Nat → CrossbarWrState
    | 0 => crossbarWrResetState
    | 1 => mkS 0#1 0#1 0#1 0#1 0#1 0#6 0#6 0#1 0#1 1#1 0#1
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
    | 2 => mkS 1#1 0#1 1#1 1#1 1#1 0#6 0#6 0#1 0#1 1#1 0#1
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
    | 3 => mkS 1#1 0#1 1#1 0#1 0#1 1#6 0#6 0#1 1#1 1#1 0#1
             (mkM 0#6 0#6 1#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
    | 4 => mkS 0#1 1#1 0#1 0#1 0#1 1#6 1#6 1#1 1#1 1#1 0#1
             (mkM 1#6 0#6 0#1 1#1 0#1 0#1 1#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
    | 5 => mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 1#1 0#1 1#1 0#1
             (mkM 1#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 1#1 0xDEADBEEF#32 0xF#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0x40000000#32 0#1 0xDEADBEEF#32 0xF#4)
    | 6 => mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 0#1 0#1 1#1
             (mkM 1#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
    | _ => mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 0#1 1#1 0#1
             (mkM 1#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
             (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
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
  have hRun : ∀ k, crossbarWrRun crossbarWrResetState inputs k = exp k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change (crossbarWrStepSpec (crossbarWrRun crossbarWrResetState inputs m) (inputs m)).1 = _
      rw [ih]; clear ih
      by_cases hm : m < 7
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
           slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
           bSimpleSliceSpec, wSkidSliceSpec, crossbarWrResetState, crossbarWrMasterResetState,
           wrMasterWResetState, slaveRespFifoResetState, masterFifoResetState,
           exp, inputs, idleIn, reqIn, rspIn, drainIn, mkS, mkM];
         simp only [hG, hMod0]; rfl)
      · have hIn : inputs m = idleIn := by
          simp [inputs, show m ≠ 0 by omega, show ¬(m ≤ 4) by omega,
            show m ≠ 5 by omega, show m ≠ 6 by omega]
        have hExpM : exp m =
            mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 0#1 1#1 0#1
              (mkM 1#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ m by omega)
          rw [Nat.add_comm]; rfl
        have hExpS : exp (m + 1) =
            mkS 0#1 0#1 0#1 0#1 0#1 1#6 1#6 0#1 0#1 1#1 0#1
              (mkM 1#6 1#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4)
              (mkM 0#6 0#6 0#1 0#1 1#1 1#1 0#1 0#32 0#1 0#32 0#4) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ m by omega)
          rw [show 7 + d + 1 = d + 8 by omega]; rfl
        rw [hIn, hExpM, hExpS]
        dsimp only [crossbarWrStepSpec, crossbarWrMasterSpec, crossbarAddrWrSpec,
          slaveRespFifoSpec, masterFifoSpec, arbiter1StepSpec, addrSimpleSliceSpec,
          bSimpleSliceSpec, wSkidSliceSpec, idleIn, mkS, mkM]
        simp only [hG]; rfl
  have hNoRst : ∀ k, (inputs k).rst = 0#1 := by
    intro k; dsimp only [inputs]; repeat (first | rfl | split)
  have hSingle : ∀ k,
      (wrActiveTxn (stAt k) > 0 ∨ (stAt k).sWCtl.w_select_valid_reg = 1#1 ∨
       (stAt k).sAddr.m_wc_valid_reg = 1#1 ∨ (stAt k).sAddr.m_axil_avalid_reg = 1#1 ∨
       (stAt k).m0.arb.grant_reg = 1#1 ∨ (stAt k).m1.arb.grant_reg = 1#1) →
      (stAt k).sAddr.state_reg = 0#1 → (stAt k).sAddr.s_axil_aready_reg = 0#1 →
      (inputs k).s.aw.valid = 0#1 := by
    intro k; rw [hStEq k, hRun k]
    by_cases hk : k < 7
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
        dsimp only [wrActiveTxn, sFifoCount, sRegWrCount, exp, inputs, idleIn, reqIn, rspIn,
          drainIn, mkS, mkM, crossbarWrResetState, crossbarWrMasterResetState,
          wrMasterWResetState, slaveRespFifoResetState]
        decide
    · have hIn : inputs k = idleIn := by
        simp [inputs, show k ≠ 0 by omega, show ¬(k ≤ 4) by omega,
          show k ≠ 5 by omega, show k ≠ 6 by omega]
      rw [hIn]; intro _ _ _; rfl
  have hNoUnsol0 : ∀ k, (stAt k).m0.fifo.fifo_wr_ptr_reg = (stAt k).m0.fifo.fifo_rd_ptr_reg →
      (inputs k).m0.b.valid = 0#1 := by
    intro k; rw [hStEq k, hRun k]
    by_cases hk : k < 7
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
        dsimp only [exp, inputs, idleIn, reqIn, rspIn, drainIn, mkS, mkM, crossbarWrResetState,
          crossbarWrMasterResetState, masterFifoResetState]
        decide
    · have hIn : inputs k = idleIn := by
        simp [inputs, show k ≠ 0 by omega, show ¬(k ≤ 4) by omega,
          show k ≠ 5 by omega, show k ≠ 6 by omega]
      rw [hIn]; intro _; rfl
  have hNoUnsol1 : ∀ k, (stAt k).m1.fifo.fifo_wr_ptr_reg = (stAt k).m1.fifo.fifo_rd_ptr_reg →
      (inputs k).m1.b.valid = 0#1 := by
    intro k _; dsimp only [inputs]; repeat (first | rfl | split)
  refine ⟨rfl, by rw [hOutEq 4, hRun 4]; rfl, rfl, by rw [hOutEq 4, hRun 4]; rfl,
          by rw [hOutEq 4, hRun 4]; rfl, by rw [hOutEq 5, hRun 5]; rfl,
          by rw [hOutEq 6, hRun 6]; rfl, fun t => ?_⟩
  exact qCrossbarWr_single_outstanding_immune inputs hNoRst hSingle hNoUnsol0 hNoUnsol1 t

/-! ## 5. Top-Level `qCrossbar` Combined `P1-5` Conservation Headline (`<= std3`) -/

/-- **Combined Top-Level Master-FIFO + `W`-Channel Conservation (`qCrossbar`, `619` FF,
`<= std3`)**:
Lifts both `qCrossbarRd_master_fifo_conservation_trace` and
`qCrossbarWr_master_fifo_and_w_conservation_trace` to the composite `qCrossbar` module via
`qCrossbar_stateAt_decomposes` / `qCrossbar_outAt_decomposes`. -/
theorem qCrossbar_master_and_w_conservation_trace (inputs : Nat → CrossbarIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hRdDQ : ∀ k,
      rdDecerrMasterQuiet
        (CrossbarState.ofQ
          (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).rd
        (crossbarInToRd (inputs k)))
    (hWrDQ : ∀ k,
      wrDecerrMasterQuiet
        (CrossbarState.ofQ
          (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).wr
        (crossbarInToWr (inputs k)))
    (hWSafe : ∀ k,
      wrWReadySafe
        (CrossbarState.ofQ
          (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).wr)
    (hNoUnsolRd0 : ∀ k,
      let st := (CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).rd
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.r.valid = 0#1)
    (hNoUnsolRd1 : ∀ k,
      let st := (CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).rd
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.r.valid = 0#1)
    (hNoUnsolWr0 : ∀ k,
      let st := (CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).wr
      st.m0.fifo.fifo_wr_ptr_reg = st.m0.fifo.fifo_rd_ptr_reg → (inputs k).m0.b.valid = 0#1)
    (hNoUnsolWr1 : ∀ k,
      let st := (CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)).wr
      st.m1.fifo.fifo_wr_ptr_reg = st.m1.fifo.fifo_rd_ptr_reg → (inputs k).m1.b.valid = 0#1)
    (t : Nat) :
    let st (k : Nat) := CrossbarState.ofQ
      (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
    let out (k : Nat) := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
    mFifoCount (st t).rd.m0.fifo ≤ 17 ∧ mFifoCount (st t).rd.m1.fifo ≤ 17 ∧
    mFifoCount (st t).wr.m0.fifo ≤ 17 ∧ mFifoCount (st t).wr.m1.fifo ≤ 17 ∧
    ((out t).s.wready = 1#1 →
      (st t).wr.sWCtl.w_select_valid_reg = 1#1 ∨ (st t).wr.sWCtl.w_drop_reg = 1#1) ∧
    countHandshakes (fun k => (inputs k).s.w.valid == 1#1 && (out k).s.wready == 1#1) t =
      countHandshakes
        (fun k => (inputs k).s.w.valid == 1#1 && (st k).wr.sWCtl.w_drop_reg == 1#1) t +
      wSkidCount (st t).wr.m0.reg.w +
      countHandshakes (fun k => (out k).m0.w.valid == 1#1 && (inputs k).m0.wready == 1#1) t +
      wSkidCount (st t).wr.m1.reg.w +
      countHandshakes (fun k => (out k).m1.w.valid == 1#1 && (inputs k).m1.wready == 1#1) t := by
  have hStD : ∀ k,
      CrossbarState.ofQ (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k) =
      { wr := CrossbarWrState.ofQ (qCrossbarWr.stateAt crossbarWrResetState.toQ
          (fun i => (crossbarInToWr (inputs i)).toQ) k)
      , rd := CrossbarRdState.ofQ (qCrossbarRd.stateAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (inputs i)).toQ) k) } :=
    fun k => qCrossbar_stateAt_decomposes crossbarResetState inputs k
  have hOutD : ∀ k,
      CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) k) =
      combineCrossbarOut
        (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
          (fun i => (crossbarInToWr (inputs i)).toQ) k))
        (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
          (fun i => (crossbarInToRd (inputs i)).toQ) k)) :=
    fun k => qCrossbar_outAt_decomposes crossbarResetState inputs k
  have hRd := qCrossbarRd_master_fifo_conservation_trace (fun i => crossbarInToRd (inputs i))
    hNoRst (fun k => by simpa [hStD k] using hRdDQ k)
    (fun k => by simpa [hStD k, crossbarInToRd] using hNoUnsolRd0 k)
    (fun k => by simpa [hStD k, crossbarInToRd] using hNoUnsolRd1 k) t
  have hWr := qCrossbarWr_master_fifo_and_w_conservation_trace (fun i => crossbarInToWr (inputs i))
    hNoRst (fun k => by simpa [hStD k] using hWrDQ k)
    (fun k => by simpa [hStD k] using hWSafe k)
    (fun k => by simpa [hStD k, crossbarInToWr] using hNoUnsolWr0 k)
    (fun k => by simpa [hStD k, crossbarInToWr] using hNoUnsolWr1 k) t
  dsimp only at hRd hWr ⊢
  have hC1 := countHandshakes_congr_cc
    (fun k => (inputs k).s.w.valid == 1#1 &&
      (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.wready == 1#1)
    (fun k => (crossbarInToWr (inputs k)).s.w.valid == 1#1 &&
      (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).s.wready == 1#1)
    (fun k => by rw [hOutD k]; rfl) t
  have hC2 := countHandshakes_congr_cc
    (fun k => (inputs k).s.w.valid == 1#1 &&
      (CrossbarState.ofQ (qCrossbar.stateAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).wr.sWCtl.w_drop_reg == 1#1)
    (fun k => (crossbarInToWr (inputs k)).s.w.valid == 1#1 &&
      (CrossbarWrState.ofQ (qCrossbarWr.stateAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).sWCtl.w_drop_reg == 1#1)
    (fun k => by rw [hStD k]; rfl) t
  have hC3 := countHandshakes_congr_cc
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).m0.w.valid == 1#1 && (inputs k).m0.wready == 1#1)
    (fun k => (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).m0.w.valid == 1#1 &&
      (crossbarInToWr (inputs k)).m0.wready == 1#1)
    (fun k => by rw [hOutD k]; rfl) t
  have hC4 := countHandshakes_congr_cc
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).m1.w.valid == 1#1 && (inputs k).m1.wready == 1#1)
    (fun k => (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).m1.w.valid == 1#1 &&
      (crossbarInToWr (inputs k)).m1.wready == 1#1)
    (fun k => by rw [hOutD k]; rfl) t
  rw [hStD t, hOutD t, hC1, hC2, hC3, hC4]
  exact ⟨hRd.1, hRd.2.1, hWr.1, hWr.2.1, hWr.2.2.2.1, hWr.2.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWrConservation
