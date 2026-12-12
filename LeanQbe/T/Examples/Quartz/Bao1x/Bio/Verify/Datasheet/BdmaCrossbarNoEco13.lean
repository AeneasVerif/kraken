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
# Baochip-1x BIO Crossbar `noEco13` Read-Backpressure Compatibility Wrappers
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13`)

Thin `<= std3` compatibility bridge expressing S6a's `rdNoEco13Backpressure` crossbar theorems
(`qCrossbarRd_unmapped_decerr_trace_safe`, `qCrossbarRd_req_rsp_conservation_trace_safe`,
`qCrossbar_req_rsp_conservation_trace_safe`, `qCrossbarRd_single_outstanding_immune`) in terms of
the output-level predicate `noEco13RdBackpressure` / `noEco13Crossbar`
(`out.s.r.valid = 1#1 → s.rready = 1#1`).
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

private theorem noEco13Rd_to_rdNoEco13 (inputs : Nat → CrossbarRdIn)
    (h : noEco13RdBackpressure inputs) (k : Nat) :
    let st := CrossbarRdState.ofQ
      (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)
    rdNoEco13Backpressure st.sReg (inputs k).s.rready := by
  dsimp only
  intro ⟨_, hv, hr0⟩
  have hStep := congrArg Prod.snd
    (qCrossbarRd_step_eq
      (CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k))
      (inputs k))
  dsimp only at hStep
  have hOutV :
      (CrossbarRdOut.ofQ
        (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) k)).s.r.valid =
      1#1 := by
    simp only [qseq_outAt_eq]
    rw [← CrossbarRdState.toQ_ofQ (qCrossbarRd.stateAt _ _ k), hStep]
    exact hv
  have hr1 := h k hOutV
  rw [hr1] at hr0
  exact absurd hr0 (by decide)

private theorem noEco13Crossbar_toRd (inputs : Nat → CrossbarIn)
    (h : noEco13Crossbar inputs) :
    noEco13RdBackpressure (fun i => crossbarInToRd (inputs i)) := by
  intro k hv
  apply h k
  rw [qCrossbar_outAt_decomposes crossbarResetState inputs k]
  exact hv

private theorem noEco13Crossbar_to_rdNoEco13 (inputs : Nat → CrossbarIn)
    (h : noEco13Crossbar inputs) (k : Nat) :
    let st := CrossbarState.ofQ
      (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
    rdNoEco13Backpressure st.rd.sReg (inputs k).s.rready := by
  dsimp only
  rw [qCrossbar_stateAt_decomposes crossbarResetState inputs k]
  exact noEco13Rd_to_rdNoEco13 (fun i => crossbarInToRd (inputs i))
    (noEco13Crossbar_toRd inputs h) k

/-- **All-Trace Unmapped Read `DECERR` Safety Under `noEco13RdBackpressure` (`<= std3`):**
Delegates directly to S6a's `qCrossbarRd_unmapped_decerr_trace_safe`. -/
theorem qCrossbarRd_unmapped_decerr_trace_noEco13 (inputs : Nat → CrossbarRdIn)
    (hUnmapped : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hNoEco : noEco13RdBackpressure inputs)
    (t : Nat) :
    let out := CrossbarRdOut.ofQ
      (qCrossbarRd.outAt crossbarRdResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.ar.valid = 0#1 ∧
    out.m1.ar.valid = 0#1 ∧
    (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32) :=
  qCrossbarRd_unmapped_decerr_trace_safe inputs hUnmapped (noEco13Rd_to_rdNoEco13 inputs hNoEco) t

/-- **Composite `qCrossbar` Unmapped `DECERR` Under `noEco13Crossbar` (`<= std3`):**
Separates write `DECERR` (unconditional via `qCrossbarWr_unmapped_decerr_trace`) and read `DECERR`
(via `qCrossbarRd_unmapped_decerr_trace_safe`). -/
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
    dsimp only; rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]; exact hWr
  · intro hUnmRd hNoEco t
    have hRd := qCrossbarRd_unmapped_decerr_trace_noEco13 (fun i => crossbarInToRd (inputs i))
      hUnmRd (noEco13Crossbar_toRd inputs hNoEco) t
    dsimp only; rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]; exact hRd

/-- **All-Trace Read 1-Request-Yields-1-Response Conservation Under `noEco13RdBackpressure`
(`<= std3`):** delegates directly to S6a's `qCrossbarRd_req_rsp_conservation_trace_safe`. -/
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
      countHandshakes (fun k => (out k).s.r.valid == 1#1 && (inputs k).s.rready == 1#1) t :=
  qCrossbarRd_req_rsp_conservation_trace_safe inputs hNoRst hStable
    (noEco13Rd_to_rdNoEco13 inputs hNoEco) t

/-- **Composite `qCrossbar` 1:1 Request-Response Conservation Under `noEco13Crossbar` (`<= std3`):**
delegates directly to S6a's `qCrossbar_req_rsp_conservation_trace_safe`. -/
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
      countHandshakes (fun k => (out k).s.b.valid == 1#1 && (inputs k).s.bready == 1#1) t :=
  qCrossbar_req_rsp_conservation_trace_safe inputs hNoRst hStable
    (noEco13Crossbar_to_rdNoEco13 inputs hNoEco) t

/-- **Single-Outstanding Immunity to Silicon Erratum R95 P0-10 Under `noEco13RdBackpressure`
(`<= std3`):** delegates directly to S6a's `qCrossbarRd_single_outstanding_immune`. -/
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
    rdDecerrMasterQuiet st (inputs t) :=
  qCrossbarRd_single_outstanding_immune inputs hNoRst (noEco13Rd_to_rdNoEco13 inputs hNoEco)
    hSingle hNoUnsol0 hNoUnsol1 t

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.BdmaCrossbarNoEco13
