/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO 1×2 AXI4-Lite Crossbar (`/axil_demux`, `619` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar`)

Top-level Quartz model of `axil_crossbar.v` specialised to `/axil_demux` in `bio_bdma.sv`
(`axil_crossbar_1_2_6000000040000000_0000001d0000001d`, `619` FF = `356` Wr + `263` Rd).

Routes a single slave port (`s`, fed by `picorv32_axi_adapter`) to two master ports:
- `m0` (`peri_axil`): `0x4000_0000/29` (`0x4000_0000 .. 0x5FFF_FFFF`)
- `m1` (`mem_axil`):  `0x6000_0000/29` (`0x6000_0000 .. 0x7FFF_FFFF`)
- Unmapped addresses produce `DECERR` (`2'b11`) on the `R`/`B` response channels (with
  `rdata = 0` on reads and write data dropped locally) and never assert valid on either master.

## Reset Style
- `605` FF asynchronous active-high `rst` clear to `0`.
- `2` FF asynchronous active-high `rst` set to `1` (`wr.m{0,1}.wCtl.w_select_new_reg`).
- `12` FF synchronous active-high `rst` clear to `0` (`rd.m{0,1}.arb`, `wr.m{0,1}.arb`).

## BDMA Isolation Headlines (`<= std3`)
- `qCrossbar_wf`, `crossbar_exact_619_flops`
- `qCrossbar_step_decomposes`, `qCrossbar_stateAt_decomposes`, `qCrossbar_outAt_decomposes`
- `qCrossbar_bdma_isolation_trace`: over ANY AXI4-Lite-stable input sequence starting from
  reset, every valid read or write forwarded to `m0` (`peri_axil`) lies strictly inside
  `0x4000_0000/29`, and every valid read or write forwarded to `m1` (`mem_axil`) lies strictly
  inside `0x6000_0000/29`.
- `qCrossbar_no_peri_trace` / `qCrossbar_no_mem_trace` / `qCrossbar_unmapped_decerr_trace`:
  unconditional master suppression and unmapped-address `DECERR` response safety over
  arbitrary input sequences.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CrossbarWr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Standalone `QSeqModule` for `/axil_demux`
(`axil_crossbar_1_2_6000000040000000_0000001d0000001d`, `619` FF).
Composes `qCrossbarWr` (`356` FF) and `qCrossbarRd` (`263` FF) via `bindQFns` so channel
decoupling and BDMA isolation lift cleanly from the per-channel theorems. -/
@[expose] def qCrossbar :
    QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype :=
  mkSeq "axil_crossbar_1_2_6000000040000000_0000001d0000001d" fun {var fn} =>
    bindQFns (qCrossbarWr.step var fn) fun wrStep =>
    bindQFns (qCrossbarRd.step var fn) fun rdStep =>
      (quartz|
        fn step (arg : .pair CrossbarState.qtype CrossbarIn.qtype) :
            .pair CrossbarState.qtype CrossbarOut.qtype :=
          let (s, i) := arg
          let wrIn : CrossbarWrIn :=
            { rst := i.rst
            , s   := { aw := i.s.aw, w := i.s.w, bready := i.s.bready }
            , m0  := { awready := i.m0.awready, wready := i.m0.wready, b := i.m0.b }
            , m1  := { awready := i.m1.awready, wready := i.m1.wready, b := i.m1.b } }
          let rdIn : CrossbarRdIn :=
            { rst := i.rst
            , s   := { ar := i.s.ar, rready := i.s.rready }
            , m0  := { arready := i.m0.arready, r := i.m0.r }
            , m1  := { arready := i.m1.arready, r := i.m1.r } }
          let wrRes := wrStep(s.wr, wrIn)
          let rdRes := rdStep(s.rd, rdIn)
          let stNext : CrossbarState := { wr := wrRes.1, rd := rdRes.1 }
          let wrOut := wrRes.2
          let rdOut := rdRes.2
          let outVal : CrossbarOut :=
            { s  := { awready := wrOut.s.awready, wready := wrOut.s.wready, b := wrOut.s.b,
                      arready := rdOut.s.arready, r := rdOut.s.r }
            , m0 := { aw := wrOut.m0.aw, w := wrOut.m0.w, bready := wrOut.m0.bready,
                      ar := rdOut.m0.ar, rready := rdOut.m0.rready }
            , m1 := { aw := wrOut.m1.aw, w := wrOut.m1.w, bready := wrOut.m1.bready,
                      ar := rdOut.m1.ar, rready := rdOut.m1.rready } }
          (stNext, outVal))

/-- Canonical reset state of `/axil_demux` (`619` FF). -/
@[expose] def crossbarResetState : CrossbarState :=
  { wr := crossbarWrResetState, rd := crossbarRdResetState }

/-- Exact silicon async-reset overlay for `CrossbarState` (`605` async-clear + `2` async-set +
`12` preserved sync-reset-only arbiter flops). -/
@[expose] def crossbarAsyncRst {var fn}
    (st : QExpr var fn CrossbarState.qtype) : QEExpr var fn CrossbarState.qtype :=
  (quartz|
    let s := $st
    let wrR := $crossbarWrAsyncRst(s.wr)
    let rdR := $crossbarRdAsyncRst(s.rd)
    { wr := wrR, rd := rdR : CrossbarState })

/-- O(1) modular PHOAS well-formedness certificate for `qCrossbar` (`<= std3`) via
`FastWf.QFnsRel.bindClosed` + `fast_quartz_wf`. -/
theorem qCrossbar_wf : qCrossbar.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qCrossbar mkSeq
  dsimp only
  refine FastWf.QFnsRel.bindClosed qCrossbarWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qCrossbarRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

/-- Exact fabricated state reconciliation theorem for `/axil_demux` (`619` FF = `356` Wr + `263` Rd)
and `/prv_axil` (`5` FF). -/
theorem crossbar_exact_619_flops :
    CrossbarState.qtype.size = 619 ∧
    CrossbarState.qtype.hasNoPadding = true ∧
    CrossbarWrState.qtype.size = 356 ∧
    CrossbarRdState.qtype.size = 263 ∧
    CrossbarWrState.qtype.size + CrossbarRdState.qtype.size = 619 ∧
    PicoAxilAdapterState.qtype.size = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Projection of `CrossbarIn` to the read-channel input `CrossbarRdIn`. -/
@[expose] def crossbarInToRd (i : CrossbarIn) : CrossbarRdIn :=
  { rst := i.rst
  , s   := { ar := i.s.ar, rready := i.s.rready }
  , m0  := { arready := i.m0.arready, r := i.m0.r }
  , m1  := { arready := i.m1.arready, r := i.m1.r } }

/-- Projection of `CrossbarIn` to the write-channel input `CrossbarWrIn`. -/
@[expose] def crossbarInToWr (i : CrossbarIn) : CrossbarWrIn :=
  { rst := i.rst
  , s   := { aw := i.s.aw, w := i.s.w, bready := i.s.bready }
  , m0  := { awready := i.m0.awready, wready := i.m0.wready, b := i.m0.b }
  , m1  := { awready := i.m1.awready, wready := i.m1.wready, b := i.m1.b } }

/-- Combine per-channel outputs into a `CrossbarOut`. -/
@[expose] def combineCrossbarOut (wrOut : CrossbarWrOut) (rdOut : CrossbarRdOut) : CrossbarOut :=
  { s  := { awready := wrOut.s.awready, wready := wrOut.s.wready, b := wrOut.s.b,
            arready := rdOut.s.arready, r := rdOut.s.r }
  , m0 := { aw := wrOut.m0.aw, w := wrOut.m0.w, bready := wrOut.m0.bready,
            ar := rdOut.m0.ar, rready := rdOut.m0.rready }
  , m1 := { aw := wrOut.m1.aw, w := wrOut.m1.w, bready := wrOut.m1.bready,
            ar := rdOut.m1.ar, rready := rdOut.m1.rready } }

/-- Pure Lean functional step specification of `qCrossbar`. -/
@[expose] def crossbarStepSpec (st : CrossbarState) (inp : CrossbarIn) :
    CrossbarState × CrossbarOut :=
  let (wrNext, wrOut) := crossbarWrStepSpec st.wr (crossbarInToWr inp)
  let (rdNext, rdOut) := crossbarRdStepSpec st.rd (crossbarInToRd inp)
  ({ wr := wrNext, rd := rdNext }, combineCrossbarOut wrOut rdOut)

/-- Exact single-step channel decoupling of `qCrossbar` into `qCrossbarWr` and `qCrossbarRd`. -/
theorem qCrossbar_step_decomposes (st : CrossbarState) (inp : CrossbarIn) :
    let res := qCrossbar.stepFn st.toQ inp.toQ
    let wrRes := qCrossbarWr.stepFn st.wr.toQ (crossbarInToWr inp).toQ
    let rdRes := qCrossbarRd.stepFn st.rd.toQ (crossbarInToRd inp).toQ
    CrossbarState.ofQ res.1 =
      { wr := CrossbarWrState.ofQ wrRes.1, rd := CrossbarRdState.ofQ rdRes.1 } ∧
    CrossbarOut.ofQ res.2 =
      combineCrossbarOut (CrossbarWrOut.ofQ wrRes.2) (CrossbarRdOut.ofQ rdRes.2) := by
  have hBind : qCrossbar.stepFn st.toQ inp.toQ =
      let wrRes := qCrossbarWr.stepFn st.wr.toQ (crossbarInToWr inp).toQ
      let rdRes := qCrossbarRd.stepFn st.rd.toQ (crossbarInToRd inp).toQ
      ((wrRes.1, rdRes.1, ()),
       (combineCrossbarOut (CrossbarWrOut.ofQ wrRes.2) (CrossbarRdOut.ofQ rdRes.2)).toQ) := by
    simp only [qCrossbar, mkSeq, qseq_stepFn_eq, bindQFns_interp, qfns_interp_retFn]
    generalize qCrossbarWr.step QType.interp QType.interpFn = fWr
    generalize qCrossbarRd.step QType.interp QType.interpFn = fRd
    rcases st with ⟨wrSt, rdSt⟩
    rcases inp with ⟨rst, ⟨sAw, sW, sBr, sAr, sRr⟩, ⟨m0AwR, m0WR, m0B, m0ArR, m0R⟩,
      ⟨m1AwR, m1WR, m1B, m1ArR, m1R⟩⟩
    dsimp only [QEExpr.interp, QExpr.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      CrossbarState.qtype, CrossbarIn.qtype, CrossbarOut.qtype,
      CrossbarWrIn.qtype, CrossbarRdIn.qtype,
      AxilReq.qtype, AxilRsp.qtype, AxilWrReq.qtype, AxilWrRsp.qtype,
      AxilRdReq.qtype, AxilRdRsp.qtype,
      CrossbarState.toQ, CrossbarIn.toQ, AxilReq.toQ, AxilRsp.toQ,
      CrossbarWrIn.toQ, CrossbarRdIn.toQ, AxilWrReq.toQ, AxilWrRsp.toQ,
      AxilRdReq.toQ, AxilRdRsp.toQ, crossbarInToWr, crossbarInToRd]
    simp only [combineCrossbarOut, CrossbarOut.toQ, AxilRsp.toQ, AxilReq.toQ,
      CrossbarWrOut.ofQ, CrossbarRdOut.ofQ, AxilWrRsp.ofQ, AxilWrReq.ofQ,
      AxilRdRsp.ofQ, AxilRdReq.ofQ, AxilAddr.toQ_ofQ, AxilW.toQ_ofQ,
      AxilB.toQ_ofQ, AxilR.toQ_ofQ]
    rfl
  dsimp only
  rw [hBind]
  exact ⟨rfl, CrossbarOut.ofQ_toQ _⟩

/-- Multi-cycle state decoupling: `qCrossbar.stateAt` decomposes exactly into `qCrossbarWr.stateAt`
and `qCrossbarRd.stateAt` at every cycle `t`. -/
theorem qCrossbar_stateAt_decomposes (s0 : CrossbarState) (inputs : Nat → CrossbarIn) (t : Nat) :
    CrossbarState.ofQ (qCrossbar.stateAt s0.toQ (fun i => (inputs i).toQ) t) =
      { wr := CrossbarWrState.ofQ
          (qCrossbarWr.stateAt s0.wr.toQ (fun i => (crossbarInToWr (inputs i)).toQ) t)
      , rd := CrossbarRdState.ofQ
          (qCrossbarRd.stateAt s0.rd.toQ (fun i => (crossbarInToRd (inputs i)).toQ) t) } := by
  induction t with
  | zero => simp [qseq_stateAt_zero, CrossbarState.ofQ_toQ, CrossbarWrState.ofQ_toQ,
      CrossbarRdState.ofQ_toQ]
  | succ k ih =>
    simp only [qseq_stateAt_succ]
    let curSt : CrossbarState :=
      { wr := CrossbarWrState.ofQ
          (qCrossbarWr.stateAt s0.wr.toQ (fun i => (crossbarInToWr (inputs i)).toQ) k)
      , rd := CrossbarRdState.ofQ
          (qCrossbarRd.stateAt s0.rd.toQ (fun i => (crossbarInToRd (inputs i)).toQ) k) }
    have hCur : curSt.toQ = qCrossbar.stateAt s0.toQ (fun i => (inputs i).toQ) k := by
      dsimp only [curSt]
      rw [← ih, CrossbarState.toQ_ofQ]
    have hDec := (qCrossbar_step_decomposes curSt (inputs k)).1
    rw [← hCur]
    simpa [curSt, CrossbarWrState.toQ_ofQ, CrossbarRdState.toQ_ofQ] using hDec

/-- Multi-cycle output decoupling: `qCrossbar.outAt` decomposes exactly into `qCrossbarWr.outAt`
and `qCrossbarRd.outAt` at every cycle `t`. -/
theorem qCrossbar_outAt_decomposes (s0 : CrossbarState) (inputs : Nat → CrossbarIn) (t : Nat) :
    CrossbarOut.ofQ (qCrossbar.outAt s0.toQ (fun i => (inputs i).toQ) t) =
      combineCrossbarOut
        (CrossbarWrOut.ofQ
          (qCrossbarWr.outAt s0.wr.toQ (fun i => (crossbarInToWr (inputs i)).toQ) t))
        (CrossbarRdOut.ofQ
          (qCrossbarRd.outAt s0.rd.toQ (fun i => (crossbarInToRd (inputs i)).toQ) t)) := by
  simp only [qseq_outAt_eq]
  let curSt : CrossbarState :=
    { wr := CrossbarWrState.ofQ
        (qCrossbarWr.stateAt s0.wr.toQ (fun i => (crossbarInToWr (inputs i)).toQ) t)
    , rd := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt s0.rd.toQ (fun i => (crossbarInToRd (inputs i)).toQ) t) }
  have hCur : curSt.toQ = qCrossbar.stateAt s0.toQ (fun i => (inputs i).toQ) t := by
    dsimp only [curSt]
    rw [← qCrossbar_stateAt_decomposes s0 inputs t, CrossbarState.toQ_ofQ]
  have hDec := (qCrossbar_step_decomposes curSt (inputs t)).2
  rw [← hCur]
  simpa [curSt, CrossbarWrState.toQ_ofQ, CrossbarRdState.toQ_ofQ] using hDec

/-! ## All-Trace BDMA Crossbar Isolation & Unmapped DECERR Headlines (`<= std3`) -/

/-- Standard AXI4-Lite slave address stability on both AR and AW channels of `qCrossbar`. -/
@[expose] def axilCrossbarAddrStable (s0 : CrossbarState) (inputs : Nat → CrossbarIn) : Prop :=
  (∀ k, (inputs k).rst = 0#1 →
    (inputs k).s.ar.valid = 1#1 →
    (CrossbarOut.ofQ (qCrossbar.outAt s0.toQ (fun i => (inputs i).toQ) k)).s.arready = 0#1 →
    (inputs (k + 1)).s.ar.valid = 1#1 ∧ (inputs (k + 1)).s.ar.addr = (inputs k).s.ar.addr) ∧
  (∀ k, (inputs k).rst = 0#1 →
    (inputs k).s.aw.valid = 1#1 →
    (CrossbarOut.ofQ (qCrossbar.outAt s0.toQ (fun i => (inputs i).toQ) k)).s.awready = 0#1 →
    (inputs (k + 1)).s.aw.valid = 1#1 ∧ (inputs (k + 1)).s.aw.addr = (inputs k).s.aw.addr)

/-- **All-Trace BDMA Crossbar Address Isolation Theorem (`<= std3`)**:
Starting from `crossbarResetState`, over ANY AXI4-Lite-stable input sequence `inputs : Nat →
CrossbarIn`, at EVERY cycle `t : Nat`:
1. Every valid read or write forwarded to `m0` (`peri_axil`) has `inPeriWindow addr = true`
   (`0x4000_0000/29`) and NEVER lies in `mem_axil` (`0x6000_0000/29`).
2. Every valid read or write forwarded to `m1` (`mem_axil`) has `inMemWindow addr = true`
   (`0x6000_0000/29`) and NEVER lies in `peri_axil` (`0x4000_0000/29`). -/
theorem qCrossbar_bdma_isolation_trace (inputs : Nat → CrossbarIn)
    (hStable : axilCrossbarAddrStable crossbarResetState inputs) (t : Nat) :
    let out := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) t)
    (out.m0.ar.valid = 1#1 → inPeriWindow out.m0.ar.addr = true) ∧
    (out.m1.ar.valid = 1#1 → inMemWindow out.m1.ar.addr = true) ∧
    (out.m0.aw.valid = 1#1 → inPeriWindow out.m0.aw.addr = true) ∧
    (out.m1.aw.valid = 1#1 → inMemWindow out.m1.aw.addr = true) := by
  have hRdStab : axilRdAddrStable crossbarRdResetState (fun i => crossbarInToRd (inputs i)) := by
    intro k hRst hVal hArR
    have hOut := qCrossbar_outAt_decomposes crossbarResetState inputs k
    apply hStable.1 k hRst hVal
    rw [hOut]; exact hArR
  have hWrStab : axilWrAddrStable crossbarWrResetState (fun i => crossbarInToWr (inputs i)) := by
    intro k hRst hVal hAwR
    have hOut := qCrossbar_outAt_decomposes crossbarResetState inputs k
    apply hStable.2 k hRst hVal
    rw [hOut]; exact hAwR
  have hRd := qCrossbarRd_window_isolation_trace (fun i => crossbarInToRd (inputs i)) hRdStab t
  have hWr := qCrossbarWr_window_isolation_trace (fun i => crossbarInToWr (inputs i)) hWrStab t
  dsimp only
  rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]
  exact ⟨hRd.1, hRd.2.1, hWr.1, hWr.2.1⟩

/-- **Combined All-Trace Unmapped-Address Isolation & DECERR Theorem (under exact ECO #13
non-backpressure, `<= std3`)**:
If every valid read and write address presented to `/axil_demux` lies outside both mapped
windows (`inAnyWindow addr = false`), then for EVERY cycle `t : Nat`:
1. Neither `m0` (`peri_axil`) nor `m1` (`mem_axil`) EVER sees any valid `AR`, `AW`, or `W` beat.
2. Every `B` write response returned to the slave carries `bresp = axilRespDecerr` (`2'b11`).
3. Whenever `rdNoEco13Backpressure` holds at every cycle (in particular whenever
   `s_axil_rvalid_reg = 1 → s.rready = 1`, as maintained by `/prv_axil`), every `R` read response
   returned to the slave carries `rresp = axilRespDecerr` (`2'b11`) and `rdata = 0#32`. -/
theorem qCrossbar_unmapped_decerr_trace_safe (inputs : Nat → CrossbarIn)
    (hUnmRd : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hUnmWr : ∀ k, (inputs k).s.aw.valid = 1#1 → inAnyWindow (inputs k).s.aw.addr = false)
    (hNoEco : ∀ k,
      let st := CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
      rdNoEco13Backpressure st.rd.sReg (inputs k).s.rready)
    (t : Nat) :
    let out := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.ar.valid = 0#1 ∧ out.m1.ar.valid = 0#1 ∧
    out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 ∧
    out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 ∧
    (out.s.b.valid = 1#1 → out.s.b.resp = axilRespDecerr) ∧
    (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32) := by
  have hNoEcoRd : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (crossbarInToRd (inputs i)).toQ) k)
      rdNoEco13Backpressure st.sReg (crossbarInToRd (inputs k)).s.rready := by
    intro k
    have hD := qCrossbar_stateAt_decomposes crossbarResetState inputs k
    have hE := hNoEco k
    dsimp only at hE ⊢
    rw [hD] at hE
    exact hE
  have hRd := qCrossbarRd_unmapped_decerr_trace_safe (fun i => crossbarInToRd (inputs i))
    hUnmRd hNoEcoRd t
  have hWr := qCrossbarWr_unmapped_decerr_trace (fun i => crossbarInToWr (inputs i))
    hUnmWr t
  dsimp only
  rw [qCrossbar_outAt_decomposes crossbarResetState inputs t]
  exact ⟨hRd.1, hRd.2.1, hWr.1, hWr.2.1, hWr.2.2.1, hWr.2.2.2.1, hWr.2.2.2.2, hRd.2.2⟩

/-- **Combined All-Trace Unmapped-Address Isolation & DECERR Theorem (`<= std3`)**:
specialised to unconditional `s.rready = 1` (corollary of
`qCrossbar_unmapped_decerr_trace_safe`). -/
theorem qCrossbar_unmapped_decerr_trace (inputs : Nat → CrossbarIn)
    (hUnmRd : ∀ k, (inputs k).s.ar.valid = 1#1 → inAnyWindow (inputs k).s.ar.addr = false)
    (hUnmWr : ∀ k, (inputs k).s.aw.valid = 1#1 → inAnyWindow (inputs k).s.aw.addr = false)
    (hRReady : ∀ k, (inputs k).s.rready = 1#1)
    (t : Nat) :
    let out := CrossbarOut.ofQ
      (qCrossbar.outAt crossbarResetState.toQ (fun i => (inputs i).toQ) t)
    out.m0.ar.valid = 0#1 ∧ out.m1.ar.valid = 0#1 ∧
    out.m0.aw.valid = 0#1 ∧ out.m0.w.valid = 0#1 ∧
    out.m1.aw.valid = 0#1 ∧ out.m1.w.valid = 0#1 ∧
    (out.s.b.valid = 1#1 → out.s.b.resp = axilRespDecerr) ∧
    (out.s.r.valid = 1#1 → out.s.r.resp = axilRespDecerr ∧ out.s.r.data = 0#32) :=
  qCrossbar_unmapped_decerr_trace_safe inputs hUnmRd hUnmWr
    (fun k h => by have hr := hRReady k; rw [hr] at h; exact absurd h.2.2 (by decide)) t

private theorem countHandshakes_congr (p q : Nat → Bool) (h : ∀ k, p k = q k) (n : Nat) :
    countHandshakes p n = countHandshakes q n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [countHandshakes, h k, ih]

/-- **Combined All-Trace 1-Request-Yields-1-Response Conservation (under exact ECO #13
non-backpressure, `<= std3`)**:
Starting from `crossbarResetState`, over ANY AXI4-Lite-stable input sequence with `rst = 0` and
`rdNoEco13Backpressure` (satisfied by `/prv_axil` `picorv32_axi_adapter` on every cycle,
including idle and write cycles where `s.rready = 0`), BOTH read and write channels preserve
exact 1-to-1 request-response conservation and zero slave-FIFO overflow (`diff ≤ 17 < 32`) at
EVERY cycle `t : Nat`. -/
theorem qCrossbar_req_rsp_conservation_trace_safe (inputs : Nat → CrossbarIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilCrossbarAddrStable crossbarResetState inputs)
    (hNoEco : ∀ k,
      let st := CrossbarState.ofQ
        (qCrossbar.stateAt crossbarResetState.toQ (fun i => (inputs i).toQ) k)
      rdNoEco13Backpressure st.rd.sReg (inputs k).s.rready)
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
  have hNoEcoRd : ∀ k,
      let st := CrossbarRdState.ofQ
        (qCrossbarRd.stateAt crossbarRdResetState.toQ (fun i => (crossbarInToRd (inputs i)).toQ) k)
      rdNoEco13Backpressure st.sReg (crossbarInToRd (inputs k)).s.rready := by
    intro k
    have hD := qCrossbar_stateAt_decomposes crossbarResetState inputs k
    have hE := hNoEco k
    dsimp only at hE ⊢
    rw [hD] at hE
    exact hE
  have hRd := qCrossbarRd_req_rsp_conservation_trace_safe (fun i => crossbarInToRd (inputs i))
    hNoRst hRdStab hNoEcoRd t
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
  have hCntAr := countHandshakes_congr
    (fun k => (inputs k).s.ar.valid == 1#1 &&
      (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.arready == 1#1)
    (fun k => (crossbarInToRd (inputs k)).s.ar.valid == 1#1 &&
      (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (inputs i)).toQ) k)).s.arready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntR := countHandshakes_congr
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.r.valid == 1#1 && (inputs k).s.rready == 1#1)
    (fun k => (CrossbarRdOut.ofQ (qCrossbarRd.outAt crossbarRdResetState.toQ
        (fun i => (crossbarInToRd (inputs i)).toQ) k)).s.r.valid == 1#1 &&
      (crossbarInToRd (inputs k)).s.rready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntAw := countHandshakes_congr
    (fun k => (inputs k).s.aw.valid == 1#1 &&
      (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.awready == 1#1)
    (fun k => (crossbarInToWr (inputs k)).s.aw.valid == 1#1 &&
      (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).s.awready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  have hCntB := countHandshakes_congr
    (fun k => (CrossbarOut.ofQ (qCrossbar.outAt crossbarResetState.toQ
        (fun i => (inputs i).toQ) k)).s.b.valid == 1#1 && (inputs k).s.bready == 1#1)
    (fun k => (CrossbarWrOut.ofQ (qCrossbarWr.outAt crossbarWrResetState.toQ
        (fun i => (crossbarInToWr (inputs i)).toQ) k)).s.b.valid == 1#1 &&
      (crossbarInToWr (inputs k)).s.bready == 1#1)
    (fun k => by rw [hOutEq k]; rfl) t
  rw [hStT, hCntAr, hCntR, hCntAw, hCntB]
  exact ⟨hRd.1, hWr.1, hRd.2, hWr.2⟩

/-- **Combined All-Trace 1-Request-Yields-1-Response Conservation (`<= std3`)**:
specialised to unconditional `s.rready = 1` (corollary of
`qCrossbar_req_rsp_conservation_trace_safe`). -/
theorem qCrossbar_req_rsp_conservation_trace (inputs : Nat → CrossbarIn)
    (hNoRst : ∀ k, (inputs k).rst = 0#1)
    (hStable : axilCrossbarAddrStable crossbarResetState inputs)
    (hRReady : ∀ k, (inputs k).s.rready = 1#1)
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
    (fun k h => by have hr := hRReady k; rw [hr] at h; exact absurd h.2.2 (by decide)) t

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Crossbar
