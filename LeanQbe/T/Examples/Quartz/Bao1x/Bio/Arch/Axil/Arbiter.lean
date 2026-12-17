/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.PriorityEncoder
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO AXI4-Lite 1-Port Blocking Arbiter
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter`)

Quartz model of `arbiter.v` specialised to the `/axil_demux` silicon parameters:
- `PORTS = 1`
- `ARB_TYPE_ROUND_ROBIN = 1`
- `ARB_BLOCK = 1`
- `ARB_BLOCK_ACK = 1`
- `ARB_LSB_HIGH_PRIORITY = 1`

Instantiated 4 times inside `/axil_demux` (`m_ifaces_{0,1}__a_arb_inst` in both
`axil_crossbar_rd_inst` and `axil_crossbar_wr_inst`).

## Reset & Fabricated State (`3` FF)
- Reset style: **synchronous active-high `rst`** (`always @(posedge clk) if (rst)`),
  clearing `grant_reg`, `grant_valid_reg`, and `grant_encoded_reg` to `0`.
- Synthesis removal: `mask_reg` (`1` bit in RTL) is identically `0` because
  `{1{1'b1}} << (idx + 1)` truncates to `1'b0` in 1-bit width, and reset clears it to `0`.
  Synthesis removes `mask_reg`, leaving the `3` fabricated flops listed in `ff_inventory.txt`.
- `grant_encoded_reg` (`1` bit) is retained in silicon because it holds its previous value
  while `grant_valid_reg && !(grant_reg && acknowledge)` is asserted.

Provides `stepArbiter1`, `qArbiter1`, `qArbiter1_wf`, state-size lemma, and functional
handshake/blocking/reachability theorems (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.PriorityEncoder
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Single-cycle next-state + Moore output step for the 1-port blocking-ack `arbiter` (`3` FF).
Calls `priorityEncoder1Body` for unmasked request decoding (`mask_reg = 0` for `PORTS = 1`). -/
@[expose] def stepArbiter1 {var fn}
    (st : QExpr var fn Arbiter1State.qtype)
    (inp : QExpr var fn Arbiter1In.qtype) :
    QEExpr var fn (.pair Arbiter1State.qtype Arbiter1Out.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let pe := $priorityEncoder1Body({ input_unencoded := i.request : PriorityEncoder1In })
    let blocked := s.grant_valid_reg && !(s.grant_reg && i.acknowledge)
    let gNext := if blocked then s.grant_reg
                 else if pe.output_valid then pe.output_unencoded
                 else false
    let gvNext := if blocked then s.grant_valid_reg else pe.output_valid
    let geNext := if blocked then s.grant_encoded_reg
                  else if pe.output_valid then pe.output_encoded
                  else false
    let nxt : Arbiter1State :=
      if i.rst then default
      else { grant_reg := gNext, grant_valid_reg := gvNext, grant_encoded_reg := geNext }
    let out : Arbiter1Out :=
      { grant := s.grant_reg, grant_valid := s.grant_valid_reg,
        grant_encoded := s.grant_encoded_reg }
    (nxt, out))

/-- Standalone `QSeqModule` for `arbiter` (`PORTS = 1`, `3` FF, sync active-high `rst`). -/
@[expose] def qArbiter1 :
    QSeqModule Arbiter1In.qtype Arbiter1State.qtype Arbiter1Out.qtype :=
  mkSeq "arbiter_PORTS1_RR1_BLK1_ACK1_LSB1" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepArbiter1(st, inp))

/-- PHOAS well-formedness certificate for `qArbiter1` (`<= std3`). -/
theorem qArbiter1_wf : qArbiter1.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Fabricated state bitwidth of `qArbiter1` (`3` FF). -/
theorem qArbiter1_state_size : Arbiter1State.qtype.size = 3 := rfl

/-- Functional step equation for `qArbiter1`. -/
@[expose] def arbiter1StepSpec (st : Arbiter1State) (inp : Arbiter1In) :
    Arbiter1State × Arbiter1Out :=
  let out : Arbiter1Out :=
    { grant := st.grant_reg, grant_valid := st.grant_valid_reg,
      grant_encoded := st.grant_encoded_reg }
  if inp.rst == 1#1 then
    ({ grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }, out)
  else
    let blocked :=
      (st.grant_valid_reg == 1#1) && !((st.grant_reg == 1#1) && (inp.acknowledge == 1#1))
    let nxt : Arbiter1State :=
      if blocked then st
      else { grant_reg := inp.request, grant_valid_reg := inp.request, grant_encoded_reg := 0#1 }
    (nxt, out)

/-- Exact equivalence between `qArbiter1.stepFn` and `arbiter1StepSpec` over all 64 state/input
combinations. -/
theorem qArbiter1_step_eq (st : Arbiter1State) (inp : Arbiter1In) :
    let res := qArbiter1.stepFn (Arbiter1State.toQ st) (Arbiter1In.toQ inp)
    (Arbiter1State.ofQ res.1, Arbiter1Out.ofQ res.2) = arbiter1StepSpec st inp := by
  rcases st with ⟨g, gv, ge⟩
  rcases inp with ⟨rst, req, ack⟩
  rcases bv1_cases g with rfl | rfl <;>
    rcases bv1_cases gv with rfl | rfl <;>
    rcases bv1_cases ge with rfl | rfl <;>
    rcases bv1_cases rst with rfl | rfl <;>
    rcases bv1_cases req with rfl | rfl <;>
    rcases bv1_cases ack with rfl | rfl <;>
    (dsimp only [qArbiter1, mkSeq, stepArbiter1, priorityEncoder1Body, arbiter1StepSpec,
      Arbiter1State.toQ, Arbiter1State.ofQ, Arbiter1In.toQ, Arbiter1Out.ofQ,
      QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QUnop.interp, QBinop.interp,
      Arbiter1State.qtype, Arbiter1Out.qtype, PriorityEncoder1In.qtype, PriorityEncoder1Out.qtype];
     simp only [quartz_simp]; rfl)

/-- Synchronous reset clears all 3 arbiter flops to `0`. -/
theorem qArbiter1_reset (st : Arbiter1State) (req ack : BitVec 1) :
    Arbiter1State.ofQ
      (qArbiter1.stepFn (Arbiter1State.toQ st)
        (Arbiter1In.toQ { rst := 1#1, request := req, acknowledge := ack })).1 =
    { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 } := by
  have h := qArbiter1_step_eq st { rst := 1#1, request := req, acknowledge := ack }
  simpa [arbiter1StepSpec] using congrArg Prod.fst h

/-- Blocking invariant: an active, unacknowledged grant holds steady regardless of `request`. -/
theorem qArbiter1_holds_until_ack (st : Arbiter1State) (req ack : BitVec 1)
    (hgv : st.grant_valid_reg = 1#1) (hnoack : ¬(st.grant_reg = 1#1 ∧ ack = 1#1)) :
    Arbiter1State.ofQ
      (qArbiter1.stepFn (Arbiter1State.toQ st)
        (Arbiter1In.toQ { rst := 0#1, request := req, acknowledge := ack })).1 = st := by
  have h := congrArg Prod.fst <|
    qArbiter1_step_eq st { rst := 0#1, request := req, acknowledge := ack }
  rcases st with ⟨g, gv, ge⟩
  dsimp only at h hgv hnoack ⊢; subst hgv; rw [h]
  rcases bv1_cases g with rfl | rfl <;> rcases bv1_cases ack with rfl | rfl <;>
    first | rfl | exact absurd ⟨rfl, rfl⟩ hnoack

/-- Reachable invariant: `grant_encoded_reg = 0` and `grant_reg = grant_valid_reg` are preserved
from reset on every step. -/
theorem qArbiter1_inv_preserved (st : Arbiter1State) (inp : Arbiter1In)
    (hge : st.grant_encoded_reg = 0#1) (hggv : st.grant_reg = st.grant_valid_reg) :
    let nxt := Arbiter1State.ofQ (qArbiter1.stepFn (Arbiter1State.toQ st) (Arbiter1In.toQ inp)).1
    nxt.grant_encoded_reg = 0#1 ∧ nxt.grant_reg = nxt.grant_valid_reg := by
  have h := congrArg Prod.fst (qArbiter1_step_eq st inp)
  simp only at h ⊢
  rw [h]
  rcases st with ⟨g, gv, ge⟩
  rcases inp with ⟨rst, req, ack⟩
  simp only at hge hggv
  subst hge; subst hggv
  rcases bv1_cases g with rfl | rfl <;>
    rcases bv1_cases rst with rfl | rfl <;>
    rcases bv1_cases req with rfl | rfl <;>
    rcases bv1_cases ack with rfl | rfl <;> simp [arbiter1StepSpec]

/-- Multi-cycle reachability: starting from reset, `grant_encoded_reg = 0` and
`grant_reg = grant_valid_reg` hold at every cycle `t` for arbitrary input sequences. -/
theorem qArbiter1_trace_inv (inputs : Nat → Arbiter1In) (t : Nat) :
    let s0 : Arbiter1State := { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 }
    let st := Arbiter1State.ofQ
      (qArbiter1.stateAt (Arbiter1State.toQ s0) (fun k => Arbiter1In.toQ (inputs k)) t)
    st.grant_encoded_reg = 0#1 ∧ st.grant_reg = st.grant_valid_reg := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp only [qseq_stateAt_succ]
    have hcur := qArbiter1_inv_preserved
      (Arbiter1State.ofQ (qArbiter1.stateAt
        (Arbiter1State.toQ { grant_reg := 0#1, grant_valid_reg := 0#1, grant_encoded_reg := 0#1 })
        (fun i => Arbiter1In.toQ (inputs i)) k))
      (inputs k) ih.1 ih.2
    simpa [Arbiter1State.toQ_ofQ] using hcur

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Arbiter
