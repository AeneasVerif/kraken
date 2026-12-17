/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Baochip-1x BIO `cdc_blinded` Quartz Model
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded`)

Cycle-exact, register-exact Quartz architectural specification of the LiteX-generated
acknowledged blinded pulse synchronizer `cdc_blinded` (`baochip-1x` @ `86d5293`,
`rtl/modules/bio_bdma/lib/cdc_blinded.v`), instantiated once in `bio_bdma` as
`ctl_action_ack_cdc` (`clk_a = aclk`, `clk_b = pclk`, `in_a = ctl_action_sync`,
`out_b = ctl_action_sync_ack`).

## Clocking & Reset
- Dual-clock module (`clk_a`, `clk_b`), modeled as discrete independent rising-edge ticks
  (`tick_a`, `tick_b`) with zero physical metastability (analog/timing effects are outside the
  functional RTL model).
- **Synchronous active-high `reset`** in each domain:
  - `clk_a` domain (`tick_a = 1`): `blind` and `ps_toggle_i` synchronously clear to `0` on
    `reset = 1`; `ps_ack_toggle_o_r`, `multiregimpl10`, and `multiregimpl11` have no hardware reset.
  - `clk_b` domain (`tick_b = 1`): `ps_ack_toggle_i` synchronously clears to `0` on `reset = 1`;
    `ps_toggle_o_r`, `multiregimpl00`, and `multiregimpl01` have no hardware reset.
- Because the 6 synchronizer flip-flops have no hardware reset (matching the fabricated RTL),
  callers must account for their initial state; `qCdcBlinded_pulse_handshake` verifies one concrete
  8-tick schedule from `cdcBlindedZeroState` rather than arbitrary `(tick_a, tick_b)` clock ratios.

## State Reconciliation (`9` FF bits)
| RTL register | Clock domain | Width | Netlist FFs |
| :--- | :--- | ---: | ---: |
| `blind` | `clk_a` | 1 | 1 |
| `ps_toggle_i` | `clk_a` | 1 | 1 |
| `ps_ack_toggle_o_r` | `clk_a` | 1 | 1 |
| `multiregimpl10` | `clk_a` | 1 | 1 |
| `multiregimpl11` | `clk_a` | 1 | 1 |
| `ps_ack_toggle_i` | `clk_b` | 1 | 1 |
| `ps_toggle_o_r` | `clk_b` | 1 | 1 |
| `multiregimpl00` | `clk_b` | 1 | 1 |
| `multiregimpl01` | `clk_b` | 1 | 1 |
| **Total** | | **9** | **9** |
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv1_ofBool_eq0)

/-! ## 1. RTL Port & State Schemas (`quartz_struct!`) -/

public section

-- `cdc_blinded` input bundle mirroring RTL ports `(reset, in_a)` plus dual-clock ticks
-- `(tick_a, tick_b)`.
quartz_struct! CdcBlindedIn where
  reset  : BitVec 1
  tick_a : BitVec 1
  tick_b : BitVec 1
  in_a   : BitVec 1

-- `cdc_blinded` output bundle mirroring RTL port `out_b`.
quartz_struct! CdcBlindedOut where
  out_b : BitVec 1

-- `cdc_blinded` fabricated flip-flop state (`9` FF bits exact: `5` in `clk_a`, `4` in `clk_b`).
quartz_struct! CdcBlindedState where
  blind             : BitVec 1
  ps_toggle_i       : BitVec 1
  ps_ack_toggle_o_r : BitVec 1
  multiregimpl10    : BitVec 1
  multiregimpl11    : BitVec 1
  ps_ack_toggle_i   : BitVec 1
  ps_toggle_o_r     : BitVec 1
  multiregimpl00    : BitVec 1
  multiregimpl01    : BitVec 1

/-! ## 2. Quartz Transition Function & Module (`qCdcBlinded`) -/

/-- Dual-clock single-step transition of `cdc_blinded`. -/
@[expose] def stepCdcBlinded {var fn}
    (st : QExpr var fn CdcBlindedState.qtype) (inp : QExpr var fn CdcBlindedIn.qtype) :
    QEExpr var fn (.pair CdcBlindedState.qtype CdcBlindedOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let ps_i := inp.in_a && !st.blind
    let ps_toggle_o := st.multiregimpl01
    let ps_ack_toggle_o := st.multiregimpl11
    let ps_o := ps_toggle_o ^^^ st.ps_toggle_o_r
    let ps_ack_o := ps_ack_toggle_o ^^^ st.ps_ack_toggle_o_r
    let ps_ack_i := ps_o
    -- clk_a domain (5 FF)
    let blind_a :=
      if inp.reset then 0#1
      else if ps_ack_o then 0#1
      else if inp.in_a then 1#1
      else st.blind
    let ps_toggle_i_a :=
      if inp.reset then 0#1
      else if ps_i then !st.ps_toggle_i
      else st.ps_toggle_i
    -- clk_b domain (4 FF)
    let ps_ack_toggle_i_b :=
      if inp.reset then 0#1
      else if ps_ack_i then !st.ps_ack_toggle_i
      else st.ps_ack_toggle_i
    let st_next : CdcBlindedState := {
      blind             := if inp.tick_a then blind_a else st.blind,
      ps_toggle_i       := if inp.tick_a then ps_toggle_i_a else st.ps_toggle_i,
      ps_ack_toggle_o_r := if inp.tick_a then ps_ack_toggle_o else st.ps_ack_toggle_o_r,
      multiregimpl10    := if inp.tick_a then st.ps_ack_toggle_i else st.multiregimpl10,
      multiregimpl11    := if inp.tick_a then st.multiregimpl10 else st.multiregimpl11,
      ps_ack_toggle_i   := if inp.tick_b then ps_ack_toggle_i_b else st.ps_ack_toggle_i,
      ps_toggle_o_r     := if inp.tick_b then ps_toggle_o else st.ps_toggle_o_r,
      multiregimpl00    := if inp.tick_b then st.ps_toggle_i else st.multiregimpl00,
      multiregimpl01    := if inp.tick_b then st.multiregimpl00 else st.multiregimpl01
    }
    let out : CdcBlindedOut := { out_b := ps_o }
    (st_next, out))

/-- Sequential Quartz module for `cdc_blinded` (`9` FF bits). -/
@[expose] def qCdcBlinded :
    QSeqModule CdcBlindedIn.qtype CdcBlindedState.qtype CdcBlindedOut.qtype :=
  mkSeq "cdc_blinded" (quartz|
    fn step_cdc_blinded (arg : .pair CdcBlindedState.qtype CdcBlindedIn.qtype) :
        .pair CdcBlindedState.qtype CdcBlindedOut.qtype :=
      $(stepCdcBlinded (quartz| arg.1) (quartz| arg.2)))

/-! ## 3. Layout, State Size, and Well-Formedness Proofs -/

theorem cdcBlindedState_size : CdcBlindedState.qtype.size = 9 := rfl

theorem cdcBlindedState_hasNoPadding : CdcBlindedState.qtype.hasNoPadding = true := rfl

theorem cdcBlinded_layout_checks :
    CdcBlindedIn.qtype.size = 4 ∧ CdcBlindedIn.qtype.hasNoPadding = true ∧
    CdcBlindedOut.qtype.size = 1 ∧ CdcBlindedOut.qtype.hasNoPadding = true ∧
    CdcBlindedState.qtype.size = 9 ∧ CdcBlindedState.qtype.hasNoPadding = true := by
  decide

theorem qCdcBlinded_wf : qCdcBlinded.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 4. Functional Semantics & Theorems -/

/-- Plain-Lean step specification equivalent to `qCdcBlinded.stepFn`. -/
@[expose] def cdcBlindedStepSpec (st : CdcBlindedState) (inp : CdcBlindedIn) :
    CdcBlindedState × CdcBlindedOut :=
  let ps_i : BitVec 1 := inp.in_a &&& ~~~st.blind
  let ps_toggle_o : BitVec 1 := st.multiregimpl01
  let ps_ack_toggle_o : BitVec 1 := st.multiregimpl11
  let ps_o : BitVec 1 := ps_toggle_o ^^^ st.ps_toggle_o_r
  let ps_ack_o : BitVec 1 := ps_ack_toggle_o ^^^ st.ps_ack_toggle_o_r
  let blind_a : BitVec 1 :=
    if inp.reset != 0#1 then 0#1
    else if ps_ack_o != 0#1 then 0#1
    else if inp.in_a != 0#1 then 1#1
    else st.blind
  let ps_toggle_i_a : BitVec 1 :=
    if inp.reset != 0#1 then 0#1
    else if ps_i != 0#1 then ~~~st.ps_toggle_i
    else st.ps_toggle_i
  let ps_ack_toggle_i_b : BitVec 1 :=
    if inp.reset != 0#1 then 0#1
    else if ps_o != 0#1 then ~~~st.ps_ack_toggle_i
    else st.ps_ack_toggle_i
  let st' : CdcBlindedState := {
    blind             := if inp.tick_a != 0#1 then blind_a else st.blind,
    ps_toggle_i       := if inp.tick_a != 0#1 then ps_toggle_i_a else st.ps_toggle_i,
    ps_ack_toggle_o_r := if inp.tick_a != 0#1 then ps_ack_toggle_o else st.ps_ack_toggle_o_r,
    multiregimpl10    := if inp.tick_a != 0#1 then st.ps_ack_toggle_i else st.multiregimpl10,
    multiregimpl11    := if inp.tick_a != 0#1 then st.multiregimpl10 else st.multiregimpl11,
    ps_ack_toggle_i   := if inp.tick_b != 0#1 then ps_ack_toggle_i_b else st.ps_ack_toggle_i,
    ps_toggle_o_r     := if inp.tick_b != 0#1 then ps_toggle_o else st.ps_toggle_o_r,
    multiregimpl00    := if inp.tick_b != 0#1 then st.ps_toggle_i else st.multiregimpl00,
    multiregimpl01    := if inp.tick_b != 0#1 then st.multiregimpl00 else st.multiregimpl01
  }
  (st', { out_b := ps_o })

/-- Settled all-zero quiescent state of `cdc_blinded`. -/
@[expose] def cdcBlindedZeroState : CdcBlindedState :=
  { blind := 0#1, ps_toggle_i := 0#1, ps_ack_toggle_o_r := 0#1,
    multiregimpl10 := 0#1, multiregimpl11 := 0#1,
    ps_ack_toggle_i := 0#1, ps_toggle_o_r := 0#1,
    multiregimpl00 := 0#1, multiregimpl01 := 0#1 }

/-- Exact denotational bridge between `qCdcBlinded.stepFn` and `cdcBlindedStepSpec`. -/
theorem qCdcBlinded_stepFn_eq (st : CdcBlindedState) (inp : CdcBlindedIn) :
    let res := qCdcBlinded.stepFn st.toQ inp.toQ
    (CdcBlindedState.ofQ res.1, CdcBlindedOut.ofQ res.2) = cdcBlindedStepSpec st inp := by
  rcases st with ⟨bl, ti, aor, m10, m11, ati, tor, m00, m01⟩
  rcases inp with ⟨rst, ta, tb, ina⟩
  let st0 : CdcBlindedState := ⟨bl, ti, aor, m10, m11, ati, tor, m00, m01⟩
  let inp0 : CdcBlindedIn := ⟨rst, ta, tb, ina⟩
  have h1 :
      (CdcBlindedState.ofQ (qCdcBlinded.stepFn st0.toQ inp0.toQ).1,
       CdcBlindedOut.ofQ (qCdcBlinded.stepFn st0.toQ inp0.toQ).2) =
      ({ blind := if ta != 0#1 then
            (if rst != 0#1 then 0#1 else if m11 ^^^ aor != 0#1 then 0#1
             else if ina != 0#1 then 1#1 else bl)
          else bl,
         ps_toggle_i := if ta != 0#1 then
            (if rst != 0#1 then 0#1 else if ina &&& BitVec.ofBool (bl == 0#1) != 0#1 then
              BitVec.ofBool (ti == 0#1) else ti)
          else ti,
         ps_ack_toggle_o_r := if ta != 0#1 then m11 else aor,
         multiregimpl10 := if ta != 0#1 then ati else m10,
         multiregimpl11 := if ta != 0#1 then m10 else m11,
         ps_ack_toggle_i := if tb != 0#1 then
            (if rst != 0#1 then 0#1 else if m01 ^^^ tor != 0#1 then
              BitVec.ofBool (ati == 0#1) else ati)
          else ati,
         ps_toggle_o_r := if tb != 0#1 then m01 else tor,
         multiregimpl00 := if tb != 0#1 then ti else m00,
         multiregimpl01 := if tb != 0#1 then m00 else m01 },
       { out_b := m01 ^^^ tor }) := rfl
  dsimp only [cdcBlindedStepSpec]
  rw [h1]
  simp only [bv1_ofBool_eq0]

/-- Clock-domain isolation: `tick_a = 0` holds all 5 `clk_a` flops; `tick_b = 0` holds all
4 `clk_b` flops. -/
theorem qCdcBlinded_domain_isolation (st : CdcBlindedState) (inp : CdcBlindedIn) :
    let st' := CdcBlindedState.ofQ (qCdcBlinded.stepFn st.toQ inp.toQ).1
    (inp.tick_a = 0#1 →
      st'.blind = st.blind ∧ st'.ps_toggle_i = st.ps_toggle_i ∧
      st'.ps_ack_toggle_o_r = st.ps_ack_toggle_o_r ∧
      st'.multiregimpl10 = st.multiregimpl10 ∧ st'.multiregimpl11 = st.multiregimpl11) ∧
    (inp.tick_b = 0#1 →
      st'.ps_ack_toggle_i = st.ps_ack_toggle_i ∧ st'.ps_toggle_o_r = st.ps_toggle_o_r ∧
      st'.multiregimpl00 = st.multiregimpl00 ∧ st'.multiregimpl01 = st.multiregimpl01) := by
  have h := congrArg Prod.fst (qCdcBlinded_stepFn_eq st inp)
  dsimp only at h
  constructor
  · intro hta
    rw [h]
    simp [cdcBlindedStepSpec, hta]
  · intro htb
    rw [h]
    simp [cdcBlindedStepSpec, htb]

/-- Quiescence: from `cdcBlindedZeroState`, keeping `in_a = 0` preserves the zero state and
produces `out_b = 0` for arbitrary `reset`, `tick_a`, `tick_b`. -/
theorem qCdcBlinded_quiescent (rst ta tb : BitVec 1) :
    let inp : CdcBlindedIn := { reset := rst, tick_a := ta, tick_b := tb, in_a := 0#1 }
    let res := qCdcBlinded.stepFn cdcBlindedZeroState.toQ inp.toQ
    CdcBlindedState.ofQ res.1 = cdcBlindedZeroState ∧ (CdcBlindedOut.ofQ res.2).out_b = 0#1 := by
  have h := qCdcBlinded_stepFn_eq cdcBlindedZeroState
    { reset := rst, tick_a := ta, tick_b := tb, in_a := 0#1 }
  dsimp only at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp only [cdcBlindedStepSpec, cdcBlindedZeroState]
    cases (ta != 0#1) <;> cases (tb != 0#1) <;> cases (rst != 0#1) <;> simp
  · rw [h2]; rfl

/-- End-to-end blinded pulse handshake (concrete non-vacuous trace):
1. `clk_a` pulse (`in_a = 1`) latches `blind = 1` and toggles `ps_toggle_i`.
2. A second `clk_a` pulse while blinded is ignored (`ps_toggle_i` unchanged).
3. Two `clk_b` ticks deliver a single-cycle `out_b = 1` pulse and launch the ack toggle.
4. A third `clk_b` tick clears `out_b` back to `0`.
5. Three `clk_a` ticks synchronize the ack toggle and clear `blind` back to `0`. -/
theorem qCdcBlinded_pulse_handshake :
    let tickA (ina : BitVec 1) : CdcBlindedIn :=
      { reset := 0#1, tick_a := 1#1, tick_b := 0#1, in_a := ina }
    let tickB : CdcBlindedIn :=
      { reset := 0#1, tick_a := 0#1, tick_b := 1#1, in_a := 0#1 }
    let s0 := cdcBlindedZeroState
    let s1 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s0.toQ (tickA 1#1).toQ).1
    let s2 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s1.toQ (tickA 1#1).toQ).1
    let s3 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s2.toQ tickB.toQ).1
    let s4 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s3.toQ tickB.toQ).1
    let o4 := CdcBlindedOut.ofQ (qCdcBlinded.stepFn s4.toQ tickB.toQ).2
    let s5 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s4.toQ tickB.toQ).1
    let o5 := CdcBlindedOut.ofQ (qCdcBlinded.stepFn s5.toQ tickB.toQ).2
    let s6 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s5.toQ (tickA 0#1).toQ).1
    let s7 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s6.toQ (tickA 0#1).toQ).1
    let s8 := CdcBlindedState.ofQ (qCdcBlinded.stepFn s7.toQ (tickA 0#1).toQ).1
    s1.blind = 1#1 ∧ s1.ps_toggle_i = 1#1 ∧
    s2.blind = 1#1 ∧ s2.ps_toggle_i = 1#1 ∧
    o4.out_b = 1#1 ∧ o5.out_b = 0#1 ∧
    s8.blind = 0#1 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
