/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO `cdc_blinded` Quartz Model
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded`)

Cycle-exact, register-exact Quartz architectural specification of the LiteX-generated
acknowledged blinded pulse synchronizer `cdc_blinded` (`baochip-1x` @ `86d5293`,
`rtl/modules/bio_bdma/lib/cdc_blinded.v`), instantiated once in `bio_bdma` as
`ctl_action_ack_cdc` (`clk_a = aclk`, `clk_b = pclk`, `in_a = ctl_action_sync`,
`out_b = ctl_action_sync_ack`).

## Clocking & Reset
- Dual-clock module (`clk_a`, `clk_b`), modeled with independent rising-edge tick inputs
  `tick_a` and `tick_b`.
- **Synchronous active-high `reset`** in each domain:
  - `clk_a` domain (`tick_a = 1`): `blind` and `ps_toggle_i` synchronously clear to `0` on
    `reset = 1`; `ps_ack_toggle_o_r`, `multiregimpl10`, and `multiregimpl11` have no reset.
  - `clk_b` domain (`tick_b = 1`): `ps_ack_toggle_i` synchronously clears to `0` on `reset = 1`;
    `ps_toggle_o_r`, `multiregimpl00`, and `multiregimpl01` have no reset.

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
    let st' : CdcBlindedState := {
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
    (st', out))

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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
