/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO `pio_divider` Quartz Model
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider`)

Cycle-exact, register-exact Quartz architectural specification of the fractional clock divider
`pio_divider`, instantiated four times as `mach_0__clk_divider .. mach_3__clk_divider`
(`pio_divider3 .. pio_divider0`) in `bio_bdma`.

## Fabricated Silicon vs. Public `pio_divider.v` Reconciliation
The public `baochip-1x` (`tapeout-a1` @ `86d5293`) `rtl/modules/bio_bdma/rtl/pio_divider.v`
declares 51 register bits (`div_counter[23:0]`, `pen`, `old_pen`, plus input pipeline flops
`div_int_r[15:0]`, `div_frac_r[7:0]`, and registered output `penable`).
In the fabricated silicon netlist (`mach_0..3__clk_divider`, `pio_divider0..3`), `div_int` and
`div_frac` feed the combinational logic directly without input pipeline flops, and `penable` is
purely combinational (`((pen & ~old_pen) || !use_divider) ^ divint_1`). Only 26 flip-flop bits
exist per instance: `div_counter[23:0]` (24), `pen` (1), and `old_pen` (1).
Furthermore, the Verilog wrap condition `div_counter >= div - 256` evaluates `div - 256` at
32-bit integer width, so when `div_int = 0` (`div < 256`) the unsigned comparison is always
false (`(div_int != 0) && (div_counter >= (div - 24'd256))`).

## Clocking & Reset
- Single clock domain (`clk` = `aclk`, rising edge).
- **Synchronous active-high `reset`**: sets `div_counter <= 0`, `pen <= 1`, `old_pen <= 0`.
- When `reset = 0` and `use_divider = 0` (`div_int = 0 ∧ div_frac = 0`), all 26 flops hold
  their values (clock-gated in silicon).

## State Reconciliation (`26` FF bits per instance)
| RTL register | Public `pio_divider.v` | Silicon FFs | Notes |
| :--- | ---: | ---: | :--- |
| `div_counter` | 24 | 24 | 16.8 fixed-point phase accumulator |
| `pen` | 1 | 1 | half-period phase bit (`div_counter < (div >> 1)`) |
| `old_pen` | 1 | 1 | previous cycle `pen` for rising-edge pulse detection |
| `penable` | 1 | 0 | combinational output in fabricated silicon |
| `div_int_r` | 16 | 0 | absent in fabricated silicon (`div_int` used directly) |
| `div_frac_r` | 8 | 0 | absent in fabricated silicon (`div_frac` used directly) |
| **Total** | **51** | **26** | Exact 1:1 match with `mach_0..3__clk_divider` |
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. RTL Port & State Schemas (`quartz_struct!`) -/

public section

-- `pio_divider` input bundle mirroring RTL ports `(reset, div_int, div_frac)`.
quartz_struct! PioDividerIn where
  reset    : BitVec 1
  div_int  : BitVec 16
  div_frac : BitVec 8

-- `pio_divider` output bundle mirroring RTL port `penable`.
quartz_struct! PioDividerOut where
  penable : BitVec 1

-- `pio_divider` fabricated flip-flop state (`26` FF bits exact).
quartz_struct! PioDividerState where
  div_counter : BitVec 24
  pen         : BitVec 1
  old_pen     : BitVec 1

/-! ## 2. Quartz Transition Function & Module (`qPioDivider`) -/

/-- Single-cycle combinational output and next-state transition of silicon `pio_divider`. -/
@[expose] def stepPioDivider {var fn}
    (st : QExpr var fn PioDividerState.qtype) (inp : QExpr var fn PioDividerIn.qtype) :
    QEExpr var fn (.pair PioDividerState.qtype PioDividerOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let use_divider := !((inp.div_int == 0#16) && (inp.div_frac == 0#8))
    let divint_1 := inp.div_int == 1#16
    let div := inp.div_int ++ inp.div_frac
    let penable := ((st.pen && !st.old_pen) || !use_divider) ^^^ divint_1
    let div_sub := div - 256#24
    let wrap := (inp.div_int != 0#16) && (st.div_counter >= div_sub)
    let cnt_run := if wrap then st.div_counter - div_sub else st.div_counter + 256#24
    let div_half := 0#1 ++ div[23:1]
    let pen_run := st.div_counter < div_half
    let div_counter' :=
      if inp.reset then 0#24
      else if use_divider then cnt_run
      else st.div_counter
    let pen' :=
      if inp.reset then 1#1
      else if use_divider then pen_run
      else st.pen
    let old_pen' :=
      if inp.reset then 0#1
      else if use_divider then st.pen
      else st.old_pen
    let st' : PioDividerState := {
      div_counter := div_counter',
      pen         := pen',
      old_pen     := old_pen'
    }
    let out : PioDividerOut := { penable := penable }
    (st', out))

/-- Sequential Quartz module for silicon `pio_divider` (`26` FF bits). -/
@[expose] def qPioDivider :
    QSeqModule PioDividerIn.qtype PioDividerState.qtype PioDividerOut.qtype :=
  mkSeq "pio_divider" (quartz|
    fn step_pio_divider (arg : .pair PioDividerState.qtype PioDividerIn.qtype) :
        .pair PioDividerState.qtype PioDividerOut.qtype :=
      $(stepPioDivider (quartz| arg.1) (quartz| arg.2)))

/-! ## 3. Layout, State Size, and Well-Formedness Proofs -/

theorem pioDividerState_size : PioDividerState.qtype.size = 26 := rfl

theorem pioDividerState_hasNoPadding : PioDividerState.qtype.hasNoPadding = true := rfl

theorem pioDivider_layout_checks :
    PioDividerIn.qtype.size = 25 ∧ PioDividerIn.qtype.hasNoPadding = true ∧
    PioDividerOut.qtype.size = 1 ∧ PioDividerOut.qtype.hasNoPadding = true ∧
    PioDividerState.qtype.size = 26 ∧ PioDividerState.qtype.hasNoPadding = true := by
  decide

theorem qPioDivider_wf : qPioDivider.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
