/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO `regfifo` Quartz Model
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo`)

Cycle-exact, register-exact Quartz architectural specification of the LiteX-generated
32-bit × 8-word buffered synchronous FIFO `regfifo` (`baochip-1x` @ `86d5293`,
`rtl/modules/bio_bdma/rtl/regfifo.v`, CERN-OHL-W-2.0), instantiated four times as
`fifos_0__regfifo .. fifos_3__regfifo` in `bio_bdma`.

## Clocking & Reset
- Single clock domain (`aclk`, rising edge).
- **Synchronous active-high `reset`**: clears `readable_1`, `level0`, `produce`, and `consume`
  to `0`. The data storage array `storage[0..7]` and output register `storage_dat1` have no reset
  and retain their write/read-enable behavior even while `reset = 1`, matching the RTL and
  fabricated silicon.

## State Reconciliation (`299` FF bits per instance)
| RTL register | Width | Netlist FFs | Notes |
| :--- | ---: | ---: | :--- |
| `storage[0:7]` | 256 | 256 | 8 × 32-bit storage entries |
| `storage_dat1` | 32 | 32 | registered read output stage (`rdata`) |
| `level0` | 4 | 4 | internal storage occupancy (`0..8`) |
| `produce` | 3 | 3 | write pointer (`0..7`) |
| `consume` | 3 | 3 | read pointer (`0..7`) |
| `readable_1` | 1 | 1 | output stage valid flag (`readable`) |
| `storage_dat0` | 32 | 0 | drives unused `wrport_dat_r`; dead-code eliminated by synthesis |
| **Total** | **331** | **299** | Exact 1:1 match with `fifos_0..3__regfifo` (`regfifo0..3`) |
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. RTL Port & State Schemas (`quartz_struct!`) -/

public section

-- `regfifo` input bundle mirroring RTL ports `(reset, wdata, we, re)`.
quartz_struct! RegFifoIn where
  reset : BitVec 1
  wdata : BitVec 32
  we    : BitVec 1
  re    : BitVec 1

-- `regfifo` output bundle mirroring RTL ports `(writable, readable, rdata, level)`.
quartz_struct! RegFifoOut where
  writable : BitVec 1
  readable : BitVec 1
  rdata    : BitVec 32
  level    : BitVec 4

-- `regfifo` fabricated flip-flop state (`299` FF bits exact).
quartz_struct! RegFifoState where
  storage      : QVec (BitVec 32) 8
  storage_dat1 : BitVec 32
  level0       : BitVec 4
  produce      : BitVec 3
  consume      : BitVec 3
  readable_1   : BitVec 1

/-! ## 2. Quartz Transition Function & Module (`qRegFifo`) -/

/-- Single-cycle combinational output and next-state transition of `regfifo`. -/
@[expose] def stepRegFifo {var fn}
    (st : QExpr var fn RegFifoState.qtype) (inp : QExpr var fn RegFifoIn.qtype) :
    QEExpr var fn (.pair RegFifoState.qtype RegFifoOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let syncfifo_writable := st.level0 != 8#4
    let syncfifo_readable := st.level0 != 0#4
    let syncfifo_re := syncfifo_readable && (!st.readable_1 || inp.re)
    let wrport_we := inp.we && syncfifo_writable
    let do_read := syncfifo_readable && syncfifo_re
    let level1 := st.level0 + zext(4, st.readable_1)
    let storage' :=
      if wrport_we then st.storage[st.produce := inp.wdata] else st.storage
    let storage_dat1' :=
      if do_read then st.storage[st.consume] else st.storage_dat1
    let readable_1' :=
      if inp.reset then 0#1
      else if syncfifo_re then 1#1
      else if inp.re then 0#1
      else st.readable_1
    let produce' :=
      if inp.reset then 0#3
      else if wrport_we then st.produce + 1#3
      else st.produce
    let consume' :=
      if inp.reset then 0#3
      else if do_read then st.consume + 1#3
      else st.consume
    let level0' :=
      if inp.reset then 0#4
      else if wrport_we then (if !do_read then st.level0 + 1#4 else st.level0)
      else if do_read then st.level0 - 1#4
      else st.level0
    let st' : RegFifoState := {
      storage      := storage',
      storage_dat1 := storage_dat1',
      level0       := level0',
      produce      := produce',
      consume      := consume',
      readable_1   := readable_1'
    }
    let out : RegFifoOut := {
      writable := syncfifo_writable,
      readable := st.readable_1,
      rdata    := st.storage_dat1,
      level    := level1
    }
    (st', out))

/-- Sequential Quartz module for `regfifo` (`299` FF bits). -/
@[expose] def qRegFifo : QSeqModule RegFifoIn.qtype RegFifoState.qtype RegFifoOut.qtype :=
  mkSeq "regfifo" (quartz|
    fn step_regfifo (arg : .pair RegFifoState.qtype RegFifoIn.qtype) :
        .pair RegFifoState.qtype RegFifoOut.qtype :=
      $(stepRegFifo (quartz| arg.1) (quartz| arg.2)))

/-! ## 3. Layout, State Size, and Well-Formedness Proofs -/

theorem regFifoState_size : RegFifoState.qtype.size = 299 := rfl

theorem regFifoState_hasNoPadding : RegFifoState.qtype.hasNoPadding = true := rfl

theorem regFifo_layout_checks :
    RegFifoIn.qtype.size = 35 ∧ RegFifoIn.qtype.hasNoPadding = true ∧
    RegFifoOut.qtype.size = 38 ∧ RegFifoOut.qtype.hasNoPadding = true ∧
    RegFifoState.qtype.size = 299 ∧ RegFifoState.qtype.hasNoPadding = true := by
  decide

theorem qRegFifo_wf : qRegFifo.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
