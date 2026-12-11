/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Register File (`picorv32_regs_bio`)

Quartz architectural model of `picorv32_regs_bio` from `baochip-1x` (`bio_bdma.sv`, lines
2034-2263, silicon parameters `NUM_MACH = 4`, `NUM_MACH_BITS = 2`).

## State & Reset Style (`544` FF exact, `hasNoPadding = true`)
- `regs : QVec (BitVec 32) 15` (`480` FF): general-purpose registers `x1`..`x15` stored in
  `regs[0:14]` at inverted index `~addr[3:0]` (`x1` at `regs[14]`, ..., `x15` at `regs[0]`).
  Matches RTL `always_ff @(posedge clk)` (**no reset**; not gated by `reset_n`).
  Accesses to `x0` compute `~4'd0 = 4'd15` (out of bounds for length `15`): reads yield `0`
  and writes are no-ops, matching both Quartz `QPath` semantics and all four synthesized
  netlist instances `picorv32_regs_bio0..3`.
- `gpio_mask : BitVec 32` (`32` FF): RTL `always_ff @(posedge clk or negedge reset_n)`
  (**asynchronous active-low `reset_n`** to `32'hffff_ffff`), written at `waddr = 26`.
- `event_mask : BitVec 32` (`32` FF): RTL `always_ff @(posedge clk or negedge reset_n)`
  (**asynchronous active-low `reset_n`** to `32'h0`), written at `waddr = 27`.

## Faithful RTL Behaviour & Notable Quirks
- `quanta_halt` is asserted on a write to `x20` (`wen && waddr == 20`) **or** whenever
  `raddr1 == 20 || raddr2 == 20`, **ungated by `ren1`/`ren2`** (the BIO "phantom rs2"
  erratum).
- `regfifo_rd` uses sequential blocking assignment in `always_comb`: `casez (raddr2)` runs
  after `casez (raddr1)`, so when `raddr1 == raddr2 ∈ {16..19}`, `ren2` overwrites `ren1`.
- `gpio_clr = gpio_mask & ~wdata` unconditionally (including writes to `x23`), while
  `gpio_set`, `gpdir_set`, `gpdir_clr` are `gpio_mask & wdata` and `event_set`/`event_clr`
  are `wdata[23:0]`; only the `*_valid` strobes and `regfifo_wr` are gated by `wen`/`waddr`.
- `stalling_for_event` is gated by `ren1`/`ren2` and suppressed when `event_mask == 0`.
- Synthesis boundary note: `picorv32` passes 5-bit register addresses zero-extended to 6 bits
  and fixed `core_id` (`0..3`), so netlist copies `picorv32_regs_bio0..3` constant-folded
  `raddr1[5] = raddr2[5] = waddr[5] = 0` and `core_id` (`bio0 -> 3`, `bio1 -> 2`, `bio2 -> 1`,
  `bio3 -> 0`). This model preserves the full 6-bit RTL decode and `core_id` input port.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware State & Port Record Types (`quartz_struct!`) -/

-- Fabricated flip-flop state of `picorv32_regs_bio` (`480 + 32 + 32 = 544` FF exact).
quartz_struct! PicoRegsBioState where
  regs       : QVec (BitVec 32) 15
  gpio_mask  : BitVec 32
  event_mask : BitVec 32

-- Non-clock RTL input ports of `picorv32_regs_bio` (`NUM_MACH = 4`, `NUM_MACH_BITS = 2`).
quartz_struct! PicoRegsBioIn where
  reset_n           : BitVec 1
  wen               : BitVec 1
  ren1              : BitVec 1
  ren2              : BitVec 1
  waddr             : BitVec 6
  raddr1            : BitVec 6
  raddr2            : BitVec 6
  wdata             : BitVec 32
  regfifo_rdata_0   : BitVec 32
  regfifo_rdata_1   : BitVec 32
  regfifo_rdata_2   : BitVec 32
  regfifo_rdata_3   : BitVec 32
  gpio_pins         : BitVec 32
  aggregated_events : BitVec 32
  core_id           : BitVec 2
  clk_count         : BitVec 30

-- RTL output ports of `picorv32_regs_bio`.
quartz_struct! PicoRegsBioOut where
  rdata1             : BitVec 32
  rdata2             : BitVec 32
  regfifo_rd         : BitVec 4
  regfifo_wdata      : BitVec 32
  regfifo_wr         : BitVec 4
  quanta_halt        : BitVec 1
  gpio_set           : BitVec 32
  gpio_clr           : BitVec 32
  gpdir_set          : BitVec 32
  gpdir_clr          : BitVec 32
  gpio_set_valid     : BitVec 1
  gpio_clr_valid     : BitVec 1
  gpdir_set_valid    : BitVec 1
  gpdir_clr_valid    : BitVec 1
  stalling_for_event : BitVec 1
  event_set          : BitVec 24
  event_set_valid    : BitVec 1
  event_clr          : BitVec 24
  event_clr_valid    : BitVec 1

/-! ## 2. Quartz Tier-2 Kernels (`QEExpr`) -/

/-- Combinational read-data mux for one read port (`raddr1` or `raddr2`) of `picorv32_regs_bio`. -/
@[expose] def picoRegsBioReadData {var fn}
    (st : QExpr var fn PicoRegsBioState.qtype)
    (inp : QExpr var fn PicoRegsBioIn.qtype)
    (raddr : QExpr var fn (.bits 6)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let st := $st; let inp := $inp; let ra := $raddr
    let ridx := ~~~(ra[3:0])
    if ra[5:4] == 0#2 then st.regs[ridx]
    else if ra == 16#6 then inp.regfifo_rdata_0
    else if ra == 17#6 then inp.regfifo_rdata_1
    else if ra == 18#6 then inp.regfifo_rdata_2
    else if ra == 19#6 then inp.regfifo_rdata_3
    else if ra == 21#6 then inp.gpio_pins
    else if ra == 26#6 then st.gpio_mask
    else if ra == 27#6 then st.event_mask
    else if ra == 30#6 then inp.aggregated_events
    else if ra == 31#6 then inp.core_id ++ inp.clk_count
    else 0#32)

/-- Pure combinational output block of `picorv32_regs_bio` (both `always_comb` blocks). -/
@[expose] def picoRegsBioOut {var fn}
    (st : QExpr var fn PicoRegsBioState.qtype)
    (inp : QExpr var fn PicoRegsBioIn.qtype) : QEExpr var fn PicoRegsBioOut.qtype :=
  (quartz|
    let st := $st; let inp := $inp
    let wen := inp.wen; let wa := inp.waddr; let wd := inp.wdata
    let ra1 := inp.raddr1; let ra2 := inp.raddr2
    let ren1 := inp.ren1; let ren2 := inp.ren2
    let gm := st.gpio_mask; let em := st.event_mask
    let rdata1 := $picoRegsBioReadData(st, inp, ra1)
    let rdata2 := $picoRegsBioReadData(st, inp, ra2)
    let rd0 := if ra2 == 16#6 then ren2 else if ra1 == 16#6 then ren1 else false
    let rd1 := if ra2 == 17#6 then ren2 else if ra1 == 17#6 then ren1 else false
    let rd2 := if ra2 == 18#6 then ren2 else if ra1 == 18#6 then ren1 else false
    let rd3 := if ra2 == 19#6 then ren2 else if ra1 == 19#6 then ren1 else false
    let wr0 := wen && (wa == 16#6)
    let wr1 := wen && (wa == 17#6)
    let wr2 := wen && (wa == 18#6)
    let wr3 := wen && (wa == 19#6)
    let quantaWr := wen && (wa == 20#6)
    let quantaRd := (ra1 == 20#6) || (ra2 == 20#6)
    let stallEv :=
      ((em &&& inp.aggregated_events) == 0#32) && (em != 0#32) &&
      ((ren1 && (ra1 == 30#6)) || (ren2 && (ra2 == 30#6)))
    { rdata1             := rdata1
    , rdata2             := rdata2
    , regfifo_rd         := rd3 ++ rd2 ++ rd1 ++ rd0
    , regfifo_wdata      := wd
    , regfifo_wr         := wr3 ++ wr2 ++ wr1 ++ wr0
    , quanta_halt        := quantaWr || quantaRd
    , gpio_set           := gm &&& wd
    , gpio_clr           := gm &&& (~~~wd)
    , gpdir_set          := gm &&& wd
    , gpdir_clr          := gm &&& wd
    , gpio_set_valid     := wen && ((wa == 21#6) || (wa == 22#6))
    , gpio_clr_valid     := wen && ((wa == 21#6) || (wa == 23#6))
    , gpdir_set_valid    := wen && (wa == 24#6)
    , gpdir_clr_valid    := wen && (wa == 25#6)
    , stalling_for_event := stallEv
    , event_set          := wd[23:0]
    , event_set_valid    := wen && (wa == 28#6)
    , event_clr          := wd[23:0]
    , event_clr_valid    := wen && (wa == 29#6) : PicoRegsBioOut })

/-- Pure sequential next-state transition of `picorv32_regs_bio` (`544` FF). -/
@[expose] def picoRegsBioNext {var fn}
    (st : QExpr var fn PicoRegsBioState.qtype)
    (inp : QExpr var fn PicoRegsBioIn.qtype) : QEExpr var fn PicoRegsBioState.qtype :=
  (quartz|
    let st := $st; let inp := $inp
    let rstn := inp.reset_n; let wen := inp.wen; let wa := inp.waddr; let wd := inp.wdata
    let widx := ~~~(wa[3:0])
    let regsUpd := st.regs[widx := wd]
    let regsNext := if wen && (wa[5:4] == 0#2) then regsUpd else st.regs
    let gpioMaskNext :=
      if !rstn then 0xffffffff#32
      else if wen && (wa == 26#6) then wd
      else st.gpio_mask
    let eventMaskNext :=
      if !rstn then 0#32
      else if wen && (wa == 27#6) then wd
      else st.event_mask
    { regs := regsNext, gpio_mask := gpioMaskNext, event_mask := eventMaskNext
      : PicoRegsBioState })

/-- Combined single-cycle `(state', out)` step for `picorv32_regs_bio`. -/
@[expose] def stepPicoRegsBio {var fn}
    (st : QExpr var fn PicoRegsBioState.qtype)
    (inp : QExpr var fn PicoRegsBioIn.qtype) :
    QEExpr var fn (.pair PicoRegsBioState.qtype PicoRegsBioOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let stNext := $picoRegsBioNext(st, inp)
    let out := $picoRegsBioOut(st, inp)
    (stNext, out))

/-! ## 3. Quartz Tier-3 Module Exports (`QFns` / `QSeqModule`) -/

/-- Closed `QFns` step function for `picorv32_regs_bio` (for `bindQFns` composition in `Core`). -/
@[expose] def picoRegsBioStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PicoRegsBioState.qtype PicoRegsBioIn.qtype)
                (.pair PicoRegsBioState.qtype PicoRegsBioOut.qtype) :=
  (quartz|
    fn step_picorv32_regs_bio (arg : .pair PicoRegsBioState.qtype PicoRegsBioIn.qtype) :
        .pair PicoRegsBioState.qtype PicoRegsBioOut.qtype :=
      $(stepPicoRegsBio (quartz| arg.1) (quartz| arg.2)))

/-- Standalone sequential Quartz module for `picorv32_regs_bio` (`544` FF). -/
@[expose] def qPicoRegsBio :
    QSeqModule PicoRegsBioIn.qtype PicoRegsBioState.qtype PicoRegsBioOut.qtype :=
  mkSeq "picorv32_regs_bio" (picoRegsBioStepFn _ _)

/-! ## 4. Pure Lean Lookup & Next-State Interface -/

/-- Storage index map `~addr[3:0]` into `regs[0:14]`: `1..15 ↦ 14..0`, `0 ↦ 15` (out of bounds). -/
@[expose] def regStorageIdx (addr : BitVec 4) : Nat := (~~~addr).toNat

/-- Pure register lookup for 4-bit address (`x0` returns `0#32`, `x1..x15` read `regs[15-i]`). -/
@[expose] def readReg (regs : QVec (BitVec 32) 15) (addr : BitVec 4) : BitVec 32 :=
  regs.getD 0#32 (regStorageIdx addr)

/-- Pure register update for low 4-bit address (`x0` is a no-op, `x1..x15` update `regs[15-i]`). -/
@[expose] def writeReg (regs : QVec (BitVec 32) 15) (addr : BitVec 4) (val : BitVec 32) :
    QVec (BitVec 32) 15 :=
  regs.set (regStorageIdx addr) val

/-- Pure read-data lookup matching `picoRegsBioReadData`. -/
@[expose] def picoRegsBioLookup (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (raddr : BitVec 6) : BitVec 32 :=
  if raddr.extractLsb' 4 2 == 0#2 then readReg st.regs (raddr.extractLsb' 0 4)
  else if raddr == 16#6 then inp.regfifo_rdata_0
  else if raddr == 17#6 then inp.regfifo_rdata_1
  else if raddr == 18#6 then inp.regfifo_rdata_2
  else if raddr == 19#6 then inp.regfifo_rdata_3
  else if raddr == 21#6 then inp.gpio_pins
  else if raddr == 26#6 then st.gpio_mask
  else if raddr == 27#6 then st.event_mask
  else if raddr == 30#6 then inp.aggregated_events
  else if raddr == 31#6 then inp.core_id ++ inp.clk_count
  else 0#32

/-- Pure combinational output evaluation matching `picoRegsBioOut`. -/
@[expose] def picoRegsBioEvalOut (st : PicoRegsBioState) (inp : PicoRegsBioIn) : PicoRegsBioOut :=
  let wen := inp.wen != 0#1
  let ren1 := inp.ren1 != 0#1
  let ren2 := inp.ren2 != 0#1
  let rdBit (a : BitVec 6) : BitVec 1 :=
    if inp.raddr2 == a then inp.ren2 else if inp.raddr1 == a then inp.ren1 else 0#1
  let wrBit (a : BitVec 6) : BitVec 1 := BitVec.ofBool (wen && (inp.waddr == a))
  let quantaWr := wen && (inp.waddr == 20#6)
  let quantaRd := (inp.raddr1 == 20#6) || (inp.raddr2 == 20#6)
  let stallEv :=
    ((st.event_mask &&& inp.aggregated_events) == 0#32) && (st.event_mask != 0#32) &&
    ((ren1 && (inp.raddr1 == 30#6)) || (ren2 && (inp.raddr2 == 30#6)))
  { rdata1             := picoRegsBioLookup st inp inp.raddr1
    rdata2             := picoRegsBioLookup st inp inp.raddr2
    regfifo_rd         := rdBit 19#6 ++ rdBit 18#6 ++ rdBit 17#6 ++ rdBit 16#6
    regfifo_wdata      := inp.wdata
    regfifo_wr         := wrBit 19#6 ++ wrBit 18#6 ++ wrBit 17#6 ++ wrBit 16#6
    quanta_halt        := BitVec.ofBool (quantaWr || quantaRd)
    gpio_set           := st.gpio_mask &&& inp.wdata
    gpio_clr           := st.gpio_mask &&& (~~~inp.wdata)
    gpdir_set          := st.gpio_mask &&& inp.wdata
    gpdir_clr          := st.gpio_mask &&& inp.wdata
    gpio_set_valid     := BitVec.ofBool (wen && ((inp.waddr == 21#6) || (inp.waddr == 22#6)))
    gpio_clr_valid     := BitVec.ofBool (wen && ((inp.waddr == 21#6) || (inp.waddr == 23#6)))
    gpdir_set_valid    := BitVec.ofBool (wen && (inp.waddr == 24#6))
    gpdir_clr_valid    := BitVec.ofBool (wen && (inp.waddr == 25#6))
    stalling_for_event := BitVec.ofBool stallEv
    event_set          := inp.wdata.extractLsb' 0 24
    event_set_valid    := BitVec.ofBool (wen && (inp.waddr == 28#6))
    event_clr          := inp.wdata.extractLsb' 0 24
    event_clr_valid    := BitVec.ofBool (wen && (inp.waddr == 29#6)) }

/-- Pure sequential next-state evaluation matching `picoRegsBioNext`. -/
@[expose] def picoRegsBioEvalNext (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    PicoRegsBioState :=
  let rstn := inp.reset_n != 0#1
  let wen := inp.wen != 0#1
  { regs :=
      if wen && (inp.waddr.extractLsb' 4 2 == 0#2) then
        writeReg st.regs (inp.waddr.extractLsb' 0 4) inp.wdata
      else st.regs
    gpio_mask :=
      if !rstn then 0xffffffff#32
      else if wen && (inp.waddr == 26#6) then inp.wdata
      else st.gpio_mask
    event_mask :=
      if !rstn then 0#32
      else if wen && (inp.waddr == 27#6) then inp.wdata
      else st.event_mask }

/-- Pure combined `(state', out)` evaluation matching `qPicoRegsBio.stepFn`. -/
@[expose] def picoRegsBioEvalStep (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    PicoRegsBioState × PicoRegsBioOut :=
  (picoRegsBioEvalNext st inp, picoRegsBioEvalOut st inp)

/-! ## 5. Exact Flop-Count, Zero-Padding & Well-Formedness Theorems (`<= std3`) -/

/-- Exact flip-flop count of `PicoRegsBioState`: `15 × 32 + 32 + 32 = 544` FF. -/
theorem picoRegsBioState_size : PicoRegsBioState.qtype.size = 544 := by decide

/-- Zero-padding guarantee for `PicoRegsBioState`. -/
theorem picoRegsBioState_noPadding : PicoRegsBioState.qtype.hasNoPadding = true := by decide

/-- Combined layout check for `picorv32_regs_bio` state (`544` FF, no padding). -/
theorem picoRegsBio_layout_checks :
    PicoRegsBioState.qtype.size = 544 ∧
    PicoRegsBioState.qtype.hasNoPadding = true := by decide

/-- PHOAS well-formedness of `picoRegsBioStepFn`. -/
theorem picoRegsBioStepFn_wf : QFns.Wf picoRegsBioStepFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Sequential module well-formedness of `qPicoRegsBio`. -/
theorem qPicoRegsBio_wf : qPicoRegsBio.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
