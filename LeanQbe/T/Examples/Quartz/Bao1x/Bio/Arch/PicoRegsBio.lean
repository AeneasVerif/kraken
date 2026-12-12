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

/-! ## 6. Denotational Step Equivalence Bridge (`qPicoRegsBio.stepFn` ↔ Pure Eval) -/

private theorem qvec_getD_modify_same {α : Type} (d : α) :
    {n : Nat} → (v : QVec α n) → (i : Nat) → (hi : i < n) → (f : α → α) →
    (v.modify i f).getD d i = f (v.getD d i)
  | 0, .nil, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ + 1, .cons _ _, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, hi, f =>
      qvec_getD_modify_same d tl i (Nat.lt_of_succ_lt_succ hi) f

private theorem qvec_getD_modify_ne {α : Type} (d : α) :
    {n : Nat} → (v : QVec α n) → (i j : Nat) → (hij : i ≠ j) → (f : α → α) →
    (v.modify i f).getD d j = v.getD d j
  | 0, .nil, _, _, _, _ => rfl
  | _ + 1, .cons _ _, 0, 0, hij, _ => absurd rfl hij
  | _ + 1, .cons _ _, 0, _ + 1, _, _ => rfl
  | _ + 1, .cons _ _, _ + 1, 0, _, _ => rfl
  | _ + 1, .cons _ tl, i + 1, j + 1, hij, f =>
      qvec_getD_modify_ne d tl i j (fun h => hij (congrArg Nat.succ h)) f

private theorem qvec_getD_oob {α : Type} (d : α) :
    {n : Nat} → (v : QVec α n) → (i : Nat) → (hi : n ≤ i) →
    v.getD d i = d
  | 0, .nil, _, _ => rfl
  | _ + 1, .cons _ _, 0, hi => absurd hi (Nat.not_le_of_lt (Nat.zero_lt_succ _))
  | _ + 1, .cons _ tl, i + 1, hi =>
      qvec_getD_oob d tl i (Nat.le_of_succ_le_succ hi)

private theorem qvec_modify_oob {α : Type} :
    {n : Nat} → (v : QVec α n) → (i : Nat) → (hi : n ≤ i) → (f : α → α) →
    v.modify i f = v
  | 0, .nil, _, _, _ => rfl
  | _ + 1, .cons _ _, 0, hi, _ => absurd hi (Nat.not_le_of_lt (Nat.zero_lt_succ _))
  | _ + 1, .cons hd tl, i + 1, hi, f => by
      simp only [QVec.modify, qvec_modify_oob tl i (Nat.le_of_succ_le_succ hi) f]

private theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

private theorem bv1_or_eq_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

private theorem bv1_eq_zero_eq_not_ne (a : BitVec 1) :
    (a == 0#1) = !(a != 0#1) := by
  revert a; decide

private theorem bv1_ofBool_ne_zero (b : Bool) :
    (BitVec.ofBool b != 0#1) = b := by
  cases b <;> decide

private theorem bv_app4_r2l (b3 b2 b1 b0 : BitVec 1) :
    b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0 := by
  revert b3 b2 b1 b0; decide

/-- Exact bridge between the Quartz sequential step `qPicoRegsBio.stepFn` and the pure Lean
record step `(picoRegsBioEvalNext, picoRegsBioEvalOut)`. -/
theorem qPicoRegsBio_stepFn_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    qPicoRegsBio.stepFn st.toQ inp.toQ =
      ((picoRegsBioEvalNext st inp).toQ, (picoRegsBioEvalOut st inp).toQ) := by
  rcases st with ⟨regs, gm, em⟩
  rcases inp with ⟨rstn, wen, ren1, ren2, wa, ra1, ra2, wd, f0, f1, f2, f3, gp, ev, cid, cc⟩
  dsimp only [QSeqModule.stepFn, qPicoRegsBio, mkSeq, picoRegsBioStepFn, stepPicoRegsBio,
    picoRegsBioNext, picoRegsBioOut, picoRegsBioReadData,
    picoRegsBioEvalNext, picoRegsBioEvalOut, picoRegsBioLookup,
    readReg, writeReg, regStorageIdx, QVec.set,
    PicoRegsBioState.toQ, PicoRegsBioIn.toQ, PicoRegsBioOut.toQ,
    PicoRegsBioState.qtype, PicoRegsBioIn.qtype, PicoRegsBioOut.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero, bv1_eq_zero_eq_not_ne,
    BitVec.cast_eq, Bool.and_assoc]
  rw [bv_app4_r2l, bv_app4_r2l]
  rfl

/-- Next-state projection of `qPicoRegsBio.stepFn` in structured record form. -/
theorem qPicoRegsBio_stepFn_next (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1 = picoRegsBioEvalNext st inp := by
  rw [qPicoRegsBio_stepFn_eq]
  exact PicoRegsBioState.ofQ_toQ _

/-- Output projection of `qPicoRegsBio.stepFn` in structured record form. -/
theorem qPicoRegsBio_stepFn_out (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2 = picoRegsBioEvalOut st inp := by
  rw [qPicoRegsBio_stepFn_eq]
  exact PicoRegsBioOut.ofQ_toQ _

/-! ## 7. Storage-Index Map, `x0`, GPR Read-After-Write & Frame Theorems -/

/-- `x0` maps to out-of-bounds storage index `15`. -/
theorem regStorageIdx_zero : regStorageIdx 0#4 = 15 := by decide

/-- Exact arithmetic formula for the inverted storage index: `regStorageIdx a = 15 - a.toNat`. -/
theorem regStorageIdx_eq_sub (a : BitVec 4) : regStorageIdx a = 15 - a.toNat := by
  revert a; decide

/-- Every non-zero general register `x1`..`x15` maps strictly inside `regs[0:14]`. -/
theorem regStorageIdx_lt_of_ne_zero (a : BitVec 4) (ha : a ≠ 0#4) : regStorageIdx a < 15 := by
  revert a ha; decide

/-- The inverted storage-index map is injective on all 4-bit register indices. -/
theorem regStorageIdx_inj {a b : BitVec 4} (h : regStorageIdx a = regStorageIdx b) : a = b := by
  revert a b h; decide

/-- Bijection between `x1`..`x15` and storage slots `Fin 15` (`regs[0:14]`). -/
theorem regStorageIdx_surj (i : Fin 15) :
    ∃ a : BitVec 4, a ≠ 0#4 ∧ regStorageIdx a = i.val := by
  refine ⟨BitVec.ofNat 4 (15 - i.val), ?_, ?_⟩
  · have hi := i.isLt
    intro h
    have hval : (BitVec.ofNat 4 (15 - i.val)).toNat = 0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hval
    omega
  · rw [regStorageIdx_eq_sub]
    have hi := i.isLt
    simp only [BitVec.toNat_ofNat]
    omega

/-- Reading `x0` from `regs` always returns `0#32`. -/
theorem readReg_zero (regs : QVec (BitVec 32) 15) : readReg regs 0#4 = 0#32 := by
  unfold readReg
  rw [regStorageIdx_zero]
  exact qvec_getD_oob 0#32 regs 15 (Nat.le_refl 15)

/-- Writing `x0` in `regs` is a no-op. -/
theorem writeReg_zero (regs : QVec (BitVec 32) 15) (v : BitVec 32) :
    writeReg regs 0#4 v = regs := by
  unfold writeReg QVec.set
  rw [regStorageIdx_zero]
  exact qvec_modify_oob regs 15 (Nat.le_refl 15) (fun _ => v)

/-- Read-after-write for `x1`..`x15` (`a ≠ 0#4`). -/
theorem readReg_writeReg_same (regs : QVec (BitVec 32) 15) (a : BitVec 4) (ha : a ≠ 0#4)
    (v : BitVec 32) :
    readReg (writeReg regs a v) a = v := by
  unfold readReg writeReg QVec.set
  exact qvec_getD_modify_same 0#32 regs (regStorageIdx a) (regStorageIdx_lt_of_ne_zero a ha) _

/-- Frame property for `x0`..`x15`: writing register `a` leaves every other register `b ≠ a`
unchanged. -/
theorem readReg_writeReg_other (regs : QVec (BitVec 32) 15) (a b : BitVec 4) (hab : a ≠ b)
    (v : BitVec 32) :
    readReg (writeReg regs a v) b = readReg regs b := by
  unfold readReg writeReg QVec.set
  exact qvec_getD_modify_ne 0#32 regs (regStorageIdx a) (regStorageIdx b)
    (fun h => hab (regStorageIdx_inj h)) _

/-- Port 1 reads `0#32` when `raddr1 = 0#6` (`x0`). -/
theorem picoRegsBio_read1_x0 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 0#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [qPicoRegsBio_stepFn_out]
  simp only [picoRegsBioEvalOut, picoRegsBioLookup, h]
  exact readReg_zero st.regs

/-- Port 2 reads `0#32` when `raddr2 = 0#6` (`x0`). -/
theorem picoRegsBio_read2_x0 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr2 = 0#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata2 = 0#32 := by
  rw [qPicoRegsBio_stepFn_out]
  simp only [picoRegsBioEvalOut, picoRegsBioLookup, h]
  exact readReg_zero st.regs

/-- Writing to `x0` (`waddr = 0#6`) leaves `regs` unchanged. -/
theorem picoRegsBio_write_x0_regs (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.waddr = 0#6) :
    (PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1).regs = st.regs := by
  rw [qPicoRegsBio_stepFn_next]
  simp only [picoRegsBioEvalNext, h]
  split
  · exact writeReg_zero st.regs inp.wdata
  · rfl

/-- Port 1 read of any general register `x0`..`x15` (`raddr1[5:4] = 0`). -/
theorem picoRegsBio_read1_gpr (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1.extractLsb' 4 2 = 0#2) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 =
      readReg st.regs (inp.raddr1.extractLsb' 0 4) := by
  rw [qPicoRegsBio_stepFn_out]
  simp [picoRegsBioEvalOut, picoRegsBioLookup, h]

/-- Port 2 read of any general register `x0`..`x15` (`raddr2[5:4] = 0`). -/
theorem picoRegsBio_read2_gpr (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr2.extractLsb' 4 2 = 0#2) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata2 =
      readReg st.regs (inp.raddr2.extractLsb' 0 4) := by
  rw [qPicoRegsBio_stepFn_out]
  simp [picoRegsBioEvalOut, picoRegsBioLookup, h]

/-- Step-level read-after-write for `x1`..`x15`: after a write to `waddr ∈ 1..15` (`wen = 1`),
reading `waddr` in the next cycle returns `wdata`. -/
theorem picoRegsBio_write_gpr_raw (st : PicoRegsBioState) (inp inp2 : PicoRegsBioIn)
    (hwen : inp.wen = 1#1)
    (hhi : inp.waddr.extractLsb' 4 2 = 0#2)
    (hlo : inp.waddr.extractLsb' 0 4 ≠ 0#4)
    (hr : inp2.raddr1 = inp.waddr) :
    let st' := PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st'.toQ inp2.toQ).2).rdata1 = inp.wdata := by
  intro st'
  have hst' : st' = picoRegsBioEvalNext st inp := qPicoRegsBio_stepFn_next st inp
  rw [qPicoRegsBio_stepFn_out, hst']
  simp only [picoRegsBioEvalOut, picoRegsBioLookup, picoRegsBioEvalNext, hr, hhi, hwen]
  simp only [beq_self_eq_true, Bool.and_true, ite_true]
  exact readReg_writeReg_same st.regs (inp.waddr.extractLsb' 0 4) hlo inp.wdata

/-- Step-level frame for `x1`..`x15`: writing `waddr` leaves every other GPR `r ≠ waddr[3:0]`
unchanged in `regs`. -/
theorem picoRegsBio_write_gpr_frame (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (r : BitVec 4) (hne : inp.waddr.extractLsb' 0 4 ≠ r) :
    let st' := PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1
    readReg st'.regs r = readReg st.regs r := by
  intro st'
  rw [show st' = picoRegsBioEvalNext st inp from qPicoRegsBio_stepFn_next st inp]
  simp only [picoRegsBioEvalNext]
  split
  · exact readReg_writeReg_other st.regs (inp.waddr.extractLsb' 0 4) r hne inp.wdata
  · rfl

/-- Device-range writes (`waddr[5:4] ≠ 0`) never modify `regs`. -/
theorem picoRegsBio_device_write_preserves_regs (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.waddr.extractLsb' 4 2 ≠ 0#2) :
    (PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1).regs = st.regs := by
  rw [qPicoRegsBio_stepFn_next]
  simp only [picoRegsBioEvalNext]
  have hbeq : (inp.waddr.extractLsb' 4 2 == 0#2) = false := beq_false_of_ne h
  simp [hbeq]

/-! ## 8. Reset Values of `gpio_mask` and `event_mask` -/

/-- Asserting active-low `reset_n = 0#1` resets `gpio_mask` to `0xffff_ffff` and `event_mask` to
`0x0000_0000`. -/
theorem picoRegsBio_reset_masks (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 0#1) :
    let st' := PicoRegsBioState.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).1
    st'.gpio_mask = 0xffffffff#32 ∧ st'.event_mask = 0#32 := by
  rw [qPicoRegsBio_stepFn_next]
  simp [picoRegsBioEvalNext, hrst]

/-! ## 9. Per-Device-Address (`x16`..`x31`) Read & Write Rewrite Lemmas -/

/-- Pure read-data rewrite rules for every device address `x16`..`x31`. -/
theorem picoRegsBioLookup_x16 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 16#6 = inp.regfifo_rdata_0 := rfl
theorem picoRegsBioLookup_x17 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 17#6 = inp.regfifo_rdata_1 := rfl
theorem picoRegsBioLookup_x18 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 18#6 = inp.regfifo_rdata_2 := rfl
theorem picoRegsBioLookup_x19 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 19#6 = inp.regfifo_rdata_3 := rfl
theorem picoRegsBioLookup_x20 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 20#6 = 0#32 := rfl
theorem picoRegsBioLookup_x21 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 21#6 = inp.gpio_pins := rfl
theorem picoRegsBioLookup_x22 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 22#6 = 0#32 := rfl
theorem picoRegsBioLookup_x23 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 23#6 = 0#32 := rfl
theorem picoRegsBioLookup_x24 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 24#6 = 0#32 := rfl
theorem picoRegsBioLookup_x25 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 25#6 = 0#32 := rfl
theorem picoRegsBioLookup_x26 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 26#6 = st.gpio_mask := rfl
theorem picoRegsBioLookup_x27 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 27#6 = st.event_mask := rfl
theorem picoRegsBioLookup_x28 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 28#6 = 0#32 := rfl
theorem picoRegsBioLookup_x29 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 29#6 = 0#32 := rfl
theorem picoRegsBioLookup_x30 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 30#6 = inp.aggregated_events := rfl
theorem picoRegsBioLookup_x31 (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    picoRegsBioLookup st inp 31#6 = inp.core_id ++ inp.clk_count := rfl

/-- Step-level port-1 read data equals `picoRegsBioLookup st inp inp.raddr1`. -/
theorem picoRegsBio_rdata1_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 =
      picoRegsBioLookup st inp inp.raddr1 := by
  rw [qPicoRegsBio_stepFn_out]; rfl

/-- Step-level port-2 read data equals `picoRegsBioLookup st inp inp.raddr2`. -/
theorem picoRegsBio_rdata2_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata2 =
      picoRegsBioLookup st inp inp.raddr2 := by
  rw [qPicoRegsBio_stepFn_out]; rfl

/-- Step-level read rewrite rules on `qPicoRegsBio.stepFn` for every device address `x16`..`x31`
(port 1; identical rules hold for `rdata2` via `picoRegsBio_rdata2_eq` and
`picoRegsBioLookup_x16`..`picoRegsBioLookup_x31`). -/
theorem picoRegsBio_read1_x16 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 16#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = inp.regfifo_rdata_0 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x17 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 17#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = inp.regfifo_rdata_1 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x18 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 18#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = inp.regfifo_rdata_2 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x19 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 19#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = inp.regfifo_rdata_3 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x20 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 20#6) :
    let out := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2
    out.rdata1 = 0#32 ∧ out.quanta_halt = 1#1 := by
  refine ⟨by rw [picoRegsBio_rdata1_eq, h]; rfl, ?_⟩
  rw [qPicoRegsBio_stepFn_out]; simp [picoRegsBioEvalOut, h]
theorem picoRegsBio_read1_x21 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 21#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = inp.gpio_pins := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x22 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 22#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x23 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 23#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x24 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 24#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x25 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 25#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x26 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 26#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = st.gpio_mask := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x27 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 27#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = st.event_mask := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x28 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 28#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x29 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 29#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 = 0#32 := by
  rw [picoRegsBio_rdata1_eq, h]; rfl
theorem picoRegsBio_read1_x30 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 30#6) :
    let out := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2
    out.rdata1 = inp.aggregated_events ∧
    (inp.ren1 = 1#1 → out.stalling_for_event =
      BitVec.ofBool (((st.event_mask &&& inp.aggregated_events) == 0#32) &&
        (st.event_mask != 0#32))) := by
  refine ⟨by rw [picoRegsBio_rdata1_eq, h]; rfl, fun hren => ?_⟩
  rw [qPicoRegsBio_stepFn_out]; simp [picoRegsBioEvalOut, h, hren]
theorem picoRegsBio_read1_x31 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 31#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).rdata1 =
      inp.core_id ++ inp.clk_count := by
  rw [picoRegsBio_rdata1_eq, h]; rfl

/-- Exact `regfifo_rd` output bit for FIFO `k ∈ {0,1,2,3}` (address `16+k`), showing that `raddr2`
overwrites `raddr1` when both address the same FIFO (faithful to RTL blocking assignment). -/
theorem picoRegsBio_regfifo_rd_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    let out := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2
    let rdBit (a : BitVec 6) : BitVec 1 :=
      if inp.raddr2 == a then inp.ren2 else if inp.raddr1 == a then inp.ren1 else 0#1
    out.regfifo_rd = rdBit 19#6 ++ rdBit 18#6 ++ rdBit 17#6 ++ rdBit 16#6 := by
  rw [qPicoRegsBio_stepFn_out]; rfl

/-- BIO RTL quirk: when `raddr1 = raddr2 = 16#6` with `ren1 = 1#1` and `ren2 = 0#1`, `casez(raddr2)`
overwrites `regfifo_rd[0]` to `0` (suppressing the FIFO-0 read strobe). -/
theorem picoRegsBio_regfifo_rd_raddr2_overrides_raddr1 (st : PicoRegsBioState)
    (inp : PicoRegsBioIn) (h1 : inp.raddr1 = 16#6) (h2 : inp.raddr2 = 16#6)
    (he1 : inp.ren1 = 1#1) (he2 : inp.ren2 = 0#1) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).regfifo_rd = 0#4 := by
  rw [qPicoRegsBio_stepFn_out]
  simp [picoRegsBioEvalOut, h1, h2, he1, he2]

/-- Exact characterization of `quanta_halt`: asserted on write to `x20` or ANY `raddr1 = 20` /
`raddr2 = 20` (ungated by `ren1`/`ren2` — the BIO "phantom rs2" erratum). -/
theorem picoRegsBio_quanta_halt_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).quanta_halt =
      BitVec.ofBool (((inp.wen != 0#1) && (inp.waddr == 20#6)) ||
        (inp.raddr1 == 20#6) || (inp.raddr2 == 20#6)) := by
  rw [qPicoRegsBio_stepFn_out]
  simp only [picoRegsBioEvalOut, Bool.or_assoc]

/-- Reading `x20` on port 1 or port 2 asserts `quanta_halt = 1#1` regardless of `ren1`/`ren2`. -/
theorem picoRegsBio_quanta_halt_of_read_x20 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (h : inp.raddr1 = 20#6 ∨ inp.raddr2 = 20#6) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).quanta_halt = 1#1 := by
  rw [picoRegsBio_quanta_halt_eq]
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Exact characterization of `stalling_for_event` on reads of `x30`. -/
theorem picoRegsBio_stalling_for_event_eq (st : PicoRegsBioState) (inp : PicoRegsBioIn) :
    (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn st.toQ inp.toQ).2).stalling_for_event =
      BitVec.ofBool (((st.event_mask &&& inp.aggregated_events) == 0#32) &&
        (st.event_mask != 0#32) &&
        (((inp.ren1 != 0#1) && (inp.raddr1 == 30#6)) ||
         ((inp.ren2 != 0#1) && (inp.raddr2 == 30#6)))) := by
  rw [qPicoRegsBio_stepFn_out]; rfl

/-- When `wen = 0#1` and `reset_n = 1#1`, no state changes and all write strobes are `0`. -/
theorem picoRegsBio_write_disabled (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 0#1) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen]
  refine ⟨by cases st; rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x16` (FIFO 0 push). -/
theorem picoRegsBio_write_x16 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 16#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0x1#4 ∧ out.regfifo_wdata = inp.wdata ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x17` (FIFO 1 push). -/
theorem picoRegsBio_write_x17 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 17#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0x2#4 ∧ out.regfifo_wdata = inp.wdata ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x18` (FIFO 2 push). -/
theorem picoRegsBio_write_x18 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 18#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0x4#4 ∧ out.regfifo_wdata = inp.wdata ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x19` (FIFO 3 push). -/
theorem picoRegsBio_write_x19 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 19#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0x8#4 ∧ out.regfifo_wdata = inp.wdata ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x20` (quantum halt). -/
theorem picoRegsBio_write_x20 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 20#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.quanta_halt = 1#1 ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp

/-- Write side-effect rewrite rule for `x21` (GPIO masked set + clear). -/
theorem picoRegsBio_write_x21 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 21#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.gpio_set_valid = 1#1 ∧ out.gpio_clr_valid = 1#1 ∧
    out.gpio_set = (st.gpio_mask &&& inp.wdata) ∧
    out.gpio_clr = (st.gpio_mask &&& ~~~inp.wdata) ∧
    out.regfifo_wr = 0#4 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x22` (GPIO masked set only). -/
theorem picoRegsBio_write_x22 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 22#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.gpio_set_valid = 1#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpio_set = (st.gpio_mask &&& inp.wdata) ∧
    out.regfifo_wr = 0#4 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x23` (GPIO masked clear only; note `gpio_clr` uses
`~~~inp.wdata` in the RTL). -/
theorem picoRegsBio_write_x23 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 23#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 1#1 ∧
    out.gpio_clr = (st.gpio_mask &&& ~~~inp.wdata) ∧
    out.regfifo_wr = 0#4 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x24` (GPIO direction set). -/
theorem picoRegsBio_write_x24 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 24#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.gpdir_set_valid = 1#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.gpdir_set = (st.gpio_mask &&& inp.wdata) ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x25` (GPIO direction clear). -/
theorem picoRegsBio_write_x25 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 25#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 1#1 ∧
    out.gpdir_clr = (st.gpio_mask &&& inp.wdata) ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x26` (`gpio_mask` update). -/
theorem picoRegsBio_write_x26 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 26#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = { st with gpio_mask := inp.wdata } ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x27` (`event_mask` update). -/
theorem picoRegsBio_write_x27 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 27#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = { st with event_mask := inp.wdata } ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x28` (event set, low 24 bits). -/
theorem picoRegsBio_write_x28 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 28#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.event_set_valid = 1#1 ∧ out.event_clr_valid = 0#1 ∧
    out.event_set = inp.wdata.extractLsb' 0 24 ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x29` (event clear, low 24 bits). -/
theorem picoRegsBio_write_x29 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 29#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 1#1 ∧
    out.event_clr = inp.wdata.extractLsb' 0 24 ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x30` (read-only aggregated events: write is ignored). -/
theorem picoRegsBio_write_x30 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 30#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Write side-effect rewrite rule for `x31` (read-only `{core_id, clk_count}`: write ignored). -/
theorem picoRegsBio_write_x31 (st : PicoRegsBioState) (inp : PicoRegsBioIn)
    (hrst : inp.reset_n = 1#1) (hwen : inp.wen = 1#1) (hwa : inp.waddr = 31#6) :
    let step := qPicoRegsBio.stepFn st.toQ inp.toQ
    let st' := PicoRegsBioState.ofQ step.1
    let out := PicoRegsBioOut.ofQ step.2
    st' = st ∧
    out.regfifo_wr = 0#4 ∧
    out.gpio_set_valid = 0#1 ∧ out.gpio_clr_valid = 0#1 ∧
    out.gpdir_set_valid = 0#1 ∧ out.gpdir_clr_valid = 0#1 ∧
    out.event_set_valid = 0#1 ∧ out.event_clr_valid = 0#1 := by
  simp only [qPicoRegsBio_stepFn_next, qPicoRegsBio_stepFn_out, picoRegsBioEvalNext,
    picoRegsBioEvalOut, hrst, hwen, hwa]
  refine ⟨by cases st; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
