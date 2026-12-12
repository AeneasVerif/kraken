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
    let div_counter_next :=
      if inp.reset then 0#24
      else if use_divider then cnt_run
      else st.div_counter
    let pen_next :=
      if inp.reset then 1#1
      else if use_divider then pen_run
      else st.pen
    let old_pen_next :=
      if inp.reset then 0#1
      else if use_divider then st.pen
      else st.old_pen
    let st_next : PioDividerState := {
      div_counter := div_counter_next,
      pen         := pen_next,
      old_pen     := old_pen_next
    }
    let out : PioDividerOut := { penable := penable }
    (st_next, out))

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

/-! ## 4. Functional Semantics, Recurrence & Periodicity Theorems -/

/-- Fixed-point divisor value `D = div_int * 256 + div_frac` (`0 ≤ D < 2^24`). -/
@[expose] def divVal (di : BitVec 16) (df : BitVec 8) : Nat :=
  di.toNat * 256 + df.toNat

/-- Reset / restart state of `pio_divider`: `div_counter = 0`, `pen = 1`, `old_pen = 0`. -/
@[expose] def pioDividerResetState : PioDividerState :=
  { div_counter := 0#24, pen := 1#1, old_pen := 0#1 }

/-- Plain-Lean step specification equivalent to `qPioDivider.stepFn`. -/
@[expose] def pioDividerStepSpec (st : PioDividerState) (inp : PioDividerIn) :
    PioDividerState × PioDividerOut :=
  let useDiv : Bool := !((inp.div_int == 0#16) && (inp.div_frac == 0#8))
  let divint1 : Bool := inp.div_int == 1#16
  let div : BitVec 24 := inp.div_int ++ inp.div_frac
  let risingPen : Bool := (st.pen != 0#1) && (st.old_pen == 0#1)
  let penable : BitVec 1 := BitVec.ofBool ((risingPen || !useDiv) != divint1)
  let divSub : BitVec 24 := div - 256#24
  let wrap : Bool := (inp.div_int != 0#16) && (st.div_counter ≥ divSub)
  let cntRun : BitVec 24 :=
    if wrap then st.div_counter - divSub else st.div_counter + 256#24
  let penRun : BitVec 1 := BitVec.ofBool (st.div_counter.toNat < div.toNat / 2)
  let st' : PioDividerState :=
    if inp.reset != 0#1 then pioDividerResetState
    else if useDiv then { div_counter := cntRun, pen := penRun, old_pen := st.pen }
    else st
  (st', { penable := penable })

private theorem bv1_ofBool_ne_zero (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> decide

private theorem bv1_ofBool_eq_zero (b : Bool) :
    BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) := by
  cases b <;> decide

private theorem bv1_and_ofBool (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> decide

private theorem bv1_or_ofBool (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> decide

private theorem bv1_xor_ofBool (a b : Bool) :
    (BitVec.ofBool a ^^^ BitVec.ofBool b) = BitVec.ofBool (a != b) := by
  cases a <;> cases b <;> decide

private theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& BitVec.ofBool (b == 0#1)) = BitVec.ofBool ((a != 0#1) && (b == 0#1)) := by
  revert a b; decide

private theorem div_cast_eq (di : BitVec 16) (df : BitVec 8) :
    BitVec.cast (by omega) (di ++ df) = (di ++ df) := rfl

private theorem div_toNat_eq (di : BitVec 16) (df : BitVec 8) :
    (di ++ df).toNat = divVal di df := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt df.isLt, Nat.shiftLeft_eq]
  simp [divVal]

private theorem divHalf_toNat (x : BitVec 24) :
    (BitVec.cast (by omega) (0#1 ++ BitVec.extractLsb' 1 23 x) : BitVec 24).toNat =
      x.toNat / 2 := by
  have hx : x.toNat < 2 ^ 24 := x.isLt
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  have h1 : x.toNat >>> 1 = x.toNat / 2 := Nat.shiftRight_eq_div_pow x.toNat 1
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv24_ule_eq (a b : BitVec 24) :
    BitVec.ule b a = decide (a ≥ b) := by
  simp [BitVec.ule, BitVec.le_def]

private theorem bv24_ult_eq (a b : BitVec 24) :
    BitVec.ult a b = decide (a.toNat < b.toNat) := rfl

/-- Exact denotational bridge between `qPioDivider.stepFn` and `pioDividerStepSpec`. -/
theorem qPioDivider_stepFn_eq (st : PioDividerState) (inp : PioDividerIn) :
    let res := qPioDivider.stepFn st.toQ inp.toQ
    (PioDividerState.ofQ res.1, PioDividerOut.ofQ res.2) = pioDividerStepSpec st inp := by
  rcases st with ⟨cnt, pen, oldPen⟩
  rcases inp with ⟨rst, di, df⟩
  let st0 : PioDividerState := ⟨cnt, pen, oldPen⟩
  let inp0 : PioDividerIn := ⟨rst, di, df⟩
  let useDivQ := BitVec.ofBool ((BitVec.ofBool (di == 0#16) &&& BitVec.ofBool (df == 0#8)) == 0#1)
  let divint1Q := BitVec.ofBool (di == 1#16)
  let divQ : BitVec 24 := BitVec.cast (Nat.add_comm 16 8) (di ++ df)
  let divSubQ := divQ - 256#24
  let wrapQ := BitVec.ofBool (BitVec.ofBool (di == 0#16) == 0#1) &&&
    BitVec.ofBool (BitVec.ule divSubQ cnt)
  let divHalfQ : BitVec 24 :=
    BitVec.cast (Nat.add_comm 1 23) (0#1 ++ BitVec.extractLsb' 1 23 divQ)
  let penRunQ := BitVec.ofBool (BitVec.ult cnt divHalfQ)
  let penableQ :=
    ((pen &&& BitVec.ofBool (oldPen == 0#1)) ||| BitVec.ofBool (useDivQ == 0#1)) ^^^ divint1Q
  have h1 :
      (PioDividerState.ofQ (qPioDivider.stepFn st0.toQ inp0.toQ).1,
       PioDividerOut.ofQ (qPioDivider.stepFn st0.toQ inp0.toQ).2) =
      ({ div_counter := if rst != 0#1 then 0#24
            else if useDivQ != 0#1 then (if wrapQ != 0#1 then cnt - divSubQ else cnt + 256#24)
            else cnt,
         pen := if rst != 0#1 then 1#1 else if useDivQ != 0#1 then penRunQ else pen,
         old_pen := if rst != 0#1 then 0#1 else if useDivQ != 0#1 then pen else oldPen },
       { penable := penableQ }) := rfl
  dsimp only [pioDividerStepSpec, pioDividerResetState]
  rw [h1]
  dsimp only [useDivQ, divint1Q, divQ, divSubQ, wrapQ, divHalfQ, penRunQ, penableQ]
  simp only [div_cast_eq, bv1_and_eq_ofBool, bv1_and_ofBool, bv1_ofBool_eq_zero, bv1_or_ofBool,
    bv1_xor_ofBool, bv1_ofBool_ne_zero, bv24_ule_eq, bv24_ult_eq, divHalf_toNat]
  have hne : (!(di == 0#16)) = (di != 0#16) := by
    cases h : (di == 0#16) <;> simp [bne, h]
  rw [hne]
  cases (rst != 0#1) <;> cases !((di == 0#16) && (df == 0#8)) <;> simp

/-- Synchronous reset / restart: whenever `inp.reset = 1#1`, the next state is
`pioDividerResetState` (`div_counter = 0`, `pen = 1`, `old_pen = 0`). -/
theorem qPioDivider_reset (st : PioDividerState) (inp : PioDividerIn) (hrst : inp.reset = 1#1) :
    PioDividerState.ofQ (qPioDivider.stepFn st.toQ inp.toQ).1 = pioDividerResetState := by
  have h := congrArg Prod.fst (qPioDivider_stepFn_eq st inp)
  dsimp only at h
  rw [h]
  simp [pioDividerStepSpec, hrst]

/-- Divider-disabled bypass: when `reset = 0`, `div_int = 0`, `div_frac = 0`, `penable = 1`
combinatorially and all 26 state bits hold unchanged. -/
theorem qPioDivider_disabled_bypass (st : PioDividerState) :
    let inp : PioDividerIn := { reset := 0#1, div_int := 0#16, div_frac := 0#8 }
    let res := qPioDivider.stepFn st.toQ inp.toQ
    PioDividerState.ofQ res.1 = st ∧ (PioDividerOut.ofQ res.2).penable = 1#1 := by
  dsimp only
  have h := qPioDivider_stepFn_eq st { reset := 0#1, div_int := 0#16, div_frac := 0#8 }
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only [pioDividerStepSpec] at h1 h2
  refine ⟨by rw [h1]; rfl, ?_⟩
  rw [h2]; simp

/-- Sub-unit divisor regime (`div_int = 0`, `div_frac ≠ 0`): because Verilog compares against
32-bit `div - 256`, `wrap` is never taken and `div_counter` increments by `256` mod `2^24`. -/
theorem qPioDivider_sub_unit_step (st : PioDividerState) (df : BitVec 8) (hdf : df ≠ 0#8) :
    let inp : PioDividerIn := { reset := 0#1, div_int := 0#16, div_frac := df }
    let st' := PioDividerState.ofQ (qPioDivider.stepFn st.toQ inp.toQ).1
    st'.div_counter = st.div_counter + 256#24 ∧
    st'.pen = BitVec.ofBool (st.div_counter.toNat < df.toNat / 2) ∧
    st'.old_pen = st.pen := by
  dsimp only
  have h := congrArg Prod.fst
    (qPioDivider_stepFn_eq st { reset := 0#1, div_int := 0#16, div_frac := df })
  dsimp only [pioDividerStepSpec] at h
  have hdfB : (df == 0#8) = false := beq_false_of_ne hdf
  have hdiv : (0#16 ++ df).toNat = df.toNat := by
    rw [div_toNat_eq]; simp [divVal]
  rw [h]
  simp [hdfB, hdiv]

/-- Single-step accumulator recurrence for general `(di, df)` with `di ≠ 0#16` (`divVal ≥ 256`):
if `st.div_counter.toNat < divVal di df`, the next counter is `(st.div_counter.toNat + 256) % D`. -/
theorem qPioDivider_accum_step (st : PioDividerState) (di : BitVec 16) (df : BitVec 8)
    (hdi : di ≠ 0#16) (hlt : st.div_counter.toNat < divVal di df) :
    let inp : PioDividerIn := { reset := 0#1, div_int := di, div_frac := df }
    let st' := PioDividerState.ofQ (qPioDivider.stepFn st.toQ inp.toQ).1
    st'.div_counter.toNat = (st.div_counter.toNat + 256) % divVal di df ∧
    st'.pen = BitVec.ofBool (st.div_counter.toNat < divVal di df / 2) ∧
    st'.old_pen = st.pen := by
  dsimp only
  have h := congrArg Prod.fst
    (qPioDivider_stepFn_eq st { reset := 0#1, div_int := di, div_frac := df })
  dsimp only [pioDividerStepSpec] at h
  have hdiB : (di == 0#16) = false := beq_false_of_ne hdi
  have hdiNe : (di != 0#16) = true := bne_iff_ne.mpr hdi
  have hdiPos : 1 ≤ di.toNat := by
    have : di.toNat ≠ 0 := fun hz => hdi (BitVec.eq_of_toNat_eq hz)
    omega
  have hDge : 256 ≤ divVal di df := by simp only [divVal]; omega
  have hDlt : divVal di df < 2 ^ 24 := by
    simp only [divVal]; have := di.isLt; have := df.isLt; omega
  have hdivNat : (di ++ df).toNat = divVal di df := div_toNat_eq di df
  have hsubNat : (di ++ df - 256#24).toNat = divVal di df - 256 := by
    rw [BitVec.toNat_sub_of_le]
    · simp [hdivNat]
    · rw [BitVec.le_def]; simp [hdivNat]; omega
  rw [h]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiB, Bool.false_and,
    Bool.not_false, hdiNe, Bool.true_and, hdivNat]
  refine ⟨?_, trivial, trivial⟩
  by_cases hwrap : di ++ df - 256#24 ≤ st.div_counter
  · have hwrapG : st.div_counter ≥ di ++ df - 256#24 := hwrap
    simp only [hwrapG, decide_true, ↓reduceIte]
    have hcge : divVal di df - 256 ≤ st.div_counter.toNat := by
      rw [BitVec.le_def, hsubNat] at hwrap; exact hwrap
    rw [BitVec.toNat_sub_of_le hwrap, hsubNat]
    have hsum : st.div_counter.toNat + 256 =
        divVal di df + (st.div_counter.toNat - (divVal di df - 256)) := by omega
    rw [hsum, Nat.add_mod_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hwrapG : ¬(st.div_counter ≥ di ++ df - 256#24) := hwrap
    simp only [hwrapG, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hclt : st.div_counter.toNat < divVal di df - 256 := by
      rw [BitVec.le_def, hsubNat] at hwrap; omega
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Constant-divisor input stream with `reset = 0#1`. -/
@[expose] def constDivInputs (di : BitVec 16) (df : BitVec 8) : Nat → PioDividerIn.qtype.interp :=
  fun _ => ({ reset := 0#1, div_int := di, div_frac := df } : PioDividerIn).toQ

/-- **General multi-cycle accumulator recurrence & `penable` formula** over `qPioDivider.stateAt`
and `qPioDivider.outAt`: for any `(di, df)` with `di ≠ 0#16`, starting from `pioDividerResetState`,
at every cycle `k`:
- `div_counter(k) = (256 * k) % D` where `D = di * 256 + df`,
- `pen(k + 1) = ((256 * k) % D < D / 2)`,
- `old_pen(k + 1) = pen(k)`,
- `penable(0) = (di != 1)`, `penable(1) = (di == 1)`, and for `k ≥ 2`,
  `penable(k) = ((p(k-1) && !p(k-2)) != (di == 1))` where `p(m) := (256 * m) % D < D / 2`. -/
theorem qPioDivider_accum_recurrence (di : BitVec 16) (df : BitVec 8) (hdi : di ≠ 0#16) :
    let s0 := pioDividerResetState.toQ
    let inps := constDivInputs di df
    let stAt (k : Nat) := PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)
    let outAt (k : Nat) := PioDividerOut.ofQ (qPioDivider.outAt s0 inps k)
    let D := divVal di df
    let p (m : Nat) : Bool := decide ((256 * m) % D < D / 2)
    (∀ k, (stAt k).div_counter.toNat = (256 * k) % D) ∧
    (∀ k, (stAt (k + 1)).pen = BitVec.ofBool (p k)) ∧
    (∀ k, (stAt (k + 1)).old_pen = (stAt k).pen) ∧
    (outAt 0).penable = BitVec.ofBool (di != 1#16) ∧
    (outAt 1).penable = BitVec.ofBool (di == 1#16) ∧
    (∀ k, (outAt (k + 2)).penable = BitVec.ofBool ((p (k + 1) && !(p k)) != (di == 1#16))) := by
  have hdiPos : 1 ≤ di.toNat := by
    have : di.toNat ≠ 0 := fun hz => hdi (BitVec.eq_of_toNat_eq hz)
    omega
  have hDge : 256 ≤ divVal di df := by simp only [divVal]; omega
  have hDpos : 0 < divVal di df := by omega
  have hdiB : (di == 0#16) = false := beq_false_of_ne hdi
  let s0 := pioDividerResetState.toQ
  let inps := constDivInputs di df
  have hstep : ∀ k,
      PioDividerState.ofQ (qPioDivider.stateAt s0 inps (k + 1)) =
        PioDividerState.ofQ (qPioDivider.stepFn
          (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).toQ
          ({ reset := 0#1, div_int := di, div_frac := df } : PioDividerIn).toQ).1 := by
    intro k
    simp only [QSeqModule.stateAt, PioDividerState.toQ_ofQ, inps, constDivInputs]
  have hcnt : ∀ k,
      (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).div_counter.toNat =
        (256 * k) % divVal di df := by
    intro k
    induction k with
    | zero =>
      simp only [QSeqModule.stateAt, s0, pioDividerResetState, PioDividerState.ofQ_toQ,
        BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod]
    | succ k ih =>
      rw [hstep k]
      have hlt : (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).div_counter.toNat <
          divVal di df := by
        rw [ih]; exact Nat.mod_lt _ hDpos
      have ha := qPioDivider_accum_step
        (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)) di df hdi hlt
      rw [ha.1, ih, Nat.mod_add_mod]
      have hmul : 256 * k + 256 = 256 * (k + 1) := by omega
      rw [hmul]
  have hpen : ∀ k,
      (PioDividerState.ofQ (qPioDivider.stateAt s0 inps (k + 1))).pen =
        BitVec.ofBool (decide ((256 * k) % divVal di df < divVal di df / 2)) := by
    intro k
    rw [hstep k]
    have hlt : (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).div_counter.toNat <
        divVal di df := by
      rw [hcnt k]; exact Nat.mod_lt _ hDpos
    have ha := qPioDivider_accum_step
      (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)) di df hdi hlt
    rw [ha.2.1, hcnt k]
  have hold : ∀ k,
      (PioDividerState.ofQ (qPioDivider.stateAt s0 inps (k + 1))).old_pen =
        (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).pen := by
    intro k
    rw [hstep k]
    have hlt : (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).div_counter.toNat <
        divVal di df := by
      rw [hcnt k]; exact Nat.mod_lt _ hDpos
    exact (qPioDivider_accum_step
      (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)) di df hdi hlt).2.2
  have hout : ∀ k,
      (PioDividerOut.ofQ (qPioDivider.outAt s0 inps k)).penable =
        BitVec.ofBool ((((PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).pen != 0#1) &&
          ((PioDividerState.ofQ (qPioDivider.stateAt s0 inps k)).old_pen == 0#1)) !=
            (di == 1#16)) := by
    intro k
    dsimp only [QSeqModule.outAt, inps, constDivInputs]
    have heq := congrArg Prod.snd
      (qPioDivider_stepFn_eq (PioDividerState.ofQ (qPioDivider.stateAt s0 inps k))
        { reset := 0#1, div_int := di, div_frac := df })
    dsimp only [pioDividerStepSpec] at heq
    rw [PioDividerState.toQ_ofQ] at heq
    rw [heq]
    simp only [hdiB, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_false]
    rfl
  refine ⟨hcnt, hpen, hold, ?_, ?_, ?_⟩
  · rw [hout 0]
    simp only [QSeqModule.stateAt, s0, pioDividerResetState, PioDividerState.ofQ_toQ]
    cases h1 : (di == 1#16) <;> simp [bne, h1]
  · rw [hout 1, hpen 0, hold 0]
    simp only [QSeqModule.stateAt, s0, pioDividerResetState, PioDividerState.ofQ_toQ,
      Nat.mul_zero, Nat.zero_mod]
    have hlt0 : 0 < divVal di df / 2 := by omega
    simp only [hlt0, decide_true]
    cases (di == 1#16) <;> rfl
  · intro k
    rw [hout (k + 2), hpen (k + 1), hold (k + 1), hpen k]
    rw [bv1_ofBool_ne_zero]
    have hb0 : ∀ b : Bool, (BitVec.ofBool b == 0#1) = !b := by intro b; cases b <;> decide
    rw [hb0]

/-- **Exact period for integer divisor `di ≥ 2` (`div_frac = 0#8`):**
After the reset startup pulse (`k = 0`: `penable = 1`, `k = 1`: `penable = 0`), `penable` is
strictly periodic with exact period `di.toNat`, pulsing on cycle `k` iff `k % di.toNat = 1`. -/
theorem qPioDivider_exact_period_int_ge2 (di : BitVec 16) (hge : 2 ≤ di.toNat) :
    let s0 := pioDividerResetState.toQ
    let inps := constDivInputs di 0#8
    let outAt (k : Nat) := PioDividerOut.ofQ (qPioDivider.outAt s0 inps k)
    (outAt 0).penable = 1#1 ∧
    (outAt 1).penable = 0#1 ∧
    (∀ k, 2 ≤ k → (outAt k).penable = BitVec.ofBool (k % di.toNat == 1)) ∧
    (∀ k, 2 ≤ k → (outAt (k + di.toNat)).penable = (outAt k).penable) := by
  have hdi : di ≠ 0#16 := fun h => by subst h; simp at hge
  have hdi1 : di ≠ 1#16 := fun h => by subst h; simp at hge
  have hdi1B : (di == 1#16) = false := beq_false_of_ne hdi1
  have hdi1Ne : (di != 1#16) = true := bne_iff_ne.mpr hdi1
  have hrec := qPioDivider_accum_recurrence di 0#8 hdi
  rcases hrec with ⟨_, _, _, ho0, ho1, ho2⟩
  dsimp only [divVal] at ho0 ho1 ho2
  have hz8 : (0#8 : BitVec 8).toNat = 0 := rfl
  simp only [hz8] at ho0 ho1 ho2
  have hNpos : 0 < di.toNat := by omega
  have hmod : ∀ m,
      decide ((256 * m) % (di.toNat * 256 + 0) < (di.toNat * 256 + 0) / 2) =
      decide (2 * (m % di.toNat) < di.toNat) := by
    intro m
    have h1 : (256 * m) % (di.toNat * 256 + 0) = 256 * (m % di.toNat) := by
      rw [Nat.add_zero, Nat.mul_comm di.toNat 256, Nat.mul_mod_mul_left]
    have h2 : (di.toNat * 256 + 0) / 2 = 128 * di.toNat := by omega
    rw [h1, h2]
    exact decide_eq_decide.mpr (by omega)
  have hkey : ∀ k,
      (PioDividerOut.ofQ (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs di 0#8)
        (k + 2))).penable = BitVec.ofBool ((k + 2) % di.toNat == 1) := by
    intro k
    rw [ho2 k, hmod (k + 1), hmod k, hdi1B, Bool.bne_false]
    congr 1
    have hlt1 : k % di.toNat < di.toNat := Nat.mod_lt k hNpos
    have hmod1 : (k + 1) % di.toNat = (k % di.toNat + 1) % di.toNat := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < di.toNat)]
    have hmod2 : (k + 2) % di.toNat = ((k + 1) % di.toNat + 1) % di.toNat := by
      have h2eq : k + 2 = (k + 1) + 1 := rfl
      rw [h2eq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < di.toNat)]
    by_cases hlast : k % di.toNat = di.toNat - 1
    · have hk1 : (k + 1) % di.toNat = 0 := by
        rw [hmod1, hlast]; have : di.toNat - 1 + 1 = di.toNat := by omega
        rw [this, Nat.mod_self]
      have hk2 : (k + 2) % di.toNat = 1 := by
        rw [hmod2, hk1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < di.toNat)]
      have hpa : 2 * ((k + 1) % di.toNat) < di.toNat := by omega
      have hpb : ¬(2 * (k % di.toNat) < di.toNat) := by omega
      simp [hpa, hpb, hk2]
    · have hk1 : (k + 1) % di.toNat = k % di.toNat + 1 := by
        rw [hmod1, Nat.mod_eq_of_lt (by omega)]
      have hne1 : (k + 2) % di.toNat ≠ 1 := by
        rw [hmod2, hk1]
        by_cases h2 : k % di.toNat + 1 + 1 = di.toNat
        · rw [h2, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hne1B : ((k + 2) % di.toNat == 1) = false := beq_false_of_ne hne1
      rw [hne1B]
      by_cases hp : 2 * (k % di.toNat) < di.toNat
      · simp [hp]
      · have hp1 : ¬(2 * ((k + 1) % di.toNat) < di.toNat) := by omega
        simp [hp, hp1]
  refine ⟨by rw [ho0, hdi1Ne]; rfl, by rw [ho1, hdi1B]; rfl, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    exact hkey m
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have heq1 := hkey m
    have heq2 := hkey (m + di.toNat)
    have hadd : m + di.toNat + 2 = m + 2 + di.toNat := by omega
    rw [hadd] at heq2
    rw [heq2, heq1, Nat.add_mod_right]

/-- **Exact period `1` for `div_int = 1`, `div_frac = 0`:**
After 1-cycle startup (`k = 0`: `penable = 0`), `penable = 1#1` on every cycle `k ≥ 1`. -/
theorem qPioDivider_exact_period_one :
    let s0 := pioDividerResetState.toQ
    let inps := constDivInputs 1#16 0#8
    let outAt (k : Nat) := PioDividerOut.ofQ (qPioDivider.outAt s0 inps k)
    (outAt 0).penable = 0#1 ∧ (∀ k, 1 ≤ k → (outAt k).penable = 1#1) := by
  have hdi : (1#16 : BitVec 16) ≠ 0#16 := by decide
  have hrec := qPioDivider_accum_recurrence 1#16 0#8 hdi
  rcases hrec with ⟨_, _, _, ho0, ho1, ho2⟩
  dsimp only [divVal] at ho0 ho1 ho2
  refine ⟨by rw [ho0]; rfl, ?_⟩
  intro k hk
  match k with
  | 1 => rw [ho1]; rfl
  | m + 2 =>
    rw [ho2 m]
    have hzero : ∀ n, (256 * n) % (1 * 256 + 0) = 0 := by
      intro n
      have : 1 * 256 + 0 = 256 := rfl
      rw [this, Nat.mul_mod_right]
    simp [hzero]

/-- **Restart behavior:** asserting `reset = 1#1` on any cycle `r` from any state `st` re-enters
`pioDividerResetState`, so any subsequent `k`-cycle suffix obeys the same evolution as starting
fresh from reset. -/
theorem qPioDivider_restart_resynchronizes (st : PioDividerState) (rstInp : PioDividerIn)
    (hrst : rstInp.reset = 1#1) (suffixInps : Nat → PioDividerIn.qtype.interp) (k : Nat) :
    let stAfterRst := (qPioDivider.stepFn st.toQ rstInp.toQ).1
    qPioDivider.stateAt stAfterRst suffixInps k =
      qPioDivider.stateAt pioDividerResetState.toQ suffixInps k ∧
    qPioDivider.outAt stAfterRst suffixInps k =
      qPioDivider.outAt pioDividerResetState.toQ suffixInps k := by
  have h := qPioDivider_reset st rstInp hrst
  have hq : (qPioDivider.stepFn st.toQ rstInp.toQ).1 = pioDividerResetState.toQ := by
    have := congrArg PioDividerState.toQ h
    rw [PioDividerState.toQ_ofQ] at this
    exact this
  simp only [hq, and_self]

/-- Concrete non-vacuity witness: integer period-3 (`div_int = 3, div_frac = 0`) and fractional
1.5× pulse-skipping (`div_int = 1, div_frac = 128`, 2 pulses per 3 cycles). -/
theorem qPioDivider_concrete_witnesses :
    let out3 (k : Nat) :=
      (PioDividerOut.ofQ
        (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs 3#16 0#8) k)).penable
    let out15 (k : Nat) :=
      (PioDividerOut.ofQ
        (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs 1#16 128#8) k)).penable
    out3 0 = 1#1 ∧ out3 1 = 0#1 ∧ out3 2 = 0#1 ∧ out3 3 = 0#1 ∧
    out3 4 = 1#1 ∧ out3 5 = 0#1 ∧ out3 6 = 0#1 ∧ out3 7 = 1#1 ∧
    out15 0 = 0#1 ∧ out15 1 = 1#1 ∧ out15 2 = 1#1 ∧
    out15 3 = 0#1 ∧ out15 4 = 1#1 ∧ out15 5 = 1#1 := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
