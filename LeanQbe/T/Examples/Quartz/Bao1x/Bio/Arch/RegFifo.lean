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
    let storage_next :=
      if wrport_we then st.storage[st.produce := inp.wdata] else st.storage
    let storage_dat1_next :=
      if do_read then st.storage[st.consume] else st.storage_dat1
    let readable_1_next :=
      if inp.reset then 0#1
      else if syncfifo_re then 1#1
      else if inp.re then 0#1
      else st.readable_1
    let produce_next :=
      if inp.reset then 0#3
      else if wrport_we then st.produce + 1#3
      else st.produce
    let consume_next :=
      if inp.reset then 0#3
      else if do_read then st.consume + 1#3
      else st.consume
    let level0_next :=
      if inp.reset then 0#4
      else if wrport_we then (if !do_read then st.level0 + 1#4 else st.level0)
      else if do_read then st.level0 - 1#4
      else st.level0
    let st_next : RegFifoState := {
      storage      := storage_next,
      storage_dat1 := storage_dat1_next,
      level0       := level0_next,
      produce      := produce_next,
      consume      := consume_next,
      readable_1   := readable_1_next
    }
    let out : RegFifoOut := {
      writable := syncfifo_writable,
      readable := st.readable_1,
      rdata    := st.storage_dat1,
      level    := level1
    }
    (st_next, out))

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

/-! ## 4. Functional Semantics, Event Thresholds & `List (BitVec 32)` Queue Abstraction -/

/-- Plain-Lean step specification equivalent to `qRegFifo.stepFn`. -/
@[expose] def regFifoStepSpec (st : RegFifoState) (inp : RegFifoIn) :
    RegFifoState × RegFifoOut :=
  let writableB : Bool := st.level0 != 8#4
  let readableB : Bool := st.level0 != 0#4
  let syncReB : Bool := readableB && ((st.readable_1 == 0#1) || (inp.re != 0#1))
  let wrWeB : Bool := (inp.we != 0#1) && writableB
  let doReadB : Bool := readableB && syncReB
  let level1 : BitVec 4 := st.level0 + st.readable_1.setWidth 4
  let storage' : QVec (BitVec 32) 8 :=
    if wrWeB then st.storage.set st.produce.toNat inp.wdata else st.storage
  let storage_dat1' : BitVec 32 :=
    if doReadB then st.storage.getD 0#32 st.consume.toNat else st.storage_dat1
  let readable_1' : BitVec 1 :=
    if inp.reset != 0#1 then 0#1
    else if syncReB then 1#1
    else if inp.re != 0#1 then 0#1
    else st.readable_1
  let produce' : BitVec 3 :=
    if inp.reset != 0#1 then 0#3
    else if wrWeB then st.produce + 1#3
    else st.produce
  let consume' : BitVec 3 :=
    if inp.reset != 0#1 then 0#3
    else if doReadB then st.consume + 1#3
    else st.consume
  let level0' : BitVec 4 :=
    if inp.reset != 0#1 then 0#4
    else if wrWeB then (if !doReadB then st.level0 + 1#4 else st.level0)
    else if doReadB then st.level0 - 1#4
    else st.level0
  ({ storage := storage', storage_dat1 := storage_dat1', level0 := level0',
     produce := produce', consume := consume', readable_1 := readable_1' },
   { writable := BitVec.ofBool writableB, readable := st.readable_1,
     rdata := st.storage_dat1, level := level1 })

/-- Top-level `bio_bdma` FIFO level-event comparator (`bio_bdma.sv` lines 789-803):
compares `regfifo.level` against a configured 4-bit threshold using the EQ/LT/GT mask bits. -/
@[expose] def fifoEventMatch (eqMask ltMask gtMask : Bool) (thresh level : BitVec 4) : Bool :=
  (eqMask && (level == thresh)) ||
  (ltMask && decide (level.toNat < thresh.toNat)) ||
  (gtMask && decide (thresh.toNat < level.toNat))

/-- Legal operating invariant for `regfifo`: internal storage holds at most 8 words and
`produce ≡ consume + level0 (mod 8)`. -/
@[expose] def RegFifoInv (st : RegFifoState) : Prop :=
  st.level0.toNat ≤ 8 ∧ (st.consume.toNat + st.level0.toNat) % 8 = st.produce.toNat

/-- Read `n` consecutive circular-buffer words from `storage` starting at `c`. -/
@[expose] def storageSlice (s : QVec (BitVec 32) 8) (c : BitVec 3) (n : Nat) : List (BitVec 32) :=
  (List.range n).map fun i => s.getD 0#32 ((c.toNat + i) % 8)

/-- Abstract `List (BitVec 32)` queue represented by a `RegFifoState`: the optional buffered
output stage `storage_dat1` (when `readable_1 = 1`) followed by the `level0` words in `storage`. -/
@[expose] def absQueue (st : RegFifoState) : List (BitVec 32) :=
  (if st.readable_1 = 1#1 then [st.storage_dat1] else []) ++
    storageSlice st.storage st.consume st.level0.toNat

/-- Canonical post-reset empty state (for arbitrary unreset `storage` and `storage_dat1`). -/
@[expose] def regFifoResetState (storage : QVec (BitVec 32) 8) (dat1 : BitVec 32) : RegFifoState :=
  { storage := storage, storage_dat1 := dat1, level0 := 0#4, produce := 0#3,
    consume := 0#3, readable_1 := 0#1 }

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

private theorem bv1_or_right_eq (a b : BitVec 1) :
    (BitVec.ofBool (a == 0#1) ||| b) = BitVec.ofBool ((a == 0#1) || (b != 0#1)) := by
  revert a b; decide

private theorem bv1_and_left_eq (a : BitVec 1) (b : Bool) :
    (a &&& BitVec.ofBool b) = BitVec.ofBool ((a != 0#1) && b) := by
  revert a; cases b <;> decide

private theorem bv4_not_eq_eq (a b : BitVec 4) :
    (!(a == b)) = (a != b) := by
  cases h : (a == b) <;> simp [bne, h]

private theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  revert b; decide

private theorem qvec_getD_set {α : Type} (d : α) :
    ∀ {n : Nat} (v : QVec α n) (i j : Nat) (x : α),
      i < n → (v.set i x).getD d j = if j = i then x else v.getD d j
  | 0, .nil, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, .cons hd tl, 0, 0, x, _ => rfl
  | _ + 1, .cons hd tl, 0, _ + 1, x, _ => rfl
  | _ + 1, .cons hd tl, _ + 1, 0, x, _ => rfl
  | _ + 1, .cons hd tl, i + 1, j + 1, x, hi => by
    simp only [QVec.set, QVec.modify, QVec.getD]
    have hrec := qvec_getD_set d tl i j x (Nat.lt_of_succ_lt_succ hi)
    simp only [QVec.set] at hrec
    rw [hrec]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-- Exact denotational bridge between `qRegFifo.stepFn` and `regFifoStepSpec`. -/
theorem qRegFifo_stepFn_eq (st : RegFifoState) (inp : RegFifoIn) :
    let res := qRegFifo.stepFn st.toQ inp.toQ
    (RegFifoState.ofQ res.1, RegFifoOut.ofQ res.2) = regFifoStepSpec st inp := by
  rcases st with ⟨stor, dat1, lv0, prod, cons, rd1⟩
  rcases inp with ⟨rst, wdata, we, re⟩
  let st0 : RegFifoState := ⟨stor, dat1, lv0, prod, cons, rd1⟩
  let inp0 : RegFifoIn := ⟨rst, wdata, we, re⟩
  let wrQ := BitVec.ofBool (BitVec.ofBool (lv0 == 8#4) == 0#1)
  let rdQ := BitVec.ofBool (BitVec.ofBool (lv0 == 0#4) == 0#1)
  let syncReQ := rdQ &&& (BitVec.ofBool (rd1 == 0#1) ||| re)
  let wrWeQ := we &&& wrQ
  let doRdQ := rdQ &&& syncReQ
  have h1 :
      (RegFifoState.ofQ (qRegFifo.stepFn st0.toQ inp0.toQ).1,
       RegFifoOut.ofQ (qRegFifo.stepFn st0.toQ inp0.toQ).2) =
      ({ storage := if wrWeQ != 0#1 then stor.modify prod.toNat (fun _ => wdata) else stor,
         storage_dat1 := if doRdQ != 0#1 then stor.getD 0#32 cons.toNat else dat1,
         level0 := if rst != 0#1 then 0#4
            else if wrWeQ != 0#1 then
              (if BitVec.ofBool (doRdQ == 0#1) != 0#1 then lv0 + 1#4 else lv0)
            else if doRdQ != 0#1 then lv0 - 1#4 else lv0,
         produce := if rst != 0#1 then 0#3 else if wrWeQ != 0#1 then prod + 1#3 else prod,
         consume := if rst != 0#1 then 0#3 else if doRdQ != 0#1 then cons + 1#3 else cons,
         readable_1 := if rst != 0#1 then 0#1 else if syncReQ != 0#1 then 1#1
            else if re != 0#1 then 0#1 else rd1 },
       { writable := wrQ, readable := rd1, rdata := dat1, level := lv0 + rd1.setWidth 4 }) := rfl
  dsimp only [regFifoStepSpec, QVec.set]
  rw [h1]
  dsimp only [wrQ, rdQ, syncReQ, wrWeQ, doRdQ]
  simp only [bv1_or_right_eq, bv1_and_left_eq, bv1_ofBool_eq_zero,
    bv1_ofBool_ne_zero, bv4_not_eq_eq]

/-- Concrete non-vacuity witness for `RegFifoInv` (empty, partial, and full states). -/
theorem regFifoInv_nonvacuous :
    (∃ st, RegFifoInv st ∧ absQueue st = [] ∧ st.readable_1 = 0#1) ∧
    (∃ st, RegFifoInv st ∧ (absQueue st).length = 9 ∧ st.level0 = 8#4 ∧ st.readable_1 = 1#1) := by
  refine ⟨⟨regFifoResetState (QVec.replicate 8 0#32) 0#32, ?_, ?_, rfl⟩,
          ⟨{ storage := QVec.replicate 8 0x55#32, storage_dat1 := 0xaa#32,
             level0 := 8#4, produce := 0#3, consume := 0#3, readable_1 := 1#1 },
           ?_, ?_, rfl, rfl⟩⟩
  · exact ⟨by decide, by decide⟩
  · rfl
  · exact ⟨by decide, by decide⟩
  · decide

/-- **Reset state is empty:** stepping with `inp.reset = 1#1` clears `level0`, `produce`,
`consume`, and `readable_1` to `0`, establishes `RegFifoInv` with `absQueue = []`, and makes
the next cycle report `readable = 0`, `writable = 1`, `level = 0`. -/
theorem qRegFifo_reset_empty (st : RegFifoState) (inp inp2 : RegFifoIn)
    (hrst : inp.reset = 1#1) :
    let st' := RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1
    let out2 := RegFifoOut.ofQ (qRegFifo.stepFn st'.toQ inp2.toQ).2
    st'.level0 = 0#4 ∧ st'.produce = 0#3 ∧ st'.consume = 0#3 ∧ st'.readable_1 = 0#1 ∧
    RegFifoInv st' ∧ absQueue st' = [] ∧
    out2.readable = 0#1 ∧ out2.writable = 1#1 ∧ out2.level = 0#4 := by
  dsimp only
  have h1 := congrArg Prod.fst (qRegFifo_stepFn_eq st inp)
  dsimp only [regFifoStepSpec] at h1
  let st' := RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1
  have hfields : st'.level0 = 0#4 ∧ st'.produce = 0#3 ∧ st'.consume = 0#3 ∧
      st'.readable_1 = 0#1 := by
    change (RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1).level0 = 0#4 ∧
      (RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1).produce = 0#3 ∧
      (RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1).consume = 0#3 ∧
      (RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1).readable_1 = 0#1
    rw [h1]; simp [hrst]
  have h2 := congrArg Prod.snd (qRegFifo_stepFn_eq st' inp2)
  dsimp only [regFifoStepSpec] at h2
  refine ⟨hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RegFifoInv; rw [hfields.1, hfields.2.1, hfields.2.2.1]; decide
  · unfold absQueue storageSlice; rw [hfields.1, hfields.2.2.2]; rfl
  · rw [h2]; simp [hfields.2.2.2]
  · rw [h2]; simp [hfields.1]
  · rw [h2]; simp [hfields.1, hfields.2.2.2]

/-- Direct characterization of the combinational outputs `(writable, readable, rdata, level)`. -/
theorem qRegFifo_outputs (st : RegFifoState) (inp : RegFifoIn) :
    let out := RegFifoOut.ofQ (qRegFifo.stepFn st.toQ inp.toQ).2
    out.writable = BitVec.ofBool (st.level0 != 8#4) ∧
    out.readable = st.readable_1 ∧
    out.rdata = st.storage_dat1 ∧
    out.level = st.level0 + st.readable_1.setWidth 4 := by
  dsimp only
  have h := congrArg Prod.snd (qRegFifo_stepFn_eq st inp)
  dsimp only [regFifoStepSpec] at h
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Under `RegFifoInv st`, `out.level.toNat` equals `(absQueue st).length` (and is at most `9`,
never overflowing the 4-bit `level` port). -/
theorem qRegFifo_level_eq_length (st : RegFifoState) (inp : RegFifoIn) (hinv : RegFifoInv st) :
    let out := RegFifoOut.ofQ (qRegFifo.stepFn st.toQ inp.toQ).2
    out.level.toNat = (absQueue st).length ∧ out.level.toNat ≤ 9 := by
  dsimp only
  have hout := (qRegFifo_outputs st inp).2.2.2
  rw [hout]
  have hlen : (absQueue st).length = st.readable_1.toNat + st.level0.toNat := by
    simp only [absQueue, storageSlice, List.length_append, List.length_map, List.length_range]
    rcases bv1_cases st.readable_1 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hr1 : st.readable_1.toNat ≤ 1 := by rcases bv1_cases st.readable_1 with h | h <;> simp [h]
  have hsw : (st.readable_1.setWidth 4).toNat = st.readable_1.toNat := by
    rcases bv1_cases st.readable_1 with h | h <;> simp [h]
  have hadd : (st.level0 + st.readable_1.setWidth 4).toNat =
      st.level0.toNat + st.readable_1.toNat := by
    rw [BitVec.toNat_add, hsw]
    exact Nat.mod_eq_of_lt (by have := hinv.1; omega)
  rw [hadd, hlen]
  exact ⟨by omega, by have := hinv.1; omega⟩

/-- **Top-level FIFO level/threshold event equivalence:** under `RegFifoInv st`, the 4-bit
`level` output compared against any 4-bit threshold `thresh` (`==`, `<`, `>`, and the combined
`bio_bdma` `fifoEventMatch`) agrees identically with comparing `(absQueue st).length` against
`thresh.toNat`. -/
theorem qRegFifo_event_thresholds (st : RegFifoState) (inp : RegFifoIn)
    (hinv : RegFifoInv st) (eqM ltM gtM : Bool) (thresh : BitVec 4) :
    let out := RegFifoOut.ofQ (qRegFifo.stepFn st.toQ inp.toQ).2
    (out.level == thresh) = ((absQueue st).length == thresh.toNat) ∧
    decide (out.level.toNat < thresh.toNat) = decide ((absQueue st).length < thresh.toNat) ∧
    decide (thresh.toNat < out.level.toNat) = decide (thresh.toNat < (absQueue st).length) ∧
    fifoEventMatch eqM ltM gtM thresh out.level =
      ((eqM && ((absQueue st).length == thresh.toNat)) ||
       (ltM && decide ((absQueue st).length < thresh.toNat)) ||
       (gtM && decide (thresh.toNat < (absQueue st).length))) := by
  dsimp only
  have hl := (qRegFifo_level_eq_length st inp hinv).1
  have heq : ((RegFifoOut.ofQ (qRegFifo.stepFn st.toQ inp.toQ).2).level == thresh) =
      ((absQueue st).length == thresh.toNat) := by
    rw [← hl]
    cases h : ((RegFifoOut.ofQ (qRegFifo.stepFn st.toQ inp.toQ).2).level == thresh)
    · symm; apply beq_false_of_ne
      intro hn; have := BitVec.eq_of_toNat_eq hn
      rw [this] at h; simp at h
    · have := eq_of_beq h
      subst this; simp
  refine ⟨heq, by rw [hl], by rw [hl], ?_⟩
  simp only [fifoEventMatch, heq, hl]

private theorem storageSlice_set_outside (s : QVec (BitVec 32) 8) (c p : BitVec 3) (n : Nat)
    (w : BitVec 32) (hdisj : ∀ i, i < n → (c.toNat + i) % 8 ≠ p.toNat) :
    storageSlice (s.set p.toNat w) c n = storageSlice s c n := by
  simp only [storageSlice]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [qvec_getD_set 0#32 s p.toNat ((c.toNat + i) % 8) w p.isLt]
  have hne := hdisj i hi
  simp [hne]

private theorem storageSlice_succ_snoc (s : QVec (BitVec 32) 8) (c : BitVec 3) (n : Nat) :
    storageSlice s c (n + 1) = storageSlice s c n ++ [s.getD 0#32 ((c.toNat + n) % 8)] := by
  simp [storageSlice, List.range_succ, List.map_append]

private theorem storageSlice_succ_cons (s : QVec (BitVec 32) 8) (c : BitVec 3) (n : Nat) :
    storageSlice s c (n + 1) = s.getD 0#32 c.toNat :: storageSlice s (c + 1#3) n := by
  simp only [storageSlice]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · have hc : c.toNat < 8 := c.isLt
    simp [Nat.mod_eq_of_lt hc]
  · apply List.map_congr_left
    intro i _
    have hc1 : (c + 1#3).toNat = (c.toNat + 1) % 8 := by
      simp [BitVec.toNat_add]
    simp only [Function.comp_apply, hc1]
    congr 1
    omega

/-- **Invariant preservation:** `RegFifoInv` is preserved by every step of `qRegFifo`
(both `reset = 0` and `reset = 1`). -/
theorem qRegFifo_inv_preserved (st : RegFifoState) (inp : RegFifoIn) (hinv : RegFifoInv st) :
    RegFifoInv (RegFifoState.ofQ (qRegFifo.stepFn st.toQ inp.toQ).1) := by
  have h := congrArg Prod.fst (qRegFifo_stepFn_eq st inp)
  dsimp only [regFifoStepSpec] at h
  rw [h]
  rcases hinv with ⟨hle, hmod⟩
  by_cases hr : inp.reset != 0#1
  · simp [RegFifoInv, hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    have hprod_add : (st.produce + 1#3).toNat = (st.produce.toNat + 1) % 8 := by
      simp [BitVec.toNat_add]
    have hcons_add : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
      simp [BitVec.toNat_add]
    cases hwr : ((inp.we != 0#1) && (st.level0 != 8#4)) <;>
    cases hrd : ((st.level0 != 0#4) &&
      ((st.level0 != 0#4) && ((st.readable_1 == 0#1) || (inp.re != 0#1))))
    · simp only [Bool.false_eq_true, ↓reduceIte, RegFifoInv]; exact ⟨hle, hmod⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, RegFifoInv]
      have hne0 : st.level0 ≠ 0#4 := by
        intro hz; simp [hz] at hrd
      have hpos : 1 ≤ st.level0.toNat := by
        have : st.level0.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq hz)
        omega
      have hsub : (st.level0 - 1#4).toNat = st.level0.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp
      refine ⟨by rw [hsub]; omega, ?_⟩
      rw [hcons_add, hsub]; omega
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, RegFifoInv]
      have hne8 : st.level0 ≠ 8#4 := by
        intro h8; simp [h8] at hwr
      have hlt8 : st.level0.toNat < 8 := by
        have : st.level0.toNat ≠ 8 := fun h8 => hne8 (BitVec.eq_of_toNat_eq h8)
        omega
      have hadd : (st.level0 + 1#4).toNat = st.level0.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by rw [hadd]; omega, ?_⟩
      rw [hadd, hprod_add]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, RegFifoInv]
      refine ⟨hle, ?_⟩
      rw [hcons_add, hprod_add]; omega

/-- **Queue abstraction theorem (`List (BitVec 32)`):** for every legal state (`RegFifoInv st`)
and every non-reset step (`inp.reset = 0#1`):
1. Whenever `out.readable = 1#1`, the abstract queue is nonempty with head `out.rdata`.
2. Regardless of internal refill-bubble transitions, the abstract queue updates as a pure
   FIFO: pop head iff `out.readable = 1#1 ∧ inp.re = 1#1`, then append `inp.wdata` iff
   `out.writable = 1#1 ∧ inp.we = 1#1`. -/
theorem qRegFifo_absQueue_step (st : RegFifoState) (inp : RegFifoIn)
    (hinv : RegFifoInv st) (hrst : inp.reset = 0#1) :
    let res := qRegFifo.stepFn st.toQ inp.toQ
    let st' := RegFifoState.ofQ res.1
    let out := RegFifoOut.ofQ res.2
    (out.readable = 1#1 → (absQueue st).head? = some out.rdata) ∧
    absQueue st' =
      (let q1 := if out.readable = 1#1 ∧ inp.re = 1#1 then (absQueue st).tail else absQueue st
       if out.writable = 1#1 ∧ inp.we = 1#1 then q1 ++ [inp.wdata] else q1) := by
  dsimp only
  have hstep := qRegFifo_stepFn_eq st inp
  have hst := congrArg Prod.fst hstep
  have hout := congrArg Prod.snd hstep
  dsimp only [regFifoStepSpec] at hst hout
  constructor
  · intro hread
    rw [hout] at hread ⊢
    dsimp only at hread ⊢
    simp only [absQueue, hread, ↓reduceIte, List.singleton_append, List.head?_cons]
  · rw [hst, hout]
    dsimp only
    rcases hinv with ⟨hle, hmod⟩
    have hrstB : (inp.reset != 0#1) = false := by rw [hrst]; decide
    have hpush_iff : (BitVec.ofBool (st.level0 != 8#4) = 1#1 ∧ inp.we = 1#1) ↔
        ((inp.we != 0#1) && (st.level0 != 8#4)) = true := by
      rcases bv1_cases inp.we with hwe | hwe <;> cases (st.level0 != 8#4) <;> simp [hwe]
    have hlt8_of_wr : ((inp.we != 0#1) && (st.level0 != 8#4)) = true → st.level0.toNat < 8 := by
      intro hw
      have hne8 : st.level0 ≠ 8#4 := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hw; exact hw.2
      have : st.level0.toNat ≠ 8 := fun h8 => hne8 (BitVec.eq_of_toNat_eq h8)
      omega
    have hpos_of_ne0 : (st.level0 != 0#4) = true → 1 ≤ st.level0.toNat := by
      intro hne
      have h0 : st.level0 ≠ 0#4 := bne_iff_ne.mp hne
      have : st.level0.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
      omega
    -- Case split on (readable_1, re, level0 != 0, wrWe)
    rcases bv1_cases st.readable_1 with hrd | hrd <;>
    rcases bv1_cases inp.re with hre | hre <;>
    cases hlv0 : (st.level0 != 0#4) <;>
    cases hwr : ((inp.we != 0#1) && (st.level0 != 8#4))
    all_goals
      simp only [hrstB, Bool.false_eq_true, ↓reduceIte, hrd, hre, hwr,
        Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
        bne_self_eq_false, beq_self_eq_true, BitVec.reduceEq, BitVec.reduceBEq, BitVec.reduceBNe,
        and_false, and_true, hpush_iff]
    · -- rd1=0, re=0, lv0=0, wr=0
      simp [absQueue, hrd]
    · -- rd1=0, re=0, lv0=0, wr=1
      have h0 : st.level0 = 0#4 := bne_eq_false_iff_eq.mp hlv0
      have hpc : st.produce = st.consume := by
        apply BitVec.eq_of_toNat_eq
        rw [← hmod, h0]; simp [Nat.mod_eq_of_lt st.consume.isLt]
      simp only [absQueue, hrd, h0, hpc, BitVec.reduceEq, ↓reduceIte, List.nil_append]
      have hadd1 : (0#4 + 1#4 : BitVec 4).toNat = 1 := by decide
      rw [hadd1, storageSlice_succ_snoc]
      simp only [storageSlice, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero]
      rw [Nat.mod_eq_of_lt st.consume.isLt,
        qvec_getD_set 0#32 st.storage st.consume.toNat st.consume.toNat inp.wdata st.consume.isLt]
      simp
    · -- rd1=0, re=0, lv0>0, wr=0 (refill bubble, no write)
      have hpos := hpos_of_ne0 hlv0
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      have hsub : (st.level0 - 1#4).toNat = m := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp [hm]
      simp only [absQueue, hrd, ↓reduceIte, BitVec.reduceEq, List.nil_append, List.singleton_append]
      rw [hm, hsub, storageSlice_succ_cons]
    · -- rd1=0, re=0, lv0>0, wr=1 (refill bubble + simultaneous write)
      have hpos := hpos_of_ne0 hlv0
      have hlt8 := hlt8_of_wr hwr
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      simp only [absQueue, hrd, ↓reduceIte, BitVec.reduceEq, List.nil_append, List.singleton_append]
      rw [hm, storageSlice_succ_snoc, storageSlice_succ_cons]
      have hidx : ((st.consume + 1#3).toNat + m) % 8 = st.produce.toNat := by
        have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
          simp [BitVec.toNat_add]
        rw [hc1]; omega
      rw [hidx, qvec_getD_set 0#32 st.storage st.produce.toNat st.produce.toNat
        inp.wdata st.produce.isLt]
      simp only [↓reduceIte, List.cons_append]
      congr 2
      apply storageSlice_set_outside
      intro i hi
      have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
        simp [BitVec.toNat_add]
      rw [hc1]; omega
    · -- rd1=0, re=1, lv0=0, wr=0 (read when empty, no write)
      simp [absQueue, hrd]
    · -- rd1=0, re=1, lv0=0, wr=1 (read when empty + write)
      have h0 : st.level0 = 0#4 := bne_eq_false_iff_eq.mp hlv0
      have hpc : st.produce = st.consume := by
        apply BitVec.eq_of_toNat_eq
        rw [← hmod, h0]; simp [Nat.mod_eq_of_lt st.consume.isLt]
      simp only [absQueue, hrd, h0, hpc, BitVec.reduceEq, ↓reduceIte, List.nil_append]
      have hadd1 : (0#4 + 1#4 : BitVec 4).toNat = 1 := by decide
      rw [hadd1, storageSlice_succ_snoc]
      simp only [storageSlice, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero]
      rw [Nat.mod_eq_of_lt st.consume.isLt,
        qvec_getD_set 0#32 st.storage st.consume.toNat st.consume.toNat inp.wdata st.consume.isLt]
      simp
    · -- rd1=0, re=1, lv0>0, wr=0 (read during refill bubble, no write)
      have hpos := hpos_of_ne0 hlv0
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      have hsub : (st.level0 - 1#4).toNat = m := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp [hm]
      simp only [absQueue, hrd, ↓reduceIte, BitVec.reduceEq, List.nil_append, List.singleton_append]
      rw [hm, hsub, storageSlice_succ_cons]
    · -- rd1=0, re=1, lv0>0, wr=1 (read during refill bubble + write)
      have hpos := hpos_of_ne0 hlv0
      have hlt8 := hlt8_of_wr hwr
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      simp only [absQueue, hrd, ↓reduceIte, BitVec.reduceEq, List.nil_append, List.singleton_append]
      rw [hm, storageSlice_succ_snoc, storageSlice_succ_cons]
      have hidx : ((st.consume + 1#3).toNat + m) % 8 = st.produce.toNat := by
        have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
          simp [BitVec.toNat_add]
        rw [hc1]; omega
      rw [hidx, qvec_getD_set 0#32 st.storage st.produce.toNat st.produce.toNat
        inp.wdata st.produce.isLt]
      simp only [↓reduceIte, List.cons_append]
      congr 2
      apply storageSlice_set_outside
      intro i hi
      have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
        simp [BitVec.toNat_add]
      rw [hc1]; omega
    · -- rd1=1, re=0, lv0=0, wr=0
      simp [absQueue, hrd]
    · -- rd1=1, re=0, lv0=0, wr=1
      have h0 : st.level0 = 0#4 := bne_eq_false_iff_eq.mp hlv0
      have hpc : st.produce = st.consume := by
        apply BitVec.eq_of_toNat_eq
        rw [← hmod, h0]; simp [Nat.mod_eq_of_lt st.consume.isLt]
      simp only [absQueue, hrd, h0, hpc, ↓reduceIte, List.singleton_append]
      have hadd1 : (0#4 + 1#4 : BitVec 4).toNat = 1 := by decide
      rw [hadd1, storageSlice_succ_snoc]
      simp only [storageSlice, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero]
      rw [Nat.mod_eq_of_lt st.consume.isLt,
        qvec_getD_set 0#32 st.storage st.consume.toNat st.consume.toNat inp.wdata st.consume.isLt]
      simp
    · -- rd1=1, re=0, lv0>0, wr=0
      simp [absQueue, hrd]
    · -- rd1=1, re=0, lv0>0, wr=1
      have hlt8 := hlt8_of_wr hwr
      have hadd : (st.level0 + 1#4).toNat = st.level0.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [absQueue, hrd, ↓reduceIte, List.cons_append, List.nil_append]
      congr 1
      rw [hadd, storageSlice_succ_snoc, hmod,
        qvec_getD_set 0#32 st.storage st.produce.toNat st.produce.toNat inp.wdata st.produce.isLt]
      simp only [↓reduceIte]
      congr 1
      apply storageSlice_set_outside
      intro i hi; omega
    · -- rd1=1, re=1, lv0=0, wr=0 (pop last element)
      have h0 : st.level0 = 0#4 := bne_eq_false_iff_eq.mp hlv0
      simp [absQueue, storageSlice, hrd, h0]
    · -- rd1=1, re=1, lv0=0, wr=1 (pop last element + simultaneous push)
      have h0 : st.level0 = 0#4 := bne_eq_false_iff_eq.mp hlv0
      have hpc : st.produce = st.consume := by
        apply BitVec.eq_of_toNat_eq
        rw [← hmod, h0]; simp [Nat.mod_eq_of_lt st.consume.isLt]
      simp only [absQueue, hrd, h0, hpc, BitVec.reduceEq, ↓reduceIte, List.nil_append,
        List.singleton_append, List.tail_cons]
      have hadd1 : (0#4 + 1#4 : BitVec 4).toNat = 1 := by decide
      rw [hadd1, storageSlice_succ_snoc]
      simp only [storageSlice, List.range_zero, List.map_nil, List.nil_append, Nat.add_zero]
      rw [Nat.mod_eq_of_lt st.consume.isLt,
        qvec_getD_set 0#32 st.storage st.consume.toNat st.consume.toNat inp.wdata st.consume.isLt]
      simp
    · -- rd1=1, re=1, lv0>0, wr=0 (pop with refill from storage)
      have hpos := hpos_of_ne0 hlv0
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      have hsub : (st.level0 - 1#4).toNat = m := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp [hm]
      simp only [absQueue, hrd, ↓reduceIte, List.singleton_append, List.tail_cons]
      rw [hm, hsub, storageSlice_succ_cons]
    · -- rd1=1, re=1, lv0>0, wr=1 (simultaneous read+write with storage nonempty)
      have hpos := hpos_of_ne0 hlv0
      have hlt8 := hlt8_of_wr hwr
      obtain ⟨m, hm⟩ : ∃ m, st.level0.toNat = m + 1 := ⟨st.level0.toNat - 1, by omega⟩
      simp only [absQueue, hrd, ↓reduceIte, List.singleton_append, List.tail_cons]
      rw [hm, storageSlice_succ_snoc, storageSlice_succ_cons]
      have hidx : ((st.consume + 1#3).toNat + m) % 8 = st.produce.toNat := by
        have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
          simp [BitVec.toNat_add]
        rw [hc1]; omega
      rw [hidx, qvec_getD_set 0#32 st.storage st.produce.toNat st.produce.toNat
        inp.wdata st.produce.isLt]
      simp only [↓reduceIte, List.cons_append]
      congr 2
      apply storageSlice_set_outside
      intro i hi
      have hc1 : (st.consume + 1#3).toNat = (st.consume.toNat + 1) % 8 := by
        simp [BitVec.toNat_add]
      rw [hc1]; omega

/-- **Simultaneous read + write** when readable and writable: pops `out.rdata` from the front
and appends `inp.wdata` to the back while keeping queue length constant. -/
theorem qRegFifo_simultaneous_rw (st : RegFifoState) (w : BitVec 32)
    (hinv : RegFifoInv st) (hrd : st.readable_1 = 1#1) (hwr : st.level0 ≠ 8#4) :
    let inp : RegFifoIn := { reset := 0#1, wdata := w, we := 1#1, re := 1#1 }
    let res := qRegFifo.stepFn st.toQ inp.toQ
    let st' := RegFifoState.ofQ res.1
    let out := RegFifoOut.ofQ res.2
    (absQueue st).head? = some out.rdata ∧
    absQueue st' = (absQueue st).tail ++ [w] ∧
    (absQueue st').length = (absQueue st).length := by
  have habs := qRegFifo_absQueue_step st { reset := 0#1, wdata := w, we := 1#1, re := 1#1 } hinv rfl
  have hout := qRegFifo_outputs st { reset := 0#1, wdata := w, we := 1#1, re := 1#1 }
  have hwrB : (st.level0 != 8#4) = true := bne_iff_ne.mpr hwr
  have hread1 : (RegFifoOut.ofQ (qRegFifo.stepFn st.toQ
      ({ reset := 0#1, wdata := w, we := 1#1, re := 1#1 } : RegFifoIn).toQ).2).readable = 1#1 := by
    rw [hout.2.1, hrd]
  have hwrit1 : (RegFifoOut.ofQ (qRegFifo.stepFn st.toQ
      ({ reset := 0#1, wdata := w, we := 1#1, re := 1#1 } : RegFifoIn).toQ).2).writable = 1#1 := by
    rw [hout.1, hwrB]; rfl
  have hhead := habs.1 hread1
  have hq := habs.2
  simp only [hread1, hwrit1, and_self, ↓reduceIte] at hq
  refine ⟨hhead, hq, ?_⟩
  rw [hq]
  simp only [absQueue, hrd, ↓reduceIte, List.singleton_append, List.tail_cons, List.length_append,
    List.length_cons, List.length_nil]

/-- **Write-when-full RTL behavior (`level0 = 8`, `we = 1`):**
- `writable = 0`, so `storage` and `produce` are NOT modified (incoming `wdata` is dropped).
- When `readable_1 = 1` and `re = 0` (`level = 9`, full and idle), the entire state is unchanged.
- When `readable_1 = 1` and `re = 1`, the read still pops and refills `storage_dat1` while the
  write is still dropped (`absQueue st' = (absQueue st).tail`, `level0' = 7`). -/
theorem qRegFifo_write_when_full (st : RegFifoState) (w : BitVec 32) (re : BitVec 1)
    (hinv : RegFifoInv st) (hfull : st.level0 = 8#4) :
    let inp : RegFifoIn := { reset := 0#1, wdata := w, we := 1#1, re := re }
    let res := qRegFifo.stepFn st.toQ inp.toQ
    let st' := RegFifoState.ofQ res.1
    let out := RegFifoOut.ofQ res.2
    out.writable = 0#1 ∧
    st'.storage = st.storage ∧
    st'.produce = st.produce ∧
    (st.readable_1 = 1#1 → re = 0#1 → st' = st) ∧
    (st.readable_1 = 1#1 → re = 1#1 →
      st'.level0 = 7#4 ∧ st'.readable_1 = 1#1 ∧ absQueue st' = (absQueue st).tail) := by
  dsimp only
  have hstep := qRegFifo_stepFn_eq st { reset := 0#1, wdata := w, we := 1#1, re := re }
  have hst := congrArg Prod.fst hstep
  have hout := congrArg Prod.snd hstep
  have habs :=
    (qRegFifo_absQueue_step st { reset := 0#1, wdata := w, we := 1#1, re := re } hinv rfl).2
  dsimp only [regFifoStepSpec] at hst hout
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hout]; simp [hfull]
  · rw [hst]; simp [hfull]
  · rw [hst]; simp [hfull]
  · intro hrd hre0
    rw [hst]
    rcases st with ⟨s, d, l, p, c, r⟩
    simp only at hfull hrd
    simp [hfull, hrd, hre0]
  · intro hrd hre1
    have hlv : (RegFifoState.ofQ (qRegFifo.stepFn st.toQ
        ({ reset := 0#1, wdata := w, we := 1#1, re := re } : RegFifoIn).toQ).1).level0 = 7#4 := by
      rw [hst]; simp [hfull, hrd, hre1]
    have hrd' : (RegFifoState.ofQ (qRegFifo.stepFn st.toQ
        ({ reset := 0#1, wdata := w, we := 1#1, re := re } : RegFifoIn).toQ).1).readable_1 =
          1#1 := by
      rw [hst]; simp [hfull, hrd, hre1]
    have hq : absQueue (RegFifoState.ofQ (qRegFifo.stepFn st.toQ
        ({ reset := 0#1, wdata := w, we := 1#1, re := re } : RegFifoIn).toQ).1) =
        (absQueue st).tail := by
      rw [habs, hout]
      simp [hfull, hrd, hre1]
    exact ⟨hlv, hrd', hq⟩

/-- **Read-when-empty RTL behavior (`readable_1 = 0`, `re = 1`):**
- When `level0 = 0` (truly empty, `level = 0`), `re = 1` is a no-op on the read side:
  `consume`, `storage_dat1`, and `readable_1` are unchanged (if `we = 0`, `st' = st`).
- When `level0 ≠ 0` (1-cycle refill bubble), `syncfifo_re` fires regardless of `re`, moving
  `storage[consume]` into `storage_dat1` and setting `readable_1' = 1` without dropping any word. -/
theorem qRegFifo_read_when_empty (st : RegFifoState) (w : BitVec 32) (we : BitVec 1)
    (hinv : RegFifoInv st) (hempty : st.readable_1 = 0#1) :
    let inp : RegFifoIn := { reset := 0#1, wdata := w, we := we, re := 1#1 }
    let res := qRegFifo.stepFn st.toQ inp.toQ
    let st' := RegFifoState.ofQ res.1
    let out := RegFifoOut.ofQ res.2
    out.readable = 0#1 ∧
    (st.level0 = 0#4 →
      st'.consume = st.consume ∧ st'.storage_dat1 = st.storage_dat1 ∧ st'.readable_1 = 0#1 ∧
      (we = 0#1 → st' = st)) ∧
    (st.level0 ≠ 0#4 →
      st'.readable_1 = 1#1 ∧ st'.storage_dat1 = st.storage.getD 0#32 st.consume.toNat ∧
      st'.consume = st.consume + 1#3 ∧
      (we = 0#1 → absQueue st' = absQueue st)) := by
  dsimp only
  have hstep := qRegFifo_stepFn_eq st { reset := 0#1, wdata := w, we := we, re := 1#1 }
  have hst := congrArg Prod.fst hstep
  have hout := congrArg Prod.snd hstep
  have habs :=
    (qRegFifo_absQueue_step st { reset := 0#1, wdata := w, we := we, re := 1#1 } hinv rfl).2
  dsimp only [regFifoStepSpec] at hst hout
  refine ⟨by rw [hout]; exact hempty, ?_, ?_⟩
  · intro h0
    refine ⟨by rw [hst]; simp [hempty, h0], by rw [hst]; simp [hempty, h0],
            by rw [hst]; simp [hempty, h0], ?_⟩
    intro hwe0
    rw [hst]
    rcases st with ⟨s, d, l, p, c, r⟩
    simp only at hempty h0
    simp [hempty, h0, hwe0]
  · intro hne0
    have hne0B : (st.level0 != 0#4) = true := bne_iff_ne.mpr hne0
    refine ⟨by rw [hst]; simp [hempty, hne0B], by rw [hst]; simp [hempty, hne0B],
            by rw [hst]; simp [hempty, hne0B], ?_⟩
    intro hwe0
    rw [habs, hout]
    simp [hempty, hwe0]

/-- **Two-cycle push-from-empty latency witness:** pushing `w` into an empty FIFO enters
`storage` on cycle 1 (`level = 1, readable = 0`), then automatically refills `storage_dat1` on
cycle 2 (`level = 1, readable = 1, rdata = w`). -/
theorem qRegFifo_push_from_empty_two_cycle (storage : QVec (BitVec 32) 8) (dat1 w : BitVec 32) :
    let s0 := regFifoResetState storage dat1
    let pushIn : RegFifoIn := { reset := 0#1, wdata := w, we := 1#1, re := 0#1 }
    let idleIn : RegFifoIn := { reset := 0#1, wdata := 0#32, we := 0#1, re := 0#1 }
    let s1 := RegFifoState.ofQ (qRegFifo.stepFn s0.toQ pushIn.toQ).1
    let o1 := RegFifoOut.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).2
    let s2 := RegFifoState.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).1
    let o2 := RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2
    o1.level = 1#4 ∧ o1.readable = 0#1 ∧
    o2.level = 1#4 ∧ o2.readable = 1#1 ∧ o2.rdata = w := by
  dsimp only
  let s0 := regFifoResetState storage dat1
  let pushIn : RegFifoIn := { reset := 0#1, wdata := w, we := 1#1, re := 0#1 }
  let idleIn : RegFifoIn := { reset := 0#1, wdata := 0#32, we := 0#1, re := 0#1 }
  let s1 := RegFifoState.ofQ (qRegFifo.stepFn s0.toQ pushIn.toQ).1
  let s2 := RegFifoState.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).1
  have hs1_eq : s1 = RegFifoState.mk (storage.set 0 w) dat1 1#4 1#3 0#3 0#1 := by
    have h := congrArg Prod.fst (qRegFifo_stepFn_eq s0 pushIn)
    dsimp only at h
    change RegFifoState.ofQ (qRegFifo.stepFn s0.toQ pushIn.toQ).1 = _
    rw [h]
    simp [regFifoStepSpec, s0, regFifoResetState, pushIn]
  have hs2_eq : s2 = RegFifoState.mk (storage.set 0 w) ((storage.set 0 w).getD 0#32 0)
      0#4 1#3 1#3 1#1 := by
    have h := congrArg Prod.fst (qRegFifo_stepFn_eq s1 idleIn)
    dsimp only at h
    change RegFifoState.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).1 = _
    rw [h, hs1_eq]
    simp [regFifoStepSpec, idleIn]
  have ho1 : RegFifoOut.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).2 =
      { writable := 1#1, readable := 0#1, rdata := dat1, level := 1#4 } := by
    have h := congrArg Prod.snd (qRegFifo_stepFn_eq s1 idleIn)
    dsimp only at h
    rw [h, hs1_eq]
    simp [regFifoStepSpec, idleIn]
  have hget0 : (storage.set 0 w).getD 0#32 0 = w := by
    rw [qvec_getD_set 0#32 storage 0 0 w (by decide)]; rfl
  have ho2 : RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2 =
      { writable := 1#1, readable := 1#1, rdata := w, level := 1#4 } := by
    have h := congrArg Prod.snd (qRegFifo_stepFn_eq s2 idleIn)
    dsimp only at h
    rw [h, hs2_eq, hget0]
    simp [regFifoStepSpec, idleIn]
  refine ⟨by change (RegFifoOut.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).2).level = _; rw [ho1],
          by change (RegFifoOut.ofQ (qRegFifo.stepFn s1.toQ idleIn.toQ).2).readable = _; rw [ho1],
          by change (RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2).level = _; rw [ho2],
          by change (RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2).readable = _; rw [ho2],
          by change (RegFifoOut.ofQ (qRegFifo.stepFn s2.toQ idleIn.toQ).2).rdata = _; rw [ho2]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
