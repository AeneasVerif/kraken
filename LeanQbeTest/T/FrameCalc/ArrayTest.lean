module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbeTest.T.FrameCalc.LetStepper
import LeanQbeTest.T.FrameCalc.Budget

/-!
# `framecalc` v2: array module tests

Covers `FC.Array` (`Std/Array.lean`) instantiated for `array64`:
* element focus at a constant offset, a symbolic index `8 * i`, and a shifted index `i <<< 3`,
  with an unknown value or a known value `xs[i]`;
* slice focus with a direct length and with a scaled length;
* element focus inside a `@[framecalc]` bundle;
* reading two bytes inside an element (focus element → `cell64_eq_bytes` → `bytesSlice`);
* let-stepper store into an element followed by a load of another element, preserving `array64`
  and naming the updated list;
* negative tests for an unproved bounds guard and an unaligned offset.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCArrayTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

def ArrayPair (a b : BitVec 64) (xs : List (BitVec 64)) (bs : List UInt8) : Mem 64 → Prop :=
  array64 a xs ⋆ bytes b bs

@[framecalc] theorem arrayPair_def (a b : BitVec 64) (xs : List (BitVec 64)) (bs : List UInt8) :
    ArrayPair a b xs bs = (array64 a xs ⋆ bytes b bs) := rfl

fc_budget 650 in
theorem elem_const_off (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 3 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ v F, (cell64 (a + 16) v ⋆ F) m := by
  framecalc

fc_budget 650 in
theorem elem_sym_idx (a : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (hi : i < xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ v F, (cell64 (a + BitVec.ofNat 64 (8 * i)) v ⋆ F) m := by
  framecalc

fc_budget 1450 in
theorem elem_shift_idx (a i : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i.toNat < xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ v F, (cell64 (a + (i <<< 3)) v ⋆ F) m := by
  framecalc

fc_budget 1500 in
theorem elem_known_val (a : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (hi : i < xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ F, (cell64 (a + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ F) m := by
  framecalc

fc_budget 600 in
theorem slice_direct_len (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 6 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ (sub : List (BitVec 64)) (F : Mem 64 → Prop),
      (array64 (a + 16) sub ⋆ F) m ∧ sub.length = 4 := by
  framecalc

fc_budget 650 in
theorem slice_scaled_len (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 6 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ (sub : List (BitVec 64)) (F : Mem 64 → Prop),
      (array64 (a + 16) sub ⋆ F) m ∧ 8 * sub.length = 32 := by
  framecalc

fc_budget 700 in
theorem elem_in_bundle (a b : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i < xs.length) (hm : (ArrayPair a b xs bs ⋆ R) m) :
    ∃ v F, (cell64 (a + BitVec.ofNat 64 (8 * i)) v ⋆ F) m := by
  framecalc

fc_budget 1200 in
theorem two_bytes_of_elem_aligned (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (hlen : 2 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 8) sub ⋆ F) m ∧ sub.length = 2 := by
  framecalc

fc_budget 1450 in
theorem two_bytes_of_elem_inner (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (hlen : 2 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ (sub : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 10) sub ⋆ F) m ∧ sub.length = 2 := by
  framecalc

fc_budget 2300 in
theorem store_then_load_elem (m : Mem 64) (a : BitVec 64) (i j : Nat) (xs : List (BitVec 64))
    (v : BitVec 64) (R : Mem 64 → Prop) (hi : i < xs.length) (hj : j < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    let m1 := m.storeInt (a + BitVec.ofNat 64 (8 * i)) 8 v.toInt
    let x := m1.loadInt (a + BitVec.ofNat 64 (8 * j)) 8
    ∃ (xs' : List (BitVec 64)) (bs : List UInt8),
      xs'.length = xs.length ∧ (array64 a xs' ⋆ R) m1 ∧ x = some (Int.ofBytes bs) := by
  lstep
  lstep
  exact ⟨_, _, by assumption, by assumption, by assumption⟩

fc_budget 2200 in
theorem two_stores_named (m : Mem 64) (a : BitVec 64) (i j : Nat) (xs : List (BitVec 64))
    (v w : BitVec 64) (R : Mem 64 → Prop) (hi : i < xs.length) (hj : j < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    let m1 := m.storeInt (a + BitVec.ofNat 64 (8 * i)) 8 v.toInt
    let m2 := m1.storeInt (a + BitVec.ofNat 64 (8 * j)) 8 w.toInt
    ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧ (array64 a xs' ⋆ R) m2 := by
  lstep
  lstep
  refine ⟨_, ?_, by assumption⟩
  omega

-- Negative: index not provably in bounds fails with a report naming the bound.
/-- blocked by 8 * i / 8 < xs.length (guard) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (i : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 a xs ⋆ R) m) :
    ∃ v F, (cell64 (a + BitVec.ofNat 64 (8 * i)) v ⋆ F) m := by
  framecalc

-- Negative: offset not a multiple of 8 does not focus an element.
/-- blocked by 3 % 8 = 0 (guard) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 2 ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    ∃ v F, (cell64 (a + 3) v ⋆ F) m := by
  framecalc

#eval Lean.collectAxioms ``elem_const_off
#eval Lean.collectAxioms ``elem_sym_idx
#eval Lean.collectAxioms ``elem_shift_idx
#eval Lean.collectAxioms ``elem_known_val
#eval Lean.collectAxioms ``slice_direct_len
#eval Lean.collectAxioms ``slice_scaled_len
#eval Lean.collectAxioms ``elem_in_bundle
#eval Lean.collectAxioms ``two_bytes_of_elem_aligned
#eval Lean.collectAxioms ``two_bytes_of_elem_inner
#eval Lean.collectAxioms ``store_then_load_elem
#eval Lean.collectAxioms ``two_stores_named

end FCArrayTest
