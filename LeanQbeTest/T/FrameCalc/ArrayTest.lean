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

fc_budget 1500 in
/-- Element store refolds to `List.set`, so `pk_h : pk = xs.set (8 * i / 8) v` directly. -/
theorem elem_store_list_set (m : Mem 64) (a : BitVec 64) (i : Nat) (xs : List (BitVec 64))
    (v : BitVec 64) (R : Mem 64 → Prop) (hi : i < xs.length)
    (hm : (array64 a xs ⋆ R) m) :
    let m1 := m.storeInt (a + BitVec.ofNat 64 (8 * i)) 8 v.toInt
    ∃ xs' : List (BitVec 64), xs' = xs.set i v ∧ (array64 a xs' ⋆ R) m1 := by
  lstep
  refine ⟨_, ?_, by assumption⟩
  simpa using ‹_ = xs.set (8 * i / 8) v›

fc_budget 600 in
/-- Non-update `List` equalities (`xs' = xs`) are internalised into the E-graph so `framecalc`
matches `array64 a xs'` against `array64 a xs` without manual `rw`. -/
theorem list_eq_fvar_match (a : BitVec 64) (xs xs' : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (h : xs' = xs) (hm : (array64 a xs ⋆ R) m) :
    (array64 a xs' ⋆ R) m := by
  framecalc

fc_budget 600 in
/-- Non-update function-application `List` equalities (`f xs' = f xs`) are also internalised. -/
theorem list_eq_fn_match (f : List (BitVec 64) → List (BitVec 64))
    (a : BitVec 64) (xs xs' : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) (hf : f xs' = f xs) (hm : (array64 a (f xs) ⋆ R) m) :
    (array64 a (f xs') ⋆ R) m := by
  framecalc

fc_budget 1500 in
/-- `cons`-peeling with `(8 * i) + 8` vs `8 * i + 8` (`Arm64.arm_restore_pair_step` shape). -/
theorem cons_pair_add8_peel (sp v1 v2 : BitVec 64) (i : Nat) (rest : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array64 (sp + BitVec.ofNat 64 (8 * i)) (v1 :: v2 :: rest) ⋆ R) m) :
    (cell64 (sp + BitVec.ofNat 64 (8 * i)) v1 ⋆
      (cell64 (sp + BitVec.ofNat 64 (8 * i + 8)) v2 ⋆
        (array64 (sp + BitVec.ofNat 64 (8 * (i + 2))) rest ⋆ R))) m := by
  framecalc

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
#eval Lean.collectAxioms ``elem_store_list_set
#eval Lean.collectAxioms ``list_eq_fvar_match
#eval Lean.collectAxioms ``list_eq_fn_match
#eval Lean.collectAxioms ``cons_pair_add8_peel

end FCArrayTest
