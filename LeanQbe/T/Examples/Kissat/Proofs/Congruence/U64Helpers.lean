/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base

/-!
# Pure `u64` Heap, Sort & Packed-32 Helpers (`Proofs.Congruence.U64Helpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-- `x &&& 1#32 = 0#32` iff `x.toNat % 2 = 0`. -/
public theorem bv32_and1_eq0_iff (x : BitVec 32) : x &&& 1#32 = 0#32 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h; have h0 := congrArg BitVec.toNat h; rw [BitVec.toNat_and] at h0
    simp only [BitVec.toNat_ofNat] at h0; rwa [Nat.and_one_is_mod] at h0
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat]; rw [Nat.and_one_is_mod]; exact h

/-- For even `x`, `x ||| 1#32 = x ^^^ 1#32`. -/
public theorem bv32_or1_eq_xor1 (x : BitVec 32) (hx : x &&& 1#32 = 0#32) :
    x ||| 1#32 = x ^^^ 1#32 := by
  have hx0 : x.toNat % 2 = 0 := (bv32_and1_eq0_iff x).mp hx
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_xor]; rcases i with _ | i
  · simp [BitVec.getElem_eq_testBit_toNat, hx0]
  · simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero i))]

/-- `litNeg` / `^^^ 1#32` preserves `< 2 * n`. -/
public theorem bv32_xor1_lt_even {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  have heq : (x ^^^ 1#32).toNat = litNeg x.toNat := by simp [litNeg, BitVec.toNat_xor]
  rw [heq, litNeg_eq]; split <;> omega

/-- Swapping indices `i, j < n` maps every index `< n` to some pre-swap index `< n`. -/
public theorem bv64_swap_preserves_elem (xs : List (BitVec 64)) {i j n k : Nat}
    (hi : i < n) (hj : j < n) (hn : n ≤ xs.length) (hk : k < n) :
    ∃ m < n, ((xs.set i (xs[j]'(by omega))).set j (xs[i]'(by omega)))[k]? = xs[m]? := by
  by_cases hkj : k = j
  · subst hkj; refine ⟨i, hi, ?_⟩
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega),
      List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki; refine ⟨j, hj, ?_⟩
      rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm hki)]; exact ⟨k, hk, rfl⟩

/-- Swapping two indices `< n` leaves elements at indices `≥ n` unchanged. -/
public theorem bv64_swap_tail {xs : List (BitVec 64)} {i j n k : Nat} {vi vj : BitVec 64}
    (hi : i < n) (hj : j < n) (hk : n ≤ k) :
    ((xs.set i vi).set j vj)[k]? = xs[k]? := by
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- Every element in a `[0, hi)` max-heap is `≤` the root `xs[0]`. -/
public theorem maxHeap_le_root {xs : List (BitVec 64)} {hi : Nat}
    (hheap : MaxHeapRange xs 0 hi) :
    ∀ k < hi, xs[k]?.getD 0#64 ≤ xs[0]?.getD 0#64 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact BitVec.le_refl _
    | succ k' =>
      let j := k' / 2
      have hj_lt : j < k' + 1 := by omega
      have hhj := hheap j (Nat.zero_le _) (by omega)
      have hchild : xs[k' + 1]?.getD 0#64 ≤ xs[j]?.getD 0#64 := by
        rcases Nat.mod_two_eq_zero_or_one k' with hm | hm
        · have heq : 2 * j + 1 = k' + 1 := by omega
          simpa only [heq] using hhj.1 (by omega)
        · have heq : 2 * j + 2 = k' + 1 := by omega
          simpa only [heq] using hhj.2 (by omega)
      exact BitVec.le_trans hchild (ih j hj_lt (by omega))

/-- Subrange restriction of `SortedRange64`. -/
public theorem sortedRange64_sub {xs : List (BitVec 64)} {lo hi m : Nat}
    (hs : SortedRange64 xs 0 m) (_hlo : lo ≤ hi) (hhi : hi ≤ m) :
    SortedRange64 xs lo hi :=
  fun i j _ hij _ => hs i j (by omega) hij (by omega)

/-- High 32 bits of packed `((x : u64) <<< 32) ||| (y : u64)` equal `x.toNat`. -/
public theorem u64_pack32_hi (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) >>> 32).toNat = a.toNat := by
  have heq :
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) >>> 32 = BitVec.setWidth 64 a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, show i + 32 < 64 by omega, show ¬(i + 32 < 32) by omega, hi, Nat.add_comm]
    · simp [BitVec.getLsbD_of_ge a i (by omega), hi]
  rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))]

/-- Low 32 bits of packed `((x : u64) <<< 32) ||| (y : u64)` equal `y.toNat`. -/
public theorem u64_pack32_lo (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) &&& 4294967295#64).toNat =
      b.toNat := by
  have heq :
      (BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) &&& 4294967295#64 =
        BitVec.setWidth 64 b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm : (4294967295#64 : BitVec 64).getLsbD i = decide (i < 32) := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hm]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, hi, BitVec.getLsbD_of_ge b i (by omega)]
  rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]

/-- `(BitVec.setWidth 32 (w >>> 32#64)).toNat = (w >>> 32).toNat`. -/
public theorem u64_trunc_shr32 (w : BitVec 64) :
    (BitVec.setWidth 32 (w >>> 32#64)).toNat = (w >>> 32).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (show w.toNat >>> 32 < 2 ^ 32 by
    rw [Nat.shiftRight_eq_div_pow]; have := w.isLt; omega)

/-- `(BitVec.setWidth 32 w).toNat = (w &&& 4294967295#64).toNat`. -/
public theorem u64_trunc_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 w).toNat = (w &&& 4294967295#64).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_and]
  have h1 : (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
