/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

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
    ∃ m < n, ((xs.set i (xs[j]'(by omega))).set j (xs[i]'(by omega)))[k]? = xs[m]? :=
  (Lib.SortKit.list_swap_subset (Nat.lt_of_lt_of_le hi hn) (Nat.lt_of_lt_of_le hj hn) hi hj).2 k hk

/-- Swapping two indices `< n` leaves elements at indices `≥ n` unchanged. -/
public theorem bv64_swap_tail {xs : List (BitVec 64)} {i j n k : Nat} {vi vj : BitVec 64}
    (hi : i < n) (hj : j < n) (hk : n ≤ k) :
    ((xs.set i vi).set j vj)[k]? = xs[k]? :=
  Lib.SortKit.list_swap_tail hi hj hk

/-- Every element in a `[0, hi)` max-heap is `≤` the root `xs[0]`. -/
public theorem maxHeap_le_root {xs : List (BitVec 64)} {hi : Nat}
    (hheap : MaxHeapRange xs 0 hi) :
    ∀ k < hi, xs[k]?.getD 0#64 ≤ xs[0]?.getD 0#64 := fun k hk =>
  BitVec.le_def.mpr <|
    Lib.SortKit.natMaxHeap_root_ge (key := fun ys j => (ys[j]?.getD 0#64).toNat)
      (fun j h0 hj => ⟨fun h1 => BitVec.le_def.mp ((hheap j h0 hj).1 h1),
        fun h2 => BitVec.le_def.mp ((hheap j h0 hj).2 h2)⟩) k hk

/-- Subrange restriction of `SortedRange64`. -/
public theorem sortedRange64_sub {xs : List (BitVec 64)} {lo hi m : Nat}
    (hs : SortedRange64 xs 0 m) (_hlo : lo ≤ hi) (hhi : hi ≤ m) :
    SortedRange64 xs lo hi :=
  fun i j _ hij _ => hs i j (by omega) hij (by omega)

/-- High 32 bits of packed `((x : u64) <<< 32) ||| (y : u64)` equal `x.toNat`. -/
public theorem u64_pack32_hi (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) >>> 32).toNat = a.toNat :=
  Lib.SortKit.u32PairToU64_hi_toNat b a

/-- Low 32 bits of packed `((x : u64) <<< 32) ||| (y : u64)` equal `y.toNat`. -/
public theorem u64_pack32_lo (a b : BitVec 32) :
    ((BitVec.setWidth 64 a <<< 32 ||| BitVec.setWidth 64 b) &&& 4294967295#64).toNat =
      b.toNat :=
  Lib.SortKit.u32PairToU64_lo_toNat b a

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
