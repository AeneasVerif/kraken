/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Sorting, Pair-Packing, Swap-Permutation & Max-Heap Proof Kit (`Proofs.Lib.SortKit`)

Consolidates reusable pure and separation-logic sorting helpers across Kissat subsystems:
1. 64-bit `(lo, hi)` pair-packing & `array (t := i32)` ↔ `array64` / `array (t := i64)` slice
   bridges backed by `LeanQbe.T.Logic.FrameCalc.Std.ArrayView`.
2. Typeclass-free polymorphic list swap (`swapIdx`, `list_swap_perm`, `list_take_swap_perm`),
   insertion/Shell shift-as-swap (`shell_shift_swap_eq`, `ins_step_swap_eq`), prefix-permutation
   splitting (`list_perm_take_split`, `list_perm_take_of_drop_eq`, `perm_of_nodup_subset_len`),
   elementwise invariant transport (`perm_take_forall_getD`), and even/odd `List.set` projections.
3. Keyed binary max-heap root-dominance (`natMaxHeap_root_ge`), sift-down step preservation
   (`natMaxHeap_sift_done`, `natMaxHeap_sift_step`), and index-bijection coverage (`IdxCovers`,
   `idxCovers_swap`, `idxCovers_of_perm_take`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. 64-Bit `(lo, hi)` Pair-Packing & `array (t := i32)` Slice Bridges -/

public theorem u32PairToU64_shr32 (lo hi : BitVec 32) :
    u32PairToU64 lo hi >>> 32 = hi.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [u32PairToU64, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp [h32, hi_lt, show i + 32 < 64 by omega, show ¬(i + 32 < 32) by omega, Nat.add_comm]
  · simp [hi_lt, BitVec.getLsbD_of_ge hi i (by omega)]

public theorem u32PairToU64_hi_toNat (lo hi : BitVec 32) :
    (u32PairToU64 lo hi >>> 32).toNat = hi.toNat := by
  rw [u32PairToU64_shr32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]

public theorem u32PairToU64_hi_setWidth32 (lo hi : BitVec 32) :
    (u32PairToU64 lo hi >>> 32).setWidth 32 = hi :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, u32PairToU64_hi_toNat, Nat.mod_eq_of_lt hi.isLt])

public theorem u32PairToU64_and_mask32 (lo hi : BitVec 32) :
    u32PairToU64 lo hi &&& 4294967295#64 = lo.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  have hm : (4294967295#64 : BitVec 64).getLsbD i = decide (i < 32) := by
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi_lt, Bool.true_and,
      show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
  simp only [u32PairToU64, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hm]
  by_cases h32 : i < 32
  · simp [h32, hi_lt]
  · simp [h32, hi_lt, BitVec.getLsbD_of_ge lo i (by omega)]

public theorem u32PairToU64_lo_toNat (lo hi : BitVec 32) :
    (u32PairToU64 lo hi &&& 4294967295#64).toNat = lo.toNat := by
  rw [u32PairToU64_and_mask32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans lo.isLt (by decide))]

public theorem array_i64_eq_array32_unpack (a : BitVec 64) (ys : List (BitVec 64)) :
    array (t := i64) a ys = array (t := i32) a (unpackU64ToU32 ys) := by
  rw [← array64_eq_array, array64_eq_array_i32_unpack]

public theorem array32_eq_array_i64_pack (a : BitVec 64) (xs : List (BitVec 32))
    (heven : xs.length % 2 = 0) :
    array (t := i32) a xs = array (t := i64) a (packU32ToU64 xs) := by
  rw [array_i32_eq_array64_pack a xs heven, array64_eq_array]

public theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have h := array_append (t := i32) a (xs.take k) (xs.drop k)
  rwa [List.take_append_drop, List.length_take_of_le hk] at h

public theorem array_i32_join (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (array (t := i32) a xs ⋆ array (t := i32) (a + BitVec.ofNat 64 (4 * xs.length)) ys) =
      array (t := i32) a (xs ++ ys) :=
  (array_append (t := i32) a xs ys).symm

public theorem array32_cnt256_focus (a : BitVec 64) (sbuf : List (BitVec 32))
    (hge : 256 ≤ sbuf.length) :
    array (t := i32) a sbuf =
      (array (t := i32) a (sbuf.take 256) ⋆
        array (t := i32) (a + 1024#64) (sbuf.drop 256)) := by
  simpa only [show BitVec.ofNat 64 (4 * 256) = 1024#64 from rfl] using
    array_i32_split_at a sbuf 256 hge

public theorem array32_cnt256_replace (a : BitVec 64) (sbuf cnt : List (BitVec 32))
    (hcnt : cnt.length = 256) :
    (array (t := i32) a cnt ⋆ array (t := i32) (a + 1024#64) (sbuf.drop 256)) =
      array (t := i32) a (cnt ++ sbuf.drop 256) := by
  have h := array_i32_join a cnt (sbuf.drop 256)
  rwa [hcnt] at h

public theorem array32_pack64_prefix_focus (a : BitVec 64) (xs : List (BitVec 32)) (n : Nat)
    (hn : 2 * n ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i64) a (packU32ToU64 (xs.take (2 * n))) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (2 * n))) (xs.drop (2 * n))) := by
  rw [array_i32_split_at a xs (2 * n) hn,
    array32_eq_array_i64_pack a (xs.take (2 * n)) (by rw [List.length_take_of_le hn]; omega)]

public theorem array32_unpack64_prefix_replace (a : BitVec 64) (xs : List (BitVec 32))
    (sh : List (BitVec 64)) (n : Nat) (hsh : sh.length = n) :
    (array (t := i64) a sh ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (2 * n))) (xs.drop (2 * n))) =
      array (t := i32) a (unpackU64ToU32 sh ++ xs.drop (2 * n)) := by
  rw [array_i64_eq_array32_unpack a sh,
    array_append (t := i32) a (unpackU64ToU32 sh) (xs.drop (2 * n)),
    unpackU64ToU32_length, hsh, show Ty.bytes i32 = 4 from rfl]

public theorem pack_rk_step {rk1 : List (BitVec 64)} {ana0 : List (BitVec 32)}
    {i : Nat} (hi_ana : i < ana0.length) (hi_rk1 : i < rk1.length) (q : BitVec 32)
    (hpk1 : ∀ k < i, (rk1[k]?.getD 0#64).setWidth 32 = ana0[k]?.getD 0#32) :
    ∀ k < i + 1,
      ((rk1.set i (u32PairToU64 (ana0[i]'hi_ana) q))[k]?.getD 0#64).setWidth 32 =
        ana0[k]?.getD 0#32 := by
  intro k hk
  by_cases hki : k = i
  · subst hki
    rw [List.getElem?_set_self hi_rk1, Option.getD_some,
      show (u32PairToU64 (ana0[k]'hi_ana) q).setWidth 32 = ana0[k]'hi_ana from
        u64ToU32Lo_u32PairToU64 _ _,
      List.getElem?_eq_getElem hi_ana, Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hpk1 k (by omega)

public theorem copy_ana_step {ana3 : List (BitVec 32)} {s_list : List (BitVec 64)}
    {k : Nat} (hk_sl : k < s_list.length) (hk_ana3 : k < ana3.length)
    (hcp3 : ∀ j < k, ana3[j]? = some ((s_list[j]?.getD 0#64).setWidth 32)) :
    ∀ j < k + 1,
      (ana3.set k ((s_list[k]'hk_sl).setWidth 32))[j]? =
        some ((s_list[j]?.getD 0#64).setWidth 32) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem?_set_self hk_ana3, List.getElem?_eq_getElem hk_sl, Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hcp3 j (by omega)

/-! ## 2. Typeclass-Free Polymorphic Swap, Shift & Prefix-Permutation Kit -/

private theorem perm_middle_swap {α : Type _} (a : α) (l₁ l₂ : List α) :
    (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    simpa [List.cons_append] using (List.Perm.cons b ih).trans (List.Perm.swap a b _)

public theorem list_swap_perm_lt {α : Type _} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'(Nat.lt_trans hij hj))).Perm xs := by
  have hi : i < xs.length := Nat.lt_trans hij hj
  have heq : xs = xs.take i ++ xs[i] ::
      ((xs.drop (i + 1)).take (j - i - 1) ++ xs[j] :: xs.drop (j + 1)) := by
    have hs1 := List.take_append_drop i xs
    have hd1 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hs2 := List.take_append_drop (j - i - 1) (xs.drop (i + 1))
    have hd2 : (xs.drop (i + 1)).drop (j - i - 1) = xs[j] :: xs.drop (j + 1) := by
      rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega]
      exact List.drop_eq_getElem_cons hj
    rw [← hs2, hd2] at hd1
    conv => lhs; rw [← hs1, hd1]
  have hsw : ((xs.set i (xs[j]'hj)).set j (xs[i]'hi)) =
      xs.take i ++ xs[j] ::
        ((xs.drop (i + 1)).take (j - i - 1) ++ xs[i] :: xs.drop (j + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hmid_len : ((xs.drop (i + 1)).take (j - i - 1)).length = j - i - 1 := by
        simp; omega
      have hti_len : (xs.take i).length = i := by simp; omega
      by_cases hki : k < i
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_append_left (by omega), List.getElem_take]
      · have hti_le : (xs.take i).length ≤ k := by rw [hti_len]; omega
        by_cases hkei : k = i
        · subst hkei
          rw [List.getElem_set_ne (by omega), List.getElem_set_self]
          simp only [List.getElem_append_right hti_le, hti_len, Nat.sub_self,
            List.getElem_cons_zero]
        · simp only [List.getElem_append_right hti_le, hti_len]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0) with ⟨d0, hd0⟩
          simp only [hd0, List.getElem_cons_succ]
          by_cases hkj : k = j
          · subst k
            rw [List.getElem_set_self]
            have hmid_le : ((xs.drop (i + 1)).take (j - i - 1)).length ≤ d0 := by
              rw [hmid_len]; omega
            simp only [List.getElem_append_right hmid_le, hmid_len,
              show d0 - (j - i - 1) = 0 by omega, List.getElem_cons_zero]
          · rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hkei)]
            by_cases hk_lt_j : k < j
            · have hmid_lt : d0 < ((xs.drop (i + 1)).take (j - i - 1)).length := by
                rw [hmid_len]; omega
              simp only [List.getElem_append_left hmid_lt, List.getElem_take, List.getElem_drop]
              congr 1; omega
            · have hmid_le : ((xs.drop (i + 1)).take (j - i - 1)).length ≤ d0 := by
                rw [hmid_len]; omega
              simp only [List.getElem_append_right hmid_le, hmid_len,
                show d0 - (j - i - 1) = k - j by omega]
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0) with ⟨d, hd⟩
              simp only [hd, List.getElem_cons_succ, List.getElem_drop]
              congr 1; omega
  rw [hsw]; conv => rhs; rw [heq]
  apply List.Perm.append_left
  let mid := (xs.drop (i + 1)).take (j - i - 1)
  have hp1 : (xs[j]'hj :: (mid ++ xs[i]'hi :: xs.drop (j + 1))).Perm
      (xs[j]'hj :: xs[i]'hi :: (mid ++ xs.drop (j + 1))) :=
    List.Perm.cons _ (perm_middle_swap (xs[i]'hi) mid (xs.drop (j + 1)))
  have hp2 : (xs[j]'hj :: xs[i]'hi :: (mid ++ xs.drop (j + 1))).Perm
      (xs[i]'hi :: xs[j]'hj :: (mid ++ xs.drop (j + 1))) :=
    List.Perm.swap _ _ _
  have hp3 : (xs[i]'hi :: xs[j]'hj :: (mid ++ xs.drop (j + 1))).Perm
      (xs[i]'hi :: (mid ++ xs[j]'hj :: xs.drop (j + 1))) :=
    List.Perm.cons _ (perm_middle_swap (xs[j]'hj) mid (xs.drop (j + 1))).symm
  simpa [mid, List.append_assoc] using (hp1.trans hp2).trans hp3

public theorem list_swap_perm {α : Type _} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'hi)).Perm xs := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact list_swap_perm_lt xs hlt hj
  · simp [List.set_getElem_self]
  · rw [List.set_comm _ _ (Ne.symm (Nat.ne_of_lt hgt))]
    exact list_swap_perm_lt xs hgt hi

public theorem list_swap_perm_of_getElem? {α : Type _} {xs : List α} {i j : Nat}
    {w1 w2 : α} (hi : i < xs.length) (hj : j < xs.length)
    (hgi : xs[i]? = some w1) (hgj : xs[j]? = some w2) :
    ((xs.set i w2).set j w1).Perm xs := by
  have hw1 : xs[i]'hi = w1 := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hgi)
  have hw2 : xs[j]'hj = w2 := Option.some.inj (by rwa [List.getElem?_eq_getElem hj] at hgj)
  rw [← hw1, ← hw2]
  exact list_swap_perm xs hi hj

public theorem list_set_take {α : Type _} (l : List α) (m n : Nat) (a : α) :
    (l.set m a).take n = (l.take n).set m a := by
  induction l generalizing m n with
  | nil => simp
  | cons _ _ ih =>
    cases n with
    | zero => simp
    | succ _ => cases m <;> simp [ih]

public theorem list_take_swap_perm {α : Type _} (xs : List α) {i j n : Nat}
    (hi : i < n) (hj : j < n) (hn : n ≤ xs.length) :
    (((xs.set i (xs[j]'(Nat.lt_of_lt_of_le hj hn))).set j
      (xs[i]'(Nat.lt_of_lt_of_le hi hn))).take n).Perm (xs.take n) := by
  have hi' : i < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hi
  have hj' : j < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hj
  have heq_j : xs[j]'(Nat.lt_of_lt_of_le hj hn) = (xs.take n)[j]'hj' := by simp
  have heq_i : xs[i]'(Nat.lt_of_lt_of_le hi hn) = (xs.take n)[i]'hi' := by simp
  rw [list_set_take, list_set_take, heq_j, heq_i]
  exact list_swap_perm (xs.take n) hi' hj'

public theorem list_swap_tail {α : Type _} {xs : List α} {i j n k : Nat} {vi vj : α}
    (hi : i < n) (hj : j < n) (hk : n ≤ k) :
    ((xs.set i vi).set j vj)[k]? = xs[k]? := by
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

public theorem list_swap_subset {α : Type _} {xs : List α} {n a b : Nat}
    (ha_len : a < xs.length) (hb_len : b < xs.length) (ha : a < n) (hb : b < n) :
    let xs' := (xs.set a (xs[b]'hb_len)).set b (xs[a]'ha_len)
    (∀ k, n ≤ k → xs'[k]? = xs[k]?) ∧
    (∀ k < n, ∃ j < n, xs'[k]? = xs[j]?) := by
  intro xs'
  refine ⟨fun k hk => list_swap_tail ha hb hk, fun k hk => ?_⟩
  by_cases hkb : k = b
  · subst hkb
    exact ⟨a, ha, by rw [List.getElem?_set_self (by simp; omega), List.getElem?_eq_getElem ha_len]⟩
  · by_cases hka : k = a
    · subst hka
      exact ⟨b, hb, by rw [List.getElem?_set_ne (Ne.symm hkb), List.getElem?_set_self ha_len,
        List.getElem?_eq_getElem hb_len]⟩
    · exact ⟨k, hk, by rw [List.getElem?_set_ne (Ne.symm hkb), List.getElem?_set_ne (Ne.symm hka)]⟩

/-- Total index-swap on a list (no-op if either index is out of bounds). -/
@[expose] public def swapIdx {α : Type _} (xs : List α) (i j : Nat) : List α :=
  if h : i < xs.length ∧ j < xs.length then
    (xs.set i (xs[j]'h.2)).set j (xs[i]'h.1)
  else xs

public theorem swapIdx_eq_set {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    swapIdx xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) := by
  simp [swapIdx, hi, hj]

public theorem swapIdx_length {α : Type _} {xs : List α} {i j : Nat} :
    (swapIdx xs i j).length = xs.length := by
  unfold swapIdx; split <;> simp [List.length_set]

public theorem swapIdx_getElem_self {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (swapIdx xs i j)[i]'(by rw [swapIdx_length]; exact hi) = xs[j]'hj ∧
    (swapIdx xs i j)[j]'(by rw [swapIdx_length]; exact hj) = xs[i]'hi := by
  unfold swapIdx; split
  · by_cases hij : i = j
    · subst hij; simp
    · exact ⟨by rw [List.getElem_set_ne (Ne.symm hij), List.getElem_set_self],
        by rw [List.getElem_set_self]⟩
  · next h => exact absurd ⟨hi, hj⟩ h

public theorem swapIdx_getElem_other {α : Type _} {xs : List α} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swapIdx xs i j)[k]'(by rw [swapIdx_length]; exact hk) = xs[k]'hk := by
  unfold swapIdx; split
  · rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
  · next h => exact absurd ⟨hi, hj⟩ h

public theorem swapIdx_getElem?_other {α : Type _} {xs : List α} {i j k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swapIdx xs i j)[k]? = xs[k]? := by
  unfold swapIdx; split
  · rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (Ne.symm hki)]
  · rfl

public theorem swapIdx_getD {α : Type _} (d : α) {xs : List α} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (swapIdx xs i j)[k]?.getD d =
      if k = i then xs[j]?.getD d
      else if k = j then xs[i]?.getD d
      else xs[k]?.getD d := by
  rw [swapIdx_eq_set hi hj]
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simp [List.getElem?_eq_getElem hi]
    · simp only [↓reduceIte, List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_self hi,
        List.getElem?_eq_getElem hj, Option.getD_some]
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte]
      rw [List.getElem?_set_self (by simp [hj]), Option.getD_some,
        List.getElem?_eq_getElem hi, Option.getD_some]
    · simp only [hki, hkj, ↓reduceIte, List.getElem?_set_ne (Ne.symm hkj),
        List.getElem?_set_ne (Ne.symm hki)]

public theorem swapIdx_perm {α : Type _} {xs : List α} {i j : Nat} :
    (swapIdx xs i j).Perm xs := by
  unfold swapIdx; split
  · next h => exact list_swap_perm xs h.1 h.2
  · exact List.Perm.refl xs

public theorem swapIdx_take_perm {α : Type _} (xs : List α) {i j n : Nat}
    (hi : i < n) (hj : j < n) (hn : n ≤ xs.length) :
    ((swapIdx xs i j).take n).Perm (xs.take n) := by
  rw [swapIdx_eq_set (Nat.lt_of_lt_of_le hi hn) (Nat.lt_of_lt_of_le hj hn)]
  exact list_take_swap_perm xs hi hj hn

public theorem shell_shift_swap_eq {α : Type _} (xs : List α) {j g : Nat}
    (hg_pos : 0 < g) (hg_le : g ≤ j) (hj : j < xs.length) (x : α) :
    (xs.set j (xs[j - g]'(by omega))).set (j - g) x =
      swapIdx (xs.set j x) (j - g) j := by
  rw [swapIdx_eq_set (by simp; omega) (by simp [hj]),
    List.getElem_set_self (by simp [hj]), List.getElem_set_ne (by omega),
    List.set_comm x x (by omega), List.set_set]
  exact List.set_comm _ _ (by omega)

public theorem ins_step_swap_eq {α : Type _} (xs : List α) {j : Nat}
    (hj0 : 0 < j) (hj : j < xs.length) (x : α) :
    (xs.set j (xs[j - 1]'(by omega))).set (j - 1) x =
      swapIdx (xs.set j x) (j - 1) j :=
  shell_shift_swap_eq xs (by decide) hj0 hj x

public theorem list_perm_take_split {α : Type _} (a b : List α)
    {m n : Nat} (hmn : m ≤ n) (hpm : (b.take m).Perm (a.take m))
    (htail : ∀ k, m ≤ k → b[k]? = a[k]?) :
    (b.take n).Perm (a.take n) := by
  have hsplit (xs : List α) : xs.take n = xs.take m ++ (xs.drop m).take (n - m) := by
    rw [← List.take_append_drop m (xs.take n), List.take_take, Nat.min_eq_left hmn, List.drop_take]
  have hdt : (b.drop m).take (n - m) = (a.drop m).take (n - m) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n - m
    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
        List.getElem?_drop, List.getElem?_drop]
      exact htail (m + k) (by omega)
    · rw [List.getElem?_take, List.getElem?_take]; simp [hk]
  rw [hsplit b, hsplit a, hdt]
  exact hpm.append_right _

public theorem list_perm_take_of_drop_eq {α : Type _} {xs ys : List α} {n : Nat}
    (hp : xs.Perm ys) (hd : xs.drop n = ys.drop n) :
    (xs.take n).Perm (ys.take n) := by
  have hcat : (xs.take n ++ xs.drop n).Perm (ys.take n ++ ys.drop n) := by
    simpa [List.take_append_drop] using hp
  rw [hd] at hcat
  exact (List.perm_append_right_iff _).mp hcat

public theorem perm_of_nodup_subset_len {α : Type _} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) (hlen : xs.length = ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons _ _ => simp at hlen
  | cons a t ih =>
    have ha_nd := List.nodup_cons.mp hnd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
    refine (List.Perm.cons a (ih ha_nd.2 (fun x hx => ?_)
      (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega))).trans
      List.perm_middle.symm
    have hxy := hsub x (List.mem_cons_of_mem a hx)
    simp only [List.mem_append, List.mem_cons] at hxy ⊢
    exact hxy.elim Or.inl (fun h => h.elim (fun h' => absurd (h' ▸ hx) ha_nd.1) Or.inr)

public theorem perm_take_forall_getD {α : Type _} (d : α) {P : α → Prop}
    {xs ys : List α} {n : Nat} (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (hperm : (ys.take n).Perm (xs.take n))
    (hP : ∀ k < n, P (xs[k]?.getD d)) :
    ∀ k < n, P (ys[k]?.getD d) := by
  intro k hk
  have hk_y : k < ys.length := Nat.lt_of_lt_of_le hk hy
  have hk_tk : k < (ys.take n).length := by rw [List.length_take_of_le hy]; exact hk
  have hmem : ys[k]'hk_y ∈ xs.take n :=
    hperm.mem_iff.mp (by simpa only [List.getElem_take] using List.getElem_mem hk_tk)
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have hjn : j < n := by rwa [List.length_take_of_le hx] at hj
  rw [List.getElem_take] at hjeq
  have hjP := hP j hjn
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjn hx), Option.getD_some, hjeq] at hjP
  rwa [List.getElem?_eq_getElem hk_y, Option.getD_some]

public theorem ana_copy_perm_cov (ana0 ana_end : List (BitVec 32))
    (rk0 rk_end : List (BitVec 64)) {n cv : Nat}
    (hna0 : n ≤ ana0.length) (hna1 : ana_end.length = ana0.length)
    (hnrk0 : n ≤ rk0.length) (hrk1 : rk_end.length = rk0.length)
    (hinit : ∀ k < n, (rk0[k]?.getD 0#64).setWidth 32 = ana0[k]?.getD 0#32)
    (hperm : (rk_end.take n).Perm (rk0.take n))
    (hcopy : ∀ k < n, ana_end[k]? = some ((rk_end[k]?.getD 0#64).setWidth 32))
    (hcov0 : ∀ k < n, (ana0[k]?.getD 0#32).toNat < cv) :
    (ana_end.take n).Perm (ana0.take n) ∧
      ∀ k < n, (ana_end[k]?.getD 0#32).toNat < cv := by
  have htake : ana_end.take n = (rk_end.take n).map (·.setWidth 32) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n
    · rw [List.getElem?_take_of_lt hk, List.getElem?_map, List.getElem?_take_of_lt hk, hcopy k hk]
      simp [List.getElem?_eq_getElem (by omega : k < rk_end.length)]
    · rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]; simp [hk]
  have hinit_map : (rk0.take n).map (·.setWidth 32) = ana0.take n := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n
    · rw [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk]
      have h1 := hinit k hk
      simp only [List.getElem?_eq_getElem (by omega : k < rk0.length),
        List.getElem?_eq_getElem (by omega : k < ana0.length), Option.getD_some] at h1 ⊢
      exact congrArg some h1
    · rw [List.getElem?_map, List.getElem?_take, List.getElem?_take]; simp [hk]
  have hpm : (ana_end.take n).Perm (ana0.take n) := by
    rw [htake, ← hinit_map]; exact hperm.map _
  exact ⟨hpm, perm_take_forall_getD 0#32 (P := fun v => v.toNat < cv)
    hna0 (hna1 ▸ hna0) hpm hcov0⟩

public theorem list_set_even_eq {α : Type _} {xs : List α} {l : Nat} {v : α}
    (hl : 2 * l < xs.length) :
    ∀ j,
      (xs.set (2 * l) v)[2 * j + 1]? = xs[2 * j + 1]? ∧
      (j ≠ l → (xs.set (2 * l) v)[2 * j]? = xs[2 * j]?) ∧
      (xs.set (2 * l) v)[2 * l]? = some v := fun _ =>
  ⟨List.getElem?_set_ne (by omega), fun _ => List.getElem?_set_ne (by omega),
    List.getElem?_set_self hl⟩

public theorem list_set_odd_eq {α : Type _} {xs : List α} {l : Nat} {v : α}
    (hl : 2 * l + 1 < xs.length) :
    ∀ j,
      (xs.set (2 * l + 1) v)[2 * j]? = xs[2 * j]? ∧
      (j ≠ l → (xs.set (2 * l + 1) v)[2 * j + 1]? = xs[2 * j + 1]?) ∧
      (xs.set (2 * l + 1) v)[2 * l + 1]? = some v := fun _ =>
  ⟨List.getElem?_set_ne (by omega), fun _ => List.getElem?_set_ne (by omega),
    List.getElem?_set_self hl⟩

/-! ## 3. Keyed Binary Max-Heap, Sift-Down & Index-Coverage Kit -/

/-- Binary max-heap order on `[lo, n)` under an elementwise `Nat` key `key xs i`. -/
@[expose] public def NatMaxHeap {α : Type _} (key : List α → Nat → Nat) (xs : List α)
    (lo n : Nat) : Prop :=
  ∀ i, lo ≤ i → i < n →
    (2 * i + 1 < n → key xs (2 * i + 1) ≤ key xs i) ∧
    (2 * i + 2 < n → key xs (2 * i + 2) ≤ key xs i)

/-- Binary max-heap order on `[lo, n)` with a single sift-down hole at `root`. -/
@[expose] public def NatMaxHeapExcept {α : Type _} (key : List α → Nat → Nat) (xs : List α)
    (lo n root : Nat) : Prop :=
  ∀ i, lo ≤ i → i < n → i ≠ root →
    (2 * i + 1 < n → key xs (2 * i + 1) ≤ key xs i) ∧
    (2 * i + 2 < n → key xs (2 * i + 2) ≤ key xs i)

/-- Grandparent dominance across a sift-down hole at `root`. -/
@[expose] public def NatHoleParent {α : Type _} (key : List α → Nat → Nat) (xs : List α)
    (lo n root : Nat) : Prop :=
  lo ≤ root ∧ root < n ∧
  ∀ c, c = 2 * root + 1 ∨ c = 2 * root + 2 → c < n → root ≠ lo →
    key xs c ≤ key xs ((root - 1) / 2)

public theorem natMaxHeap_root_ge {α : Type _} {key : List α → Nat → Nat} {xs : List α} {n : Nat}
    (hmh : NatMaxHeap key xs 0 n) :
    ∀ j < n, key xs j ≤ key xs 0 := by
  intro j hj
  refine Nat.strongRecOn (motive := fun k => k < n → key xs k ≤ key xs 0)
    j (fun k ih hk => ?_) hj
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.le_refl _
  · have hle_par := ih ((k - 1) / 2) (by omega) (by omega)
    have hpar := hmh ((k - 1) / 2) (Nat.zero_le _) (by omega)
    rcases (by omega : 2 * ((k - 1) / 2) + 1 = k ∨ 2 * ((k - 1) / 2) + 2 = k) with hc | hc
    · have h1 := hpar.1 (by omega); rw [hc] at h1; exact Nat.le_trans h1 hle_par
    · have h2 := hpar.2 (by omega); rw [hc] at h2; exact Nat.le_trans h2 hle_par

public theorem natMaxHeap_sift_done {α : Type _} {key : List α → Nat → Nat} {xs : List α}
    {lo n root : Nat} (hmax : NatMaxHeapExcept key xs lo n root)
    (h1 : 2 * root + 1 < n → key xs (2 * root + 1) ≤ key xs root)
    (h2 : 2 * root + 2 < n → key xs (2 * root + 2) ≤ key xs root) :
    NatMaxHeap key xs lo n := fun i hlo hi =>
  if hir : i = root then hir ▸ ⟨h1, h2⟩ else hmax i hlo hi hir

public theorem natMaxHeap_sift_step {α : Type _} (d : α) (f : α → Nat) {xs : List α}
    {lo n root ch : Nat}
    (hlo : lo ≤ root) (hch : ch < n) (hrel : ch = 2 * root + 1 ∨ ch = 2 * root + 2)
    (hil : root < xs.length) (hjl : ch < xs.length)
    (hmax : NatMaxHeapExcept (fun ys k => f (ys[k]?.getD d)) xs lo n root)
    (hpar : NatHoleParent (fun ys k => f (ys[k]?.getD d)) xs lo n root)
    (hlt : f (xs[root]?.getD d) < f (xs[ch]?.getD d))
    (hmaxch :
      (2 * root + 1 < n → f (xs[2 * root + 1]?.getD d) ≤ f (xs[ch]?.getD d)) ∧
      (2 * root + 2 < n → f (xs[2 * root + 2]?.getD d) ≤ f (xs[ch]?.getD d))) :
    let key := fun (ys : List α) k => f (ys[k]?.getD d)
    NatMaxHeapExcept key (swapIdx xs root ch) lo n ch ∧
    NatHoleParent key (swapIdx xs root ch) lo n ch := by
  intro key
  let xs' := swapIdx xs root ch
  have hk_root : key xs' root = key xs ch := by simp [key, xs', swapIdx_getD d hil hjl]
  have hk_ch : key xs' ch = key xs root := by
    simp [key, xs', swapIdx_getD d hil hjl, show ch ≠ root by omega]
  have hk_other : ∀ k, k ≠ root → k ≠ ch → key xs' k = key xs k := fun k hkr hkc => by
    simp [key, xs', swapIdx_getD d hil hjl, hkr, hkc]
  have hpar_ch : (ch - 1) / 2 = root := by omega
  refine ⟨fun i hloi hi hich => ?_, ⟨by omega, hch, fun c hc hc_lt _ => ?_⟩⟩
  · by_cases hir : i = root
    · subst hir; rw [hk_root]
      refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
      · by_cases h1c : 2 * i + 1 = ch
        · rw [h1c, hk_ch]; exact Nat.le_of_lt hlt
        · rw [hk_other _ (by omega) h1c]; exact hmaxch.1 hc1
      · by_cases h2c : 2 * i + 2 = ch
        · rw [h2c, hk_ch]; exact Nat.le_of_lt hlt
        · rw [hk_other _ (by omega) h2c]; exact hmaxch.2 hc2
    · rw [hk_other i hir hich]; have hold := hmax i hloi hi hir
      refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
      · by_cases h1c : 2 * i + 1 = ch
        · omega
        · by_cases h1r : 2 * i + 1 = root
          · rw [h1r, hk_root]
            have hpr : (root - 1) / 2 = i := by rw [← h1r]; omega
            rw [← hpr]; exact hpar.2.2 ch hrel hch (by omega)
          · rw [hk_other _ h1r h1c]; exact hold.1 hc1
      · by_cases h2c : 2 * i + 2 = ch
        · omega
        · by_cases h2r : 2 * i + 2 = root
          · rw [h2r, hk_root]
            have hpr : (root - 1) / 2 = i := by rw [← h2r]; omega
            rw [← hpr]; exact hpar.2.2 ch hrel hch (by omega)
          · rw [hk_other _ h2r h2c]; exact hold.2 hc2
  · rw [hpar_ch, hk_root, hk_other c (by omega) (by omega)]
    have hmch := hmax ch (by omega) hch (by omega)
    rcases hc with rfl | rfl
    · exact hmch.1 hc_lt
    · exact hmch.2 hc_lt

/-- Exact injective coverage of `{l < dom | active l}` in the `n`-element prefix of `xs`. -/
@[expose] public def IdxCovers (xs : List (BitVec 32)) (n dom : Nat) (active : Nat → Prop) : Prop :=
  (∀ j < n, (xs[j]?.getD 0#32).toNat < dom ∧ active (xs[j]?.getD 0#32).toNat) ∧
  (∀ a < n, ∀ b < n, a ≠ b → (xs[a]?.getD 0#32).toNat ≠ (xs[b]?.getD 0#32).toNat) ∧
  (∀ l < dom, active l → ∃ j < n, (xs[j]?.getD 0#32).toNat = l)

public theorem idxCovers_lt {xs : List (BitVec 32)} {n dom : Nat} {active : Nat → Prop}
    (h : IdxCovers xs n dom active) {j : Nat} (hj : j < n) :
    (xs[j]?.getD 0#32).toNat < dom :=
  (h.1 j hj).1

public theorem idxCovers_active {xs : List (BitVec 32)} {n dom : Nat} {active : Nat → Prop}
    (h : IdxCovers xs n dom active) {j : Nat} (hj : j < n) :
    active (xs[j]?.getD 0#32).toNat :=
  (h.1 j hj).2

public theorem idxCovers_nodup {xs : List (BitVec 32)} {n dom : Nat} {active : Nat → Prop}
    (h : IdxCovers xs n dom active) {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (xs[a]?.getD 0#32).toNat ≠ (xs[b]?.getD 0#32).toNat :=
  h.2.1 a ha b hb hab

public theorem idxCovers_surj {xs : List (BitVec 32)} {n dom : Nat} {active : Nat → Prop}
    (h : IdxCovers xs n dom active) {l : Nat} (hl : l < dom) (ha : active l) :
    ∃ j < n, (xs[j]?.getD 0#32).toNat = l :=
  h.2.2 l hl ha

public theorem idxCovers_swap {xs : List (BitVec 32)} {n dom : Nat} {active : Nat → Prop}
    (hcov : IdxCovers xs n dom active) {i j : Nat} (hi : i < n) (hj : j < n)
    (hil : i < xs.length) (hjl : j < xs.length) :
    IdxCovers (swapIdx xs i j) n dom active := by
  let p : Nat → Nat := fun a => if a = i then j else if a = j then i else a
  have hp_lt : ∀ a < n, p a < n := fun a ha => by
    dsimp only [p]; split; exact hj; split; exact hi; exact ha
  have hp_inv : ∀ a, p (p a) = a := fun a => by
    dsimp only [p]; by_cases ha1 : a = i <;> by_cases ha2 : a = j <;> simp_all
  have hp_inj : ∀ a b, p a = p b → a = b := fun a b hab => by rw [← hp_inv a, ← hp_inv b, hab]
  have h1 : ∀ a, ((swapIdx xs i j)[a]?.getD 0#32).toNat = (xs[p a]?.getD 0#32).toNat := fun a => by
    rw [swapIdx_getD 0#32 hil hjl]; dsimp only [p]
    by_cases hij : i = j <;> by_cases ha1 : a = i <;> by_cases ha2 : a = j <;> simp_all
  refine ⟨fun a ha => h1 a ▸ hcov.1 (p a) (hp_lt a ha),
    fun a ha b hb hab => h1 a ▸ h1 b ▸ hcov.2.1 (p a) (hp_lt a ha) (p b) (hp_lt b hb)
      (fun h => hab (hp_inj a b h)),
    fun l hl hact => ?_⟩
  obtain ⟨k, hk, hkl⟩ := hcov.2.2 l hl hact
  exact ⟨p k, hp_lt k hk, by rw [h1 (p k), hp_inv k]; exact hkl⟩

public theorem idxCovers_of_perm_take {xs xs' : List (BitVec 32)} {n dom : Nat}
    {active : Nat → Prop} (hcov : IdxCovers xs n dom active)
    (hperm : (xs'.take n).Perm (xs.take n)) (hle : n ≤ xs.length) (hle' : n ≤ xs'.length) :
    IdxCovers xs' n dom active := by
  have hmem2 : ∀ k < n, ∃ j < n, xs'[j]? = xs[k]? := fun k hk => by
    have hin0 : (xs.take n)[k]'(by rw [List.length_take]; omega) ∈ xs.take n := List.getElem_mem _
    have hin : xs[k]'(by omega) ∈ xs'.take n :=
      hperm.symm.mem_iff.mp (by simpa [List.getElem_take] using hin0)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hin
    have hjn : j < n := by simp [hle'] at hj; exact hj
    rw [List.getElem_take] at hjeq
    exact ⟨j, hjn, by rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), hjeq]⟩
  have hnd : (xs.take n).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hin : i < n := by simp [hle] at hi; exact hi
    have hjn : j < n := by simp [hle] at hj; exact hj
    simp only [List.getElem_take] at heq
    exact hcov.2.1 i hin j hjn (by omega) (by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq])
  have hnd' := hperm.nodup_iff.mpr hnd
  refine ⟨perm_take_forall_getD 0#32 (P := fun v => v.toNat < dom ∧ active v.toNat)
      hle hle' hperm hcov.1,
    fun a ha b hb hab => ?_, fun l hl hact => ?_⟩
  · have hne_val : xs'[a]'(by omega) ≠ xs'[b]'(by omega) := fun heq => by
      have hpw := List.pairwise_iff_getElem.mp hnd'
      rcases Nat.lt_trichotomy a b with hlt | heq_ab | hgt
      · exact hpw a b (by simp; omega) (by simp; omega) hlt (by simpa [List.getElem_take] using heq)
      · exact hab heq_ab
      · exact hpw b a (by simp; omega) (by simp; omega) hgt
          (by simpa [List.getElem_take] using heq.symm)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some]
    exact fun hn => hne_val (BitVec.eq_of_toNat_eq hn)
  · obtain ⟨k, hk, hkl⟩ := hcov.2.2 l hl hact
    obtain ⟨j, hj, hjk⟩ := hmem2 k hk
    exact ⟨j, hj, by rw [hjk]; exact hkl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
