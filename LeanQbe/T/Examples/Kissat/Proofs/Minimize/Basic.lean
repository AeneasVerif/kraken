/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.Base
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Minimize` (`Proofs.Minimize.Basic`)

Pure BitVec, list-filter/`Nodup`, `trailCount8`, `MinMarkInv`, `MinArenaInv`, and `RsnCov` /
`ShrinkResolved` lemmas shared across `Proofs/Minimize/*.lean` (`0` `Src.*` imports,
`0` `Proof.*` imports, `0` `FullMem` dependency).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-! ## 1. BitVector & Literal Arithmetic Helpers -/

public theorem bv8_eq_zero_of_masks (x : BitVec 8) (hdom : (x &&& 0xF1#8) = 0#8)
    (h8 : (x &&& 8#8) = 0#8) (h6 : (x &&& 6#8) = 0#8) : x = 0#8 := by
  revert x hdom h8 h6; decide

public theorem bv8_zero_of_masks24 (x : BitVec 8) (hdom : (x &&& 0xF1#8) = 0#8)
    (h8 : (x &&& 8#8) = 0#8) (h2 : (x &&& 2#8) = 0#8) (h4 : (x &&& 4#8) = 0#8) :
    x = 0#8 := by
  revert x hdom h8 h2 h4; decide

public theorem bv8_or_tag_dom :
    ∀ x : BitVec 8, (x &&& 0xF1#8) = 0#8 →
      ((x ||| 2#8) &&& 0xF1#8) = 0#8 ∧ ((x ||| 4#8) &&& 0xF1#8) = 0#8 ∧
      ((x ||| 8#8) &&& 0xF1#8) = 0#8 ∧ ((x &&& 0xF7#8) &&& 0xF1#8) = 0#8 := by
  decide

public theorem bv8_bit_pres :
    ∀ x : BitVec 8,
      ((x ||| 4#8) &&& 2#8) = (x &&& 2#8) ∧
      ((x ||| 2#8) &&& 2#8) = 2#8 ∧
      ((x ||| 8#8) &&& 6#8) = (x &&& 6#8) ∧
      ((x ||| 8#8) &&& 2#8) = (x &&& 2#8) ∧
      ((x &&& 0xF7#8) &&& 6#8) = (x &&& 6#8) ∧
      ((x &&& 0xF7#8) &&& 2#8) = (x &&& 2#8) := by
  decide

public theorem bv8_bit2_or_self :
    ∀ x : BitVec 8, (x &&& 2#8) ≠ 0#8 → (x ||| 2#8) = x := by decide

public theorem bv8_bit4_or_self :
    ∀ x : BitVec 8, (x &&& 4#8) ≠ 0#8 → (x ||| 4#8) = x := by decide

public theorem bv8_zext32_zero_iff (a : BitVec 8) :
    a.setWidth 32 = 0#32 ↔ a = 0#8 := by
  grind

public theorem bv8_and_zext32_zero_iff (a b : BitVec 8) :
    (a.setWidth 32 &&& b.setWidth 32 = 0#32) ↔ (a &&& b = 0#8) := by
  grind [Nat.and_lt_two_pow]

public theorem bv8_or_zext32_trunc8 (a b : BitVec 8) :
    (a.setWidth 32 ||| b.setWidth 32).setWidth 8 = a ||| b := by
  ext i hi; simp [BitVec.getElem_or]

public theorem bv8_and_zext32_trunc8 (a b : BitVec 8) :
    (a.setWidth 32 &&& b.setWidth 32).setWidth 8 = a &&& b := by
  ext i hi; simp [BitVec.getElem_and]

public theorem bv32_lshr_1 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv64_lshr_1 (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem xor1_div2 (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  have h := litVar_litNeg n; unfold litVar litNeg at h; exact h

public theorem xor1_xor1 (n : Nat) : (n ^^^ 1) ^^^ 1 = n := by
  have h := litNeg_litNeg n; unfold litNeg at h; exact h

public theorem bv32_xor1_toNat_lt {x : BitVec 32} {mv : Nat} (hx : x.toNat < 2 * mv) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 ∧ (x ^^^ 1#32).toNat < 2 * mv := by
  have := xor1_div2 x.toNat; grind

public theorem min_bv64_add1 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by bv_omega

public theorem min_bv64_sub1 {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by bv_omega

public theorem min_bv64_sub {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by bv_omega

public theorem bv64_pos_of_ne0 {x : BitVec 64} (h : ¬x = 0) : 1 ≤ x.toNat := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  exact Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq (hz.trans h0.symm))

public theorem min_bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by bv_omega

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by bv_omega

public theorem bv64_zext32_add2 (r : BitVec 32) :
    (r.setWidth 64 + 2).toNat = r.toNat + 2 := by bv_omega

public theorem bv64_zext32_add3_add (r i : BitVec 32) :
    (r.setWidth 64 + 3 + i.setWidth 64).toNat = r.toNat + 3 + i.toNat := by bv_omega

public theorem bv64_lt_zext32_add3 {a : Nat} (ha : a < 2 ^ 64) (r : BitVec 32) :
    (BitVec.ofNat 64 a).ult (r.setWidth 64 + 3) = true → a < r.toNat + 3 := by
  intro h; rw [BitVec.ult, decide_eq_true_eq] at h; bv_omega

public theorem bv64_lt_zext32_add3_add {a : Nat} (ha : a < 2 ^ 64) (r c : BitVec 32) :
    (BitVec.ofNat 64 a).ult (r.setWidth 64 + 3 + c.setWidth 64) = true →
      a < r.toNat + 3 + c.toNat := by
  intro h; rw [BitVec.ult, decide_eq_true_eq] at h; bv_omega

public theorem bv8_and2_of_or2 (a : BitVec 8) : ((a ||| 2#8) &&& 2#8) ≠ 0#8 := by revert a; decide
public theorem bv8_and8_of_or8 (a : BitVec 8) : ((a ||| 8#8) &&& 8#8) ≠ 0#8 := by revert a; decide
public theorem bv8_and8_clear (a : BitVec 8) : ((a &&& 0xF7#8) &&& 8#8) = 0#8 := by
  revert a; decide
public theorem bv8_and2_pres_clear8 (a : BitVec 8) : ((a &&& 0xF7#8) &&& 2#8) = (a &&& 2#8) := by
  revert a; decide
public theorem bv8_and6_pres_clear8 (a : BitVec 8) : ((a &&& 0xF7#8) &&& 6#8) = (a &&& 6#8) := by
  revert a; decide
public theorem bv8_and_dom_clear8 {a : BitVec 8} (h : (a &&& 0xF1#8) = 0#8) :
    ((a &&& 0xF7#8) &&& 0xF1#8) = 0#8 := by revert a h; decide
public theorem bv8_and_dom_or2 {a : BitVec 8} (h : (a &&& 0xF1#8) = 0#8) :
    ((a ||| 2#8) &&& 0xF1#8) = 0#8 := by revert a h; decide
public theorem bv8_and_dom_or4 {a : BitVec 8} (h : (a &&& 0xF1#8) = 0#8) :
    ((a ||| 4#8) &&& 0xF1#8) = 0#8 := by revert a h; decide
public theorem bv8_and2_pres_or4 (a : BitVec 8) : ((a ||| 4#8) &&& 2#8) = (a &&& 2#8) := by
  revert a; decide
public theorem bv8_and2_pres_or8 (a : BitVec 8) : ((a ||| 8#8) &&& 2#8) = (a &&& 2#8) := by
  revert a; decide
public theorem bv8_and8_pres_or2 {a : BitVec 8} (h : (a &&& 8#8) = 0#8) :
    ((a ||| 2#8) &&& 8#8) = 0#8 := by revert a h; decide
public theorem bv8_and8_pres_or4 {a : BitVec 8} (h : (a &&& 8#8) = 0#8) :
    ((a ||| 4#8) &&& 8#8) = 0#8 := by revert a h; decide

public theorem bv8_or8_c0 (a : BitVec 8) :
    (a.setWidth 32 ||| (BitVec.setWidth 8 (8 : BitVec 32)).setWidth 32).setWidth 8 = a ||| 8#8 :=
  bv8_or_zext32_trunc8 a 8#8

public theorem bv8_and247_c0 (a : BitVec 8) :
    (a.setWidth 32 &&& (BitVec.setWidth 8 (247 : BitVec 32)).setWidth 32).setWidth 8 =
      a &&& 0xF7#8 :=
  bv8_and_zext32_trunc8 a 0xF7#8

/-! ## 2. Pure List, Swap Permutation & `Nodup` Helpers -/

public theorem getElem?_getD_of_getElem {α : Type _} (d : α) {xs ys : List α}
    {i j : Nat} {hj : j < ys.length} (hxy : xs = ys) (hij : i = j) :
    xs[i]?.getD d = ys[j]'hj := by
  subst hxy hij; rw [List.getElem?_eq_getElem hj, Option.getD_some]

private theorem perm_middle_swap {α : Type _} (a : α) (l₁ l₂ : List α) :
    (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    simpa [List.cons_append] using (List.Perm.cons b ih).trans (List.Perm.swap a b _)

public theorem list_swap_perm {α : Type _} (xs : List α) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'(by omega))).Perm xs := by
  have hi : i < xs.length := by omega
  have heq : xs = xs.take i ++ xs[i] ::
      ((xs.drop (i + 1)).take (j - i - 1) ++ xs[j] :: xs.drop (j + 1)) := by
    have hs1 := List.take_append_drop i xs
    have hd1 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hj_d : j - i - 1 < (xs.drop (i + 1)).length := by simp; omega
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
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [List.getElem_append_left (by omega), List.getElem_take]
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
            have h0 : d0 - (j - i - 1) = 0 := by omega
            simp only [List.getElem_append_right hmid_le, hmid_len, h0, List.getElem_cons_zero]
          · rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hkei)]
            by_cases hk_lt_j : k < j
            · have hmid_lt : d0 < ((xs.drop (i + 1)).take (j - i - 1)).length := by
                rw [hmid_len]; omega
              simp only [List.getElem_append_left hmid_lt, List.getElem_take, List.getElem_drop]
              congr 1; omega
            · have hmid_le : ((xs.drop (i + 1)).take (j - i - 1)).length ≤ d0 := by
                rw [hmid_len]; omega
              have hk_sub : d0 - (j - i - 1) = k - j := by omega
              simp only [List.getElem_append_right hmid_le, hmid_len, hk_sub]
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0) with ⟨d, hd⟩
              simp only [hd, List.getElem_cons_succ, List.getElem_drop]
              congr 1; omega
  rw [hsw]
  conv => rhs; rw [heq]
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

public theorem mem_filter_map_toNat_take {xs : List (BitVec 32)} {n l : Nat} :
    l ∈ ((xs.take n).filter (· ≠ 0xFFFFFFFF#32)).map BitVec.toNat ↔
      ∃ k < min n xs.length, ∃ b, xs[k]? = some b ∧ b ≠ 0xFFFFFFFF#32 ∧ b.toNat = l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [List.mem_filter, List.mem_iff_getElem] at hb
    obtain ⟨⟨k, hk, hkb⟩, hne⟩ := hb
    rw [List.length_take] at hk
    rw [List.getElem_take] at hkb
    exact ⟨k, hk, b, by rw [List.getElem?_eq_getElem (by omega), hkb],
      decide_eq_true_eq.mp hne, rfl⟩
  · rintro ⟨k, hk, b, hkb, hne, rfl⟩
    refine ⟨b, List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr
      ⟨k, by rw [List.length_take]; exact hk, ?_⟩, decide_eq_true_eq.mpr hne⟩, rfl⟩
    rw [List.getElem_take]
    rw [List.getElem?_eq_getElem (by omega)] at hkb
    exact Option.some.inj hkb

private theorem mem_filter_map_div2_take {xs : List (BitVec 32)} {n v : Nat} (hn : n ≤ xs.length) :
    v ∈ (((xs.take n).filter (· ≠ 0xFFFFFFFF#32)).map fun x => x.toNat / 2) ↔
      ∃ i < n, xs[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (xs[i]?.getD 0#32).toNat / 2 = v := by
  simp only [List.mem_map, List.mem_filter, List.mem_take_iff_getElem, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨⟨i, hi, rfl⟩, hne⟩, rfl⟩
    have hi' : i < n := by omega
    exact ⟨i, hi', by simp [show i < xs.length by omega]; exact hne,
      by simp [show i < xs.length by omega]⟩
  · rintro ⟨i, hi, hne, hv⟩
    exact ⟨xs[i]'(by omega), ⟨⟨i, by omega, rfl⟩,
      by simp [show i < xs.length by omega] at hne; exact hne⟩,
      by simp [show i < xs.length by omega] at hv; exact hv⟩

public theorem nodup_filter_map_div2_iff : ∀ {xs : List (BitVec 32)} {n : Nat}, n ≤ xs.length →
    ((((xs.take n).filter (· ≠ 0xFFFFFFFF#32)).map fun x => x.toNat / 2).Nodup ↔
      ∀ i j, i < j → j < n → xs[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        xs[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        (xs[i]?.getD 0#32).toNat / 2 ≠ (xs[j]?.getD 0#32).toNat / 2)
  | _, 0, _ => by simp
  | xs, n + 1, hn => by
    have ih := nodup_filter_map_div2_iff (xs := xs) (n := n) (by omega)
    rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.map_append]
    by_cases hff : xs[n]'(by omega) = 0xFFFFFFFF#32
    · rw [show ([xs[n]'(by omega)] : List (BitVec 32)).filter (· ≠ 0xFFFFFFFF#32) = [] by
        simp [hff], List.map_nil, List.append_nil, ih]
      refine ⟨fun h i j hij hj hni hnj => h i j hij (by
        by_cases hjn : j = n
        · subst j; simp [show n < xs.length by omega, hff] at hnj
        · omega) hni hnj, fun h i j hij hj => h i j hij (by omega)⟩
    · rw [show ([xs[n]'(by omega)] : List (BitVec 32)).filter (· ≠ 0xFFFFFFFF#32) =
        [xs[n]'(by omega)] by simp [hff], List.map_singleton, List.nodup_append]
      have hm := mem_filter_map_div2_take (xs := xs) (n := n)
        (v := (xs[n]'(by omega)).toNat / 2) (by omega)
      simp only [List.nodup_cons, List.not_mem_nil, List.mem_singleton, not_false_eq_true, true_and,
        List.nodup_nil]
      refine ⟨fun ⟨hnd, hnin⟩ i j hij hj hni hnj heq => ?_, fun hall =>
        ⟨ih.mpr fun i j hij hj => hall i j hij (by omega), fun a ha b hb heq => by
          subst hb; subst heq; rw [hm] at ha; obtain ⟨i, hi, hni, heqi⟩ := ha
          exact hall i n hi (Nat.lt_succ_self n) hni
            (by simp [show n < xs.length by omega, hff])
            (by simp [show n < xs.length by omega, heqi])⟩⟩
      by_cases hjn : j = n
      · subst j
        have hn2 : (xs[n]?.getD 0#32).toNat / 2 = (xs[n]'(by omega)).toNat / 2 := by
          simp [show n < xs.length by omega]
        rw [hn2] at heq; exact hnin _ (hm.mpr ⟨i, by omega, hni, heq⟩) _ rfl rfl
      · exact ih.mp hnd i j hij (by omega) hni hnj heq

public theorem nodup_filter_set_sent {xs : List (BitVec 32)} {n beg : Nat}
    (hn : n ≤ xs.length) (hbeg : beg < n)
    (hnd : (((xs.take n).filter (· ≠ 0xFFFFFFFF#32)).map fun x => x.toNat / 2).Nodup) :
    ((((xs.set beg 0xFFFFFFFF#32).take n).filter (· ≠ 0xFFFFFFFF#32)).map
      fun x => x.toNat / 2).Nodup := by
  rw [nodup_filter_map_div2_iff (by rw [List.length_set]; exact hn)]
  have hall := (nodup_filter_map_div2_iff hn).mp hnd
  intro i j hij hj hni hnj
  have hbi : i ≠ beg := fun h => by subst i; simp [show beg < xs.length by omega] at hni
  have hbj : j ≠ beg := fun h => by subst j; simp [show beg < xs.length by omega] at hnj
  rw [List.getElem?_set_ne (Ne.symm hbi)] at hni ⊢
  rw [List.getElem?_set_ne (Ne.symm hbj)] at hnj ⊢
  exact hall i j hij hj hni hnj

public theorem nodup_filter_shrink_blk {lvl tmp tmp' : List (BitVec 32)} {n beg end_b blvl : Nat}
    (htl : n ≤ tmp.length) (htl' : n ≤ tmp'.length)
    (hnd : (((tmp.take n).filter (· ≠ 0xFFFFFFFF#32)).map fun x => x.toNat / 2).Nodup)
    (hout : ∀ k < n, (k < beg ∨ end_b ≤ k) → tmp'[k]? = tmp[k]?)
    (hin_lvl : ∀ k, beg ≤ k → k < end_b → tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl)
    (hin_uniq : ∀ i j, beg ≤ i → i < j → j < end_b →
      tmp'[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      tmp'[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 → False)
    (hother_lvl : ∀ k < n, (k < beg ∨ end_b ≤ k) →
      tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠ blvl) :
    (((tmp'.take n).filter (· ≠ 0xFFFFFFFF#32)).map fun x => x.toNat / 2).Nodup := by
  rw [nodup_filter_map_div2_iff htl']
  have hall := (nodup_filter_map_div2_iff htl).mp hnd
  intro i j hij hj hni hnj heq
  by_cases hi_in : beg ≤ i ∧ i < end_b
  · by_cases hj_in : beg ≤ j ∧ j < end_b
    · exact hin_uniq i j hi_in.1 hij hj_in.2 hni hnj
    · have ho : j < beg ∨ end_b ≤ j := by omega
      have htj := hout j hj ho
      have hlj := hother_lvl j hj ho (by rwa [← htj])
      rw [← htj, ← heq] at hlj; exact hlj (hin_lvl i hi_in.1 hi_in.2 hni)
  · have hi_out : i < beg ∨ end_b ≤ i := by omega
    have hti := hout i (by omega) hi_out
    by_cases hj_in : beg ≤ j ∧ j < end_b
    · have hli := hother_lvl i (by omega) hi_out (by rwa [← hti])
      rw [← hti, heq] at hli; exact hli (hin_lvl j hj_in.1 hj_in.2 hnj)
    · have ho : j < beg ∨ end_b ≤ j := by omega
      have htj := hout j hj ho
      rw [hti] at hni heq; rw [htj] at hnj heq; exact hall i j hij hj hni hnj heq

/-! ## 3. `trailCount8`, `MinArenaInv`, `MinMarkInv` & `RsnCov` Helpers -/

@[expose] public def trailCount8 (trl : List (BitVec 32)) (mrk : List (BitVec 8)) : Nat → Nat
  | 0 => 0
  | n + 1 => trailCount8 trl mrk n +
      if (mrk[(trl[n]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 then 1 else 0

public theorem trailCount8_mono {trl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {a b : Nat} (h : a ≤ b) : trailCount8 trl mrk a ≤ trailCount8 trl mrk b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases he : a = b + 1
    · subst he; exact le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

public theorem trailCount8_zero_of_all_zero {trl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {cv lim : Nat} (hlt : ∀ i < lim, (trl[i]?.getD 0#32).toNat / 2 < cv)
    (h0 : ∀ w < cv, (mrk[w]?.getD 0#8 &&& 8#8) = 0#8) :
    ∀ n ≤ lim, trailCount8 trl mrk n = 0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro hn; simp [trailCount8, ih (by omega), h0 _ (hlt n (by omega))]

public theorem trailCount8_eq_zero_mem {trl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {n j : Nat} (h : trailCount8 trl mrk n = 0) (hj : j < n) :
    (mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [trailCount8] at h
    by_cases hjn : j = n
    · subst hjn
      by_cases hnz : (mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8
      · simp [hnz] at h
      · exact Decidable.not_not.mp hnz
    · exact ih (by omega) (by omega)

public theorem trailCount8_eq_of_bit8_eq {trl : List (BitVec 32)} {mrk1 mrk2 : List (BitVec 8)}
    {n cv : Nat} (hlt : ∀ j < n, (trl[j]?.getD 0#32).toNat / 2 < cv)
    (heq : ∀ w < cv, (mrk2[w]?.getD 0#8 &&& 8#8) = (mrk1[w]?.getD 0#8 &&& 8#8)) :
    trailCount8 trl mrk2 n = trailCount8 trl mrk1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trailCount8, ih (fun j hj => hlt j (by omega)),
      heq _ (hlt n (Nat.lt_succ_self n))]

public theorem trailCount8_set_bit8_le {trl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {lim : Nat} (hnodup : ∀ i j, i < lim → j < lim →
      (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j)
    (v : Nat) : ∀ n ≤ lim,
    trailCount8 trl (mrk.set v (mrk[v]?.getD 0#8 ||| 8#8)) n ≤ trailCount8 trl mrk n + 1 := by
  intro n
  induction n with
  | zero => intro _; simp [trailCount8]
  | succ n ih =>
    intro hn
    by_cases hve : (trl[n]?.getD 0#32).toNat / 2 = v
    · have hpre : trailCount8 trl (mrk.set v (mrk[v]?.getD 0#8 ||| 8#8)) n =
          trailCount8 trl mrk n := by
        clear ih
        have hind : ∀ m ≤ n,
            trailCount8 trl (mrk.set v (mrk[v]?.getD 0#8 ||| 8#8)) m =
              trailCount8 trl mrk m := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            have hne : (trl[m]?.getD 0#32).toNat / 2 ≠ v := fun he => by
              have := hnodup m n (by omega) (by omega) (he.trans hve.symm); omega
            simp only [trailCount8, ihm (by omega), List.getElem?_set_ne (Ne.symm hne)]
        exact hind n (le_refl n)
      simp only [trailCount8, hpre]; split <;> split <;> omega
    · simp only [trailCount8, List.getElem?_set_ne (Ne.symm hve)]
      have := ih (by omega)
      omega

public theorem trailCount8_step_zero {trl : List (BitVec 32)} {mrk : List (BitVec 8)} {n : Nat}
    (h : (mrk[(trl[n]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8) :
    trailCount8 trl mrk (n + 1) = trailCount8 trl mrk n := by simp [trailCount8, h]

public theorem trailCount8_step_nz {trl : List (BitVec 32)} {mrk : List (BitVec 8)} {n : Nat}
    (h : (mrk[(trl[n]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8) :
    trailCount8 trl mrk (n + 1) = trailCount8 trl mrk n + 1 := by simp [trailCount8, h]

public theorem trailCount8_eq_of_zero_range {trl : List (BitVec 32)} {mrk : List (BitVec 8)}
    {a b : Nat} (hab : a ≤ b)
    (hz : ∀ j, a ≤ j → j < b → (mrk[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8) :
    trailCount8 trl mrk b = trailCount8 trl mrk a := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases hbe : a = b + 1
    · subst hbe; rfl
    · rw [trailCount8_step_zero (hz b (by omega) (by omega)),
        ih (by omega) (fun j h1 h2 => hz j h1 (by omega))]

public theorem mem_arenaClauseLits_iff {ar : List (BitVec 32)} {cref l : Nat}
    (h : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    l ∈ arenaClauseLits ar cref ↔
      ∃ (j : Nat) (_hj : j < arenaClauseSize ar cref),
        (ar[cref + 3 + j]'(by omega)).toNat = l := by
  unfold arenaClauseLits; rw [List.mem_map]; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
    have hj' : j < arenaClauseSize ar cref := by
      rw [List.length_take, List.length_drop] at hj; omega
    refine ⟨j, hj', ?_⟩; rw [List.getElem_take, List.getElem_drop] at hget
    exact congrArg BitVec.toNat hget
  · rintro ⟨j, hj, hget⟩
    refine ⟨ar[cref + 3 + j]'(by omega), ?_, hget⟩
    have hlt : j < ((ar.drop (cref + 3)).take (arenaClauseSize ar cref)).length := by
      rw [List.length_take, List.length_drop]; omega
    simpa [List.getElem_take, List.getElem_drop] using List.getElem_mem hlt

public theorem arena_lits_mem {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {cref pos : Nat}
    (href : cref ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hp : pos < arenaClauseSize ar cref) :
    (ar[cref + 3 + pos]?.getD 0#32).toNat ∈ arenaClauseLits ar cref := by
  have hwf := htr.arena.refs_wf cref href
  have hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length := by omega
  rw [mem_arenaClauseLits_iff hbd]
  exact ⟨pos, hp, by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩

public theorem minMarkInv_init {F_cur : List (List Nat)} {h : FullHdr} {vals mrk : List (BitVec 8)}
    {mclr lvl rsns trl ar : List (BitVec 32)} {mcl : Nat} {mcf : BitVec 64}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmc : ∀ v < h.cur_vars.toNat, mrk[v]?.getD 0#8 = 0#8) (keep : List Nat) :
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep := by
  exact ⟨fun v hv => by rw [hmc v hv]; decide,
    fun _ v hv hnz => by rw [hmc v hv] at hnz; exact absurd rfl hnz,
    fun idx hi h2 => by
      have hv : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
        have := htr.trail_lits_lt idx hi; omega
      rw [hmc _ hv] at h2; exact absurd rfl h2⟩

public theorem minMarkHdr_cfgEq (h : FullHdr) (mrk : List (BitVec 8)) (v : Nat)
    (tag : BitVec 8) : h.CfgEq (minMarkHdr h mrk v tag) := by
  unfold minMarkHdr; dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

public theorem minMarkMrk_length (h : FullHdr) (mrk : List (BitVec 8)) (v : Nat)
    (tag : BitVec 8) : (minMarkMrk h mrk v tag).length = mrk.length := by
  unfold minMarkMrk; dsimp only; split <;> simp

public theorem minMarkMclr_length (h : FullHdr) (mrk : List (BitVec 8))
    (mclr : List (BitVec 32)) (v : Nat) (tag : BitVec 8) :
    (minMarkMclr h mrk mclr v tag).length = mclr.length := by
  unfold minMarkMclr; dsimp only; split
  · rfl
  · split <;> simp

public theorem minMarkHdr_min_clr_len_le {h : FullHdr}
    (hmcl : h.min_clr_len.toNat ≤ h.max_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (mrk : List (BitVec 8)) (v : Nat)
    (tag : BitVec 8) :
    (minMarkHdr h mrk v tag).min_clr_len.toNat ≤ h.max_vars.toNat := by
  unfold minMarkHdr; dsimp only
  split
  · exact hmcl
  · split
    · split
      · rename_i hlt
        change (h.min_clr_len + 1#64).toNat ≤ h.max_vars.toNat
        have := h.max_vars.isLt
        bv_omega
      · exact hmcl
    · exact hmcl

public theorem minMarkStep_mrk_above {h : FullHdr} {mrk : List (BitVec 8)} {v : Nat}
    (hv : v < h.cur_vars.toNat) (tag : BitVec 8) :
    ∀ w, h.cur_vars.toNat ≤ w → (minMarkMrk h mrk v tag)[w]? = mrk[w]? := by
  intro w hw
  unfold minMarkMrk; dsimp only
  split
  · rfl
  · exact List.getElem?_set_ne (by omega)

public theorem minMarkStep_bit8_mono2 {h : FullHdr} {mrk : List (BitVec 8)}
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length) {v : Nat} (hv : v < h.cur_vars.toNat)
    {tag : BitVec 8} (htag : tag = 2#8 ∨ tag = 4#8)
    (hno8 : (mrk[v]?.getD 0#8 &&& 8#8) = 0#8) :
    (∀ w < h.cur_vars.toNat, ((minMarkMrk h mrk v tag)[w]?.getD 0#8 &&& 8#8) =
      (mrk[w]?.getD 0#8 &&& 8#8)) ∧
    (∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      ((minMarkMrk h mrk v tag)[w]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  have hv_mrk : v < mrk.length := by omega
  unfold minMarkMrk; dsimp only; split
  · exact ⟨fun _ _ => rfl, fun _ _ h2 => h2⟩
  · refine ⟨fun w _ => ?_, fun w _ h2 => ?_⟩
    · by_cases hwe : w = v
      · subst w; rw [List.getElem?_set_self hv_mrk, Option.getD_some]
        rcases htag with rfl | rfl
        · exact (bv8_and8_pres_or2 hno8).trans hno8.symm
        · exact (bv8_and8_pres_or4 hno8).trans hno8.symm
      · rw [List.getElem?_set_ne (Ne.symm hwe)]
    · by_cases hwe : w = v
      · subst w; rw [List.getElem?_set_self hv_mrk, Option.getD_some]
        rcases htag with rfl | rfl
        · exact bv8_and2_of_or2 _
        · rwa [bv8_and2_pres_or4]
      · rwa [List.getElem?_set_ne (Ne.symm hwe)]

private theorem min_clr_cov_mark_step {h : FullHdr} {mrk : List (BitVec 8)}
    {mclr : List (BitVec 32)}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (_hmrk_len : h.cur_vars.toNat ≤ mrk.length) (hmclr_len : h.cur_vars.toNat ≤ mclr.length)
    (hdom : ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 0xF1#8) = 0#8)
    (hcov : h.min_clr_full = 0#64 → ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ j < h.min_clr_len.toNat, (mclr[j]?.getD 0#32).toNat = w)
    {v : Nat} (hv : v < h.cur_vars.toNat)
    (hno8 : (mrk[v]?.getD 0#8 &&& 8#8) = 0#8) (tag : BitVec 8) :
    let h' := minMarkHdr h mrk v tag
    let mrk' := minMarkMrk h mrk v tag
    let mclr' := minMarkMclr h mrk mclr v tag
    h'.min_clr_full = 0#64 → ∀ w < h.cur_vars.toNat, (mrk'[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
      ∃ j < h'.min_clr_len.toNat, (mclr'[j]?.getD 0#32).toNat = w := by
  dsimp only [minMarkHdr, minMarkMrk, minMarkMclr]
  have hnot : ¬ (h.cur_vars.toNat ≤ v) := by omega
  by_cases htag : (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8
  · simp [hnot, htag]; exact hcov
  · simp only [hnot, htag, or_self, ↓reduceIte]
    intro hmcf w hw hnz
    by_cases hcur0 : mrk[v]?.getD 0#8 = 0#8
    · by_cases hlt : h.min_clr_len.toNat < h.cur_vars.toNat
      · simp only [hcur0, hlt, ↓reduceIte, and_self] at hmcf hnz ⊢
        have hmcl' : (h.set_min_clr_len (h.min_clr_len + 1#64)).min_clr_len.toNat =
            h.min_clr_len.toNat + 1 := by
          change (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1
          have := h.cur_vars.isLt; bv_omega
        have hmcf' : (h.set_min_clr_len (h.min_clr_len + 1#64)).min_clr_full =
            h.min_clr_full := rfl
        rw [hmcf'] at hmcf; rw [hmcl']
        by_cases hweq : w = v
        · subst w
          refine ⟨h.min_clr_len.toNat, by omega, ?_⟩
          rw [List.getElem?_set_self (by omega), Option.getD_some,
            bv32_ofNat_toNat (by omega)]
        · have hnz' : (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 := by
            simpa [List.getElem?_set_ne (Ne.symm hweq)] using hnz
          obtain ⟨j, hj, hjeq⟩ := hcov hmcf w hw hnz'
          exact ⟨j, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hjeq⟩
      · simp only [hcur0, hlt, ↓reduceIte] at hmcf
        have hmcf' : (h.set_min_clr_full 1#64).min_clr_full = 1#64 := rfl
        rw [hmcf'] at hmcf; cases hmcf
    · simp only [hcur0, ↓reduceIte, false_and] at hmcf hnz ⊢
      by_cases hweq : w = v
      · subst w
        have h6 : (mrk[v]?.getD 0#8 &&& 6#8) ≠ 0#8 := fun h6 =>
          hcur0 (bv8_eq_zero_of_masks _ (hdom v hv) hno8 h6)
        exact hcov hmcf v hv h6
      · have hnz' : (mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 := by
          simpa [List.getElem?_set_ne (Ne.symm hweq)] using hnz
        exact hcov hmcf w hw hnz'

private theorem minMarkInv_lift_sound {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    {mrk mrk' : List (BitVec 8)} {mclr : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {keep : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmono : ∀ w < h.cur_vars.toNat,
      (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hprev : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    {idx : Nat} (hi : idx < h.trail_end.toNat)
    (h2' : (mrk[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) :
    let p := (trl[idx]?.getD 0#32).toNat
    (p ^^^ 1) ∈ keep ∨
      (lvl[p / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      let rsn := rsns[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 ∧
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
            ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk'[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
      else
        rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
        arenaClauseGarb ar rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar rsn.toNat,
          q = p ∨
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
            ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk'[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  rcases hprev.rem_sound idx hi h2' with hin | ⟨hlv, hne, hif⟩
  · exact Or.inl hin
  · refine Or.inr ⟨hlv, hne, ?_⟩
    split at hif <;> split
    · obtain ⟨hot, hl0_f | ⟨j, hj, hjeq, hdep⟩⟩ := hif
      · exact ⟨hot, Or.inl hl0_f⟩
      · exact ⟨hot, Or.inr ⟨j, hj, hjeq,
          hdep.elim Or.inl fun hj2 => Or.inr (hmono _ (by omega) hj2)⟩⟩
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · obtain ⟨href, hng, hall⟩ := hif
      refine ⟨href, hng, fun q hq => ?_⟩
      rcases hall q hq with rfl | hl0_f | ⟨j, hj, hjeq, hdep⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hl0_f)
      · have hlt := htr.trail_lits_lt j (Nat.lt_trans hj hi)
        have hqv : q / 2 < h.cur_vars.toNat := by
          have := xor1_div2 q; rw [← hjeq] at this; omega
        exact Or.inr (Or.inr ⟨j, hj, hjeq, hdep.elim Or.inl fun hj2 => Or.inr (hmono _ hqv hj2)⟩)

public theorem minMarkInv_set_bit8 {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {keep : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    {v : Nat} (hv : v < h.cur_vars.toNat) :
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals (mrk.set v (mrk[v]?.getD 0#8 ||| 8#8)) mclr trl lvl rsns ar keep := by
  let mrk' := mrk.set v (mrk[v]?.getD 0#8 ||| 8#8)
  have hv_mrk : v < mrk.length := by omega
  have hbit2 : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 2#8) = (mrk[w]?.getD 0#8 &&& 2#8) := fun w _ => by
    by_cases hweq : w = v
    · subst w; simp [mrk', List.getElem?_set_self hv_mrk, (bv8_bit_pres _).2.2.2.1]
    · simp [mrk', List.getElem?_set_ne (Ne.symm hweq)]
  refine ⟨fun w hw' => ?_, fun hmcf w hw' hnz => ?_, fun idx hi h2 => ?_⟩
  · by_cases hweq : w = v
    · subst w; simp [List.getElem?_set_self hv_mrk,
        (bv8_or_tag_dom _ (hmin.mrk_dom v hv)).2.2.1]
    · simp [List.getElem?_set_ne (Ne.symm hweq), hmin.mrk_dom w hw']
  · refine hmin.clr_cov hmcf w hw' ?_
    by_cases hweq : w = v
    · subst w; simpa [mrk', List.getElem?_set_self hv_mrk, (bv8_bit_pres _).2.2.1] using hnz
    · simpa [mrk', List.getElem?_set_ne (Ne.symm hweq)] using hnz
  · have hvw : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
      have := htr.trail_lits_lt idx hi; omega
    exact minMarkInv_lift_sound (mrk' := mrk') htr (fun w hw' h2w => by rwa [hbit2 w hw'])
      hmin hi (by rwa [← hbit2 _ hvw])

public theorem minMarkInv_clear_bit8 {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {keep : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    {v : Nat} (hv : v < h.cur_vars.toNat) :
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals (mrk.set v (mrk[v]?.getD 0#8 &&& 0xF7#8)) mclr trl lvl rsns ar keep := by
  let mrk' := mrk.set v (mrk[v]?.getD 0#8 &&& 0xF7#8)
  have hv_mrk : v < mrk.length := by omega
  have hbit2 : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 2#8) = (mrk[w]?.getD 0#8 &&& 2#8) := fun w _ => by
    by_cases hweq : w = v
    · subst w; simp [mrk', List.getElem?_set_self hv_mrk, (bv8_bit_pres _).2.2.2.2.2]
    · simp [mrk', List.getElem?_set_ne (Ne.symm hweq)]
  refine ⟨fun w hw' => ?_, fun hmcf w hw' hnz => ?_, fun idx hi h2 => ?_⟩
  · by_cases hweq : w = v
    · subst w; simp [List.getElem?_set_self hv_mrk,
        (bv8_or_tag_dom _ (hmin.mrk_dom v hv)).2.2.2]
    · simp [List.getElem?_set_ne (Ne.symm hweq), hmin.mrk_dom w hw']
  · refine hmin.clr_cov hmcf w hw' ?_
    by_cases hweq : w = v
    · subst w; simpa [mrk', List.getElem?_set_self hv_mrk, (bv8_bit_pres _).2.2.2.2.1] using hnz
    · simpa [mrk', List.getElem?_set_ne (Ne.symm hweq)] using hnz
  · have hvw : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
      have := htr.trail_lits_lt idx hi; omega
    exact minMarkInv_lift_sound (mrk' := mrk') htr (fun w hw' h2w => by rwa [hbit2 w hw'])
      hmin hi (by rwa [← hbit2 _ hvw])

public theorem minMarkInv_step_poison {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {keep : List Nat}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length) (hmclr_len : h.cur_vars.toNat ≤ mclr.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar keep)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hno8 : (mrk[v]?.getD 0#8 &&& 8#8) = 0#8) :
    let h' := minMarkHdr h mrk v 4#8
    let mrk' := minMarkMrk h mrk v 4#8
    let mclr' := minMarkMclr h mrk mclr v 4#8
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar keep := by
  intro h' mrk' mclr'
  have hbit2 : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 2#8) = (mrk[w]?.getD 0#8 &&& 2#8) := fun w hw => by
    dsimp only [mrk', minMarkMrk]; split
    · rfl
    · by_cases hweq : w = v
      · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some, (bv8_bit_pres _).1]
      · rw [List.getElem?_set_ne (Ne.symm hweq)]
  refine ⟨fun w hw => ?_, min_clr_cov_mark_step hcv32 hmrk_len hmclr_len hmin.mrk_dom
    hmin.clr_cov hv hno8 4#8, fun idx hi h2 => ?_⟩
  · dsimp only [mrk', minMarkMrk]; split
    · exact hmin.mrk_dom w hw
    · by_cases hweq : w = v
      · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact (bv8_or_tag_dom _ (hmin.mrk_dom v hv)).2.1
      · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact hmin.mrk_dom w hw
  · have hvw : (trl[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
      have := htr.trail_lits_lt idx hi; omega
    exact minMarkInv_lift_sound (mrk' := mrk') htr (fun w hw h2w => by rwa [hbit2 w hw])
      hmin hi (by rwa [← hbit2 _ hvw])

public theorem minMarkInv_step_keep {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {keep : List Nat}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length) (hmclr_len : h.cur_vars.toNat ≤ mclr.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar keep)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hkeep : l ∈ keep)
    (hfals : vals[l]?.getD 0#8 = 0xFF#8)
    (hno8 : (mrk[l / 2]?.getD 0#8 &&& 8#8) = 0#8) :
    let h' := minMarkHdr h mrk (l / 2) 2#8
    let mrk' := minMarkMrk h mrk (l / 2) 2#8
    let mclr' := minMarkMclr h mrk mclr (l / 2) 2#8
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar keep := by
  intro h' mrk' mclr'
  let v := l / 2
  have hv : v < h.cur_vars.toNat := by omega
  have hmono : ∀ w < h.cur_vars.toNat,
      (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8 :=
    (minMarkStep_bit8_mono2 hmrk_len hv (Or.inl rfl) hno8).2
  refine ⟨fun w hw => ?_, min_clr_cov_mark_step hcv32 hmrk_len hmclr_len hmin.mrk_dom
    hmin.clr_cov hv hno8 2#8, fun idx hi h2 => ?_⟩
  · dsimp only [mrk', minMarkMrk]; split
    · exact hmin.mrk_dom w hw
    · by_cases hweq : w = v
      · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact (bv8_or_tag_dom _ (hmin.mrk_dom v hv)).1
      · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact hmin.mrk_dom w hw
  · by_cases hveq : (trl[idx]?.getD 0#32).toNat / 2 = v
    · have hpt : vals[(trl[idx]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := htr.trail_vals_true idx hi
      have hne : (trl[idx]?.getD 0#32).toNat ≠ l := fun heq => by
        rw [heq] at hpt; rw [hpt] at hfals; exact absurd hfals (by decide)
      have hp_xor : (trl[idx]?.getD 0#32).toNat ^^^ 1 = l := by
        have hlt_bit : ∀ a b : Nat, a / 2 = b / 2 → a ≠ b → a ^^^ 1 = b := fun a b hd hne' =>
          Nat.eq_of_testBit_eq fun k => by
            cases k with
            | zero =>
              rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl, Bool.xor_true]
              cases hta : a.testBit 0 <;> cases htb : b.testBit 0 <;> try rfl
              all_goals
                exfalso; apply hne'; refine Nat.eq_of_testBit_eq fun m => ?_
                cases m with
                | zero => exact hta.trans htb.symm
                | succ m' => rw [Nat.testBit_succ, Nat.testBit_succ, hd]
            | succ k' =>
              rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.xor_false, hd]
        exact hlt_bit _ _ hveq hne
      exact Or.inl (hp_xor ▸ hkeep)
    · have h2' : (mrk[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
        dsimp only [mrk', minMarkMrk] at h2
        split at h2
        · exact h2
        · rwa [List.getElem?_set_ne (Ne.symm hveq)] at h2
      exact minMarkInv_lift_sound (mrk' := mrk') htr hmono hmin hi h2'

public theorem minMarkInv_mark_rem {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {keep : List Nat}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32)
    (hmrk_len : h.cur_vars.toNat ≤ mrk.length) (hmclr_len : h.cur_vars.toNat ≤ mclr.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar keep)
    {idx0 : Nat} (hi0 : idx0 < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : (mrk[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8)
    (hrsn : let p0 := (trl[idx0]?.getD 0#32).toNat
      let rsn := rsns[p0 / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 ∧
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
            ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
      else
        rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
        arenaClauseGarb ar rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar rsn.toNat,
          q = p0 ∨
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
            ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    let v := (trl[idx0]?.getD 0#32).toNat / 2
    let h' := minMarkHdr h mrk v 2#8
    let mrk' := minMarkMrk h mrk v 2#8
    let mclr' := minMarkMclr h mrk mclr v 2#8
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar keep := by
  intro v h' mrk' mclr'
  have hv : v < h.cur_vars.toNat := by have := htr.trail_lits_lt idx0 hi0; omega
  have hmono : ∀ w < h.cur_vars.toNat,
      (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8 :=
    (minMarkStep_bit8_mono2 hmrk_len hv (Or.inl rfl) hno8).2
  refine ⟨fun w hw => ?_, min_clr_cov_mark_step hcv32 hmrk_len hmclr_len hmin.mrk_dom
    hmin.clr_cov hv hno8 2#8, fun idx hi h2 => ?_⟩
  · dsimp only [mrk', minMarkMrk]; split
    · exact hmin.mrk_dom w hw
    · by_cases hweq : w = v
      · subst w; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact (bv8_or_tag_dom _ (hmin.mrk_dom v hv)).1
      · rw [List.getElem?_set_ne (Ne.symm hweq)]; exact hmin.mrk_dom w hw
  · by_cases hveq : (trl[idx]?.getD 0#32).toNat / 2 = v
    · have hidx : idx = idx0 := htr.trail_vars_nodup idx idx0 hi hi0 hveq; subst hidx
      obtain ⟨hne, hif⟩ := hrsn; refine Or.inr ⟨hlvl, hne, ?_⟩
      split at hif <;> split
      · obtain ⟨hot, hl0_f | ⟨j, hj, hjeq, hdep⟩⟩ := hif
        · exact ⟨hot, Or.inl hl0_f⟩
        · exact ⟨hot, Or.inr ⟨j, hj, hjeq,
          hdep.elim Or.inl fun hj2 => Or.inr (hmono _ (by omega) hj2)⟩⟩
      · rename_i h1 h2; exact absurd h1 h2
      · rename_i h1 h2; exact absurd h2 h1
      · obtain ⟨href, hng, hall⟩ := hif; refine ⟨href, hng, fun q hq => ?_⟩
        rcases hall q hq with rfl | hl0_f | ⟨j, hj, hjeq, hdep⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hl0_f)
        · have hlt := htr.trail_lits_lt j (Nat.lt_trans hj hi0)
          have hqv : q / 2 < h.cur_vars.toNat := by
            have := xor1_div2 q; rw [← hjeq] at this; omega
          exact Or.inr (Or.inr ⟨j, hj, hjeq, hdep.elim Or.inl fun hj2 => Or.inr (hmono _ hqv hj2)⟩)
    · have h2' : (mrk[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
        dsimp only [mrk', minMarkMrk] at h2
        split at h2
        · exact h2
        · rwa [List.getElem?_set_ne (Ne.symm hveq)] at h2
      exact minMarkInv_lift_sound (mrk' := mrk') htr hmono hmin hi h2'

public theorem minMarkInv_drop {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {keep keep' : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    {root_lit : Nat} (hsub : ∀ l ∈ keep, l = root_lit ∨ l ∈ keep')
    (hlvl : (lvl[root_lit / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    {idx0 : Nat} (hi0 : idx0 < h.trail_end.toNat)
    (hroot : (trl[idx0]?.getD 0#32).toNat = root_lit ^^^ 1)
    (hrsn : let p0 := root_lit ^^^ 1
      let rsn := rsns[p0 / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 ∧
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
            ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
      else
        rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
        arenaClauseGarb ar rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar rsn.toNat,
          q = p0 ∨
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx0, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
            ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep' := by
  refine ⟨hmin.mrk_dom, hmin.clr_cov, fun idx hi h2 => ?_⟩
  rcases hmin.rem_sound idx hi h2 with hin | hok
  · rcases hsub _ hin with heq | hin'
    · have hv_eq : (trl[idx]?.getD 0#32).toNat / 2 = (trl[idx0]?.getD 0#32).toNat / 2 := by
        rw [hroot]
        have h1 : ((trl[idx]?.getD 0#32).toNat ^^^ 1) / 2 =
            (trl[idx]?.getD 0#32).toNat / 2 := litVar_litNeg _
        have h2' : (root_lit ^^^ 1) / 2 = root_lit / 2 := litVar_litNeg root_lit
        rw [← h1, heq, h2']
      have hidx : idx = idx0 := htr.trail_vars_nodup idx idx0 hi hi0 hv_eq
      subst hidx; rw [hroot]
      have hrl : (root_lit ^^^ 1) / 2 = root_lit / 2 := litVar_litNeg root_lit
      exact Or.inr ⟨by rw [hrl]; exact hlvl, hrsn⟩
    · exact Or.inl hin'
  · exact Or.inr hok

private theorem min_trail_lit_false_strong {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {keep : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    (α : Nat → Bool) (hα : (cnfOfClauses F_cur).Sat α)
    (hkeep_false : ∀ l ∈ keep, α (litVar l) ≠ !(litSign l)) :
    ∀ i < h.trail_end.toNat, let p := (trl[i]?.getD 0#32).toNat
      (lvl[p / 2]?.getD 0#32).toNat = 0 ∨ (mrk[p / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      α (litVar p) = !(litSign p) := by
  intro i hi p hcond
  rcases hcond with hl0 | hrem
  · exact (sat_cnfClause_singleton α p).mp
      (CNF.entails_clause_def.mp (htr.vals_level0_sound _ (htr.trail_lits_lt i hi)
        (htr.trail_vals_true i hi) hl0) α hα)
  · rcases hmin.rem_sound i hi hrem with hin | ⟨hlvl_lt, hne, hif⟩
    · have hf := hkeep_false _ hin
      have hv : litVar (p ^^^ 1) = litVar p := litVar_litNeg p
      have hs : litSign (p ^^^ 1) = !(litSign p) := litSign_litNeg p
      rw [hv, hs] at hf; cases h1 : α (litVar p) <;> cases h2 : litSign p <;> simp_all
    · have hcontra : ∀ (q j : Nat), j < i → (trl[j]?.getD 0#32).toNat = q ^^^ 1 →
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) →
          α (litVar q) = !(litSign q) → False := fun q j hj hjeq hjcond hqsat => by
        have hjq : (trl[j]?.getD 0#32).toNat / 2 = q / 2 := by rw [hjeq]; exact litVar_litNeg q
        have hjf := min_trail_lit_false_strong htr hmin α hα hkeep_false j
          (Nat.lt_trans hj hi) (by rw [hjq]; exact hjcond)
        have hv : litVar (q ^^^ 1) = litVar q := litVar_litNeg q
        have hs : litSign (q ^^^ 1) = !(litSign q) := litSign_litNeg q
        rw [hjeq, hv, hs] at hjf; cases h1 : α (litVar q) <;> cases h2 : litSign q <;> simp_all
      have hcontra0 : ∀ q < 2 * h.cur_vars.toNat,
          (lvl[q / 2]?.getD 0#32).toNat = 0 → vals[q]?.getD 0#8 = 0xFF#8 →
          α (litVar q) = !(litSign q) → False := fun q hq_lt hl0 hfq hqsat => by
        have hq_neg_lt : q ^^^ 1 < 2 * h.cur_vars.toNat := by have := xor1_div2 q; omega
        have hent := htr.vals_level0_sound _ hq_neg_lt ((htr.vals_neg_iff q hq_lt).mp hfq)
          (by rw [xor1_div2]; exact hl0)
        have hf := (sat_cnfClause_singleton α (q ^^^ 1)).mp (CNF.entails_clause_def.mp hent α hα)
        have hv : litVar (q ^^^ 1) = litVar q := litVar_litNeg q
        have hs : litSign (q ^^^ 1) = !(litSign q) := litSign_litNeg q
        rw [hv, hs] at hf; cases h1 : α (litVar q) <;> cases h2 : litSign q <;> simp_all
      split at hif
      · rename_i hbin
        obtain ⟨hot_lt, ⟨hl0_ot, hf_ot⟩ | ⟨j, hj, hjeq, hjcond⟩⟩ := hif
        · have hri := htr.reason_inv_below i hi hlvl_lt hne
          dsimp only at hri
          rw [ite_eq_left hbin] at hri
          obtain ⟨_, hent, _⟩ := hri
          obtain ⟨q, hq, hqsat⟩ := (clause_sat_cnfClause_iff α _).mp
            (CNF.entails_clause_def.mp hent α hα)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | hq
          · exact hqsat
          · exact False.elim (hcontra0 _ hot_lt hl0_ot hf_ot (hq ▸ hqsat))
        · have hri := htr.reason_inv_below i hi hlvl_lt hne
          dsimp only at hri
          rw [ite_eq_left hbin] at hri
          obtain ⟨_, hent, _⟩ := hri
          obtain ⟨q, hq, hqsat⟩ := (clause_sat_cnfClause_iff α _).mp
            (CNF.entails_clause_def.mp hent α hα)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | hq
          · exact hqsat
          · exact False.elim (hcontra _ j hj hjeq hjcond (hq ▸ hqsat))
      · obtain ⟨href, hng, hall⟩ := hif
        obtain ⟨q, hq, hqsat⟩ := (clause_sat_cnfClause_iff α _).mp
          (CNF.entails_clause_def.mp (htr.arena.entails _ href hng) α hα)
        rcases hall q hq with rfl | ⟨hl0_q, hf_q⟩ | ⟨j, hj, hjeq, hjcond⟩
        · exact hqsat
        · exact False.elim (hcontra0 q (htr.arena.lits_lt _ href hng _ hq) hl0_q hf_q hqsat)
        · exact False.elim (hcontra q j hj hjeq hjcond hqsat)
termination_by i => i

public theorem minMark_entails {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk : List (BitVec 8)} {mclr lvl rsns trl ar : List (BitVec 32)}
    {mcl : Nat} {mcf : BitVec 64} {orig keep : List Nat}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hmin : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl mcf vals mrk mclr trl lvl rsns ar keep)
    (horig : (cnfOfClauses F_cur).EntailsClause (cnfClause orig))
    (hspec : ∀ l ∈ orig, l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (l ∈ keep ∨ (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause keep) := by
  rw [CNF.entails_clause_def] at horig ⊢; intro α hα
  by_cases hsat : (keep.any fun l => α (litVar l) == !(litSign l)) = true
  · obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp hsat
    exact (clause_sat_cnfClause_iff α keep).mpr ⟨l, hl, beq_iff_eq.mp hlt⟩
  · exfalso
    have hkf : ∀ l ∈ keep, α (litVar l) ≠ !(litSign l) := fun l hl heq =>
      hsat (List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr heq⟩)
    obtain ⟨l, hl, hlsat⟩ := (clause_sat_cnfClause_iff α orig).mp (horig α hα)
    obtain ⟨hlt, hfals, hkm⟩ := hspec l hl
    rcases hkm with hin | hmrk
    · exact hkf l hin hlsat
    · have hl_neg_lt : l ^^^ 1 < 2 * h.cur_vars.toNat := by have := xor1_div2 l; omega
      have hval_opp := (htr.vals_neg_iff l hlt).mp hfals
      by_cases hl0 : (lvl[l / 2]?.getD 0#32).toNat = 0
      · have hent := htr.vals_level0_sound _ hl_neg_lt hval_opp (by rw [xor1_div2]; exact hl0)
        have htf := (sat_cnfClause_singleton α (l ^^^ 1)).mp (CNF.entails_clause_def.mp hent α hα)
        have hv : litVar (l ^^^ 1) = litVar l := litVar_litNeg l
        have hs : litSign (l ^^^ 1) = !(litSign l) := litSign_litNeg l
        rw [hv, hs, hlsat] at htf; cases hls : litSign l <;> simp_all
      · obtain ⟨i, hi, hieq⟩ := htr.vals_pos_on_trail (l ^^^ 1) hl_neg_lt hval_opp
          (by rw [xor1_div2]; exact Nat.pos_of_ne_zero hl0)
        have hvar : (trl[i]?.getD 0#32).toNat / 2 = l / 2 := by rw [hieq]; exact litVar_litNeg l
        have htf := min_trail_lit_false_strong htr hmin α hα hkf i hi
          (Or.inr (by rw [hvar]; exact hmrk))
        have hv : litVar (l ^^^ 1) = litVar l := litVar_litNeg l
        have hs : litSign (l ^^^ 1) = !(litSign l) := litSign_litNeg l
        rw [hieq, hv, hs, hlsat] at htf; cases hls : litSign l <;> simp_all

@[expose] public def RsnCov (cv clvl alen : Nat) (vals : List (BitVec 8))
    (trl lvl rsns ar : List (BitVec 32)) (P : Nat → Prop) (idx : Nat) : Prop :=
  let p := (trl[idx]?.getD 0#32).toNat
  (lvl[p / 2]?.getD 0#32).toNat < clvl ∧
  let rsn := rsns[p / 2]?.getD 0xFFFFFFFF#32
  rsn ≠ 0xFFFFFFFF#32 ∧
  if (rsn &&& 0x80000000#32) ≠ 0#32 then
    let ot := (rsn &&& 0x7FFFFFFF#32).toNat
    ot < 2 * cv ∧
    (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
      ∃ j < idx, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
        ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ P (ot / 2)))
  else
    rsn.toNat ∈ arenaClauseRefs ar alen ∧ arenaClauseGarb ar rsn.toNat = false ∧
    ∀ q ∈ arenaClauseLits ar rsn.toNat,
      q = p ∨ ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ j < idx, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ P (q / 2))

public theorem rsnCov_mono {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {P1 P2 : Nat → Prop} (hP : ∀ w < h.cur_vars.toNat, P1 w → P2 w) {idx : Nat}
    (hc : RsnCov h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
      P1 idx) :
    RsnCov h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar P2 idx := by
  dsimp only [RsnCov] at hc ⊢
  rcases hc with ⟨hlv, hne, hif⟩
  refine ⟨hlv, hne, ?_⟩
  split at hif <;> split
  · obtain ⟨hot, h0 | ⟨j, hj, hjeq, hdep⟩⟩ := hif
    · exact ⟨hot, Or.inl h0⟩
    · exact ⟨hot, Or.inr ⟨j, hj, hjeq, hdep.elim Or.inl fun h1 => Or.inr (hP _ (by omega) h1)⟩⟩
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · obtain ⟨href, hng, hall⟩ := hif
    refine ⟨href, hng, fun q hq => ?_⟩
    have hqlt := htr.arena.lits_lt _ href hng _ hq
    rcases hall q hq with rfl | h0 | ⟨j, hj, hjeq, hdep⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨j, hj, hjeq, hdep.elim Or.inl fun h1 => Or.inr (hP _ (by omega) h1)⟩)

public abbrev ShrinkResolved (cv clvl alen : Nat) (vals : List (BitVec 8))
    (trl lvl rsns ar : List (BitVec 32)) (mrk : List (BitVec 8)) (idx : Nat) : Prop :=
  RsnCov cv clvl alen vals trl lvl rsns ar
    (fun w => (mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk[w]?.getD 0#8 &&& 8#8) ≠ 0#8) idx

public theorem remSound_lift_mrk2 {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {mrk1 mrk2 : List (BitVec 8)}
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    {idx : Nat}
    (hc : RsnCov h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
      (fun w => (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8) idx) :
    RsnCov h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
      (fun w => (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8) idx :=
  rsnCov_mono htr hm2 hc

public theorem shrinkResolved_mono {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {mrk1 mrk2 : List (BitVec 8)}
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hm8 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 8#8) ≠ 0#8)
    {idx : Nat}
    (hr : ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
      trl lvl rsns ar mrk1 idx) :
    ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
      trl lvl rsns ar mrk2 idx :=
  rsnCov_mono htr
    (fun w hw h1 => h1.elim (fun h2 => Or.inl (hm2 w hw h2)) (fun h8 => Or.inr (hm8 w hw h8))) hr

public theorem shrinkResolved_to_rem {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) {mrk1 mrk2 : List (BitVec 8)}
    (hm2 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hm8 : ∀ w < h.cur_vars.toNat,
      (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 → (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    {idx : Nat}
    (hr : ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
      trl lvl rsns ar mrk1 idx) :
    RsnCov h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
      (fun w => (mrk2[w]?.getD 0#8 &&& 2#8) ≠ 0#8) idx :=
  rsnCov_mono htr (fun w hw h1 => h1.elim (hm2 w hw) (hm8 w hw)) hr

public theorem shrink_rsn_loop_done {F_cur : List (List Nat)} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns trl ar : List (BitVec 32)} (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk : List (BitVec 8)} {idx : Nat}
    (hi : idx < h.trail_end.toNat)
    (hlvl : (lvl[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hrs : rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hcov :
      let rsn := rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      let is_bin := (rsn &&& 0x80000000#32) ≠ 0#32
      let csz := if is_bin then 1 else arenaClauseSize ar rsn.toNat
      ∀ j < csz,
        let q := if is_bin then (rsn &&& 0x7FFFFFFF#32).toNat
                 else (ar[rsn.toNat + 3 + j]?.getD 0#32).toNat
        q = (trl[idx]?.getD 0#32).toNat ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < idx, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨
            (mrk[q / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)) :
    ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
      trl lvl rsns ar mrk idx := by
  have hr := htr.reason_inv_below idx hi hlvl hrs
  dsimp only [ShrinkResolved, RsnCov] at hr hcov ⊢
  refine ⟨hlvl, hrs, ?_⟩
  by_cases hbin : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin, ↓reduceIte] at hr hcov ⊢
    refine ⟨hr.1, ?_⟩
    rcases hcov 0 (by omega) with heq | h0 | hex
    · exfalso
      rcases hr.2.2 with ⟨_, hfv⟩ | ⟨m, hm, hmeq, _⟩
      · have htp := htr.trail_vals_true idx hi
        rw [heq] at hfv; rw [htp] at hfv; exact absurd hfv (by decide)
      · have hln := litVar_litNeg (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat
        unfold litVar litNeg at hln
        have hmi := htr.trail_vars_nodup m idx (by omega) hi (by rw [hmeq, hln, heq]); omega
    · exact Or.inl h0
    · exact Or.inr hex
  · simp only [eq_false hbin, ↓reduceIte] at hr hcov ⊢
    refine ⟨hr.1, hr.2.1, fun q hq => ?_⟩
    have hwf := htr.arena.refs_wf _ hr.1
    have hbd : (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat + 3 +
        arenaClauseSize ar (rsns[(trl[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat ≤ ar.length := by omega
    obtain ⟨j, hj, hjeq⟩ := (mem_arenaClauseLits_iff hbd).mp hq
    have hqj := hcov j hj
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some, hjeq] at hqj

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
