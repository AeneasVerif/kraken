/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic

/-!
# Pure Sort, Bucket/Scatter, and Merge Helpers for `kissat_sort_deduced_clause`

Architecture-free slice, permutation, insertion-sort, counting-sort, and merge-sort lemmas over
`List (BitVec 32)` used by `Proofs.Minimize.kissat_sort_deduced_clause`.
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-! ## 1. Level Key & Pure Slice / Permutation Helpers -/

/-- Level key of the literal stored at index `i` of `xs`. -/
@[expose] public noncomputable def sortLvlAt (lvl xs : List (BitVec 32)) (i : Nat) : Nat :=
  (lvl[(xs[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat

public theorem sortLvlAt_of_eq {lvl xs ys : List (BitVec 32)} {i j : Nat}
    (h : xs[i]? = ys[j]?) : sortLvlAt lvl xs i = sortLvlAt lvl ys j := by
  unfold sortLvlAt; rw [h]

/-- Half-open slice `xs[lo ..< hi)`. -/
@[expose] public noncomputable def m7Slice {α : Type _} (xs : List α) (lo hi : Nat) : List α :=
  (xs.take hi).drop lo

public theorem m7Slice_length {α : Type _} (xs : List α) (lo hi : Nat) :
    (m7Slice xs lo hi).length = min hi xs.length - lo := by
  simp [m7Slice, List.length_drop, List.length_take]

public theorem m7Slice_nil {α : Type _} (xs : List α) {lo hi : Nat} (h : hi ≤ lo) :
    m7Slice xs lo hi = [] := by
  rw [List.eq_nil_iff_length_eq_zero, m7Slice_length]; omega

public theorem m7Slice_getElem {α : Type _} (xs : List α) {lo hi k : Nat}
    (hk : k < (m7Slice xs lo hi).length) :
    (m7Slice xs lo hi)[k]'hk = xs[lo + k]'(by rw [m7Slice_length] at hk; omega) := by
  unfold m7Slice at hk ⊢; rw [List.getElem_drop, List.getElem_take]

public theorem m7Slice_append_succ {α : Type _} (xs : List α) {lo hi : Nat}
    (h1 : lo ≤ hi) (h2 : hi < xs.length) :
    m7Slice xs lo (hi + 1) = m7Slice xs lo hi ++ [xs[hi]'h2] := by
  apply List.ext_getElem
  · simp [m7Slice_length]; omega
  · intro k hk1 hk2
    rw [m7Slice_getElem]
    by_cases hkl : k < (m7Slice xs lo hi).length
    · rw [List.getElem_append_left hkl, m7Slice_getElem]
    · have hl1 : (m7Slice xs lo hi).length = hi - lo := by rw [m7Slice_length]; omega
      have hk_eq : k = hi - lo := by rw [m7Slice_length] at hk1; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
      have hidx : k - (m7Slice xs lo hi).length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      congr 1; omega

public theorem m7Slice_append_slice {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ xs.length) :
    m7Slice xs a b ++ m7Slice xs b c = m7Slice xs a c := by
  apply List.ext_getElem
  · simp only [List.length_append, m7Slice_length]; omega
  · intro k hk1 hk2
    rw [m7Slice_getElem]
    by_cases hkb : k < (m7Slice xs a b).length
    · rw [List.getElem_append_left hkb, m7Slice_getElem]
    · have hL : (m7Slice xs a b).length = b - a := by rw [m7Slice_length]; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hkb), m7Slice_getElem]
      congr 1; omega

public theorem m7Slice_set_outside {α : Type _} (xs : List α) {lo hi dst : Nat} (v : α)
    (hout : dst < lo ∨ hi ≤ dst) :
    m7Slice (xs.set dst v) lo hi = m7Slice xs lo hi := by
  apply List.ext_getElem
  · simp [m7Slice_length]
  · intro k hk1 hk2
    rw [m7Slice_getElem, m7Slice_getElem, List.getElem_set_ne (by
      rw [m7Slice_length] at hk1; rcases hout with h | h <;> omega)]

public theorem m7Slice_set_end {α : Type _} (xs : List α) {lo dst : Nat} (v : α)
    (h1 : lo ≤ dst) (h2 : dst < xs.length) :
    m7Slice (xs.set dst v) lo (dst + 1) = m7Slice xs lo dst ++ [v] := by
  rw [m7Slice_append_succ _ h1 (by simp; omega), List.getElem_set_self,
    m7Slice_set_outside _ _ (Or.inr (Nat.le_refl _))]

public theorem m7Slice_congr_rng {α : Type _} {xs ys : List α} {lo hi : Nat}
    (hx : hi ≤ xs.length) (hy : hi ≤ ys.length)
    (heq : ∀ q, lo ≤ q → q < hi → xs[q]? = ys[q]?) :
    m7Slice xs lo hi = m7Slice ys lo hi := by
  apply List.ext_getElem
  · simp [m7Slice_length]; omega
  · intro k hk1 hk2
    rw [m7Slice_getElem, m7Slice_getElem]
    rw [m7Slice_length] at hk1
    have hq := heq (lo + k) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
    exact Option.some.inj hq

public theorem m7Slice_perm_to_take {α : Type _} {xs ys : List α} {n : Nat}
    (h0 : xs[0]? = ys[0]?) (hperm : (m7Slice xs 1 n).Perm (m7Slice ys 1 n))
    (hpos : 0 < n) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    (xs.take n).Perm (ys.take n) := by
  have htx : xs.take n = xs[0]'(by omega) :: m7Slice xs 1 n := by
    apply List.ext_getElem
    · simp [m7Slice_length]; omega
    · intro k hk1 hk2
      rcases k with _ | k'
      · simp
      · simp [m7Slice_getElem, Nat.add_comm]
  have hty : ys.take n = ys[0]'(by omega) :: m7Slice ys 1 n := by
    apply List.ext_getElem
    · simp [m7Slice_length]; omega
    · intro k hk1 hk2
      rcases k with _ | k'
      · simp
      · simp [m7Slice_getElem, Nat.add_comm]
  have heq0 : xs[0]'(by omega) = ys[0]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  rw [htx, hty, heq0]
  exact List.Perm.cons _ hperm

public theorem m7Slice_perm_bij {xs ys : List (BitVec 32)} {n : Nat}
    (hperm : (m7Slice xs 1 n).Perm (m7Slice ys 1 n)) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    (∀ j, 1 ≤ j → j < n → ∃ i, 1 ≤ i ∧ i < n ∧ xs[j]? = ys[i]?) ∧
    (∀ i, 1 ≤ i → i < n → ∃ j, 1 ≤ j ∧ j < n ∧ ys[i]? = xs[j]?) := by
  constructor
  · intro j hj1 hj2
    have hmem : xs[j]'(by omega) ∈ m7Slice xs 1 n := by
      rw [List.mem_iff_getElem]
      exact ⟨j - 1, by rw [m7Slice_length]; omega, by rw [m7Slice_getElem]; congr 1; omega⟩
    rw [hperm.mem_iff, List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, hkeq⟩ := hmem
    rw [m7Slice_getElem] at hkeq
    rw [m7Slice_length] at hk
    refine ⟨1 + k, by omega, by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hkeq]
  · intro i hi1 hi2
    have hmem : ys[i]'(by omega) ∈ m7Slice ys 1 n := by
      rw [List.mem_iff_getElem]
      exact ⟨i - 1, by rw [m7Slice_length]; omega, by rw [m7Slice_getElem]; congr 1; omega⟩
    rw [← hperm.mem_iff, List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, hkeq⟩ := hmem
    rw [m7Slice_getElem] at hkeq
    rw [m7Slice_length] at hk
    refine ⟨1 + k, by omega, by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hkeq]

public theorem m7_slice_perm_sub {xs ys : List (BitVec 32)} {lo hi n : Nat}
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hn : hi ≤ n) (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (hsub : (m7Slice xs lo hi).Perm (m7Slice ys lo hi))
    (hout : ∀ k, (k < lo ∨ hi ≤ k) → xs[k]? = ys[k]?) :
    (m7Slice xs 1 n).Perm (m7Slice ys 1 n) := by
  have h1 := m7Slice_append_slice xs (by omega) hhi (by omega)
  have h2 := m7Slice_append_slice xs (by omega : 1 ≤ hi) hn hx
  have hy1 := m7Slice_append_slice ys (by omega) hhi (by omega)
  have hy2 := m7Slice_append_slice ys (by omega : 1 ≤ hi) hn hy
  have heqL : m7Slice xs 1 lo = m7Slice ys 1 lo := by
    apply List.ext_getElem
    · simp [m7Slice_length]; omega
    · intro k hk1 hk2
      rw [m7Slice_getElem, m7Slice_getElem]
      have ho := hout (1 + k) (Or.inl (by rw [m7Slice_length] at hk1; omega))
      rw [List.getElem?_eq_getElem (by rw [m7Slice_length] at hk1; omega),
        List.getElem?_eq_getElem (by rw [m7Slice_length] at hk2; omega)] at ho
      exact Option.some.inj ho
  have heqR : m7Slice xs hi n = m7Slice ys hi n := by
    apply List.ext_getElem
    · simp [m7Slice_length]; omega
    · intro k hk1 hk2
      rw [m7Slice_getElem, m7Slice_getElem]
      have ho := hout (hi + k) (Or.inr (by omega))
      rw [List.getElem?_eq_getElem (by rw [m7Slice_length] at hk1; omega),
        List.getElem?_eq_getElem (by rw [m7Slice_length] at hk2; omega)] at ho
      exact Option.some.inj ho
  rw [← h2, ← h1, ← hy2, ← hy1, heqL, heqR]
  exact ((List.Perm.refl _).append hsub).append (List.Perm.refl _)

public theorem m7_subslice_set_swap_perm {zs : List (BitVec 32)} {lo hi a b : Nat}
    (hlo : lo ≤ a) (hab : a < b) (hb : b < hi) (hhi : hi ≤ zs.length) :
    (m7Slice ((zs.set a (zs[b]'(by omega))).set b (zs[a]'(by omega))) lo hi).Perm
      (m7Slice zs lo hi) := by
  have heqz : m7Slice ((zs.set a zs[b]).set b zs[a]) lo hi =
      ((m7Slice zs lo hi).set (a - lo) ((m7Slice zs lo hi)[b - lo]'(by
          rw [m7Slice_length]; omega))).set
        (b - lo) ((m7Slice zs lo hi)[a - lo]'(by rw [m7Slice_length]; omega)) := by
    apply List.ext_getElem
    · simp [m7Slice_length]
    · intro k hk1 hk2
      rw [m7Slice_getElem]
      have ha_eq : (m7Slice zs lo hi)[a - lo]'(by rw [m7Slice_length]; omega) =
          zs[a]'(by omega) := by rw [m7Slice_getElem]; congr 1; omega
      have hb_eq : (m7Slice zs lo hi)[b - lo]'(by rw [m7Slice_length]; omega) =
          zs[b]'(by omega) := by rw [m7Slice_getElem]; congr 1; omega
      by_cases hk_b : b = lo + k
      · simp only [List.getElem_set, hk_b, Nat.add_sub_cancel_left, ↓reduceIte, ha_eq]
      · have hk_nb2 : ¬ b - lo = k := by omega
        by_cases hk_a : a = lo + k
        · simp only [List.getElem_set, hk_b, hk_nb2, hk_a, Nat.add_sub_cancel_left,
            ↓reduceIte, hb_eq]
        · have hk_na2 : ¬ a - lo = k := by omega
          simp only [List.getElem_set, hk_b, hk_nb2, hk_a, hk_na2, ↓reduceIte, m7Slice_getElem]
  rw [heqz]
  exact list_swap_perm (m7Slice zs lo hi) (by omega) (by rw [m7Slice_length]; omega)

public theorem m7_shift_slice_perm {xs : List (BitVec 32)} {lo hi j j' : Nat} (x : BitVec 32)
    (hlo : lo ≤ j') (hj' : j' < j) (hj : j < hi) (hhi : hi ≤ xs.length) :
    (m7Slice ((xs.set j (xs[j']'(by omega))).set j' x) lo hi).Perm
      (m7Slice (xs.set j x) lo hi) := by
  let ys := xs.set j x
  have hyl : ys.length = xs.length := by simp [ys]
  have heq : (xs.set j (xs[j']'(by omega))).set j' x =
      (ys.set j' (ys[j]'(by rw [hyl]; omega))).set j (ys[j']'(by rw [hyl]; omega)) := by
    apply List.ext_getElem
    · simp [ys]
    · intro k hk1 hk2
      by_cases h1 : j' = k
      · have h2 : ¬ j = k := by omega
        simp only [ys, List.getElem_set, h1, h2, ↓reduceIte]
      · by_cases h2 : j = k
        · have hnk : ¬ k = j' := Ne.symm h1
          simp only [ys, List.getElem_set, h1, h2, hnk, ↓reduceIte]
        · simp only [ys, List.getElem_set, h1, h2, ↓reduceIte]
  rw [heq]
  exact m7_subslice_set_swap_perm hlo hj' hj (by rw [hyl]; exact hhi)

/-- Assemble `SortDeducedPost` from slice permutation, head/tail preservation, and sortedness. -/
public theorem sortDeducedPost_of_slice {h : FullHdr} {tmp lvl wsort tmp' wsort' : List (BitVec 32)}
    (hpre : SortDeducedPre h tmp lvl wsort)
    (hpos : 0 < h.tmp_len.toNat)
    (htl : tmp'.length = tmp.length) (hwl : wsort'.length = wsort.length)
    (h0 : tmp'[0]? = tmp[0]?)
    (htail : ∀ q, h.tmp_len.toNat ≤ q → tmp'[q]? = tmp[q]?)
    (hperm : (m7Slice tmp' 1 h.tmp_len.toNat).Perm (m7Slice tmp 1 h.tmp_len.toNat))
    (hsort : ∀ i j, 1 ≤ i → i ≤ j → j < h.tmp_len.toNat →
      sortLvlAt lvl tmp' i ≤ sortLvlAt lvl tmp' j) :
    SortDeducedPost h tmp lvl wsort tmp' wsort' := by
  have ht1 : h.tmp_len.toNat ≤ tmp.length := Nat.le_trans hpre.tlen_le hpre.tmp_len
  have ht2 : h.tmp_len.toNat ≤ tmp'.length := htl ▸ ht1
  have hbij := m7Slice_perm_bij hperm ht2 ht1
  exact ⟨htl, hwl, m7Slice_perm_to_take h0 hperm hpos ht2 ht1, fun _ => h0, htail,
    hbij.1, hbij.2, hsort⟩

/-! ## 2. Insertion-Sort Helpers -/

public theorem m7_ins_shift_inv {lvl xs : List (BitVec 32)} {lo i j : Nat} {x : BitVec 32}
    (hlo : lo < j) (hj_le : j ≤ i) (hi_len : i < xs.length)
    (hsort_hole : ∀ a b, lo ≤ a → a ≤ b → b ≤ i → a ≠ j → b ≠ j →
      sortLvlAt lvl xs a ≤ sortLvlAt lvl xs b)
    (hshift_hi : ∀ k, j < k → k ≤ i →
      (lvl[x.toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl xs k)
    (hlt_prev : (lvl[x.toNat / 2]?.getD 0#32).toNat < sortLvlAt lvl xs (j - 1)) :
    let xs' := xs.set j (xs[j - 1]?.getD 0#32)
    (∀ a b, lo ≤ a → a ≤ b → b ≤ i → a ≠ j - 1 → b ≠ j - 1 →
      sortLvlAt lvl xs' a ≤ sortLvlAt lvl xs' b) ∧
    (∀ k, j - 1 < k → k ≤ i →
      (lvl[x.toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl xs' k) := by
  intro xs'
  have hget (p : Nat) : sortLvlAt lvl xs' p =
      if p = j then sortLvlAt lvl xs (j - 1) else sortLvlAt lvl xs p := by
    dsimp [xs', sortLvlAt]
    by_cases hp : p = j
    · subst hp; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm hp)]; simp [hp]
  constructor
  · intro a b ha hab hb haj hbj
    rw [hget a, hget b]
    by_cases ha_j : a = j
    · simp only [ha_j, ↓reduceIte]
      by_cases hb_j : b = j
      · simp only [hb_j, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hb_j, ↓reduceIte]
        exact hsort_hole (j - 1) b (by omega) (by omega) hb (by omega) hb_j
    · simp only [ha_j, ↓reduceIte]
      by_cases hb_j : b = j
      · simp only [hb_j, ↓reduceIte]
        exact hsort_hole a (j - 1) ha (by omega) (by omega) ha_j (by omega)
      · simp only [hb_j, ↓reduceIte]
        exact hsort_hole a b ha hab hb ha_j hb_j
  · intro k hk1 hk2
    rw [hget k]
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]; omega
    · simp only [hkj, ↓reduceIte]; exact hshift_hi k (by omega) hk2

public theorem m7_ins_place_sorted {lvl xs : List (BitVec 32)} {lo i j : Nat} {x : BitVec 32}
    (hlo : lo ≤ j) (hj_le : j ≤ i) (hi_len : i < xs.length)
    (hsort_hole : ∀ a b, lo ≤ a → a ≤ b → b ≤ i → a ≠ j → b ≠ j →
      sortLvlAt lvl xs a ≤ sortLvlAt lvl xs b)
    (hge_prev : lo < j → sortLvlAt lvl xs (j - 1) ≤ (lvl[x.toNat / 2]?.getD 0#32).toNat)
    (hshift_hi : ∀ k, j < k → k ≤ i →
      (lvl[x.toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl xs k) :
    let xs' := xs.set j x
    ∀ a b, lo ≤ a → a ≤ b → b ≤ i → sortLvlAt lvl xs' a ≤ sortLvlAt lvl xs' b := by
  intro xs' a b ha hab hb
  have hget (p : Nat) : sortLvlAt lvl xs' p =
      if p = j then (lvl[x.toNat / 2]?.getD 0#32).toNat else sortLvlAt lvl xs p := by
    dsimp [xs', sortLvlAt]
    by_cases hp : p = j
    · subst hp; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm hp)]; simp [hp]
  rw [hget a, hget b]
  by_cases ha_j : a = j
  · simp only [ha_j, ↓reduceIte]
    by_cases hb_j : b = j
    · simp only [hb_j, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hb_j, ↓reduceIte]; exact hshift_hi b (by omega) hb
  · simp only [ha_j, ↓reduceIte]
    by_cases hb_j : b = j
    · simp only [hb_j, ↓reduceIte]
      have hj_gt : lo < j := by omega
      exact Nat.le_trans
        (hsort_hole a (j - 1) ha (by omega) (by omega) ha_j (by omega))
        (hge_prev hj_gt)
    · simp only [hb_j, ↓reduceIte]; exact hsort_hole a b ha hab hb ha_j hb_j

/-! ## 3. Counting-Sort Bucket / Prefix / Scatter Helpers -/

@[expose] public noncomputable def m7Bkt (lvl : List (BitVec 32)) (minL : Nat)
    (x : BitVec 32) : Nat :=
  (lvl[x.toNat / 2]?.getD 0#32).toNat - minL

@[expose] public noncomputable def m7BktCnt (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32))
    (b : Nat) : Nat :=
  xs.countP (fun x => m7Bkt lvl minL x == b)

public theorem m7BktCnt_nil (lvl : List (BitVec 32)) (minL b : Nat) :
    m7BktCnt lvl minL [] b = 0 := by
  unfold m7BktCnt; rfl

public theorem m7BktCnt_append (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32)) (x : BitVec 32) (b : Nat) :
    m7BktCnt lvl minL (xs ++ [x]) b =
      m7BktCnt lvl minL xs b + (if b = m7Bkt lvl minL x then 1 else 0) := by
  simp only [m7BktCnt, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
  by_cases h : b = m7Bkt lvl minL x
  · subst h; simp
  · simp [h, Ne.symm h]

public theorem m7BktCnt_sum_range (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32)) (m : Nat) (hm : ∀ x ∈ xs, m7Bkt lvl minL x < m) :
    (List.range m).foldl (fun acc b => acc + m7BktCnt lvl minL xs b) 0 = xs.length := by
  induction xs with
  | nil =>
    have h0 : ∀ n init, (List.range n).foldl (fun acc (_ : Nat) => acc + 0) init = init := by
      intro n
      induction n with
      | zero => intro init; rfl
      | succ k ihk => intro init; rw [List.range_succ, List.foldl_append]; exact ihk init
    simpa [m7BktCnt] using h0 m 0
  | cons a t ih =>
    have ha : m7Bkt lvl minL a < m := hm a (by simp)
    have ht : ∀ x ∈ t, m7Bkt lvl minL x < m := fun x hx => hm x (by simp [hx])
    have ih_t := ih ht
    have hstep : ∀ n init,
        (List.range n).foldl (fun acc b =>
          acc + (m7BktCnt lvl minL t b + if m7Bkt lvl minL a == b then 1 else 0)) init =
        (List.range n).foldl (fun acc b => acc + m7BktCnt lvl minL t b) init +
          (if m7Bkt lvl minL a < n then 1 else 0) := by
      intro n
      induction n with
      | zero => intro init; simp
      | succ k ihk =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [ihk init]
        by_cases h1 : m7Bkt lvl minL a = k
        · subst h1; simp [Nat.add_assoc]
        · by_cases h2 : m7Bkt lvl minL a < k
          · simp [h1, h2, Nat.lt_succ_of_lt h2]; omega
          · simp [h1, h2, show ¬ m7Bkt lvl minL a < k + 1 by omega]
    have hcons : ∀ b, m7BktCnt lvl minL (a :: t) b =
        m7BktCnt lvl minL t b + (if m7Bkt lvl minL a == b then 1 else 0) := by
      intro b; simp [m7BktCnt, List.countP_cons]
    simp only [hcons]
    rw [hstep m 0, ih_t, ite_eq_left_iff.mpr (fun h => absurd ha h), List.length_cons]

public theorem m7BktCnt_append_list (lvl : List (BitVec 32)) (minL : Nat)
    (xs ys : List (BitVec 32)) (b : Nat) :
    m7BktCnt lvl minL (xs ++ ys) b = m7BktCnt lvl minL xs b + m7BktCnt lvl minL ys b := by
  simp [m7BktCnt, List.countP_append]

public theorem m7BktCnt_le (lvl : List (BitVec 32)) (minL : Nat) (xs : List (BitVec 32))
    (b : Nat) : m7BktCnt lvl minL xs b ≤ xs.length := by
  unfold m7BktCnt; exact List.countP_le_length

@[expose] public noncomputable def m7PrefixStart (tot : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc b => acc + tot b) 1

public theorem m7PrefixStart_zero (tot : Nat → Nat) : m7PrefixStart tot 0 = 1 := by
  simp [m7PrefixStart]

public theorem m7PrefixStart_succ (tot : Nat → Nat) (b : Nat) :
    m7PrefixStart tot (b + 1) = m7PrefixStart tot b + tot b := by
  simp only [m7PrefixStart, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem m7PrefixStart_ge1 (tot : Nat → Nat) (b : Nat) : 1 ≤ m7PrefixStart tot b := by
  induction b with
  | zero => simp [m7PrefixStart_zero]
  | succ k ih => rw [m7PrefixStart_succ]; omega

public theorem m7PrefixStart_mono {tot : Nat → Nat} {a b : Nat} (h : a ≤ b) :
    m7PrefixStart tot a ≤ m7PrefixStart tot b := by
  induction b with
  | zero => simp [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (Nat.lt_succ_iff.mp hlt)) (by rw [m7PrefixStart_succ]; omega)

public theorem m7PrefixStart_eq_sum {tot : Nat → Nat} {n : Nat} :
    m7PrefixStart tot n = 1 + (List.range n).foldl (fun acc b => acc + tot b) 0 := by
  have hf : ∀ k init,
      (List.range k).foldl (fun acc b => acc + tot b) init =
        init + (List.range k).foldl (fun acc b => acc + tot b) 0 := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k' ihk =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ihk init, ihk 0]; omega
  induction n with
  | zero => simp [m7PrefixStart_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      m7PrefixStart_succ, ih]; omega

@[expose] public noncomputable def m7FlatBkts (tmp : List (BitVec 32)) (spos epos : Nat → Nat)
    (span : Nat) :
    List (BitVec 32) :=
  (List.range span).flatMap (fun b => m7Slice tmp (spos b) (epos b))

public theorem m7FlatBkts_zero (tmp : List (BitVec 32)) (spos epos : Nat → Nat) :
    m7FlatBkts tmp spos epos 0 = [] := by
  simp [m7FlatBkts]

public theorem m7FlatBkts_succ (tmp : List (BitVec 32)) (spos epos : Nat → Nat) (b : Nat) :
    m7FlatBkts tmp spos epos (b + 1) =
      m7FlatBkts tmp spos epos b ++ m7Slice tmp (spos b) (epos b) := by
  simp only [m7FlatBkts, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

public theorem m7FlatBkts_nil (tmp : List (BitVec 32)) (spos epos : Nat → Nat) (span : Nat)
    (he : ∀ b < span, epos b ≤ spos b) :
    m7FlatBkts tmp spos epos span = [] := by
  induction span with
  | zero => rfl
  | succ k ih =>
    rw [m7FlatBkts_succ, ih (fun b hb => he b (by omega)), m7Slice_nil _ (he k (by omega)),
      List.append_nil]

public theorem m7FlatBkts_eq_slice (tmp : List (BitVec 32)) (spos : Nat → Nat) (span : Nat)
    (h0 : spos 0 = 1) (hmono : ∀ b < span, spos b ≤ spos (b + 1))
    (hle : spos span ≤ tmp.length) :
    m7FlatBkts tmp spos (fun b => spos (b + 1)) span = m7Slice tmp 1 (spos span) := by
  induction span with
  | zero => simp [m7FlatBkts_zero, h0, m7Slice_nil _ (Nat.le_refl 1)]
  | succ k ih =>
    have hsk_le : spos k ≤ spos (k + 1) := hmono k (Nat.lt_succ_self k)
    have hsk_len : spos k ≤ tmp.length := Nat.le_trans hsk_le hle
    have h1_le_k : 1 ≤ spos k := by
      have hsub : ∀ j ≤ k, 1 ≤ spos j := by
        intro j
        induction j with
        | zero => intro _; rw [h0]; exact Nat.le_refl _
        | succ j' ihj => intro hj; exact Nat.le_trans (ihj (by omega)) (hmono j' (by omega))
      exact hsub k (Nat.le_refl k)
    rw [m7FlatBkts_succ, ih (fun b hb => hmono b (by omega)) hsk_len]
    exact m7Slice_append_slice tmp h1_le_k hsk_le hle

public theorem m7FlatBkts_scatter (tmp : List (BitVec 32)) (spos epos : Nat → Nat)
    (span b0 : Nat) (x : BitVec 32) (hb0 : b0 < span) (_h0 : spos 0 = 1)
    (hmono : ∀ b < span, spos b ≤ spos (b + 1))
    (he_lo : ∀ b < span, spos b ≤ epos b) (he_hi : ∀ b < span, epos b ≤ spos (b + 1))
    (_hstep : epos b0 < spos (b0 + 1)) (hlen : spos span ≤ tmp.length) :
    let dst := epos b0
    let epos' := fun b => if b = b0 then epos b0 + 1 else epos b
    (m7FlatBkts (tmp.set dst x) spos epos' span).Perm
      (m7FlatBkts tmp spos epos span ++ [x]) := by
  intro dst epos'
  have hs_mono : ∀ {a b}, a ≤ b → b ≤ span → spos a ≤ spos b := by
    intro a b hab hb
    induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) (by omega)) (hmono k (by omega))
  have hlt_b0 : ∀ m ≤ b0, m7FlatBkts (tmp.set dst x) spos epos' m =
      m7FlatBkts tmp spos epos m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      have hk : k < b0 := by omega
      have hne : epos' k = epos k := by simp only [epos', Nat.ne_of_lt hk, ↓reduceIte]
      have hdst_ge : spos (k + 1) ≤ dst :=
        Nat.le_trans (hs_mono (by omega) (by omega)) (he_lo b0 hb0)
      have he_le : epos k ≤ dst := Nat.le_trans (he_hi k (by omega)) hdst_ge
      rw [m7FlatBkts_succ, m7FlatBkts_succ, ih (by omega), hne,
        m7Slice_set_outside _ _ (Or.inr he_le)]
  have hgo : ∀ m, b0 < m → m ≤ span →
      (m7FlatBkts (tmp.set dst x) spos epos' m).Perm (m7FlatBkts tmp spos epos m ++ [x]) := by
    intro m hbm hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hkb : k = b0
      · have heq_pre := hlt_b0 k (by omega)
        have he_end : epos' k = dst + 1 := by simp only [epos', hkb, ↓reduceIte]; rfl
        have hdst_lt : dst < tmp.length := by
          have := hs_mono (by omega : b0 + 1 ≤ span) (Nat.le_refl span)
          omega
        rw [m7FlatBkts_succ, m7FlatBkts_succ, heq_pre, he_end, hkb,
          m7Slice_set_end tmp x (he_lo b0 hb0) hdst_lt, List.append_assoc]
      · have hk_gt : b0 < k := by omega
        have ihk := ih hk_gt (by omega)
        have hne : epos' k = epos k := by simp only [epos', hkb, ↓reduceIte]
        have hdst_lt : dst < spos k := by
          have := hs_mono (by omega : b0 + 1 ≤ k) (by omega)
          omega
        rw [m7FlatBkts_succ, m7FlatBkts_succ, hne, m7Slice_set_outside _ _ (Or.inl hdst_lt)]
        exact (ihk.append_right _).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm)
  exact hgo span hb0 (Nat.le_refl span)

public theorem m7_find_bkt {tot : Nat → Nat} {span p : Nat} (hp0 : 1 ≤ p)
    (hp1 : p < m7PrefixStart tot span) :
    ∃ b < span, m7PrefixStart tot b ≤ p ∧ p < m7PrefixStart tot (b + 1) := by
  induction span with
  | zero => simp [m7PrefixStart_zero] at hp1; omega
  | succ k ih =>
    by_cases hpk : p < m7PrefixStart tot k
    · obtain ⟨b, hb1, hb2, hb3⟩ := ih hpk
      exact ⟨b, Nat.lt_succ_of_lt hb1, hb2, hb3⟩
    · exact ⟨k, Nat.lt_succ_self k, Nat.le_of_not_lt hpk, hp1⟩

public theorem m7_bucket_lvl_le {lvl : List (BitVec 32)} {minL span n : Nat}
    {tot : Nat → Nat} {tmp : List (BitVec 32)}
    (hs1 : m7PrefixStart tot span = n)
    (hm_min : ∀ k, 1 ≤ k → k < n → minL ≤ (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hm_bkt : ∀ b < span, ∀ p, m7PrefixStart tot b ≤ p → p < m7PrefixStart tot (b + 1) →
      m7Bkt lvl minL (tmp[p]?.getD 0#32) = b) :
    ∀ i j, 1 ≤ i → i ≤ j → j < n →
      sortLvlAt lvl tmp i ≤ sortLvlAt lvl tmp j := by
  intro i j hi1 hij hj
  obtain ⟨bi, hbi_lt, hbi_lo, hbi_hi⟩ :=
    m7_find_bkt (tot := tot) (span := span) hi1 (hs1 ▸ by omega)
  obtain ⟨bj, hbj_lt, hbj_lo, hbj_hi⟩ :=
    m7_find_bkt (tot := tot) (span := span) (by omega : 1 ≤ j) (hs1 ▸ by omega)
  have hbi_le_bj : bi ≤ bj := Nat.le_of_not_lt fun hgt => by
    have h2 : m7PrefixStart tot (bj + 1) ≤ m7PrefixStart tot bi := m7PrefixStart_mono hgt
    omega
  have hi_b := hm_bkt bi hbi_lt i hbi_lo hbi_hi
  have hj_b := hm_bkt bj hbj_lt j hbj_lo hbj_hi
  have hi_m := hm_min i hi1 (by omega)
  have hj_m := hm_min j (by omega) hj
  dsimp [m7Bkt] at hi_b hj_b
  dsimp [sortLvlAt]
  omega

/-! ## 4. Merge-Sort Invariant & Pass Helpers -/

/-- Shared merge / tail invariant on `(i0, i1, dst)` for merging the sorted runs
`t[lo, mid)` and `t[mid, hi)` into the scratch `h[lo, dst)`. -/
@[expose] public def s7MInv (lvl t h : List (BitVec 32)) (lo mid hi i0 i1 dst : Nat) : Prop :=
  lo ≤ i0 ∧ i0 ≤ mid ∧ mid ≤ i1 ∧ i1 ≤ hi ∧ dst = i0 + (i1 - mid) ∧
  (m7Slice h lo dst).Perm (m7Slice t lo i0 ++ m7Slice t mid i1) ∧
  (∀ a b, lo ≤ a → a ≤ b → b < dst → sortLvlAt lvl h a ≤ sortLvlAt lvl h b) ∧
  (∀ a, lo ≤ a → a < dst →
    (∀ k, i0 ≤ k → k < mid → sortLvlAt lvl h a ≤ sortLvlAt lvl t k) ∧
    (∀ k, i1 ≤ k → k < hi → sortLvlAt lvl h a ≤ sortLvlAt lvl t k))

public theorem s7MInv_init (lvl t h : List (BitVec 32)) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) : s7MInv lvl t h lo mid hi lo mid lo := by
  refine ⟨Nat.le_refl _, h1, Nat.le_refl _, h2, by omega, ?_,
    fun a b ha hab hb => by omega, fun a ha hb => absurd hb (by omega)⟩
  rw [m7Slice_nil _ (Nat.le_refl _), m7Slice_nil _ (Nat.le_refl _), m7Slice_nil _ (Nat.le_refl _)]
  exact List.Perm.refl _

public theorem s7MInv_step0 {lvl t h : List (BitVec 32)} {lo mid hi i0 i1 dst : Nat}
    {v : BitVec 32} (hinv : s7MInv lvl t h lo mid hi i0 i1 dst) (hi0 : i0 < mid)
    (hht : hi ≤ t.length) (hhh : hi ≤ h.length) (hv : t[i0]? = some v)
    (hr0 : ∀ a b, lo ≤ a → a ≤ b → b < mid → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hr1 : ∀ a b, mid ≤ a → a ≤ b → b < hi → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hle : i1 < hi → sortLvlAt lvl t i0 ≤ sortLvlAt lvl t i1) :
    s7MInv lvl t (h.set dst v) lo mid hi (i0 + 1) i1 (dst + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, hperm, hsort, hbd⟩ := hinv
  have hdst : dst < hi := by omega
  have hset_self : (h.set dst v)[dst]? = some v := by
    rw [List.getElem?_set_self (by omega)]
  have hkd : sortLvlAt lvl (h.set dst v) dst = sortLvlAt lvl t i0 :=
    sortLvlAt_of_eq (by rw [hset_self, hv])
  have hkne : ∀ a, a ≠ dst → sortLvlAt lvl (h.set dst v) a = sortLvlAt lvl h a := fun a ha =>
    sortLvlAt_of_eq (List.getElem?_set_ne (Ne.symm ha))
  refine ⟨by omega, by omega, h3, h4, by omega, ?_, ?_, ?_⟩
  · have hv' : t[i0]'(by omega) = v := by
      rw [List.getElem?_eq_getElem (by omega)] at hv; exact Option.some.inj hv
    rw [m7Slice_set_end _ _ (by omega) (by omega), m7Slice_append_succ _ h1 (by omega), hv']
    refine (hperm.append_right [v]).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · intro a b ha hab hb
    by_cases hbd' : b = dst
    · rw [hbd', hkd]
      by_cases had : a = dst
      · rw [had, hkd]; exact Nat.le_refl _
      · rw [hkne a had]; exact (hbd a ha (by omega)).1 i0 (Nat.le_refl _) hi0
    · rw [hkne a (by omega), hkne b hbd']; exact hsort a b ha hab (by omega)
  · intro a ha hadst
    by_cases had : a = dst
    · rw [had, hkd]
      exact ⟨fun k hk1 hk2 => hr0 i0 k h1 (by omega) hk2,
        fun k hk1 hk2 => Nat.le_trans (hle (by omega)) (hr1 i1 k h3 hk1 hk2)⟩
    · rw [hkne a had]
      have hb := hbd a ha (by omega)
      exact ⟨fun k hk1 hk2 => hb.1 k (by omega) hk2, hb.2⟩

public theorem s7MInv_step1 {lvl t h : List (BitVec 32)} {lo mid hi i0 i1 dst : Nat}
    {v : BitVec 32} (hinv : s7MInv lvl t h lo mid hi i0 i1 dst) (hi1 : i1 < hi)
    (hht : hi ≤ t.length) (hhh : hi ≤ h.length) (hv : t[i1]? = some v)
    (hr0 : ∀ a b, lo ≤ a → a ≤ b → b < mid → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hr1 : ∀ a b, mid ≤ a → a ≤ b → b < hi → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hle : i0 < mid → sortLvlAt lvl t i1 ≤ sortLvlAt lvl t i0) :
    s7MInv lvl t (h.set dst v) lo mid hi i0 (i1 + 1) (dst + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, hperm, hsort, hbd⟩ := hinv
  have hdst : dst < hi := by omega
  have hset_self : (h.set dst v)[dst]? = some v := by
    rw [List.getElem?_set_self (by omega)]
  have hkd : sortLvlAt lvl (h.set dst v) dst = sortLvlAt lvl t i1 :=
    sortLvlAt_of_eq (by rw [hset_self, hv])
  have hkne : ∀ a, a ≠ dst → sortLvlAt lvl (h.set dst v) a = sortLvlAt lvl h a := fun a ha =>
    sortLvlAt_of_eq (List.getElem?_set_ne (Ne.symm ha))
  refine ⟨h1, h2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have hv' : t[i1]'(by omega) = v := by
      rw [List.getElem?_eq_getElem (by omega)] at hv; exact Option.some.inj hv
    rw [m7Slice_set_end _ _ (by omega) (by omega), m7Slice_append_succ _ h3 (by omega), hv']
    rw [← List.append_assoc]
    exact hperm.append_right [v]
  · intro a b ha hab hb
    by_cases hbd' : b = dst
    · rw [hbd', hkd]
      by_cases had : a = dst
      · rw [had, hkd]; exact Nat.le_refl _
      · rw [hkne a had]; exact (hbd a ha (by omega)).2 i1 (Nat.le_refl _) hi1
    · rw [hkne a (by omega), hkne b hbd']; exact hsort a b ha hab (by omega)
  · intro a ha hadst
    by_cases had : a = dst
    · rw [had, hkd]
      exact ⟨fun k hk1 hk2 => Nat.le_trans (hle (by omega)) (hr0 i0 k h1 hk1 hk2),
        fun k hk1 hk2 => hr1 i1 k h3 (by omega) hk2⟩
    · rw [hkne a had]
      have hb := hbd a ha (by omega)
      exact ⟨hb.1, fun k hk1 hk2 => hb.2 k (by omega) hk2⟩

public theorem s7MInv_final {lvl t h : List (BitVec 32)} {lo mid hi dst : Nat}
    (hinv : s7MInv lvl t h lo mid hi mid hi dst) (hht : hi ≤ t.length) :
    dst = hi ∧ (m7Slice h lo hi).Perm (m7Slice t lo hi) ∧
    (∀ a b, lo ≤ a → a ≤ b → b < hi → sortLvlAt lvl h a ≤ sortLvlAt lvl h b) := by
  obtain ⟨h1, h2, h3, h4, h5, hperm, hsort, _⟩ := hinv
  have hd : dst = hi := by omega
  subst hd
  refine ⟨rfl, ?_, hsort⟩
  rw [← m7Slice_append_slice t h1 h3 hht]
  exact hperm

private theorem s7_div_eq {m w q : Nat} (h1 : q * w ≤ m) (h2 : m < q * w + w) : m / w = q :=
  Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul, Nat.one_mul]; exact h2)

/-- The two halves `[lo, mid)` / `[mid, hi)` of a `2w`-block are sorted `w`-runs. -/
public theorem s7_pass_runs {lvl t : List (BitVec 32)} {N w lo B : Nat}
    (hlo : lo = 1 + 2 * (B * w))
    (hsuf : ∀ i j, lo ≤ i → i ≤ j → j < N → (i - 1) / w = (j - 1) / w →
      sortLvlAt lvl t i ≤ sortLvlAt lvl t j) :
    (∀ a b, lo ≤ a → a ≤ b → b < min (lo + w) N → sortLvlAt lvl t a ≤ sortLvlAt lvl t b) ∧
    (∀ a b, min (lo + w) N ≤ a → a ≤ b → b < min (lo + 2 * w) N →
      sortLvlAt lvl t a ≤ sortLvlAt lvl t b) := by
  have e1 : (2 * B) * w = 2 * (B * w) := Nat.mul_assoc 2 B w
  have e2 : (2 * B + 1) * w = 2 * (B * w) + w := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  constructor
  · intro a b ha hab hb
    have hb' : b < lo + w := by omega
    refine hsuf a b ha hab (by omega) ?_
    rw [s7_div_eq (q := 2 * B) (by omega) (by omega),
      s7_div_eq (q := 2 * B) (by omega) (by omega)]
  · intro a b ha hab hb
    have hlt : lo + w < N := by
      rcases Nat.lt_or_ge (lo + w) N with h | h
      · exact h
      · rw [Nat.min_eq_right h] at ha; omega
    rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at ha
    have hb' : b < lo + 2 * w := by omega
    refine hsuf a b (by omega) hab (by omega) ?_
    rw [s7_div_eq (q := 2 * B + 1) (by omega) (by omega),
      s7_div_eq (q := 2 * B + 1) (by omega) (by omega)]

/-- After merging `[lo, hi)`, `[1, hi)` has sorted `2w`-runs and `[hi, N)` keeps `w`-runs. -/
public theorem s7_pass_step {lvl t tc : List (BitVec 32)} {N w lo B : Nat}
    (hw : 1 ≤ w) (hlo : lo = 1 + 2 * (B * w))
    (hpre : ∀ i j, 1 ≤ i → i ≤ j → j < lo → (i - 1) / (2 * w) = (j - 1) / (2 * w) →
      sortLvlAt lvl t i ≤ sortLvlAt lvl t j)
    (hsuf : ∀ i j, lo ≤ i → i ≤ j → j < N → (i - 1) / w = (j - 1) / w →
      sortLvlAt lvl t i ≤ sortLvlAt lvl t j)
    (hout : ∀ q, (q < lo ∨ min (lo + 2 * w) N ≤ q) → tc[q]? = t[q]?)
    (hsort : ∀ a b, lo ≤ a → a ≤ b → b < min (lo + 2 * w) N →
      sortLvlAt lvl tc a ≤ sortLvlAt lvl tc b) :
    (∀ i j, 1 ≤ i → i ≤ j → j < min (lo + 2 * w) N →
      (i - 1) / (2 * w) = (j - 1) / (2 * w) → sortLvlAt lvl tc i ≤ sortLvlAt lvl tc j) ∧
    (∀ i j, min (lo + 2 * w) N ≤ i → i ≤ j → j < N → (i - 1) / w = (j - 1) / w →
      sortLvlAt lvl tc i ≤ sortLvlAt lvl tc j) := by
  have e3 : B * (2 * w) = 2 * (B * w) := Nat.mul_left_comm B 2 w
  have hw2 : 0 < 2 * w := by omega
  constructor
  · intro i j hi hij hj hdiv
    rcases Nat.lt_or_ge j lo with hjlo | hjlo
    · rw [sortLvlAt_of_eq (hout i (Or.inl (by omega))), sortLvlAt_of_eq (hout j (Or.inl hjlo))]
      exact hpre i j hi hij hjlo hdiv
    · rcases Nat.lt_or_ge i lo with hilo | hilo
      · have hA : (i - 1) / (2 * w) < B := by
          rw [Nat.div_lt_iff_lt_mul hw2]; omega
        have hB : B ≤ (j - 1) / (2 * w) := by
          rw [Nat.le_div_iff_mul_le hw2]; omega
        omega
      · exact hsort i j hilo hij hj
  · intro i j hi hij hj hdiv
    rw [sortLvlAt_of_eq (hout i (Or.inr hi)), sortLvlAt_of_eq (hout j (Or.inr (by omega)))]
    exact hsuf i j (by omega) hij hj hdiv

/-! ## 5. Min/Max Level Range & Counting-Sort Pure Step Helpers -/

@[expose] public noncomputable def minLvlRange (lvl tmp : List (BitVec 32)) : Nat → Nat
  | 0 | 1 | 2 => sortLvlAt lvl tmp 1
  | k + 3 => min (minLvlRange lvl tmp (k + 2)) (sortLvlAt lvl tmp (k + 2))

@[expose] public noncomputable def maxLvlRange (lvl tmp : List (BitVec 32)) : Nat → Nat
  | 0 | 1 | 2 => sortLvlAt lvl tmp 1
  | k + 3 => max (maxLvlRange lvl tmp (k + 2)) (sortLvlAt lvl tmp (k + 2))

@[expose] public noncomputable def sortLvlSpan (lvl tmp : List (BitVec 32)) (tlen : Nat) : Nat :=
  maxLvlRange lvl tmp tlen - minLvlRange lvl tmp tlen + 1

public theorem min_le_maxLvlRange (lvl tmp : List (BitVec 32)) :
    ∀ k, minLvlRange lvl tmp k ≤ maxLvlRange lvl tmp k
  | 0 | 1 | 2 => Nat.le_refl _
  | k + 3 => by
    have ih := min_le_maxLvlRange lvl tmp (k + 2)
    dsimp [minLvlRange, maxLvlRange]; omega

public theorem maxLvlRange_lt_pow32 (lvl tmp : List (BitVec 32)) :
    ∀ k, maxLvlRange lvl tmp k < 2 ^ 32
  | 0 | 1 | 2 => (lvl[(tmp[1]?.getD 0#32).toNat / 2]?.getD 0#32).isLt
  | k + 3 => by
    have ih := maxLvlRange_lt_pow32 lvl tmp (k + 2)
    have hk := (lvl[(tmp[k + 2]?.getD 0#32).toNat / 2]?.getD 0#32).isLt
    dsimp [maxLvlRange, sortLvlAt] at ih hk ⊢
    omega

public theorem mem_min_maxLvlRange (lvl tmp : List (BitVec 32)) :
    ∀ k, 2 ≤ k → ∀ j, 1 ≤ j → j < k →
      minLvlRange lvl tmp k ≤ sortLvlAt lvl tmp j ∧
      sortLvlAt lvl tmp j ≤ maxLvlRange lvl tmp k
  | 0, hk, _, _, _ => by omega
  | 1, hk, _, _, _ => by omega
  | 2, _, j, hj1, hj2 => by
    have rflj : j = 1 := by omega
    subst rflj
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | k + 3, _, j, hj1, hj2 => by
    have ih := mem_min_maxLvlRange lvl tmp (k + 2) (by omega)
    dsimp [minLvlRange, maxLvlRange]
    by_cases hjk : j = k + 2
    · subst hjk; omega
    · have hj := ih j hj1 (by omega)
      omega

public theorem sortLvlSpan_eq1_sorted {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht : 2 ≤ tlen) (hs : sortLvlSpan lvl tmp tlen = 1) :
    ∀ a b, 1 ≤ a → a ≤ b → b < tlen → sortLvlAt lvl tmp a ≤ sortLvlAt lvl tmp b := by
  intro a b ha hab hb
  have h1 := mem_min_maxLvlRange lvl tmp tlen ht a ha (by omega)
  have h2 := mem_min_maxLvlRange lvl tmp tlen ht b (by omega) hb
  dsimp [sortLvlSpan] at hs
  omega

public theorem m7BktCnt_lt_succ {lvl tmp : List (BitVec 32)} {minL k tlen b0 : Nat}
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (ht : tlen ≤ tmp.length)
    (hb0 : b0 = m7Bkt lvl minL (tmp[k]'(by omega))) :
    m7BktCnt lvl minL (m7Slice tmp 1 k) b0 + 1 ≤ m7BktCnt lvl minL (m7Slice tmp 1 tlen) b0 := by
  have hsp : m7Slice tmp 1 tlen =
      m7Slice tmp 1 k ++ [tmp[k]'(by omega)] ++ m7Slice tmp (k + 1) tlen := by
    rw [← m7Slice_append_succ tmp hk1 (by omega),
      m7Slice_append_slice tmp (by omega) (by omega) ht]
  rw [hsp, m7BktCnt_append_list, m7BktCnt_append_list]
  have h1 : m7BktCnt lvl minL [tmp[k]'(by omega)] b0 = 1 := by
    simp [m7BktCnt, hb0]
  omega

public theorem m7BktCnt_mono_prefix {lvl tmp : List (BitVec 32)} {minL k tlen : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ tlen) (ht : tlen ≤ tmp.length) (b : Nat) :
    m7BktCnt lvl minL (m7Slice tmp 1 k) b ≤ m7BktCnt lvl minL (m7Slice tmp 1 tlen) b := by
  rw [← m7Slice_append_slice tmp hk1 hk2 ht, m7BktCnt_append_list]
  omega

public theorem m7Bkt_lt_span {lvl tmp : List (BitVec 32)} {tlen k : Nat}
    (ht2 : 2 ≤ tlen) (hk1 : 1 ≤ k) (hk2 : k < tlen) (ht : tlen ≤ tmp.length) :
    minLvlRange lvl tmp tlen ≤ (lvl[(tmp[k]'(by omega)).toNat / 2]?.getD 0#32).toNat ∧
    m7Bkt lvl (minLvlRange lvl tmp tlen) (tmp[k]'(by omega)) < sortLvlSpan lvl tmp tlen := by
  have hmm := mem_min_maxLvlRange lvl tmp tlen ht2 k hk1 hk2
  dsimp only [sortLvlAt] at hmm
  rw [List.getElem?_eq_getElem (by omega : k < tmp.length), Option.getD_some] at hmm
  dsimp [m7Bkt, sortLvlSpan]
  omega

public theorem m7Bkt_lt_span_mem {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    ∀ x ∈ m7Slice tmp 1 tlen,
      m7Bkt lvl (minLvlRange lvl tmp tlen) x < sortLvlSpan lvl tmp tlen := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, hxj⟩ := hx
  have hlen : (m7Slice tmp 1 tlen).length = tlen - 1 := by rw [m7Slice_length]; omega
  have hget : (m7Slice tmp 1 tlen)[j]'hj = tmp[1 + j]'(by omega) := m7Slice_getElem tmp hj
  have hx_eq : x = tmp[1 + j]'(by omega) := by rw [← hxj, hget]
  rw [hx_eq]
  exact (m7Bkt_lt_span ht2 (by omega) (by omega) ht).2

public theorem m7PrefixStart_bkt_span {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen))
      (sortLvlSpan lvl tmp tlen) = tlen := by
  have hlen : (m7Slice tmp 1 tlen).length = tlen - 1 := by rw [m7Slice_length]; omega
  rw [m7PrefixStart_eq_sum,
    m7BktCnt_sum_range lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)
      (sortLvlSpan lvl tmp tlen) (m7Bkt_lt_span_mem ht2 ht), hlen]
  omega

public structure CountScatInv (tmp lvl wsort tmpS sh : List (BitVec 32))
    (tlen mv minL span k : Nat) : Prop where
  tmp_len : tmpS.length = tmp.length
  sh_len : sh.length = wsort.length
  sh_slice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen
  head : tmpS[0]? = tmp[0]?
  tail : ∀ q, tlen ≤ q → tmpS[q]? = tmp[q]?
  k_ge1 : 1 ≤ k
  k_le : k ≤ tlen
  sh_bkt : ∀ b < span, (sh[mv + b]?.getD 0#32).toNat =
    m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b +
      m7BktCnt lvl minL (m7Slice tmp 1 k) b
  perm : (m7FlatBkts tmpS
    (m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)))
    (fun b => m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b +
      m7BktCnt lvl minL (m7Slice tmp 1 k) b)
    span).Perm (m7Slice tmp 1 k)
  bkt_ok : ∀ b < span, ∀ p,
    m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b ≤ p →
    p < m7PrefixStart (m7BktCnt lvl minL (m7Slice tmp 1 tlen)) b +
      m7BktCnt lvl minL (m7Slice tmp 1 k) b →
    m7Bkt lvl minL (tmpS[p]?.getD 0#32) = b

public theorem countScatInv_init {tmp lvl wsort sh : List (BitVec 32)}
    {tlen mv span : Nat}
    (hlen : sh.length = wsort.length) (hslice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen)
    (ht2 : 2 ≤ tlen) (_ht : tlen ≤ tmp.length)
    (hsh : ∀ b < span, (sh[mv + b]?.getD 0#32).toNat =
      m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)) b) :
    CountScatInv tmp lvl wsort tmp sh tlen mv (minLvlRange lvl tmp tlen) span 1 := by
  have h11 : m7Slice tmp 1 1 = [] := m7Slice_nil tmp (Nat.le_refl 1)
  have hcnt0 : ∀ b, m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 1) b = 0 := by
    intro b; rw [h11, m7BktCnt_nil]
  refine ⟨rfl, hlen, hslice, rfl, fun _ _ => rfl, Nat.le_refl 1, by omega, ?_, ?_, ?_⟩
  · intro b hb; rw [hcnt0 b, Nat.add_zero]; exact hsh b hb
  · rw [m7FlatBkts_nil _ _ _ _ (fun b _ => by rw [hcnt0 b]; exact Nat.le_refl _), h11]
  · intro b hb p hp1 hp2; rw [hcnt0 b] at hp2; omega

public theorem countScatInv_step {tmp lvl wsort tmpS sh : List (BitVec 32)}
    {tlen mv span k : Nat}
    (hS : CountScatInv tmp lvl wsort tmpS sh tlen mv (minLvlRange lvl tmp tlen) span k)
    (hspan : span = sortLvlSpan lvl tmp tlen)
    (hk : k < tlen) (ht2 : 2 ≤ tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hmv32 : mv < 2 ^ 32) (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) :
    let minL := minLvlRange lvl tmp tlen
    let x := tmp[k]'(by omega)
    let b0 := m7Bkt lvl minL x
    let tot := m7BktCnt lvl minL (m7Slice tmp 1 tlen)
    let dst := m7PrefixStart tot b0 + m7BktCnt lvl minL (m7Slice tmp 1 k) b0
    CountScatInv tmp lvl wsort (tmpS.set dst x) (sh.set (mv + b0) (BitVec.ofNat 32 (dst + 1)))
      tlen mv minL span (k + 1) := by
  intro minL x b0 tot dst
  have htmp_len : tlen ≤ tmp.length := Nat.le_trans htl htmv
  have hb0_lt : b0 < span := hspan ▸ (m7Bkt_lt_span ht2 hS.k_ge1 hk htmp_len).2
  have hstep : dst < m7PrefixStart tot (b0 + 1) := by
    rw [m7PrefixStart_succ]
    exact Nat.add_lt_add_left (m7BktCnt_lt_succ hS.k_ge1 hk htmp_len rfl) _
  have hs_end : m7PrefixStart tot span = tlen :=
    hspan ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 htmp_len
  have hdst_ge1 : 1 ≤ dst := Nat.le_trans (m7PrefixStart_ge1 tot b0) (by dsimp [dst]; omega)
  have hdst_lt : dst < tlen := by
    have hle := m7PrefixStart_mono (tot := tot) (by omega : b0 + 1 ≤ span)
    omega
  have hdst_len : dst < tmpS.length := by rw [hS.tmp_len]; omega
  have hsh_len : mv + b0 < sh.length := by rw [hS.sh_len]; omega
  have hcnt_step : ∀ b, m7BktCnt lvl minL (m7Slice tmp 1 (k + 1)) b =
      (if b = b0 then m7BktCnt lvl minL (m7Slice tmp 1 k) b + 1
       else m7BktCnt lvl minL (m7Slice tmp 1 k) b) := by
    intro b
    rw [m7Slice_append_succ tmp hS.k_ge1 (by omega), m7BktCnt_append_list]
    by_cases hbb : b = b0
    · subst hbb; simp [m7BktCnt, b0, x]
    · have h0 : m7BktCnt lvl minL [tmp[k]'(by omega)] b = 0 := by
        simp [m7BktCnt, b0, x, Ne.symm hbb]
      simp [hbb, h0]
  refine ⟨by simp [hS.tmp_len], by simp [hS.sh_len], ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩
  · rw [m7Slice_set_outside _ _ (Or.inr (by omega)), hS.sh_slice]
  · rw [List.getElem?_set_ne (by omega : dst ≠ 0), hS.head]
  · intro q hq
    rw [List.getElem?_set_ne (by omega : dst ≠ q), hS.tail q hq]
  · intro b hb
    by_cases hbb : b = b0
    · subst hbb
      rw [List.getElem?_set_self hsh_len, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dst + 1 < 2 ^ 32), hcnt_step b0]
      simp only [↓reduceIte]; dsimp only [dst, tot]; omega
    · rw [List.getElem?_set_ne (by omega : mv + b0 ≠ mv + b), hS.sh_bkt b hb,
        hcnt_step b, ite_eq_right_iff.mpr (fun heq => absurd heq hbb)]
  · have hscat := m7FlatBkts_scatter tmpS (m7PrefixStart tot)
      (fun b => m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 k) b)
      span b0 x hb0_lt (m7PrefixStart_zero tot)
      (fun b _ => by rw [m7PrefixStart_succ]; omega)
      (fun b _ => by omega)
      (fun b _ => by
        rw [m7PrefixStart_succ]
        exact Nat.add_le_add_left
          (m7BktCnt_mono_prefix (lvl := lvl) (tmp := tmp) hS.k_ge1 hS.k_le htmp_len b) _)
      hstep (by rw [hs_end, hS.tmp_len]; exact htmp_len)
    have heq_fn : (fun b => m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 (k + 1)) b) =
        (fun b => if b = b0 then m7PrefixStart tot b0 + m7BktCnt lvl minL (m7Slice tmp 1 k) b0 + 1
         else m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 k) b) := by
      funext b; rw [hcnt_step b]; by_cases hbb : b = b0 <;> simp [hbb]; omega
    rw [heq_fn, m7Slice_append_succ tmp hS.k_ge1 (by omega)]
    exact hscat.trans (List.Perm.append_right [x] hS.perm)
  · intro b hb p hp1 hp2
    rw [hcnt_step b] at hp2
    by_cases hbb : b = b0
    · subst hbb; simp only [↓reduceIte] at hp2
      by_cases hpd : p = dst
      · subst hpd; rw [List.getElem?_set_self hdst_len, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hpd)]
        exact hS.bkt_ok b0 hb p hp1 (by
          dsimp only [dst] at hpd; dsimp only [tot] at hpd
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp2) hpd)
    · simp only [hbb, ↓reduceIte] at hp2
      have hne : dst ≠ p := by
        by_cases hblt : b < b0
        · have hle := m7BktCnt_mono_prefix (lvl := lvl) (tmp := tmp) (minL := minL)
            hS.k_ge1 hS.k_le htmp_len b
          have h1 : m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 k) b ≤
              m7PrefixStart tot (b + 1) := by
            rw [m7PrefixStart_succ]; exact Nat.add_le_add_left hle _
          have h2 : m7PrefixStart tot (b + 1) ≤ m7PrefixStart tot b0 :=
            m7PrefixStart_mono (by omega)
          dsimp only [dst, tot] at h1 h2 hp2 ⊢; omega
        · have h1 : m7PrefixStart tot (b0 + 1) ≤ m7PrefixStart tot b :=
            m7PrefixStart_mono (by omega)
          dsimp only [dst, tot] at h1 hstep hp1 ⊢; omega
      rw [List.getElem?_set_ne hne]
      exact hS.bkt_ok b hb p hp1 hp2

public theorem countScatInv_final {tmp lvl wsort tmpS sh : List (BitVec 32)}
    {tlen mv span : Nat}
    (hS : CountScatInv tmp lvl wsort tmpS sh tlen mv (minLvlRange lvl tmp tlen) span tlen)
    (hspan : span = sortLvlSpan lvl tmp tlen)
    (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    (m7Slice tmpS 1 tlen).Perm (m7Slice tmp 1 tlen) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j < tlen → sortLvlAt lvl tmpS i ≤ sortLvlAt lvl tmpS j) := by
  have h1 := hS.perm
  have hs_end : m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen))
      span = tlen := hspan ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 ht
  have heq_ep : (fun b => m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen)
        (m7Slice tmp 1 tlen)) b +
      m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen) b) =
      (fun b => m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen)
        (m7Slice tmp 1 tlen)) (b + 1)) := by
    funext b; rw [m7PrefixStart_succ]
  rw [heq_ep, m7FlatBkts_eq_slice tmpS _ span (m7PrefixStart_zero _)
    (fun b _ => by rw [m7PrefixStart_succ]; omega) (by rw [hs_end, hS.tmp_len]; exact ht),
    hs_end] at h1
  refine ⟨h1, ?_⟩
  refine m7_bucket_lvl_le hs_end ?_ (fun b hb p hp1 hp2 => by
    have := hS.bkt_ok b hb p hp1
    rw [m7PrefixStart_succ] at hp2
    exact this hp2)
  intro k hk1 hk2
  have ⟨j, hj1, hj2, hjq⟩ :=
    (m7Slice_perm_bij h1 (by rw [hS.tmp_len]; exact ht) ht).1 k hk1 hk2
  have hmm := m7Bkt_lt_span (lvl := lvl) ht2 hj1 hj2 ht
  rw [hjq, List.getElem?_eq_getElem (by omega : j < tmp.length), Option.getD_some]
  exact hmm.1

public structure MergeOuterInv (tmp lvl tmpW shW : List (BitVec 32))
    (wlen tlen n w : Nat) : Prop where
  tmp_len : tmpW.length = tmp.length
  sh_len : shW.length = wlen
  w_ge1 : 1 ≤ w
  w_lt : w < 2 * n
  perm : (m7Slice tmpW 1 tlen).Perm (m7Slice tmp 1 tlen)
  head : tmpW[0]? = tmp[0]?
  tail : ∀ q, tlen ≤ q → tmpW[q]? = tmp[q]?
  runs : ∀ i j, 1 ≤ i → i ≤ j → j < tlen → (i - 1) / w = (j - 1) / w →
    sortLvlAt lvl tmpW i ≤ sortLvlAt lvl tmpW j

public theorem mergeOuterInv_init {tmp lvl sh : List (BitVec 32)} {wlen tlen n : Nat}
    (hlen : sh.length = wlen) (hn : 1 < n) :
    MergeOuterInv tmp lvl tmp sh wlen tlen n 1 := by
  refine ⟨rfl, hlen, Nat.le_refl 1, by omega, List.Perm.refl _, rfl, fun _ _ => rfl, ?_⟩
  intro i j hi hij hj hdiv
  have hij_eq : i = j := by simp only [Nat.div_one] at hdiv; omega
  subst hij_eq; exact Nat.le_refl _

public theorem mergeOuterInv_final {tmp lvl tmpW shW : List (BitVec 32)} {wlen tlen n w : Nat}
    (hW : MergeOuterInv tmp lvl tmpW shW wlen tlen n w) (hn_eq : n = tlen - 1) (hnw : n ≤ w) :
    ∀ i j, 1 ≤ i → i ≤ j → j < tlen → sortLvlAt lvl tmpW i ≤ sortLvlAt lvl tmpW j := by
  intro i j hi hij hj
  refine hW.runs i j hi hij hj ?_
  rw [Nat.div_eq_of_lt (by omega : i - 1 < w), Nat.div_eq_of_lt (by omega : j - 1 < w)]

public structure MergeLoInv (tmp lvl tmpL shL : List (BitVec 32))
    (wlen tlen w lo B : Nat) : Prop where
  tmp_len : tmpL.length = tmp.length
  sh_len : shL.length = wlen
  lo_ge1 : 1 ≤ lo
  lo_eq : lo < tlen → lo = 1 + 2 * (B * w)
  lo_le : lo ≤ tlen
  perm : (m7Slice tmpL 1 tlen).Perm (m7Slice tmp 1 tlen)
  head : tmpL[0]? = tmp[0]?
  tail : ∀ q, tlen ≤ q → tmpL[q]? = tmp[q]?
  pre : ∀ i j, 1 ≤ i → i ≤ j → j < lo → (i - 1) / (2 * w) = (j - 1) / (2 * w) →
    sortLvlAt lvl tmpL i ≤ sortLvlAt lvl tmpL j
  suf : ∀ i j, lo ≤ i → i ≤ j → j < tlen → (i - 1) / w = (j - 1) / w →
    sortLvlAt lvl tmpL i ≤ sortLvlAt lvl tmpL j

public theorem mergeLoInv_init {tmp lvl tmpW shW : List (BitVec 32)} {wlen tlen n w : Nat}
    (hW : MergeOuterInv tmp lvl tmpW shW wlen tlen n w) (ht1 : 1 ≤ tlen) :
    MergeLoInv tmp lvl tmpW shW wlen tlen w 1 0 :=
  ⟨hW.tmp_len, hW.sh_len, Nat.le_refl 1, fun _ => by omega, ht1, hW.perm, hW.head, hW.tail,
    fun _ _ hi _ hj _ => by omega, hW.runs⟩

public theorem mergeLoInv_exit {tmp lvl tmpL shL : List (BitVec 32)} {wlen tlen n w lo B : Nat}
    (hL : MergeLoInv tmp lvl tmpL shL wlen tlen w lo B)
    (hw1 : 1 ≤ w) (hw_lt : w < n) (hle : tlen ≤ lo) :
    MergeOuterInv tmp lvl tmpL shL wlen tlen n (2 * w) := by
  have hlo : lo = tlen := by have := hL.lo_le; omega
  refine ⟨hL.tmp_len, hL.sh_len, by omega, by omega, hL.perm, hL.head, hL.tail, ?_⟩
  intro i j hi hij hj hdiv
  exact hL.pre i j hi hij (hlo ▸ hj) hdiv

public theorem mergeLoInv_step {tmp lvl tmpL tmpC shC : List (BitVec 32)}
    {wlen tlen w lo B : Nat}
    (hL : MergeLoInv tmp lvl tmpL shC wlen tlen w lo B)
    (hw1 : 1 ≤ w) (hlo_lt : lo < tlen) (ht : tlen ≤ tmp.length)
    (hlenC : tmpC.length = tmp.length)
    (hshC : shC.length = wlen)
    (hout : ∀ q, (q < lo ∨ min (lo + 2 * w) tlen ≤ q) → tmpC[q]? = tmpL[q]?)
    (hperm : (m7Slice tmpC lo (min (lo + 2 * w) tlen)).Perm
      (m7Slice tmpL lo (min (lo + 2 * w) tlen)))
    (hsort : ∀ a b, lo ≤ a → a ≤ b → b < min (lo + 2 * w) tlen →
      sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) :
    MergeLoInv tmp lvl tmpC shC wlen tlen w (min (lo + 2 * w) tlen) (B + 1) := by
  have hst := s7_pass_step hw1 (hL.lo_eq hlo_lt) hL.pre hL.suf hout hsort
  have hp_sub : (m7Slice tmpC 1 tlen).Perm (m7Slice tmpL 1 tlen) :=
    m7_slice_perm_sub hL.lo_ge1 (by omega) (by omega)
      (by rw [hlenC]; exact ht) (by rw [hL.tmp_len]; exact ht) hperm hout
  have h0 : tmpC[0]? = tmp[0]? := (hout 0 (Or.inl (by have := hL.lo_ge1; omega))).trans hL.head
  have htl : ∀ q, tlen ≤ q → tmpC[q]? = tmp[q]? := fun q hq =>
    (hout q (Or.inr (by omega))).trans (hL.tail q hq)
  refine ⟨hlenC, hshC, by have := hL.lo_ge1; omega, fun hlt => ?_, by omega,
    hp_sub.trans hL.perm, h0, htl, hst.1, hst.2⟩
  have hlo0 := hL.lo_eq hlo_lt
  rw [Nat.min_eq_left (by omega)] at hlt ⊢
  rw [hlo0, Nat.add_mul, Nat.one_mul]; omega

public structure CopyBackInv (tmpL tmpC sh : List (BitVec 32))
    (lo hi cp : Nat) : Prop where
  tmp_len : tmpC.length = tmpL.length
  lo_le : lo ≤ cp
  cp_le : cp ≤ hi
  out : ∀ q, (q < lo ∨ hi ≤ q) → tmpC[q]? = tmpL[q]?
  copied : ∀ q, lo ≤ q → q < cp → tmpC[q]? = sh[q]?

public theorem copyBackInv_init (tmpL sh : List (BitVec 32)) {lo hi : Nat} (hle : lo ≤ hi) :
    CopyBackInv tmpL tmpL sh lo hi lo :=
  ⟨rfl, Nat.le_refl lo, hle, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (by omega)⟩

public theorem copyBackInv_step {tmpL tmpC sh : List (BitVec 32)} {lo hi cp : Nat}
    (hB : CopyBackInv tmpL tmpC sh lo hi cp)
    (hcp : cp < hi) (hc_len : cp < tmpC.length) (hs_len : cp < sh.length) :
    CopyBackInv tmpL (tmpC.set cp (sh[cp]'hs_len)) sh lo hi (cp + 1) := by
  refine ⟨by simp [hB.tmp_len], by have := hB.lo_le; omega, by omega, ?_, ?_⟩
  · intro q hq
    rw [List.getElem?_set_ne (by
      rcases hq with h | h <;> (have := hB.lo_le; omega)), hB.out q hq]
  · intro q hq1 hq2
    by_cases hqc : q = cp
    · subst hqc; rw [List.getElem?_set_self hc_len, List.getElem?_eq_getElem hs_len]
    · rw [List.getElem?_set_ne (Ne.symm hqc), hB.copied q hq1 (by omega)]

public theorem copyBackInv_final {tmpL tmpC sh : List (BitVec 32)} {lo hi : Nat}
    (hB : CopyBackInv tmpL tmpC sh lo hi hi)
    (htc : hi ≤ tmpC.length) (hs : hi ≤ sh.length) :
    m7Slice tmpC lo hi = m7Slice sh lo hi :=
  m7Slice_congr_rng htc hs hB.copied

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
