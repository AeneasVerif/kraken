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

/-! ## 0. Pure `Nat` Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_of_le_sub_lt {a b c : Nat} (h : a < c - b) : b + a < c :=
  Nat.add_comm a b ▸ Nat.add_lt_of_lt_sub h
private theorem ne_sub_of_ne_add {a b c : Nat} (hab : b ≤ a) (h : a ≠ b + c) : a - b ≠ c :=
  fun he => h (by rw [← he, Nat.add_sub_of_le hab])
private theorem lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem lt_of_sub1_lt_ne {a b : Nat} (hp : 0 < b) (h : b - 1 < a) (hne : a ≠ b) : b < a :=
  Nat.lt_of_le_of_ne (Nat.sub_add_cancel hp ▸ Nat.succ_le_of_lt h) (Ne.symm hne)
private theorem add_sub_add_cancel {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a := by rw [Nat.add_comm, ← Nat.add_sub_assoc h1, Nat.sub_add_cancel h2]
private theorem add_sub_cancel_mid {a b k : Nat} (hab : a ≤ b) (hk : b - a ≤ k) :
    b + (k - (b - a)) = a + k := by
  rw [show b + (k - (b - a)) = a + (b - a) + (k - (b - a)) by rw [Nat.add_sub_of_le hab],
    Nat.add_assoc, Nat.add_sub_of_le hk]
private theorem sub1_eq_implies_eq {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a - 1 = b - 1) :
    a = b := by
  have h1 := congrArg (· + 1) h; rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h1

/-! ## 1. Level Key & Pure Slice / Permutation Helpers -/

/-- Level key of the literal stored at index `i` of `xs`. -/
@[expose] public noncomputable def sortLvlAt (lvl xs : List (BitVec 32)) (i : Nat) : Nat :=
  (lvl[(xs[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat

public theorem sortLvlAt_of_eq {lvl xs ys : List (BitVec 32)} {i j : Nat}
    (h : xs[i]? = ys[j]?) : sortLvlAt lvl xs i = sortLvlAt lvl ys j := by unfold sortLvlAt; rw [h]

/-- Half-open slice `xs[lo ..< hi)`. -/
@[expose] public noncomputable def m7Slice {α : Type _} (xs : List α) (lo hi : Nat) : List α :=
  (xs.take hi).drop lo

public theorem m7Slice_length {α : Type _} (xs : List α) (lo hi : Nat) :
    (m7Slice xs lo hi).length = min hi xs.length - lo := by
  rw [m7Slice, List.length_drop, List.length_take]

private theorem m7Slice_len_eq {α : Type _} (xs : List α) {lo hi : Nat} (h : hi ≤ xs.length) :
    (m7Slice xs lo hi).length = hi - lo := by rw [m7Slice_length, Nat.min_eq_left h]

public theorem m7Slice_nil {α : Type _} (xs : List α) {lo hi : Nat} (h : hi ≤ lo) :
    m7Slice xs lo hi = [] := by
  rw [List.eq_nil_iff_length_eq_zero, m7Slice_length]
  exact Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.min_le_left hi xs.length) h)

public theorem m7Slice_getElem {α : Type _} (xs : List α) {lo hi k : Nat}
    (hk : k < (m7Slice xs lo hi).length) :
    (m7Slice xs lo hi)[k]'hk =
      xs[lo + k]'(Nat.lt_of_lt_of_le
        (Nat.add_comm k lo ▸ Nat.add_lt_of_lt_sub (m7Slice_length xs lo hi ▸ hk))
        (Nat.min_le_right hi xs.length)) := by
  unfold m7Slice at hk ⊢; rw [List.getElem_drop, List.getElem_take]

public theorem m7Slice_append_succ {α : Type _} (xs : List α) {lo hi : Nat}
    (h1 : lo ≤ hi) (h2 : hi < xs.length) :
    m7Slice xs lo (hi + 1) = m7Slice xs lo hi ++ [xs[hi]'h2] := by
  have hl1 : (m7Slice xs lo hi).length = hi - lo := m7Slice_len_eq xs (Nat.le_of_lt h2)
  have hl2 : (m7Slice xs lo (hi + 1)).length = hi + 1 - lo := m7Slice_len_eq xs h2
  apply List.ext_getElem
  · rw [hl2, List.length_append, List.length_singleton, hl1, Nat.sub_add_comm h1]
  · intro k hk1 hk2; rw [m7Slice_getElem]
    by_cases hkl : k < (m7Slice xs lo hi).length
    · rw [List.getElem_append_left hkl, m7Slice_getElem]
    · have hk_eq : k = hi - lo := Nat.le_antisymm
        (Nat.le_of_lt_succ (by rwa [hl2, Nat.sub_add_comm h1] at hk1)) (hl1 ▸ Nat.le_of_not_lt hkl)
      rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
      have hidx : k - (m7Slice xs lo hi).length = 0 := by rw [hk_eq, hl1, Nat.sub_self]
      simp only [hidx, List.getElem_singleton]; congr 1; rw [hk_eq, Nat.add_sub_of_le h1]

public theorem m7Slice_append_slice {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ xs.length) :
    m7Slice xs a b ++ m7Slice xs b c = m7Slice xs a c := by
  have hL := m7Slice_len_eq xs (lo := a) (Nat.le_trans hbc hc)
  apply List.ext_getElem
  · rw [List.length_append, hL, m7Slice_len_eq xs hc, m7Slice_len_eq xs hc,
      add_sub_add_cancel hab hbc]
  · intro k hk1 hk2; rw [m7Slice_getElem]
    by_cases hkb : k < (m7Slice xs a b).length
    · rw [List.getElem_append_left hkb, m7Slice_getElem]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkb), m7Slice_getElem]
      congr 1; rw [hL, add_sub_cancel_mid hab (hL ▸ Nat.le_of_not_lt hkb)]

public theorem m7Slice_set_outside {α : Type _} (xs : List α) {lo hi dst : Nat} (v : α)
    (hout : dst < lo ∨ hi ≤ dst) :
    m7Slice (xs.set dst v) lo hi = m7Slice xs lo hi := by
  apply List.ext_getElem
  · rw [m7Slice_length, m7Slice_length, List.length_set]
  · intro k hk1 hk2; rw [m7Slice_getElem, m7Slice_getElem, List.getElem_set_ne]
    rw [m7Slice_length, List.length_set] at hk1
    rcases hout with h | h
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right lo k))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (lt_of_le_sub_lt hk1) (Nat.min_le_left hi xs.length)) h)

public theorem m7Slice_set_end {α : Type _} (xs : List α) {lo dst : Nat} (v : α)
    (h1 : lo ≤ dst) (h2 : dst < xs.length) :
    m7Slice (xs.set dst v) lo (dst + 1) = m7Slice xs lo dst ++ [v] := by
  rw [m7Slice_append_succ _ h1 (List.length_set.symm ▸ h2), List.getElem_set_self,
    m7Slice_set_outside _ _ (Or.inr (Nat.le_refl _))]

public theorem m7Slice_congr_rng {α : Type _} {xs ys : List α} {lo hi : Nat}
    (hx : hi ≤ xs.length) (hy : hi ≤ ys.length)
    (heq : ∀ q, lo ≤ q → q < hi → xs[q]? = ys[q]?) :
    m7Slice xs lo hi = m7Slice ys lo hi := by
  apply List.ext_getElem
  · rw [m7Slice_len_eq xs hx, m7Slice_len_eq ys hy]
  · intro k hk1 hk2; rw [m7Slice_getElem, m7Slice_getElem]
    have hlt : lo + k < hi := lt_of_le_sub_lt (m7Slice_len_eq xs hx ▸ hk1)
    have hq := heq (lo + k) (Nat.le_add_right lo k) hlt
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hx),
      List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hy)] at hq
    exact Option.some.inj hq

private theorem take_eq_cons_m7Slice {α : Type _} (xs : List α) {n : Nat}
    (hpos : 0 < n) (hx : n ≤ xs.length) :
    xs.take n = xs[0]'(Nat.lt_of_lt_of_le hpos hx) :: m7Slice xs 1 n := by
  apply List.ext_getElem
  · rw [List.length_take, Nat.min_eq_left hx, List.length_cons, m7Slice_len_eq xs hx,
      Nat.sub_add_cancel hpos]
  · intro k hk1 hk2
    cases k with
    | zero => rw [List.getElem_take, List.getElem_cons_zero]
    | succ k' =>
        rw [List.getElem_take, List.getElem_cons_succ, m7Slice_getElem]
        congr 1; exact Nat.add_comm k' 1

public theorem m7Slice_perm_to_take {α : Type _} {xs ys : List α} {n : Nat}
    (h0 : xs[0]? = ys[0]?) (hperm : (m7Slice xs 1 n).Perm (m7Slice ys 1 n))
    (hpos : 0 < n) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    (xs.take n).Perm (ys.take n) := by
  have hx0 := Nat.lt_of_lt_of_le hpos hx; have hy0 := Nat.lt_of_lt_of_le hpos hy
  have heq0 : xs[0]'hx0 = ys[0]'hy0 := by
    rw [List.getElem?_eq_getElem hx0, List.getElem?_eq_getElem hy0] at h0; exact Option.some.inj h0
  rw [take_eq_cons_m7Slice xs hpos hx, take_eq_cons_m7Slice ys hpos hy, heq0]
  exact List.Perm.cons _ hperm

private theorem m7Slice_perm_fwd {xs ys : List (BitVec 32)} {n : Nat}
    (hperm : (m7Slice xs 1 n).Perm (m7Slice ys 1 n)) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    ∀ j, 1 ≤ j → j < n → ∃ i, 1 ≤ i ∧ i < n ∧ xs[j]? = ys[i]? := by
  intro j hj1 hj2; have hjx := Nat.lt_of_lt_of_le hj2 hx
  have hmem : xs[j]'hjx ∈ m7Slice xs 1 n := List.mem_iff_getElem.mpr
    ⟨j - 1, m7Slice_len_eq xs hx ▸ Nat.sub_lt_sub_right hj1 hj2,
      by rw [m7Slice_getElem]; congr 1; exact Nat.add_sub_of_le hj1⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp hmem)
  rw [m7Slice_getElem] at hkeq
  have hk_lt : 1 + k < n := lt_of_le_sub_lt (m7Slice_len_eq ys hy ▸ hk)
  refine ⟨1 + k, Nat.le_add_right 1 k, hk_lt, ?_⟩
  rw [List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk_lt hy), hkeq]

public theorem m7Slice_perm_bij {xs ys : List (BitVec 32)} {n : Nat}
    (hperm : (m7Slice xs 1 n).Perm (m7Slice ys 1 n)) (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    (∀ j, 1 ≤ j → j < n → ∃ i, 1 ≤ i ∧ i < n ∧ xs[j]? = ys[i]?) ∧
    (∀ i, 1 ≤ i → i < n → ∃ j, 1 ≤ j ∧ j < n ∧ ys[i]? = xs[j]?) :=
  ⟨m7Slice_perm_fwd hperm hx hy, m7Slice_perm_fwd hperm.symm hy hx⟩

public theorem m7_slice_perm_sub {xs ys : List (BitVec 32)} {lo hi n : Nat}
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hn : hi ≤ n) (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (hsub : (m7Slice xs lo hi).Perm (m7Slice ys lo hi))
    (hout : ∀ k, (k < lo ∨ hi ≤ k) → xs[k]? = ys[k]?) :
    (m7Slice xs 1 n).Perm (m7Slice ys 1 n) := by
  have h1hi := Nat.le_trans hlo hhi; have hix := Nat.le_trans hn hx; have hiy := Nat.le_trans hn hy
  have heqL := m7Slice_congr_rng (lo := 1) (Nat.le_trans hhi hix) (Nat.le_trans hhi hiy)
    (fun q _ hq => hout q (Or.inl hq))
  have heqR := m7Slice_congr_rng (lo := hi) hx hy (fun q hq _ => hout q (Or.inr hq))
  rw [← m7Slice_append_slice xs h1hi hn hx, ← m7Slice_append_slice xs hlo hhi hix,
    ← m7Slice_append_slice ys h1hi hn hy, ← m7Slice_append_slice ys hlo hhi hiy, heqL, heqR]
  exact ((List.Perm.refl _).append hsub).append (List.Perm.refl _)

public theorem m7_subslice_set_swap_perm {zs : List (BitVec 32)} {lo hi a b : Nat}
    (hlo : lo ≤ a) (hab : a < b) (hb : b < hi) (hhi : hi ≤ zs.length) :
    (m7Slice ((zs.set a (zs[b]'(Nat.lt_of_lt_of_le hb hhi))).set b
        (zs[a]'(Nat.lt_of_lt_of_le (Nat.lt_trans hab hb) hhi))) lo hi).Perm
      (m7Slice zs lo hi) := by
  have hlo_b := Nat.le_trans hlo (Nat.le_of_lt hab)
  have ha_z : a < zs.length := Nat.lt_of_lt_of_le (Nat.lt_trans hab hb) hhi
  have hb_z : b < zs.length := Nat.lt_of_lt_of_le hb hhi
  have ha_lt : a - lo < (m7Slice zs lo hi).length :=
    m7Slice_len_eq zs hhi ▸ Nat.sub_lt_sub_right hlo (Nat.lt_trans hab hb)
  have hb_lt : b - lo < (m7Slice zs lo hi).length :=
    m7Slice_len_eq zs hhi ▸ Nat.sub_lt_sub_right hlo_b hb
  have ha_eq : (m7Slice zs lo hi)[a - lo]'ha_lt = zs[a]'ha_z := by
    rw [m7Slice_getElem]; congr 1; exact Nat.add_sub_of_le hlo
  have hb_eq : (m7Slice zs lo hi)[b - lo]'hb_lt = zs[b]'hb_z := by
    rw [m7Slice_getElem]; congr 1; exact Nat.add_sub_of_le hlo_b
  have heqz : m7Slice ((zs.set a (zs[b]'hb_z)).set b (zs[a]'ha_z)) lo hi =
      ((m7Slice zs lo hi).set (a - lo) ((m7Slice zs lo hi)[b - lo]'hb_lt)).set
        (b - lo) ((m7Slice zs lo hi)[a - lo]'ha_lt) := by
    apply List.ext_getElem
    · rw [m7Slice_length, List.length_set, List.length_set, List.length_set, List.length_set,
        m7Slice_length]
    · intro k hk1 hk2; rw [m7Slice_getElem]
      by_cases hk_b : b = lo + k
      · simp only [List.getElem_set, hk_b, Nat.add_sub_cancel_left, ↓reduceIte, ha_eq]
      · have hk_nb2 := ne_sub_of_ne_add hlo_b hk_b
        by_cases hk_a : a = lo + k
        · simp only [List.getElem_set, hk_b, hk_nb2, hk_a, Nat.add_sub_cancel_left,
            ↓reduceIte, hb_eq]
        · have hk_na2 := ne_sub_of_ne_add hlo hk_a
          simp only [List.getElem_set, hk_b, hk_nb2, hk_a, hk_na2, ↓reduceIte, m7Slice_getElem]
  rw [heqz]; exact list_swap_perm (m7Slice zs lo hi) (Nat.sub_lt_sub_right hlo hab) hb_lt

public theorem m7_shift_slice_perm {xs : List (BitVec 32)} {lo hi j j' : Nat} (x : BitVec 32)
    (hlo : lo ≤ j') (hj' : j' < j) (hj : j < hi) (hhi : hi ≤ xs.length) :
    (m7Slice ((xs.set j (xs[j']'(Nat.lt_of_lt_of_le (Nat.lt_trans hj' hj) hhi))).set j' x)
        lo hi).Perm (m7Slice (xs.set j x) lo hi) := by
  let ys := xs.set j x
  have hyl : ys.length = xs.length := List.length_set
  have hj_y : j < ys.length := hyl.symm ▸ Nat.lt_of_lt_of_le hj hhi
  have hj'_y : j' < ys.length := Nat.lt_trans hj' hj_y
  have heq : (xs.set j (xs[j']'(Nat.lt_of_lt_of_le (Nat.lt_trans hj' hj) hhi))).set j' x =
      (ys.set j' (ys[j]'hj_y)).set j (ys[j']'hj'_y) := by
    apply List.ext_getElem
    · rw [List.length_set, List.length_set, List.length_set, List.length_set, hyl]
    · intro k hk1 hk2
      by_cases h1 : j' = k
      · have h2 : j ≠ k := Nat.ne_of_gt (h1 ▸ hj')
        simp only [ys, List.getElem_set, h1, h2, ↓reduceIte]
      · by_cases h2 : j = k
        · have hnk : k ≠ j' := Ne.symm h1
          simp only [ys, List.getElem_set, h1, h2, hnk, ↓reduceIte]
        · simp only [ys, List.getElem_set, h1, h2, ↓reduceIte]
  rw [heq]; exact m7_subslice_set_swap_perm hlo hj' hj (hyl.symm ▸ hhi)

/-- Assemble `SortDeducedPost` from slice permutation, head/tail preservation, and sortedness. -/
public theorem sortDeducedPost_of_slice {h : FullHdr} {tmp lvl wsort tmp' wsort' : List (BitVec 32)}
    (hpre : SortDeducedPre h tmp lvl wsort) (hpos : 0 < h.tmp_len.toNat)
    (htl : tmp'.length = tmp.length) (hwl : wsort'.length = wsort.length)
    (h0 : tmp'[0]? = tmp[0]?) (htail : ∀ q, h.tmp_len.toNat ≤ q → tmp'[q]? = tmp[q]?)
    (hperm : (m7Slice tmp' 1 h.tmp_len.toNat).Perm (m7Slice tmp 1 h.tmp_len.toNat))
    (hsort : ∀ i j, 1 ≤ i → i ≤ j → j < h.tmp_len.toNat →
      sortLvlAt lvl tmp' i ≤ sortLvlAt lvl tmp' j) :
    SortDeducedPost h tmp lvl wsort tmp' wsort' := by
  have ht1 := Nat.le_trans hpre.tlen_le hpre.tmp_len
  have ht2 : h.tmp_len.toNat ≤ tmp'.length := htl ▸ ht1
  have hbij := m7Slice_perm_bij hperm ht2 ht1
  exact ⟨htl, hwl, m7Slice_perm_to_take h0 hperm hpos ht2 ht1, fun _ => h0, htail,
    hbij.1, hbij.2, hsort⟩

/-! ## 2. Insertion-Sort Helpers -/

private theorem sortLvlAt_set_ite {lvl xs : List (BitVec 32)} {j p : Nat} {v : BitVec 32}
    (hj : j < xs.length) :
    sortLvlAt lvl (xs.set j v) p =
      if p = j then (lvl[v.toNat / 2]?.getD 0#32).toNat else sortLvlAt lvl xs p := by
  dsimp only [sortLvlAt]
  by_cases hp : p = j
  · subst hp; rw [List.getElem?_set_self hj, Option.getD_some]; simp only [↓reduceIte]
  · rw [List.getElem?_set_ne (Ne.symm hp), ite_eq_right_iff.mpr (fun h => absurd h hp)]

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
  have hj_pos := Nat.lt_of_le_of_lt (Nat.zero_le lo) hlo
  have hjm1_lt : j - 1 < j := Nat.sub_lt hj_pos (d_true rfl)
  have hjx := Nat.lt_of_le_of_lt hj_le hi_len
  constructor
  · intro a b ha hab hb _ _
    rw [sortLvlAt_set_ite hjx, sortLvlAt_set_ite hjx]
    by_cases ha_j : a = j <;> by_cases hb_j : b = j <;> simp only [ha_j, hb_j, ↓reduceIte]
    · exact Nat.le_refl _
    · exact hsort_hole (j - 1) b (Nat.le_sub_one_of_lt hlo)
        (Nat.le_trans (Nat.le_of_lt hjm1_lt) (ha_j ▸ hab)) hb (Nat.ne_of_lt hjm1_lt) hb_j
    · exact hsort_hole a (j - 1) ha (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (hb_j ▸ hab) ha_j))
        (Nat.le_trans (Nat.le_of_lt hjm1_lt) hj_le) ha_j (Nat.ne_of_lt hjm1_lt)
    · exact hsort_hole a b ha hab hb ha_j hb_j
  · intro k hk1 hk2; rw [sortLvlAt_set_ite hjx]
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]; exact Nat.le_of_lt hlt_prev
    · simp only [hkj, ↓reduceIte]; exact hshift_hi k (lt_of_sub1_lt_ne hj_pos hk1 hkj) hk2

public theorem m7_ins_place_sorted {lvl xs : List (BitVec 32)} {lo i j : Nat} {x : BitVec 32}
    (hlo : lo ≤ j) (hj_le : j ≤ i) (hi_len : i < xs.length)
    (hsort_hole : ∀ a b, lo ≤ a → a ≤ b → b ≤ i → a ≠ j → b ≠ j →
      sortLvlAt lvl xs a ≤ sortLvlAt lvl xs b)
    (hge_prev : lo < j → sortLvlAt lvl xs (j - 1) ≤ (lvl[x.toNat / 2]?.getD 0#32).toNat)
    (hshift_hi : ∀ k, j < k → k ≤ i →
      (lvl[x.toNat / 2]?.getD 0#32).toNat ≤ sortLvlAt lvl xs k) :
    let xs' := xs.set j x
    ∀ a b, lo ≤ a → a ≤ b → b ≤ i → sortLvlAt lvl xs' a ≤ sortLvlAt lvl xs' b := by
  intro xs' a b ha hab hb; have _ := hlo; have hjx := Nat.lt_of_le_of_lt hj_le hi_len
  rw [sortLvlAt_set_ite hjx, sortLvlAt_set_ite hjx]
  by_cases ha_j : a = j <;> by_cases hb_j : b = j <;> simp only [ha_j, hb_j, ↓reduceIte]
  · exact Nat.le_refl _
  · exact hshift_hi b (Nat.lt_of_le_of_ne (ha_j ▸ hab) (Ne.symm hb_j)) hb
  · have ha_lt := Nat.lt_of_le_of_ne (hb_j ▸ hab) ha_j
    have hj_gt := Nat.lt_of_le_of_lt ha ha_lt
    have hjm1_lt : j - 1 < j := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le lo) hj_gt) (d_true rfl)
    exact Nat.le_trans (hsort_hole a (j - 1) ha (Nat.le_sub_one_of_lt ha_lt)
      (Nat.le_trans (Nat.le_of_lt hjm1_lt) hj_le) ha_j (Nat.ne_of_lt hjm1_lt)) (hge_prev hj_gt)
  · exact hsort_hole a b ha hab hb ha_j hb_j

/-! ## 3. Counting-Sort Bucket / Prefix / Scatter Helpers -/

@[expose] public noncomputable def m7Bkt (lvl : List (BitVec 32)) (minL : Nat)
    (x : BitVec 32) : Nat :=
  (lvl[x.toNat / 2]?.getD 0#32).toNat - minL

@[expose] public noncomputable def m7BktCnt (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32)) (b : Nat) : Nat :=
  xs.countP (fun x => m7Bkt lvl minL x == b)

public theorem m7BktCnt_nil (lvl : List (BitVec 32)) (minL b : Nat) :
    m7BktCnt lvl minL [] b = 0 := rfl

public theorem m7BktCnt_append (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32)) (x : BitVec 32) (b : Nat) :
    m7BktCnt lvl minL (xs ++ [x]) b =
      m7BktCnt lvl minL xs b + (if b = m7Bkt lvl minL x then 1 else 0) := by
  simp only [m7BktCnt, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
  by_cases h : b = m7Bkt lvl minL x
  · subst h; simp only [beq_self_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_eq_true]

public theorem m7BktCnt_sum_range (lvl : List (BitVec 32)) (minL : Nat)
    (xs : List (BitVec 32)) (m : Nat) (hm : ∀ x ∈ xs, m7Bkt lvl minL x < m) :
    (List.range m).foldl (fun acc b => acc + m7BktCnt lvl minL xs b) 0 = xs.length := by
  induction xs with
  | nil =>
    have h0 : ∀ n init, (List.range n).foldl (fun acc (_ : Nat) => acc + 0) init = init := by
      intro n; induction n with
      | zero => intro init; rfl
      | succ k ihk => intro init; rw [List.range_succ, List.foldl_append]; exact ihk init
    exact h0 m 0
  | cons a t ih =>
    have ha := hm a (List.mem_cons_self ..)
    have hstep : ∀ n init,
        (List.range n).foldl (fun acc b =>
          acc + (m7BktCnt lvl minL t b + if m7Bkt lvl minL a == b then 1 else 0)) init =
        (List.range n).foldl (fun acc b => acc + m7BktCnt lvl minL t b) init +
          (if m7Bkt lvl minL a < n then 1 else 0) := by
      intro n; induction n with
      | zero => intro init; rfl
      | succ k ihk =>
        intro init; rw [List.range_succ, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]; rw [ihk init]
        by_cases h1 : m7Bkt lvl minL a = k
        · subst h1
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, beq_self_eq_true, Nat.lt_succ_self,
            Nat.add_assoc]
        · by_cases h2 : m7Bkt lvl minL a < k
          · simp only [h2, ↓reduceIte, Nat.lt_succ_of_lt h2, beq_eq_false_iff_ne.mpr h1,
              Bool.false_eq_true, Nat.add_zero]; rw [Nat.add_right_comm]
          · have h3 : ¬ m7Bkt lvl minL a < k + 1 := fun hlt => h2 (lt_of_lt_succ_ne hlt h1)
            simp only [h2, h3, ↓reduceIte, beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true,
              Nat.add_zero]
    have hcons : ∀ b, m7BktCnt lvl minL (a :: t) b =
        m7BktCnt lvl minL t b + (if m7Bkt lvl minL a == b then 1 else 0) :=
      fun b => by simp only [m7BktCnt, List.countP_cons]
    simp only [hcons]
    rw [hstep m 0, ih (fun x hx => hm x (List.mem_cons_of_mem a hx)),
      ite_eq_left_iff.mpr (fun h => absurd ha h), List.length_cons]

public theorem m7BktCnt_append_list (lvl : List (BitVec 32)) (minL : Nat)
    (xs ys : List (BitVec 32)) (b : Nat) :
    m7BktCnt lvl minL (xs ++ ys) b = m7BktCnt lvl minL xs b + m7BktCnt lvl minL ys b :=
  List.countP_append

public theorem m7BktCnt_le (lvl : List (BitVec 32)) (minL : Nat) (xs : List (BitVec 32))
    (b : Nat) : m7BktCnt lvl minL xs b ≤ xs.length := List.countP_le_length

@[expose] public noncomputable def m7PrefixStart (tot : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc b => acc + tot b) 1

public theorem m7PrefixStart_zero (tot : Nat → Nat) : m7PrefixStart tot 0 = 1 := rfl

public theorem m7PrefixStart_succ (tot : Nat → Nat) (b : Nat) :
    m7PrefixStart tot (b + 1) = m7PrefixStart tot b + tot b := by
  simp only [m7PrefixStart, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem m7PrefixStart_ge1 (tot : Nat → Nat) (b : Nat) : 1 ≤ m7PrefixStart tot b := by
  induction b with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [m7PrefixStart_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

public theorem m7PrefixStart_mono {tot : Nat → Nat} {a b : Nat} (h : a ≤ b) :
    m7PrefixStart tot a ≤ m7PrefixStart tot b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt))
        (m7PrefixStart_succ tot k ▸ Nat.le_add_right _ _)

public theorem m7PrefixStart_eq_sum {tot : Nat → Nat} {n : Nat} :
    m7PrefixStart tot n = 1 + (List.range n).foldl (fun acc b => acc + tot b) 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      m7PrefixStart_succ, ih, Nat.add_assoc]

@[expose] public noncomputable def m7FlatBkts (tmp : List (BitVec 32)) (spos epos : Nat → Nat)
    (span : Nat) : List (BitVec 32) :=
  (List.range span).flatMap (fun b => m7Slice tmp (spos b) (epos b))

public theorem m7FlatBkts_zero (tmp : List (BitVec 32)) (spos epos : Nat → Nat) :
    m7FlatBkts tmp spos epos 0 = [] := rfl

public theorem m7FlatBkts_succ (tmp : List (BitVec 32)) (spos epos : Nat → Nat) (b : Nat) :
    m7FlatBkts tmp spos epos (b + 1) =
      m7FlatBkts tmp spos epos b ++ m7Slice tmp (spos b) (epos b) := by
  simp only [m7FlatBkts, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

public theorem m7FlatBkts_nil (tmp : List (BitVec 32)) (spos epos : Nat → Nat) (span : Nat)
    (he : ∀ b < span, epos b ≤ spos b) : m7FlatBkts tmp spos epos span = [] := by
  induction span with
  | zero => rfl
  | succ k ih =>
    rw [m7FlatBkts_succ, ih (fun b hb => he b (Nat.lt_succ_of_lt hb)),
      m7Slice_nil _ (he k (Nat.lt_succ_self k)), List.append_nil]

public theorem m7FlatBkts_eq_slice (tmp : List (BitVec 32)) (spos : Nat → Nat) (span : Nat)
    (h0 : spos 0 = 1) (hmono : ∀ b < span, spos b ≤ spos (b + 1))
    (hle : spos span ≤ tmp.length) :
    m7FlatBkts tmp spos (fun b => spos (b + 1)) span = m7Slice tmp 1 (spos span) := by
  induction span with
  | zero => rw [m7FlatBkts_zero, h0, m7Slice_nil _ (Nat.le_refl 1)]
  | succ k ih =>
    have hsk_le := hmono k (Nat.lt_succ_self k)
    have h1_le_k : 1 ≤ spos k := by
      have hsub : ∀ j ≤ k, 1 ≤ spos j := by
        intro j; induction j with
        | zero => intro _; rw [h0]; exact Nat.le_refl _
        | succ j' ihj =>
            intro hj
            exact Nat.le_trans (ihj (Nat.le_trans (Nat.le_succ j') hj))
              (hmono j' (Nat.lt_of_lt_of_le (Nat.lt_succ_self j')
                (Nat.le_trans hj (Nat.le_succ k))))
      exact hsub k (Nat.le_refl k)
    rw [m7FlatBkts_succ, ih (fun b hb => hmono b (Nat.lt_succ_of_lt hb)) (Nat.le_trans hsk_le hle)]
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
    intro a b hab hb; induction b with
    | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_trans (Nat.le_succ k) hb))
          (hmono k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hb))
  have hlt_b0 : ∀ m ≤ b0, m7FlatBkts (tmp.set dst x) spos epos' m =
      m7FlatBkts tmp spos epos m := by
    intro m hm; induction m with
    | zero => rfl
    | succ k ih =>
      have hk := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      have hne : epos' k = epos k := ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_lt hk))
      have he_le := Nat.le_trans (he_hi k (Nat.lt_trans hk hb0))
        (Nat.le_trans (hs_mono hk (Nat.le_of_lt hb0)) (he_lo b0 hb0))
      rw [m7FlatBkts_succ, m7FlatBkts_succ, ih (Nat.le_of_lt hk), hne,
        m7Slice_set_outside _ _ (Or.inr he_le)]
  have hgo : ∀ m, b0 < m → m ≤ span →
      (m7FlatBkts (tmp.set dst x) spos epos' m).Perm (m7FlatBkts tmp spos epos m ++ [x]) := by
    intro m hbm hm; induction m with
    | zero => exact False.elim (Nat.not_lt_zero b0 hbm)
    | succ k ih =>
      by_cases hkb : k = b0
      · have he_end : epos' k = dst + 1 := ite_eq_left_iff.mpr (fun h => absurd hkb h)
        have hdst_lt :=
          Nat.lt_of_lt_of_le _hstep (Nat.le_trans (hs_mono hb0 (Nat.le_refl span)) hlen)
        rw [m7FlatBkts_succ, m7FlatBkts_succ, hlt_b0 k (Nat.le_of_eq hkb), he_end, hkb,
          m7Slice_set_end tmp x (he_lo b0 hb0) hdst_lt, List.append_assoc]
      · have hk_gt := lt_of_lt_succ_ne hbm (Ne.symm hkb)
        have ihk := ih hk_gt (Nat.le_trans (Nat.le_succ k) hm)
        have hne : epos' k = epos k := ite_eq_right_iff.mpr (fun h => absurd h hkb)
        have hdst_lt := Nat.lt_of_lt_of_le _hstep (hs_mono hk_gt (Nat.le_trans (Nat.le_succ k) hm))
        rw [m7FlatBkts_succ, m7FlatBkts_succ, hne, m7Slice_set_outside _ _ (Or.inl hdst_lt)]
        exact (ihk.append_right _).trans (by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm)
  exact hgo span hb0 (Nat.le_refl span)

public theorem m7_find_bkt {tot : Nat → Nat} {span p : Nat} (hp0 : 1 ≤ p)
    (hp1 : p < m7PrefixStart tot span) :
    ∃ b < span, m7PrefixStart tot b ≤ p ∧ p < m7PrefixStart tot (b + 1) := by
  induction span with
  | zero => exact False.elim (Nat.not_lt_of_ge hp0 hp1)
  | succ k ih =>
    by_cases hpk : p < m7PrefixStart tot k
    · obtain ⟨b, hb1, hb2, hb3⟩ := ih hpk; exact ⟨b, Nat.lt_succ_of_lt hb1, hb2, hb3⟩
    · exact ⟨k, Nat.lt_succ_self k, Nat.le_of_not_lt hpk, hp1⟩

public theorem m7_bucket_lvl_le {lvl : List (BitVec 32)} {minL span n : Nat}
    {tot : Nat → Nat} {tmp : List (BitVec 32)}
    (hs1 : m7PrefixStart tot span = n)
    (hm_min : ∀ k, 1 ≤ k → k < n → minL ≤ (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hm_bkt : ∀ b < span, ∀ p, m7PrefixStart tot b ≤ p → p < m7PrefixStart tot (b + 1) →
      m7Bkt lvl minL (tmp[p]?.getD 0#32) = b) :
    ∀ i j, 1 ≤ i → i ≤ j → j < n → sortLvlAt lvl tmp i ≤ sortLvlAt lvl tmp j := by
  intro i j hi1 hij hj
  have hi_n := Nat.lt_of_le_of_lt hij hj; have hj1 := Nat.le_trans hi1 hij
  obtain ⟨bi, hbi_lt, hbi_lo, hbi_hi⟩ := m7_find_bkt (tot := tot) (span := span) hi1 (hs1 ▸ hi_n)
  obtain ⟨bj, hbj_lt, hbj_lo, hbj_hi⟩ := m7_find_bkt (tot := tot) (span := span) hj1 (hs1 ▸ hj)
  have hbi_le_bj : bi ≤ bj := Nat.le_of_not_lt fun hgt =>
    Nat.not_lt_of_ge (Nat.le_trans (m7PrefixStart_mono hgt) (Nat.le_trans hbi_lo hij)) hbj_hi
  have hi_b := hm_bkt bi hbi_lt i hbi_lo hbi_hi; have hj_b := hm_bkt bj hbj_lt j hbj_lo hbj_hi
  dsimp only [m7Bkt] at hi_b hj_b; dsimp only [sortLvlAt]
  have h1 := Nat.add_le_add_left (hi_b.symm ▸ hj_b.symm ▸ hbi_le_bj) minL
  rwa [Nat.add_sub_of_le (hm_min i hi1 hi_n), Nat.add_sub_of_le (hm_min j hj1 hj)] at h1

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
  refine ⟨Nat.le_refl _, h1, Nat.le_refl _, h2, by rw [Nat.sub_self, Nat.add_zero], ?_,
    fun _ _ ha hab hb => False.elim (Nat.not_lt_of_ge (Nat.le_trans ha hab) hb),
    fun _ ha hb => absurd hb (Nat.not_lt_of_ge ha)⟩
  rw [m7Slice_nil _ (Nat.le_refl _), m7Slice_nil _ (Nat.le_refl _), m7Slice_nil _ (Nat.le_refl _)]
  exact List.Perm.refl _

public theorem s7MInv_step0 {lvl t h : List (BitVec 32)} {lo mid hi i0 i1 dst : Nat}
    {v : BitVec 32} (hinv : s7MInv lvl t h lo mid hi i0 i1 dst) (hi0 : i0 < mid)
    (hht : hi ≤ t.length) (hhh : hi ≤ h.length) (hv : t[i0]? = some v)
    (hr0 : ∀ a b, lo ≤ a → a ≤ b → b < mid → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hr1 : ∀ a b, mid ≤ a → a ≤ b → b < hi → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hle : i1 < hi → sortLvlAt lvl t i0 ≤ sortLvlAt lvl t i1) :
    s7MInv lvl t (h.set dst v) lo mid hi (i0 + 1) i1 (dst + 1) := by
  obtain ⟨h1, _, h3, h4, h5, hperm, hsort, hbd⟩ := hinv
  have hdst_lo : lo ≤ dst := h5 ▸ Nat.le_trans h1 (Nat.le_add_right i0 _)
  have hdst : dst < hi :=
    h5 ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi0 _) (by rw [Nat.add_sub_of_le h3]; exact h4)
  have hi0_t := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi0 (Nat.le_trans h3 h4)) hht
  have hdst_h := Nat.lt_of_lt_of_le hdst hhh
  have hkd : sortLvlAt lvl (h.set dst v) dst = sortLvlAt lvl t i0 :=
    sortLvlAt_of_eq ((List.getElem?_set_self hdst_h).trans hv.symm)
  have hkne : ∀ a, a ≠ dst → sortLvlAt lvl (h.set dst v) a = sortLvlAt lvl h a :=
    fun a ha => sortLvlAt_of_eq (List.getElem?_set_ne (Ne.symm ha))
  refine ⟨Nat.le_trans h1 (Nat.le_succ i0), hi0, h3, h4, by rw [h5, Nat.add_right_comm], ?_, ?_, ?_⟩
  · have hv' : t[i0]'hi0_t = v := Option.some.inj ((List.getElem?_eq_getElem hi0_t).symm.trans hv)
    rw [m7Slice_set_end _ _ hdst_lo hdst_h, m7Slice_append_succ _ h1 hi0_t, hv']
    refine (hperm.append_right [v]).trans ?_
    rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  · intro a b ha hab hb
    by_cases hbd' : b = dst
    · rw [hbd', hkd]; by_cases had : a = dst
      · rw [had, hkd]; exact Nat.le_refl _
      · rw [hkne a had]
        exact (hbd a ha (Nat.lt_of_le_of_ne (hbd' ▸ hab) had)).1 i0 (Nat.le_refl _) hi0
    · have hb_lt := lt_of_lt_succ_ne hb hbd'
      rw [hkne a (Nat.ne_of_lt (Nat.lt_of_le_of_lt hab hb_lt)), hkne b hbd']
      exact hsort a b ha hab hb_lt
  · intro a ha hadst
    by_cases had : a = dst
    · rw [had, hkd]
      exact ⟨fun k hk1 hk2 => hr0 i0 k h1 (Nat.le_of_lt hk1) hk2,
        fun k hk1 hk2 => Nat.le_trans (hle (Nat.lt_of_le_of_lt hk1 hk2)) (hr1 i1 k h3 hk1 hk2)⟩
    · rw [hkne a had]; have hb := hbd a ha (lt_of_lt_succ_ne hadst had)
      exact ⟨fun k hk1 hk2 => hb.1 k (Nat.le_of_lt hk1) hk2, hb.2⟩

public theorem s7MInv_step1 {lvl t h : List (BitVec 32)} {lo mid hi i0 i1 dst : Nat}
    {v : BitVec 32} (hinv : s7MInv lvl t h lo mid hi i0 i1 dst) (hi1 : i1 < hi)
    (hht : hi ≤ t.length) (hhh : hi ≤ h.length) (hv : t[i1]? = some v)
    (hr0 : ∀ a b, lo ≤ a → a ≤ b → b < mid → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hr1 : ∀ a b, mid ≤ a → a ≤ b → b < hi → sortLvlAt lvl t a ≤ sortLvlAt lvl t b)
    (hle : i0 < mid → sortLvlAt lvl t i1 ≤ sortLvlAt lvl t i0) :
    s7MInv lvl t (h.set dst v) lo mid hi i0 (i1 + 1) (dst + 1) := by
  obtain ⟨h1, h2, h3, _, h5, hperm, hsort, hbd⟩ := hinv
  have hdst_lo : lo ≤ dst := h5 ▸ Nat.le_trans h1 (Nat.le_add_right i0 _)
  have hdst : dst < hi :=
    h5 ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right h2 _) (by rw [Nat.add_sub_of_le h3]; exact hi1)
  have hi1_t := Nat.lt_of_lt_of_le hi1 hht; have hdst_h := Nat.lt_of_lt_of_le hdst hhh
  have hkd : sortLvlAt lvl (h.set dst v) dst = sortLvlAt lvl t i1 :=
    sortLvlAt_of_eq ((List.getElem?_set_self hdst_h).trans hv.symm)
  have hkne : ∀ a, a ≠ dst → sortLvlAt lvl (h.set dst v) a = sortLvlAt lvl h a :=
    fun a ha => sortLvlAt_of_eq (List.getElem?_set_ne (Ne.symm ha))
  refine ⟨h1, h2, Nat.le_trans h3 (Nat.le_succ i1), hi1,
    by rw [h5, Nat.sub_add_comm h3, Nat.add_assoc], ?_, ?_, ?_⟩
  · have hv' : t[i1]'hi1_t = v := Option.some.inj ((List.getElem?_eq_getElem hi1_t).symm.trans hv)
    rw [m7Slice_set_end _ _ hdst_lo hdst_h, m7Slice_append_succ _ h3 hi1_t, hv',
      ← List.append_assoc]; exact hperm.append_right [v]
  · intro a b ha hab hb
    by_cases hbd' : b = dst
    · rw [hbd', hkd]; by_cases had : a = dst
      · rw [had, hkd]; exact Nat.le_refl _
      · rw [hkne a had]
        exact (hbd a ha (Nat.lt_of_le_of_ne (hbd' ▸ hab) had)).2 i1 (Nat.le_refl _) hi1
    · have hb_lt := lt_of_lt_succ_ne hb hbd'
      rw [hkne a (Nat.ne_of_lt (Nat.lt_of_le_of_lt hab hb_lt)), hkne b hbd']
      exact hsort a b ha hab hb_lt
  · intro a ha hadst
    by_cases had : a = dst
    · rw [had, hkd]
      exact ⟨fun k hk1 hk2 => Nat.le_trans (hle (Nat.lt_of_le_of_lt hk1 hk2)) (hr0 i0 k h1 hk1 hk2),
        fun k hk1 hk2 => hr1 i1 k h3 (Nat.le_of_lt hk1) hk2⟩
    · rw [hkne a had]; have hb := hbd a ha (lt_of_lt_succ_ne hadst had)
      exact ⟨hb.1, fun k hk1 hk2 => hb.2 k (Nat.le_of_lt hk1) hk2⟩

public theorem s7MInv_final {lvl t h : List (BitVec 32)} {lo mid hi dst : Nat}
    (hinv : s7MInv lvl t h lo mid hi mid hi dst) (hht : hi ≤ t.length) :
    dst = hi ∧ (m7Slice h lo hi).Perm (m7Slice t lo hi) ∧
    (∀ a b, lo ≤ a → a ≤ b → b < hi → sortLvlAt lvl h a ≤ sortLvlAt lvl h b) := by
  obtain ⟨h1, _, h3, _, h5, hperm, hsort, _⟩ := hinv
  have hd : dst = hi := h5.trans (Nat.add_sub_of_le h3); subst hd
  exact ⟨rfl, m7Slice_append_slice t h1 h3 hht ▸ hperm, hsort⟩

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
  have h1_lo : 1 ≤ lo := hlo ▸ Nat.le_add_right 1 _
  have hrun : ∀ {q base a b}, lo ≤ base → base = 1 + q * w →
      base ≤ a → a ≤ b → b < base + w → b < N → sortLvlAt lvl t a ≤ sortLvlAt lvl t b :=
    fun {q base a b} hlb hbq ha hab hb hbN => by
      have h1b : 1 ≤ base := Nat.le_trans h1_lo hlb
      have hsb : base - 1 = q * w := by rw [hbq, Nat.add_sub_cancel_left]
      have hlt : ∀ {x}, base ≤ x → x < base + w → x - 1 < q * w + w := fun hx1 hx2 =>
        Nat.sub_lt_left_of_lt_add (Nat.le_trans h1b hx1)
          (by rw [← Nat.add_assoc, ← hbq]; exact hx2)
      refine hsuf a b (Nat.le_trans hlb ha) hab hbN ?_
      rw [s7_div_eq (q := q) (hsb ▸ Nat.sub_le_sub_right ha 1) (hlt ha (Nat.lt_of_le_of_lt hab hb)),
        s7_div_eq (q := q) (hsb ▸ Nat.sub_le_sub_right (Nat.le_trans ha hab) 1)
          (hlt (Nat.le_trans ha hab) hb)]
  refine ⟨fun a b ha hab hb => hrun (q := 2 * B) (Nat.le_refl _) (by rw [hlo, Nat.mul_assoc]) ha hab
      (Nat.lt_of_lt_of_le hb (Nat.min_le_left _ _)) (Nat.lt_of_lt_of_le hb (Nat.min_le_right _ _)),
    fun a b ha hab hb => ?_⟩
  have hbN := Nat.lt_of_lt_of_le hb (Nat.min_le_right _ _)
  have hlt : lo + w < N := Nat.lt_of_not_ge fun hge =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.min_eq_right hge ▸ ha) hab) hbN
  rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at ha
  exact hrun (q := 2 * B + 1) (Nat.le_add_right lo w) (by rw [hlo, Nat.add_mul, Nat.mul_assoc,
    Nat.one_mul, Nat.add_assoc]) ha hab
    (by rw [Nat.add_assoc, ← Nat.two_mul]; exact Nat.lt_of_lt_of_le hb (Nat.min_le_left _ _)) hbN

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
  have hw2 : 0 < 2 * w := Nat.mul_pos (d_true rfl) hw
  have hsub_lo : lo - 1 = B * (2 * w) := by
    rw [hlo, Nat.add_sub_cancel_left, Nat.mul_left_comm B 2 w]
  constructor
  · intro i j hi hij hj hdiv
    rcases Nat.lt_or_ge j lo with hjlo | hjlo
    · rw [sortLvlAt_of_eq (hout i (Or.inl (Nat.lt_of_le_of_lt hij hjlo))),
        sortLvlAt_of_eq (hout j (Or.inl hjlo))]
      exact hpre i j hi hij hjlo hdiv
    · rcases Nat.lt_or_ge i lo with hilo | hilo
      · have hA : (i - 1) / (2 * w) < B := by
          rw [Nat.div_lt_iff_lt_mul hw2, ← hsub_lo]; exact Nat.sub_lt_sub_right hi hilo
        have hB : B ≤ (j - 1) / (2 * w) := by
          rw [Nat.le_div_iff_mul_le hw2, ← hsub_lo]; exact Nat.sub_le_sub_right hjlo 1
        exact False.elim (Nat.not_lt_of_ge hB (hdiv ▸ hA))
      · exact hsort i j hilo hij hj
  · intro i j hi hij hj hdiv
    rw [sortLvlAt_of_eq (hout i (Or.inr hi)),
      sortLvlAt_of_eq (hout j (Or.inr (Nat.le_trans hi hij)))]
    have hlo_i : lo ≤ i := by
      rcases Nat.le_total (lo + 2 * w) N with h | h
      · exact Nat.le_trans (Nat.le_add_right lo _) (Nat.min_eq_left h ▸ hi)
      · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.min_eq_right h ▸ hi) hij) hj)
    exact hsuf i j hlo_i hij hj hdiv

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
    ∀ k, minLvlRange lvl tmp k ≤ maxLvlRange lvl tmp k := by
  intro k; induction k with
  | zero => exact Nat.le_refl _
  | succ k1 ih =>
      rcases k1 with _ | _ | k3
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans ih (Nat.le_max_left _ _))

public theorem maxLvlRange_lt_pow32 (lvl tmp : List (BitVec 32)) :
    ∀ k, maxLvlRange lvl tmp k < 2 ^ 32 := by
  intro k; induction k with
  | zero => exact (lvl[(tmp[1]?.getD 0#32).toNat / 2]?.getD 0#32).isLt
  | succ k1 ih =>
      rcases k1 with _ | _ | k3
      · exact (lvl[(tmp[1]?.getD 0#32).toNat / 2]?.getD 0#32).isLt
      · exact (lvl[(tmp[1]?.getD 0#32).toNat / 2]?.getD 0#32).isLt
      · exact Nat.max_lt.mpr ⟨ih, (lvl[(tmp[k3 + 2]?.getD 0#32).toNat / 2]?.getD 0#32).isLt⟩

public theorem mem_min_maxLvlRange (lvl tmp : List (BitVec 32)) :
    ∀ k, 2 ≤ k → ∀ j, 1 ≤ j → j < k →
      minLvlRange lvl tmp k ≤ sortLvlAt lvl tmp j ∧
      sortLvlAt lvl tmp j ≤ maxLvlRange lvl tmp k := by
  intro k; induction k with
  | zero => intro hk; exact False.elim (Nat.not_lt_zero _ hk)
  | succ k1 ih =>
      rcases k1 with _ | _ | k3
      · intro hk; exact False.elim (Nat.not_le_of_lt (d_true rfl) hk)
      · intro _ j hj1 hj2
        rw [Nat.le_antisymm (Nat.le_of_lt_succ hj2) hj1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · intro _ j hj1 hj2
        by_cases hjk : j = k3 + 2
        · subst hjk; exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩
        · have hj := ih (Nat.le_add_left 2 k3) j hj1 (lt_of_lt_succ_ne hj2 hjk)
          exact ⟨Nat.le_trans (Nat.min_le_left _ _) hj.1, Nat.le_trans hj.2 (Nat.le_max_left _ _)⟩

public theorem sortLvlSpan_eq1_sorted {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht : 2 ≤ tlen) (hs : sortLvlSpan lvl tmp tlen = 1) :
    ∀ a b, 1 ≤ a → a ≤ b → b < tlen → sortLvlAt lvl tmp a ≤ sortLvlAt lvl tmp b := by
  intro a b ha hab hb
  have h1 := mem_min_maxLvlRange lvl tmp tlen ht a ha (Nat.lt_of_le_of_lt hab hb)
  have h2 := mem_min_maxLvlRange lvl tmp tlen ht b (Nat.le_trans ha hab) hb
  exact Nat.le_trans h1.2 (Nat.le_trans (Nat.sub_eq_zero_iff_le.mp
    (Nat.add_right_cancel (hs : _ + 1 = 0 + 1))) h2.1)

public theorem m7BktCnt_lt_succ {lvl tmp : List (BitVec 32)} {minL k tlen b0 : Nat}
    (hk1 : 1 ≤ k) (hk2 : k < tlen) (ht : tlen ≤ tmp.length)
    (hb0 : b0 = m7Bkt lvl minL (tmp[k]'(Nat.lt_of_lt_of_le hk2 ht))) :
    m7BktCnt lvl minL (m7Slice tmp 1 k) b0 + 1 ≤ m7BktCnt lvl minL (m7Slice tmp 1 tlen) b0 := by
  have hkt := Nat.lt_of_lt_of_le hk2 ht
  have hsp : m7Slice tmp 1 tlen =
      m7Slice tmp 1 k ++ [tmp[k]'hkt] ++ m7Slice tmp (k + 1) tlen := by
    rw [← m7Slice_append_succ tmp hk1 hkt,
      m7Slice_append_slice tmp (Nat.le_trans hk1 (Nat.le_succ k)) hk2 ht]
  rw [hsp, m7BktCnt_append_list, m7BktCnt_append_list,
    show m7BktCnt lvl minL [tmp[k]'hkt] b0 = 1 by
      simp only [m7BktCnt, List.countP_cons, List.countP_nil, hb0, beq_self_eq_true, ↓reduceIte]]
  exact Nat.le_add_right _ _

public theorem m7BktCnt_mono_prefix {lvl tmp : List (BitVec 32)} {minL k tlen : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ tlen) (ht : tlen ≤ tmp.length) (b : Nat) :
    m7BktCnt lvl minL (m7Slice tmp 1 k) b ≤ m7BktCnt lvl minL (m7Slice tmp 1 tlen) b := by
  rw [← m7Slice_append_slice tmp hk1 hk2 ht, m7BktCnt_append_list]; exact Nat.le_add_right _ _

public theorem m7Bkt_lt_span {lvl tmp : List (BitVec 32)} {tlen k : Nat}
    (ht2 : 2 ≤ tlen) (hk1 : 1 ≤ k) (hk2 : k < tlen) (ht : tlen ≤ tmp.length) :
    minLvlRange lvl tmp tlen ≤
      (lvl[(tmp[k]'(Nat.lt_of_lt_of_le hk2 ht)).toNat / 2]?.getD 0#32).toNat ∧
    m7Bkt lvl (minLvlRange lvl tmp tlen) (tmp[k]'(Nat.lt_of_lt_of_le hk2 ht)) <
      sortLvlSpan lvl tmp tlen := by
  have hmm := mem_min_maxLvlRange lvl tmp tlen ht2 k hk1 hk2
  dsimp only [sortLvlAt] at hmm
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk2 ht), Option.getD_some] at hmm
  exact ⟨hmm.1, Nat.lt_succ_of_le (Nat.sub_le_sub_right hmm.2 _)⟩

public theorem m7Bkt_lt_span_mem {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    ∀ x ∈ m7Slice tmp 1 tlen,
      m7Bkt lvl (minLvlRange lvl tmp tlen) x < sortLvlSpan lvl tmp tlen := by
  intro x hx; obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
  have hj_lt : 1 + j < tlen := lt_of_le_sub_lt (m7Slice_len_eq tmp ht ▸ hj)
  rw [← hxj, m7Slice_getElem tmp hj]
  exact (m7Bkt_lt_span ht2 (Nat.le_add_right 1 j) hj_lt ht).2

public theorem m7PrefixStart_bkt_span {lvl tmp : List (BitVec 32)} {tlen : Nat}
    (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen))
      (sortLvlSpan lvl tmp tlen) = tlen := by
  rw [m7PrefixStart_eq_sum,
    m7BktCnt_sum_range lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)
      (sortLvlSpan lvl tmp tlen) (m7Bkt_lt_span_mem ht2 ht),
    m7Slice_len_eq tmp ht, Nat.add_sub_of_le (Nat.le_trans (d_true rfl) ht2)]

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

public theorem countScatInv_init {tmp lvl wsort sh : List (BitVec 32)} {tlen mv span : Nat}
    (hlen : sh.length = wsort.length) (hslice : m7Slice sh 1 tlen = m7Slice tmp 1 tlen)
    (ht2 : 2 ≤ tlen) (_ht : tlen ≤ tmp.length)
    (hsh : ∀ b < span, (sh[mv + b]?.getD 0#32).toNat =
      m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen)) b) :
    CountScatInv tmp lvl wsort tmp sh tlen mv (minLvlRange lvl tmp tlen) span 1 := by
  have h11 : m7Slice tmp 1 1 = [] := m7Slice_nil tmp (Nat.le_refl 1)
  have hcnt0 : ∀ b, m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 1) b = 0 :=
    fun b => by rw [h11, m7BktCnt_nil]
  refine ⟨rfl, hlen, hslice, rfl, fun _ _ => rfl, Nat.le_refl 1, Nat.le_trans (d_true rfl) ht2,
    fun b hb => by rw [hcnt0 b, Nat.add_zero]; exact hsh b hb,
    by rw [m7FlatBkts_nil _ _ _ _ (fun b _ => by rw [hcnt0 b]; exact Nat.le_refl _), h11],
    fun b _ p hp1 hp2 => by
      rw [hcnt0 b, Nat.add_zero] at hp2; exact False.elim (Nat.not_lt_of_ge hp1 hp2)⟩

public theorem countScatInv_step {tmp lvl wsort tmpS sh : List (BitVec 32)}
    {tlen mv span k : Nat}
    (hS : CountScatInv tmp lvl wsort tmpS sh tlen mv (minLvlRange lvl tmp tlen) span k)
    (hspan : span = sortLvlSpan lvl tmp tlen)
    (hk : k < tlen) (ht2 : 2 ≤ tlen) (htl : tlen ≤ mv) (htmv : mv ≤ tmp.length)
    (hmv32 : mv < 2 ^ 32) (hsmv : span ≤ mv) (hw : 2 * mv ≤ wsort.length) :
    let minL := minLvlRange lvl tmp tlen
    let x := tmp[k]'(Nat.lt_of_lt_of_le hk (Nat.le_trans htl htmv))
    let b0 := m7Bkt lvl minL x
    let tot := m7BktCnt lvl minL (m7Slice tmp 1 tlen)
    let dst := m7PrefixStart tot b0 + m7BktCnt lvl minL (m7Slice tmp 1 k) b0
    CountScatInv tmp lvl wsort (tmpS.set dst x) (sh.set (mv + b0) (BitVec.ofNat 32 (dst + 1)))
      tlen mv minL span (k + 1) := by
  intro minL x b0 tot dst
  have htmp_len := Nat.le_trans htl htmv; have hk_len := Nat.lt_of_lt_of_le hk htmp_len
  have hb0_lt : b0 < span := hspan ▸ (m7Bkt_lt_span ht2 hS.k_ge1 hk htmp_len).2
  have hstep : dst < m7PrefixStart tot (b0 + 1) :=
    m7PrefixStart_succ tot b0 ▸ Nat.add_lt_add_left (m7BktCnt_lt_succ hS.k_ge1 hk htmp_len rfl) _
  have hs_end : m7PrefixStart tot span = tlen :=
    hspan ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 htmp_len
  have hdst_ge1 : 1 ≤ dst := Nat.le_trans (m7PrefixStart_ge1 tot b0) (Nat.le_add_right _ _)
  have hdst_lt : dst < tlen :=
    Nat.lt_of_lt_of_le hstep (hs_end ▸ m7PrefixStart_mono (tot := tot) hb0_lt)
  have hdst_len : dst < tmpS.length := hS.tmp_len.symm ▸ Nat.lt_of_lt_of_le hdst_lt htmp_len
  have hsh_len : mv + b0 < sh.length := hS.sh_len.symm ▸
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hb0_lt hsmv) mv)
      (Nat.two_mul mv ▸ hw)
  have hcnt_step : ∀ b, m7BktCnt lvl minL (m7Slice tmp 1 (k + 1)) b =
      (if b = b0 then m7BktCnt lvl minL (m7Slice tmp 1 k) b + 1
       else m7BktCnt lvl minL (m7Slice tmp 1 k) b) := fun b => by
    rw [m7Slice_append_succ tmp hS.k_ge1 hk_len, m7BktCnt_append_list]
    by_cases hbb : b = b0
    · subst hbb
      simp only [m7BktCnt, List.countP_cons, List.countP_nil, b0, x, beq_self_eq_true, ↓reduceIte]
    · have hne : m7Bkt lvl minL (tmp[k]'hk_len) ≠ b := Ne.symm hbb
      have h0 : m7BktCnt lvl minL [tmp[k]'hk_len] b = 0 := by
        rw [m7BktCnt, List.countP_cons, List.countP_nil, beq_eq_false_iff_ne.mpr hne]; rfl
      rw [h0, Nat.add_zero, ite_eq_right_iff.mpr (fun h => absurd h hbb)]
  refine ⟨by rw [List.length_set, hS.tmp_len], by rw [List.length_set, hS.sh_len],
    by rw [m7Slice_set_outside _ _ (Or.inr (Nat.le_trans htl (Nat.le_add_right mv b0))),
      hS.sh_slice],
    by rw [List.getElem?_set_ne (Nat.ne_of_gt hdst_ge1), hS.head],
    fun q hq => by
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hdst_lt hq)), hS.tail q hq],
    Nat.le_trans hS.k_ge1 (Nat.le_succ k), hk, ?_, ?_, ?_⟩
  · intro b hb; by_cases hbb : b = b0
    · subst hbb
      rw [List.getElem?_set_self hsh_len, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hdst_lt htl) hmv32),
        hcnt_step b0, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact Nat.add_assoc _ _ 1
    · rw [List.getElem?_set_ne (fun h => hbb (Nat.add_left_cancel h).symm), hS.sh_bkt b hb,
        hcnt_step b, ite_eq_right_iff.mpr (fun heq => absurd heq hbb)]
  · have hscat := m7FlatBkts_scatter tmpS (m7PrefixStart tot)
      (fun b => m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 k) b)
      span b0 x hb0_lt (m7PrefixStart_zero tot)
      (fun b _ => m7PrefixStart_succ tot b ▸ Nat.le_add_right _ _)
      (fun _ _ => Nat.le_add_right _ _)
      (fun b _ => m7PrefixStart_succ tot b ▸ Nat.add_le_add_left
        (m7BktCnt_mono_prefix (lvl := lvl) (tmp := tmp) hS.k_ge1 hS.k_le htmp_len b) _)
      hstep (by rw [hs_end, hS.tmp_len]; exact htmp_len)
    have heq_fn : (fun b => m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 (k + 1)) b) =
        (fun b => if b = b0 then m7PrefixStart tot b0 + m7BktCnt lvl minL (m7Slice tmp 1 k) b0 + 1
         else m7PrefixStart tot b + m7BktCnt lvl minL (m7Slice tmp 1 k) b) := by
      funext b; rw [hcnt_step b]
      by_cases hbb : b = b0
      · subst hbb; simp only [↓reduceIte, Nat.add_assoc]
      · simp only [hbb, ↓reduceIte]
    rw [heq_fn, m7Slice_append_succ tmp hS.k_ge1 hk_len]
    exact hscat.trans (List.Perm.append_right [x] hS.perm)
  · intro b hb p hp1 hp2; rw [hcnt_step b] at hp2
    by_cases hbb : b = b0
    · subst hbb; simp only [↓reduceIte] at hp2
      by_cases hpd : p = dst
      · subst hpd; rw [List.getElem?_set_self hdst_len, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hpd)]
        exact hS.bkt_ok b0 hb p hp1 (lt_of_lt_succ_ne hp2 hpd)
    · simp only [hbb, ↓reduceIte] at hp2
      have hne : dst ≠ p := by
        by_cases hblt : b < b0
        · have h1 := m7PrefixStart_succ tot b ▸ Nat.add_le_add_left
            (m7BktCnt_mono_prefix (lvl := lvl) (tmp := tmp) (minL := minL)
              hS.k_ge1 hS.k_le htmp_len b) (m7PrefixStart tot b)
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hp2
            (Nat.le_trans h1 (Nat.le_trans (m7PrefixStart_mono hblt) (Nat.le_add_right _ _))))
        · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hstep
            (Nat.le_trans (m7PrefixStart_mono
              (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hblt) (Ne.symm hbb))) hp1))
      rw [List.getElem?_set_ne hne]; exact hS.bkt_ok b hb p hp1 hp2

public theorem countScatInv_final {tmp lvl wsort tmpS sh : List (BitVec 32)}
    {tlen mv span : Nat}
    (hS : CountScatInv tmp lvl wsort tmpS sh tlen mv (minLvlRange lvl tmp tlen) span tlen)
    (hspan : span = sortLvlSpan lvl tmp tlen) (ht2 : 2 ≤ tlen) (ht : tlen ≤ tmp.length) :
    (m7Slice tmpS 1 tlen).Perm (m7Slice tmp 1 tlen) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j < tlen → sortLvlAt lvl tmpS i ≤ sortLvlAt lvl tmpS j) := by
  have h1 := hS.perm
  have hs_end : m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen))
      span = tlen := hspan ▸ m7PrefixStart_bkt_span (lvl := lvl) ht2 ht
  have heq_ep : (fun b => m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen)
        (m7Slice tmp 1 tlen)) b +
      m7BktCnt lvl (minLvlRange lvl tmp tlen) (m7Slice tmp 1 tlen) b) =
      (fun b => m7PrefixStart (m7BktCnt lvl (minLvlRange lvl tmp tlen)
        (m7Slice tmp 1 tlen)) (b + 1)) := funext fun b => (m7PrefixStart_succ _ b).symm
  rw [heq_ep, m7FlatBkts_eq_slice tmpS _ span (m7PrefixStart_zero _)
    (fun b _ => m7PrefixStart_succ _ b ▸ Nat.le_add_right _ _)
    (by rw [hs_end, hS.tmp_len]; exact ht), hs_end] at h1
  refine ⟨h1, m7_bucket_lvl_le hs_end ?_ (fun b hb p hp1 hp2 => by
    rw [m7PrefixStart_succ] at hp2; exact hS.bkt_ok b hb p hp1 hp2)⟩
  intro k hk1 hk2
  obtain ⟨j, hj1, hj2, hjq⟩ :=
    (m7Slice_perm_bij h1 (by rw [hS.tmp_len]; exact ht) ht).1 k hk1 hk2
  rw [hjq, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj2 ht), Option.getD_some]
  exact (m7Bkt_lt_span (lvl := lvl) ht2 hj1 hj2 ht).1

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
    (hlen : sh.length = wlen) (hn : 1 < n) : MergeOuterInv tmp lvl tmp sh wlen tlen n 1 := by
  refine ⟨rfl, hlen, Nat.le_refl 1, Nat.lt_of_lt_of_le hn (Nat.two_mul n ▸ Nat.le_add_right n n),
    List.Perm.refl _, rfl, fun _ _ => rfl, fun i j hi hij _ hdiv => ?_⟩
  rw [Nat.div_one, Nat.div_one] at hdiv
  rw [sub1_eq_implies_eq hi (Nat.le_trans hi hij) hdiv]; exact Nat.le_refl _

public theorem mergeOuterInv_final {tmp lvl tmpW shW : List (BitVec 32)} {wlen tlen n w : Nat}
    (hW : MergeOuterInv tmp lvl tmpW shW wlen tlen n w) (hn_eq : n = tlen - 1) (hnw : n ≤ w) :
    ∀ i j, 1 ≤ i → i ≤ j → j < tlen → sortLvlAt lvl tmpW i ≤ sortLvlAt lvl tmpW j := by
  intro i j hi hij hj
  have hj_sub := Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right (Nat.le_trans hi hij) hj) (hn_eq ▸ hnw)
  refine hW.runs i j hi hij hj ?_
  rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hij 1) hj_sub),
    Nat.div_eq_of_lt hj_sub]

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
  ⟨hW.tmp_len, hW.sh_len, Nat.le_refl 1,
    fun _ => by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero], ht1, hW.perm, hW.head, hW.tail,
    fun _ _ hi hij hj _ => False.elim (Nat.not_lt_of_ge (Nat.le_trans hi hij) hj), hW.runs⟩

public theorem mergeLoInv_exit {tmp lvl tmpL shL : List (BitVec 32)} {wlen tlen n w lo B : Nat}
    (hL : MergeLoInv tmp lvl tmpL shL wlen tlen w lo B)
    (hw1 : 1 ≤ w) (hw_lt : w < n) (hle : tlen ≤ lo) :
    MergeOuterInv tmp lvl tmpL shL wlen tlen n (2 * w) := by
  have hlo : lo = tlen := Nat.le_antisymm hL.lo_le hle
  exact ⟨hL.tmp_len, hL.sh_len, Nat.le_trans hw1 (Nat.two_mul w ▸ Nat.le_add_right w w),
    Nat.mul_lt_mul_of_pos_left hw_lt (d_true rfl), hL.perm, hL.head, hL.tail,
    fun i j hi hij hj hdiv => hL.pre i j hi hij (hlo ▸ hj) hdiv⟩

public theorem mergeLoInv_step {tmp lvl tmpL tmpC shC : List (BitVec 32)}
    {wlen tlen w lo B : Nat}
    (hL : MergeLoInv tmp lvl tmpL shC wlen tlen w lo B)
    (hw1 : 1 ≤ w) (hlo_lt : lo < tlen) (ht : tlen ≤ tmp.length)
    (hlenC : tmpC.length = tmp.length) (hshC : shC.length = wlen)
    (hout : ∀ q, (q < lo ∨ min (lo + 2 * w) tlen ≤ q) → tmpC[q]? = tmpL[q]?)
    (hperm : (m7Slice tmpC lo (min (lo + 2 * w) tlen)).Perm
      (m7Slice tmpL lo (min (lo + 2 * w) tlen)))
    (hsort : ∀ a b, lo ≤ a → a ≤ b → b < min (lo + 2 * w) tlen →
      sortLvlAt lvl tmpC a ≤ sortLvlAt lvl tmpC b) :
    MergeLoInv tmp lvl tmpC shC wlen tlen w (min (lo + 2 * w) tlen) (B + 1) := by
  have hst := s7_pass_step hw1 (hL.lo_eq hlo_lt) hL.pre hL.suf hout hsort
  have hlo_min : lo ≤ min (lo + 2 * w) tlen :=
    Nat.le_min.mpr ⟨Nat.le_add_right lo _, Nat.le_of_lt hlo_lt⟩
  have hmin_le := Nat.min_le_right (lo + 2 * w) tlen
  have hp_sub := m7_slice_perm_sub hL.lo_ge1 hlo_min hmin_le
    (hlenC.symm ▸ ht) (hL.tmp_len.symm ▸ ht) hperm hout
  refine ⟨hlenC, hshC, Nat.le_trans hL.lo_ge1 hlo_min, fun hlt => ?_, hmin_le,
    hp_sub.trans hL.perm, (hout 0 (Or.inl hL.lo_ge1)).trans hL.head,
    fun q hq => (hout q (Or.inr (Nat.le_trans hmin_le hq))).trans (hL.tail q hq), hst.1, hst.2⟩
  have hlt2 : lo + 2 * w < tlen := Nat.lt_of_not_ge fun hge => by
    rw [Nat.min_eq_right hge] at hlt; exact Nat.lt_irrefl tlen hlt
  rw [Nat.min_eq_left (Nat.le_of_lt hlt2), hL.lo_eq hlo_lt, Nat.add_mul, Nat.one_mul, Nat.mul_add,
    Nat.add_assoc]

public structure CopyBackInv (tmpL tmpC sh : List (BitVec 32))
    (lo hi cp : Nat) : Prop where
  tmp_len : tmpC.length = tmpL.length
  lo_le : lo ≤ cp
  cp_le : cp ≤ hi
  out : ∀ q, (q < lo ∨ hi ≤ q) → tmpC[q]? = tmpL[q]?
  copied : ∀ q, lo ≤ q → q < cp → tmpC[q]? = sh[q]?

public theorem copyBackInv_init (tmpL sh : List (BitVec 32)) {lo hi : Nat} (hle : lo ≤ hi) :
    CopyBackInv tmpL tmpL sh lo hi lo :=
  ⟨rfl, Nat.le_refl lo, hle, fun _ _ => rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩

public theorem copyBackInv_step {tmpL tmpC sh : List (BitVec 32)} {lo hi cp : Nat}
    (hB : CopyBackInv tmpL tmpC sh lo hi cp)
    (hcp : cp < hi) (hc_len : cp < tmpC.length) (hs_len : cp < sh.length) :
    CopyBackInv tmpL (tmpC.set cp (sh[cp]'hs_len)) sh lo hi (cp + 1) := by
  refine ⟨by rw [List.length_set, hB.tmp_len], Nat.le_trans hB.lo_le (Nat.le_succ cp), hcp,
    fun q hq => by
      rw [List.getElem?_set_ne, hB.out q hq]
      rcases hq with h | h
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h hB.lo_le)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hcp h),
    fun q hq1 hq2 => by
      by_cases hqc : q = cp
      · subst hqc; rw [List.getElem?_set_self hc_len, List.getElem?_eq_getElem hs_len]
      · rw [List.getElem?_set_ne (Ne.symm hqc), hB.copied q hq1 (lt_of_lt_succ_ne hq2 hqc)]⟩

public theorem copyBackInv_final {tmpL tmpC sh : List (BitVec 32)} {lo hi : Nat}
    (hB : CopyBackInv tmpL tmpC sh lo hi hi) (htc : hi ≤ tmpC.length) (hs : hi ≤ sh.length) :
    m7Slice tmpC lo hi = m7Slice sh lo hi := m7Slice_congr_rng htc hs hB.copied

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
