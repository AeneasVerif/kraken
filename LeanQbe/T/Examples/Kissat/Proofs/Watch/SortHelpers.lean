/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic

/-!
# Shared Sorting, Heap & Permutation Helpers (`Proofs.Watch.SortHelpers`)

Pure helpers for `kissat_vector_sift`, `kissat_vector_radix_sort`, and
`kissat_defrag_vectors_impl`:
- `swapIdx` and `wsVal` / `WsCovers` / `SplitLe` lemmas.
- `WsortMaxHeap` root bound (`wsortMaxHeap_root_ge`).
- `list_perm_take_of_drop_eq`, `perm_of_nodup_subset_len`, `wsCovers_of_perm_suffix`.
- `wvec_set_even_eq`, `wvec_set_odd_eq`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. `WsCovers`, `SplitLe` & `swapIdx` -/

@[expose] public def WsCovers (ws : List (BitVec 32)) (n nlits : Nat)
    (sz : Nat → Nat) : Prop :=
  (∀ j < n, wsVal ws j < nlits ∧ 0 < sz (wsVal ws j)) ∧
  (∀ a < n, ∀ b < n, a ≠ b → wsVal ws a ≠ wsVal ws b) ∧
  (∀ l < nlits, 0 < sz l → ∃ j < n, wsVal ws j = l)

@[expose] public def SplitLe (key : Nat → Nat) (ws : List (BitVec 32)) (lo n : Nat) : Prop :=
  ∀ i < lo, ∀ j, lo ≤ j → j < n → key (wsVal ws i) ≤ key (wsVal ws j)

@[expose] public def swapIdx (xs : List (BitVec 32)) (i j : Nat) : List (BitVec 32) :=
  if h : i < xs.length ∧ j < xs.length then
    (xs.set i (xs[j]'h.2)).set j (xs[i]'h.1)
  else xs

public theorem wsVal_getElem {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    wsVal xs i = (xs[i]'hi).toNat := by
  unfold wsVal; rw [List.getElem?_eq_getElem hi, Option.getD_some]

public theorem wsVal_lt_2p32 (xs : List (BitVec 32)) (i : Nat) : wsVal xs i < 2 ^ 32 :=
  (xs[i]?.getD 0#32).isLt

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
    refine (List.Perm.cons a (ih ha_nd.2 (fun x hx => ?_) (by simp at hlen ⊢; omega))).trans
      List.perm_middle.symm
    have hxy := hsub x (List.mem_cons_of_mem a hx)
    simp only [List.mem_append, List.mem_cons] at hxy ⊢
    rcases hxy with h | rfl | h
    · exact Or.inl h
    · exact absurd hx ha_nd.1
    · exact Or.inr h

public theorem swapIdx_length {xs : List (BitVec 32)} {i j : Nat} :
    (swapIdx xs i j).length = xs.length := by
  unfold swapIdx; split <;> simp [List.length_set]

public theorem swapIdx_getElem_self {xs : List (BitVec 32)} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (swapIdx xs i j)[i]'(by rw [swapIdx_length]; exact hi) = xs[j]'hj ∧
    (swapIdx xs i j)[j]'(by rw [swapIdx_length]; exact hj) = xs[i]'hi := by
  unfold swapIdx; split
  · by_cases hij : i = j
    · subst hij; simp
    · exact ⟨by rw [List.getElem_set_ne (Ne.symm hij), List.getElem_set_self],
        by rw [List.getElem_set_self]⟩
  · next h => exact absurd ⟨hi, hj⟩ h

public theorem swapIdx_getElem_other {xs : List (BitVec 32)} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swapIdx xs i j)[k]'(by rw [swapIdx_length]; exact hk) = xs[k]'hk := by
  unfold swapIdx; split
  · rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
  · next h => exact absurd ⟨hi, hj⟩ h

public theorem swapIdx_perm {xs : List (BitVec 32)} {i j : Nat} :
    (swapIdx xs i j).Perm xs := by
  unfold swapIdx; split
  case isFalse => exact List.Perm.refl xs
  case isTrue h =>
    by_cases hij : i = j
    · subst hij; simp [List.set_getElem_self h.1]
    · rw [List.perm_iff_count]; intro x
      rw [List.count_set (by rw [List.length_set]; exact h.2), List.count_set h.1,
        List.getElem_set_ne hij]
      by_cases hxi : xs[i]'h.1 = x <;> by_cases hxj : xs[j]'h.2 = x <;> simp [hxi, hxj] <;>
        first
        | (have := List.count_pos_iff.mpr (hxi ▸ List.getElem_mem h.1); omega)
        | (have := List.count_pos_iff.mpr (hxj ▸ List.getElem_mem h.2); omega)

public theorem wsVal_swap {xs : List (BitVec 32)} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    wsVal (swapIdx xs i j) k =
      if k = i then wsVal xs j
      else if k = j then wsVal xs i
      else wsVal xs k := by
  have heq : swapIdx xs i j = (xs.set i (xs[j]'hj)).set j (xs[i]'hi) := by
    simp [swapIdx, hi, hj]
  unfold wsVal; rw [heq]
  by_cases hki : k = i
  · subst hki; by_cases hkj : k = j
    · subst hkj; simp [List.getElem?_eq_getElem hi]
    · simp only [↓reduceIte]
      rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem hj,
        List.getElem_set_ne (Ne.symm hkj), List.getElem_set_self]
  · by_cases hkj : k = j
    · subst hkj; simp only [hki, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hi,
        List.getElem_set_self]
    · simp only [hki, ↓reduceIte, hkj]
      rw [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_set_ne (Ne.symm hki)]

public theorem wsCovers_swap {ws : List (BitVec 32)} {n nlits : Nat} {sz : Nat → Nat}
    (hcov : WsCovers ws n nlits sz) {i j : Nat} (hi : i < n) (hj : j < n)
    (hil : i < ws.length) (hjl : j < ws.length) :
    WsCovers (swapIdx ws i j) n nlits sz := by
  let p : Nat → Nat := fun a => if a = i then j else if a = j then i else a
  have hp_lt : ∀ a < n, p a < n := fun a ha => by
    dsimp only [p]; split; exact hj; split; exact hi; exact ha
  have hp_inv : ∀ a, p (p a) = a := fun a => by
    dsimp only [p]
    by_cases ha1 : a = i <;> by_cases ha2 : a = j <;> simp_all
  have hp_inj : ∀ a b, p a = p b → a = b := fun a b hab => by rw [← hp_inv a, ← hp_inv b, hab]
  have h1 : ∀ a, wsVal (swapIdx ws i j) a = wsVal ws (p a) := fun a => by
    rw [wsVal_swap hil hjl]; dsimp only [p]
    by_cases hij : i = j <;> by_cases ha1 : a = i <;> by_cases ha2 : a = j <;> simp_all
  refine ⟨fun a ha => h1 a ▸ hcov.1 (p a) (hp_lt a ha),
    fun a ha b hb hab => h1 a ▸ h1 b ▸ hcov.2.1 (p a) (hp_lt a ha) (p b) (hp_lt b hb)
      (fun h => hab (hp_inj a b h)),
    fun l hl hsz => ?_⟩
  obtain ⟨k, hk, hkl⟩ := hcov.2.2 l hl hsz
  exact ⟨p k, hp_lt k hk, by rw [h1 (p k), hp_inv k]; exact hkl⟩

public theorem wsCovers_of_perm_suffix {ws ws' : List (BitVec 32)} {n nlits : Nat}
    {sz : Nat → Nat}
    (hcov : WsCovers ws n nlits sz) (hperm : (ws'.take n).Perm (ws.take n))
    (hle : n ≤ ws.length) (hle' : n ≤ ws'.length) :
    WsCovers ws' n nlits sz := by
  have hmem1 : ∀ j < n, ∃ k < n, ws'[j]? = ws[k]? := fun j hj => by
    have hin0 : (ws'.take n)[j]'(by rw [List.length_take]; omega) ∈ ws'.take n :=
      List.getElem_mem _
    have hin : ws'[j]'(by omega) ∈ ws.take n :=
      hperm.mem_iff.mp (by simpa [List.getElem_take] using hin0)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
    have hkn : k < n := by simp [hle] at hk; exact hk
    rw [List.getElem_take] at hkeq
    exact ⟨k, hkn, by rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), hkeq]⟩
  have hmem2 : ∀ k < n, ∃ j < n, ws'[j]? = ws[k]? := fun k hk => by
    have hin0 : (ws.take n)[k]'(by rw [List.length_take]; omega) ∈ ws.take n :=
      List.getElem_mem _
    have hin : ws[k]'(by omega) ∈ ws'.take n :=
      hperm.symm.mem_iff.mp (by simpa [List.getElem_take] using hin0)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hin
    have hjn : j < n := by simp [hle'] at hj; exact hj
    rw [List.getElem_take] at hjeq
    exact ⟨j, hjn, by rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), hjeq]⟩
  have hnd : (ws.take n).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hin : i < n := by simp [hle] at hi; exact hi
    have hjn : j < n := by simp [hle] at hj; exact hj
    simp only [List.getElem_take] at heq
    exact hcov.2.1 i hin j hjn (by omega) (by
      unfold wsVal; rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), heq])
  have hnd' := hperm.nodup_iff.mpr hnd
  refine ⟨fun j hj => ?_, fun a ha b hb hab => ?_, fun l hl hsz => ?_⟩
  · obtain ⟨k, hk, hjk⟩ := hmem1 j hj
    have hveq : wsVal ws' j = wsVal ws k := by unfold wsVal; rw [hjk]
    rw [hveq]; exact hcov.1 k hk
  · obtain ⟨ka, hka, hja⟩ := hmem1 a ha
    obtain ⟨kb, hkb, hjb⟩ := hmem1 b hb
    have hne_val : ws'[a]'(by omega) ≠ ws'[b]'(by omega) := fun heq => by
      have hpw := List.pairwise_iff_getElem.mp hnd'
      rcases Nat.lt_trichotomy a b with hlt | heq_ab | hgt
      · exact hpw a b (by simp; omega) (by simp; omega) hlt
          (by simpa [List.getElem_take] using heq)
      · exact hab heq_ab
      · exact hpw b a (by simp; omega) (by simp; omega) hgt
          (by simpa [List.getElem_take] using heq.symm)
    have hkab : ka ≠ kb := fun heq => by
      subst heq; apply hne_val
      have h1 := hja.trans hjb.symm
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    have hva : wsVal ws' a = wsVal ws ka := by unfold wsVal; rw [hja]
    have hvb : wsVal ws' b = wsVal ws kb := by unfold wsVal; rw [hjb]
    rw [hva, hvb]; exact hcov.2.1 ka hka kb hkb hkab
  · obtain ⟨k, hk, hkl⟩ := hcov.2.2 l hl hsz
    obtain ⟨j, hj, hjk⟩ := hmem2 k hk
    exact ⟨j, hj, by unfold wsVal at hkl ⊢; rw [hjk]; exact hkl⟩

public theorem wsortMaxHeap_root_ge {wvec ws : List (BitVec 32)} {n : Nat}
    (hmh : WsortMaxHeap wvec ws 0 n) (_hn : 0 < n) :
    ∀ j < n, watchOff wvec (wsVal ws j) ≤ watchOff wvec (wsVal ws 0) := by
  intro j hj
  refine Nat.strongRecOn (motive := fun k =>
      k < n → watchOff wvec (wsVal ws k) ≤ watchOff wvec (wsVal ws 0))
    j (fun k ih hk => ?_) hj
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.le_refl _
  · have hle_par := ih ((k - 1) / 2) (by omega) (by omega)
    have hpar := hmh ((k - 1) / 2) (Nat.zero_le _) (by omega)
    dsimp only [watchOff, wsVal] at hle_par hpar ⊢
    rcases (by omega : 2 * ((k - 1) / 2) + 1 = k ∨ 2 * ((k - 1) / 2) + 2 = k) with hc | hc
    · have h1 := hpar.1 (by omega); rw [hc] at h1; exact Nat.le_trans h1 hle_par
    · have h2 := hpar.2 (by omega); rw [hc] at h2; exact Nat.le_trans h2 hle_par

/-! ## 2. `wvec` Update Helpers -/

public theorem wvec_set_even_eq {wvec : List (BitVec 32)} {l : Nat} {v : BitVec 32}
    (hl : 2 * l < wvec.length) :
    ∀ j,
      (wvec.set (2 * l) v)[2 * j + 1]? = wvec[2 * j + 1]? ∧
      (j ≠ l → (wvec.set (2 * l) v)[2 * j]? = wvec[2 * j]?) ∧
      (wvec.set (2 * l) v)[2 * l]? = some v := fun j =>
  ⟨List.getElem?_set_ne (by omega), fun _ => List.getElem?_set_ne (by omega),
    List.getElem?_set_self hl⟩

public theorem wvec_set_odd_eq {wvec : List (BitVec 32)} {l : Nat} {v : BitVec 32}
    (hl : 2 * l + 1 < wvec.length) :
    ∀ j,
      (wvec.set (2 * l + 1) v)[2 * j]? = wvec[2 * j]? ∧
      (j ≠ l → (wvec.set (2 * l + 1) v)[2 * j + 1]? = wvec[2 * j + 1]?) ∧
      (wvec.set (2 * l + 1) v)[2 * l + 1]? = some v := fun j =>
  ⟨List.getElem?_set_ne (by omega), fun _ => List.getElem?_set_ne (by omega),
    List.getElem?_set_self hl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
