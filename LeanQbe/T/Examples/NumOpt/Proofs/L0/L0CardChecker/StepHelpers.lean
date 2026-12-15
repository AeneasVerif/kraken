/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StepHelpers`: `L0C1PoolInv` Step-Transition Lemmas (`<= std3`)

Pure mathematical transition lemmas preserving `L0C1PoolInv` across every `L0C1` proof-tree opcode:
1. `l0c1_poolInv_pool_insert` (`OP_SPARSE_BETA` → `l0c1_pool_insert` when `tile = []`)
2. `l0c1_poolInv_branch` (`OP_BRANCH` binary split + optional `COMP_DISTINCT` sibling fix0)
3. `l0c1_poolInv_sos1_branch`, `l0c1_poolInv_sos1_split`, `l0c1_poolInv_sos1_singleton`
(`OP_SOS1_*`)
4. `l0c1_supportCount_le_k1_add_und`, `l0c1_poolInv_infeas`, `l0c1_poolInv_collapse0`,
   `l0c1_poolInv_collapse1` (`OP_INFEAS`, `OP_COLLAPSE0/1`)
5. `l0c1_poolInv_buffer_leaf` (`OP_DUAL_PRUNE` / `OP_CLOSE_LEAF`)
6. `l0c1_poolInv_screen_fix0` (`OP_SCREEN`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers

public section

/-! ## 1. `TopMPool` Insert / Update Preservation -/

private theorem l0c1_insertSorted_mem {p : Nat} (e x : TopMEntry p) (l : List (TopMEntry p)) :
    x ∈ insertSorted e l ↔ x = e ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons hd tl ih =>
    unfold insertSorted; split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

private theorem l0c1_insertSorted_length {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p)) :
    (insertSorted e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => unfold insertSorted; split <;> simp [ih]

private theorem l0c1_insertSorted_sorted {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) :
    (insertSorted e l).Pairwise (fun a b => a.pHi ≤ b.pHi) := by
  induction l with
  | nil => simp [insertSorted]
  | cons hd tl ih =>
    cases hs with
    | cons hhd htl =>
      unfold insertSorted
      split
      · rename_i hle
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hhd htl)
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hyt
        · exact hle
        · exact Rat.le_trans hle (hhd y hyt)
      · rename_i hgt
        refine List.Pairwise.cons ?_ (ih htl)
        intro y hy; rw [l0c1_insertSorted_mem] at hy
        rcases hy with rfl | hyt
        · exact Rat.le_of_lt (by grind)
        · exact hhd y hyt

private theorem l0c1_insertSorted_distinct {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hd : l.Pairwise (fun a b => ¬ suppEq a.beta b.beta))
    (hne : ∀ x ∈ l, ¬ suppEq e.beta x.beta) :
    (insertSorted e l).Pairwise (fun a b => ¬ suppEq a.beta b.beta) := by
  induction l with
  | nil => simp [insertSorted]
  | cons h tl ih =>
    cases hd with
    | cons hh htl =>
      unfold insertSorted; split
      · exact List.Pairwise.cons hne (List.Pairwise.cons hh htl)
      · refine List.Pairwise.cons ?_ (ih htl (fun x hx => hne x (List.mem_cons_of_mem _ hx)))
        intro y hy; rw [l0c1_insertSorted_mem] at hy
        rcases hy with rfl | hyt
        · exact fun hs => hne h (List.mem_cons_self ..) (suppEq_symm hs)
        · exact hh y hyt

private theorem l0c1_removeAt_length {α : Type} : ∀ (idx : Nat) (l : List α),
    idx < l.length → (removeAt idx l).length + 1 = l.length
  | _, [], h => by simp at h
  | 0, _ :: tl, _ => by simp [removeAt]
  | idx + 1, _ :: tl, h => by
    simp only [removeAt, List.length_cons]
    have := l0c1_removeAt_length idx tl (by simp at h; omega); omega

private theorem l0c1_removeAt_mem_subset {α : Type} : ∀ (idx : Nat) (l : List α) (x : α),
    x ∈ removeAt idx l → x ∈ l
  | _, [], _, hx => by simp [removeAt] at hx
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | idx + 1, _ :: tl, x, hx => by
    simp only [removeAt, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (l0c1_removeAt_mem_subset idx tl x htl)

private theorem l0c1_removeAt_pairwise {α : Type} {R : α → α → Prop} :
    ∀ (idx : Nat) {l : List α}, l.Pairwise R → (removeAt idx l).Pairwise R
  | _, [], _ => by simp [removeAt]
  | 0, _ :: _, List.Pairwise.cons _ htl => htl
  | idx + 1, _ :: tl, List.Pairwise.cons hh htl =>
    List.Pairwise.cons (fun y hy => hh y (l0c1_removeAt_mem_subset idx tl y hy))
      (l0c1_removeAt_pairwise idx htl)

private theorem l0c1_removeAt_mem_of_ne {α : Type} :
    ∀ (l : List α) (d : α) (idx a : Nat), a < l.length → a ≠ idx →
      l.getD a d ∈ removeAt idx l
  | [], _, _, _, ha, _ => by simp at ha
  | _ :: tl, d, 0, 0, _, hne => absurd rfl hne
  | _ :: tl, d, 0, a + 1, ha, _ => by
    simp only [removeAt, List.getD_cons_succ]
    have ha' : a < tl.length := by simp at ha; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']; exact List.getElem_mem ha'
  | hd :: _, d, idx + 1, 0, _, _ => by simp [removeAt]
  | _ :: tl, d, idx + 1, a + 1, ha, hne => by
    simp only [removeAt, List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (l0c1_removeAt_mem_of_ne tl d idx a (by
      simp at ha; omega) (by
      omega))

private theorem l0c1_getD_mem_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

private theorem l0c1_exists_getD_of_mem {α : Type} (l : List α) (d : α) {x : α} (hx : x ∈ l) :
    ∃ i : Nat, i < l.length ∧ l.getD i d = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

private theorem l0c1_pairwise_iff_getD {α : Type} (R : α → α → Prop) (l : List α) (d : α) :
    l.Pairwise R ↔ ∀ i j : Nat, i < j → j < l.length → R (l.getD i d) (l.getD j d) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    constructor
    · intro hp i j hij hj
      cases hp with
      | cons hh htl =>
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' => exact hh _ (l0c1_getD_mem_of_lt tl d (by simp at hj; omega))
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact (ih.mp htl) i' j' (by omega) (by simp at hj; omega)
    · intro h
      refine List.Pairwise.cons ?_ (ih.mpr fun i j hij hj =>
        h (i + 1) (j + 1) (by omega) (by simp; omega))
      intro y hy
      rcases l0c1_exists_getD_of_mem tl d hy with ⟨j, hj, rfl⟩
      exact h 0 (j + 1) (by omega) (by simp; omega)

private theorem l0c1_pairwise_take {α : Type} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (n : Nat) : (l.take n).Pairwise R := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih =>
    cases n with
    | zero => simp
    | succ n' =>
      cases h with
      | cons hh htl =>
        exact List.Pairwise.cons (fun y hy => hh y (List.mem_of_mem_take hy)) (ih htl n')

private theorem l0c1_insertSorted_take_exact {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) (M : Nat) (hM : 0 < M) (hfull : l.length = M)
    (hlt : e.pHi < (l.getD (M - 1) (defaultTopMEntry p)).pHi) :
    e ∈ (insertSorted e l).take M ∧
    ∀ x ∈ l, x ∈ (insertSorted e l).take M ∨ (l.getD (M - 1) (defaultTopMEntry p)).pHi ≤ x.pHi := by
  have hlen : (insertSorted e l).length = M + 1 := by rw [l0c1_insertSorted_length, hfull]
  have hs' := l0c1_insertSorted_sorted e l hs
  have hmem_e : e ∈ insertSorted e l := (l0c1_insertSorted_mem e e l).mpr (Or.inl rfl)
  rcases l0c1_exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hmem_e with ⟨ie, hie,
    hget_e⟩
  have hie_lt : ie < M := by
    refine Classical.byContradiction fun hge => ?_
    have hie_eq : ie = M := by omega
    have hall : ∀ y ∈ l, y.pHi ≤ e.pHi := by
      intro y hy
      have hym : y ∈ insertSorted e l := (l0c1_insertSorted_mem e y l).mpr (Or.inr hy)
      rcases l0c1_exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hym with ⟨iy, hiy,
        hget_y⟩
      by_cases hlt_y : iy < ie
      · have := (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry p)).mp hs' iy ie hlt_y hie
        rwa [hget_y, hget_e] at this
      · have heq_y : iy = ie := by omega
        rw [← hget_y, heq_y, hget_e]; exact Rat.le_refl
    have hMl : M - 1 < l.length := by omega
    have hlast := hall _ (l0c1_getD_mem_of_lt l (defaultTopMEntry p) hMl)
    exact absurd hlast (by grind)
  refine ⟨?_, ?_⟩
  · have htk : ((insertSorted e l).take M).getD ie (defaultTopMEntry p) = e := by
      rw [list_getD_take_lt _ _ _ _ hie_lt, hget_e]
    have hlt_take : ie < ((insertSorted e l).take M).length := by
      rw [List.length_take, hlen]; omega
    have hmem := l0c1_getD_mem_of_lt ((insertSorted e l).take M) (defaultTopMEntry p) hlt_take
    rwa [htk] at hmem
  · intro x hx
    have hxm : x ∈ insertSorted e l := (l0c1_insertSorted_mem e x l).mpr (Or.inr hx)
    rcases l0c1_exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hxm with ⟨ix, hix,
      hget_x⟩
    by_cases hltM : ix < M
    · left
      have htk : ((insertSorted e l).take M).getD ix (defaultTopMEntry p) = x := by
        rw [list_getD_take_lt _ _ _ _ hltM, hget_x]
      have hlt_take : ix < ((insertSorted e l).take M).length := by
        rw [List.length_take, hlen]; omega
      have hmem := l0c1_getD_mem_of_lt ((insertSorted e l).take M) (defaultTopMEntry p) hlt_take
      rwa [htk] at hmem
    · right
      have hix_eq : ix = M := by omega
      have hlast_m : l.getD (M - 1) (defaultTopMEntry p) ∈ insertSorted e l :=
        (l0c1_insertSorted_mem e _ l).mpr (Or.inr (l0c1_getD_mem_of_lt l _ (by omega)))
      rcases l0c1_exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hlast_m with ⟨il, hil,
        hget_l⟩
      by_cases hlt_l : il < ix
      · have := (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry p)).mp hs' il ix hlt_l hix
        rwa [hget_l, hget_x] at this
      · have : il = ix := by omega
        rw [← hget_l, this, hget_x]; exact Rat.le_refl

private theorem l0c1_poolValid_to_pairwise {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} (hv : L0C1PoolValid P lam0 flags K dmin compId M pool) :
    pool.entries.Pairwise (fun a b => ¬ suppEq a.beta b.beta) ∧
    pool.entries.Pairwise (fun a b => a.pHi ≤ b.pHi) := by
  refine ⟨(l0c1_pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mpr fun i j hij hj =>
      hv.2.2.1 i j (by unfold TopMPool.len at *; omega) hj (by omega),
    (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mpr fun i j hij hj =>
      hv.2.2.2 i j (by omega) hj⟩

private theorem l0c1_poolValid_of_pairwise {P : UnifiedProb} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hlen : pool.len ≤ M)
    (hmem : ∀ x ∈ pool.entries, L0C1Feas P flags K dmin compId x.beta ∧
      unifiedL0Obj P lam0 x.beta ≤ x.pHi)
    (hdist : pool.entries.Pairwise (fun a b => ¬ suppEq a.beta b.beta))
    (hsort : pool.entries.Pairwise (fun a b => a.pHi ≤ b.pHi)) :
    L0C1PoolValid P lam0 flags K dmin compId M pool := by
  refine ⟨hlen, fun a ha => hmem _ (l0c1_getD_mem_of_lt _ _ ha), ?_, ?_⟩
  · intro a b ha hb hne
    by_cases hlt : a < b
    · exact (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hdist a b hlt hb
    · exact fun hs =>
        (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hdist b a (by omega) ha
          (suppEq_symm hs)
  · intro a b hab hb
    by_cases heq : a = b
    · subst heq; exact Rat.le_refl
    · exact (l0c1_pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hsort a b (by omega) hb

private theorem l0c1_removeAt_getD {α : Type} (d : α) :
    ∀ (l : List α) (i k : Nat), k < (removeAt i l).length →
      (removeAt i l).getD k d = l.getD (if k < i then k else k + 1) d
  | [], _, _, hk => by simp [removeAt] at hk
  | _ :: tl, 0, _, _ => by simp [removeAt]
  | _ :: _, _ + 1, 0, _ => by simp [removeAt]
  | _ :: tl, i' + 1, k' + 1, hk => by
    simp only [removeAt, List.getD_cons_succ]
    rw [l0c1_removeAt_getD d tl i' k' (by simp [removeAt] at hk; omega)]
    by_cases hlt : k' < i' <;> simp [hlt]

/-- Pool-insert preservation of `L0C1PoolInv` (when `tile = []`, matching `l0c1_replay_stream`). -/
theorem l0c1_poolInv_pool_insert {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {oldPool newPool : TopMPool P.p} {stack : List (L0C1Node P.p)} {e : TopMEntry P.p}
    {extra : RVec P.p → Prop}
    (hM : 0 < M)
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M oldPool tol stack [] extra)
    (hfeas : L0C1Feas P flags K dmin compId e.beta)
    (hobj : unifiedL0Obj P lam0 e.beta ≤ e.pHi)
    (hstep :
      (newPool = oldPool ∧
        ((∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ oldPool.pHi idx ≤ e.pHi) ∨
         ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
           oldPool.len = M ∧ oldPool.pHi (M - 1) ≤ e.pHi))) ∨
      (∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ e.pHi < oldPool.pHi idx ∧
        newPool = poolUpdateSameSupp oldPool idx e) ∨
      ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
        (oldPool.len < M ∨ (oldPool.len = M ∧ e.pHi < oldPool.pHi (M - 1))) ∧
        newPool = poolInsertDistinct M oldPool e)) :
    L0C1PoolInv P lam0 flags K dmin compId M newPool tol stack [] extra := by
  have ⟨hpwD, hpwS⟩ := l0c1_poolValid_to_pairwise hinv.1
  have hmemOld : ∀ x ∈ oldPool.entries, L0C1Feas P flags K dmin compId x.beta ∧
      unifiedL0Obj P lam0 x.beta ≤ x.pHi := by
    intro x hx
    rcases l0c1_exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p) hx with ⟨i, hi, rfl⟩
    exact hinv.1.2.1 i hi
  rcases hstep with ⟨rfl, _⟩ | ⟨idx, hidx, hse, hlt, rfl⟩ | ⟨hndist, hcap, rfl⟩
  · exact hinv
  · have hremLen : (removeAt idx oldPool.entries).length + 1 = oldPool.entries.length :=
      l0c1_removeAt_length idx oldPool.entries hidx
    have hnewLen : (poolUpdateSameSupp oldPool idx e).len = oldPool.len := by
      unfold poolUpdateSameSupp TopMPool.len; rw [l0c1_insertSorted_length]; omega
    have hneRem : ∀ x ∈ removeAt idx oldPool.entries, ¬ suppEq e.beta x.beta := by
      intro x hx hs
      rcases l0c1_exists_getD_of_mem (removeAt idx oldPool.entries) (defaultTopMEntry P.p) hx with
        ⟨k, hk, hgk⟩
      rw [l0c1_removeAt_getD (defaultTopMEntry P.p) oldPool.entries idx k hk] at hgk
      have hne_idx : (if k < idx then k else k + 1) ≠ idx := by split <;> omega
      have hlt_len : (if k < idx then k else k + 1) < oldPool.len := by
        unfold TopMPool.len at *; split <;> omega
      have hs2 : suppEq e.beta (oldPool.beta (if k < idx then k else k + 1)) := by
        unfold TopMPool.beta; rw [hgk]; exact hs
      exact hinv.1.2.2.1 idx (if k < idx then k else k + 1) hidx hlt_len hne_idx.symm
        (suppEq_trans (suppEq_symm hse) hs2)
    have hval' : L0C1PoolValid P lam0 flags K dmin compId M (poolUpdateSameSupp oldPool idx e) := by
      refine l0c1_poolValid_of_pairwise (by rw [hnewLen]; exact hinv.1.1) ?_ ?_ ?_
      · intro x hx; rw [poolUpdateSameSupp, l0c1_insertSorted_mem] at hx
        rcases hx with rfl | hx'
        · exact ⟨hfeas, hobj⟩
        · exact hmemOld x (l0c1_removeAt_mem_subset idx _ x hx')
      · exact l0c1_insertSorted_distinct e _ (l0c1_removeAt_pairwise idx hpwD) hneRem
      · exact l0c1_insertSorted_sorted e _ (l0c1_removeAt_pairwise idx hpwS)
    have hlast_le : oldPool.len = M →
        (poolUpdateSameSupp oldPool idx e).pHi (M - 1) ≤ oldPool.pHi (M - 1) := by
      intro hfull
      have hlenM : (poolUpdateSameSupp oldPool idx e).entries.length = M := by
        change (poolUpdateSameSupp oldPool idx e).len = M; rw [hnewLen, hfull]
      have hmemL : (poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry P.p) ∈
          (poolUpdateSameSupp oldPool idx e).entries :=
        l0c1_getD_mem_of_lt _ _ (by omega)
      have hmemL' : (poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry P.p) ∈
          insertSorted e (removeAt idx oldPool.entries) := hmemL
      rw [l0c1_insertSorted_mem] at hmemL'
      rcases hmemL' with heq | hmemR
      · change ((poolUpdateSameSupp oldPool idx e).entries.getD (M -
          1) (defaultTopMEntry P.p)).pHi ≤ _
        rw [heq]; exact Rat.le_trans (Rat.le_of_lt hlt) (hinv.1.2.2.2 idx (M -
          1) (by omega) (by omega))
      · rcases l0c1_exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p)
            (l0c1_removeAt_mem_subset idx _ _ hmemR) with ⟨b, hb, hgb⟩
        change ((poolUpdateSameSupp oldPool idx e).entries.getD (M -
          1) (defaultTopMEntry P.p)).pHi ≤ _
        rw [← hgb]; exact hinv.1.2.2.2 b (M - 1) (by unfold TopMPool.len at hfull; omega) (by omega)
    refine ⟨hval', hinv.2.1, (fun _ hm => by cases hm), fun β hβ => ?_⟩
    rcases hinv.2.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨_, hm, _⟩ | ⟨hfull, hMp, hcut⟩ | hex
    · by_cases hai : a = idx
      · subst hai
        have hmemE : e ∈ (poolUpdateSameSupp oldPool a e).entries :=
          (l0c1_insertSorted_mem e e _).mpr (Or.inl rfl)
        rcases l0c1_exists_getD_of_mem _ (defaultTopMEntry P.p) hmemE with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · change suppEq β (((poolUpdateSameSupp oldPool a e).entries.getD b (defaultTopMEntry
            P.p)).beta)
          rw [hgb]; exact suppEq_trans hsa (suppEq_symm hse)
        · change ((poolUpdateSameSupp oldPool a e).entries.getD b (defaultTopMEntry P.p)).pHi - _ ≤
            _
          rw [hgb]; have := Rat.le_of_lt hlt; grind
      · have hmemA : oldPool.entries.getD a (defaultTopMEntry P.p) ∈
            (poolUpdateSameSupp oldPool idx e).entries :=
          (l0c1_insertSorted_mem e _ _).mpr (Or.inr (l0c1_removeAt_mem_of_ne _ _ idx a ha hai))
        rcases l0c1_exists_getD_of_mem _ (defaultTopMEntry P.p) hmemA with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · change suppEq β (((poolUpdateSameSupp oldPool idx e).entries.getD b (defaultTopMEntry
            P.p)).beta)
          rw [hgb]; exact hsa
        · change ((poolUpdateSameSupp oldPool idx e).entries.getD b (defaultTopMEntry P.p)).pHi -
            _ ≤ _
          rw [hgb]; exact hgap
    · exact Or.inr (Or.inl hst)
    · cases hm
    · right; right; right; left
      have := hlast_le hfull
      exact ⟨by rw [hnewLen, hfull], hMp, by grind⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))
  · have hneAll : ∀ x ∈ oldPool.entries, ¬ suppEq e.beta x.beta := by
      intro x hx
      rcases l0c1_exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p) hx with ⟨i, hi, rfl⟩
      exact hndist i hi
    have hval' : L0C1PoolValid P lam0 flags K dmin compId M (poolInsertDistinct M oldPool e) := by
      refine l0c1_poolValid_of_pairwise ?_ ?_ ?_ ?_
      · unfold poolInsertDistinct TopMPool.len; rw [List.length_take]; exact Nat.min_le_left _ _
      · intro x hx
        have hx' := List.mem_of_mem_take hx
        rw [l0c1_insertSorted_mem] at hx'
        rcases hx' with rfl | hxO
        · exact ⟨hfeas, hobj⟩
        · exact hmemOld x hxO
      · exact l0c1_pairwise_take (l0c1_insertSorted_distinct e _ hpwD hneAll) M
      · exact l0c1_pairwise_take (l0c1_insertSorted_sorted e _ hpwS) M
    refine ⟨hval', hinv.2.1, (fun _ hm => by cases hm), fun β hβ => ?_⟩
    rcases hcap with hltM | ⟨hfull, hltLast⟩
    · have htake : (insertSorted e oldPool.entries).take M = insertSorted e oldPool.entries :=
        List.take_of_length_le (by
          rw [l0c1_insertSorted_length]; unfold TopMPool.len at hltM;
          omega)
      rcases hinv.2.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨_, hm, _⟩ | ⟨hfull, _, _⟩ | hex
      · have hmemA : oldPool.entries.getD a (defaultTopMEntry P.p) ∈
            (poolInsertDistinct M oldPool e).entries := by
          unfold poolInsertDistinct; rw [htake]
          exact (l0c1_insertSorted_mem e _ _).mpr (Or.inr (l0c1_getD_mem_of_lt _ _ ha))
        rcases l0c1_exists_getD_of_mem _ (defaultTopMEntry P.p) hmemA with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · change suppEq β (((poolInsertDistinct M oldPool e).entries.getD b (defaultTopMEntry
            P.p)).beta)
          rw [hgb]; exact hsa
        · change ((poolInsertDistinct M oldPool e).entries.getD b (defaultTopMEntry P.p)).pHi - _ ≤
            _
          rw [hgb]; exact hgap
      · exact Or.inr (Or.inl hst)
      · cases hm
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))
    · have hnewLen : (poolInsertDistinct M oldPool e).len = M := by
        unfold poolInsertDistinct TopMPool.len
        rw [List.length_take, l0c1_insertSorted_length]; unfold TopMPool.len at hfull; omega
      have hlast_le : (poolInsertDistinct M oldPool e).pHi (M - 1) ≤ oldPool.pHi (M - 1) := by
        have hmemL : (poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry P.p) ∈
            insertSorted e oldPool.entries :=
          List.mem_of_mem_take (l0c1_getD_mem_of_lt _ _ (by
            change M - 1 < (poolInsertDistinct M oldPool e).len; omega))
        rw [l0c1_insertSorted_mem] at hmemL
        rcases hmemL with heq | hmemO
        · change ((poolInsertDistinct M oldPool e).entries.getD (M -
            1) (defaultTopMEntry P.p)).pHi ≤ _
          rw [heq]; exact Rat.le_of_lt hltLast
        · rcases l0c1_exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p) hmemO with ⟨b, hb,
            hgb⟩
          change ((poolInsertDistinct M oldPool e).entries.getD (M -
            1) (defaultTopMEntry P.p)).pHi ≤ _
          rw [← hgb]; exact hinv.1.2.2.2 b (M -
            1) (by unfold TopMPool.len at hfull; omega) (by omega)
      have htk := l0c1_insertSorted_take_exact e oldPool.entries hpwS M hM hfull hltLast
      rcases hinv.2.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨_, hm, _⟩ | ⟨_, hMp, hcut⟩ | hex
      · rcases htk.2 _ (l0c1_getD_mem_of_lt _ _ ha) with hkept | hevict
        · rcases l0c1_exists_getD_of_mem (poolInsertDistinct M oldPool e).entries
            (defaultTopMEntry P.p) hkept with ⟨b, hb, hgb⟩
          left; refine ⟨b, hb, ?_, ?_⟩
          · change suppEq β (((poolInsertDistinct M oldPool e).entries.getD b (defaultTopMEntry
              P.p)).beta)
            rw [hgb]; exact hsa
          · change ((poolInsertDistinct M oldPool e).entries.getD b (defaultTopMEntry P.p)).pHi -
              _ ≤ _
            rw [hgb]; exact hgap
        · right; right; right; left
          exact ⟨hnewLen, hM, by
            have h1 : oldPool.pHi (M - 1) ≤ oldPool.pHi a := hevict
            grind⟩
      · exact Or.inr (Or.inl hst)
      · cases hm
      · right; right; right; left
        exact ⟨hnewLen, hMp, by grind⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-! ## 2. Branch, SOS1, Infeasibility, Collapse, Buffer-Leaf, & Screen Transitions -/

/-- `OP_BRANCH` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_branch {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {bv : Fin P.p} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hbv : nd.raw bv = 0#8)
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm)
    (hc0r : ∀ j : Fin P.p, c0.raw j = if j = bv then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j =
      if j = bv then 2#8
      else if l0c1HasCompDist flags = true ∧ compId j = compId bv then 1#8
      else nd.raw j)
    (hsib : l0c1HasCompDist flags = true → ∀ j : Fin P.p, j ≠ bv → compId j = compId bv →
      nd.raw j ≠ 2#8 ∧ ∀ g : Fin 64, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val)) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) tile extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hwf0 : L0C1NodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; split
      · exact Or.inr (Or.inl rfl)
      · exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g).2.1 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g).2.1 h2.symm)
        · exact hwf.2 hcd g j₁ j₂ h1 h2
  have hwf1 : L0C1NodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inr (Or.inl rfl)
        · exact hwf.1 j
    · rw [hc1r j₁] at h1; rw [hc1r j₂] at h2
      have hne2 := (bv8_3_add_ne g).2.2
      have hne1 := (bv8_3_add_ne g).2.1
      split at h1
      · exact False.elim (hne2 h1.symm)
      · split at h1
        · exact False.elim (hne1 h1.symm)
        · split at h2
          · exact False.elim (hne2 h2.symm)
          · split at h2
            · exact False.elim (hne1 h2.symm)
            · exact hwf.2 hcd g j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hbz : β bv = 0
        · refine ⟨c0, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; split at hj
            · subst ‹j = bv›; exact hbz
            · exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; split at hj
            · exact absurd hj (by decide)
            · exact hcons.2.1 j hj
          · intro g hg; rw [hc0m] at hg
            obtain ⟨j0, hj0, hnz⟩ := hcons.2.2 g hg
            refine ⟨j0, ?_, hnz⟩; rw [hc0r j0]
            have hne : j0 ≠ bv := fun he => by
              subst he; rw [hbv] at hj0; exact (bv8_3_add_ne g).1 hj0.symm
            simp [hne, hj0]
        · refine ⟨c1, List.mem_cons_self .., ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj; split at hj
            · exact absurd hj (by decide)
            · split at hj
              · rename_i hne hcs
                rcases hβ.2.2.2 hcs.1 j bv hne hcs.2 with h0 | h0
                · exact h0
                · exact absurd h0 hbz
              · exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj; split at hj
            · subst ‹j = bv›; exact hbz
            · split at hj
              · exact absurd hj (by decide)
              · exact hcons.2.1 j hj
          · intro g hg; rw [hc1m] at hg
            obtain ⟨j0, hj0, hnz⟩ := hcons.2.2 g hg
            refine ⟨j0, ?_, hnz⟩; rw [hc1r j0]
            have hne : j0 ≠ bv := fun he => by
              subst he; rw [hbv] at hj0; exact (bv8_3_add_ne g).1 hj0.symm
            simp only [hne, ↓reduceIte]
            split
            · rename_i hcs; exact False.elim ((hsib hcs.1 j0 hne hcs.2).2 g hj0)
            · exact hj0
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_SOS1_BRANCH` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_sos1_branch {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {g : Fin 64} {S : Fin P.p → Bool} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hgFree : ((nd.mm >>> g.val) &&& 1#64) = 0#64)
    (hSUndec : ∀ j : Fin P.p, S j = true → nd.raw j = 0#8)
    (hSComp : l0c1HasCompDist flags = true →
      ∀ j₁ j₂ : Fin P.p, S j₁ = true → S j₂ = true → compId j₁ = compId j₂)
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm ||| (1#64 <<< g.val))
    (hc0r : ∀ j : Fin P.p, c0.raw j = if S j then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j = if S j then BitVec.ofNat 8 (3 + g.val) else nd.raw j) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) tile extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hbitOr : ∀ g' : Fin 64,
      (((nd.mm ||| (1#64 <<< g.val)) >>> g'.val) &&& 1#64) = 1#64 ↔
        (((nd.mm >>> g'.val) &&& 1#64) = 1#64 ∨ g' = g) := by
    intro g'
    have hlt := g.isLt; have hlt' := g'.isLt
    constructor
    · intro h
      by_cases he : g' = g
      · exact Or.inr he
      · left
        have hne : g'.val ≠ g.val := fun hv => he (Fin.ext hv)
        have h0 := congrArg (fun bv => bv.getLsbD 0) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft] at h0
        apply BitVec.eq_of_getLsbD_eq; intro k
        cases k with
        | zero =>
          by_cases hltg : g'.val < g.val
          · simp [hltg] at h0 ⊢; exact h0
          · have hsub : g'.val - g.val ≠ 0 := by omega
            have hg1 : (1#64 : BitVec 64).getLsbD (g'.val - g.val) = false := by
              rw [BitVec.getLsbD_one]; simp [hsub]
            simp [hltg, hg1] at h0 ⊢; exact h0
        | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro k
      cases k with
      | zero =>
        rcases h with h1 | rfl
        · have h1' := congrArg (fun bv => bv.getLsbD 0) h1
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
            Nat.add_zero] at h1' ⊢
          have hmmT : nd.mm.getLsbD g'.val = true := by simpa [hlt'] using h1'
          simp [hmmT, hlt']
        · simp [hlt]
      | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  have hwf0 : L0C1NodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; split
      · exact Or.inr (Or.inl rfl)
      · exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g').2.1 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g').2.1 h2.symm)
        · exact hwf.2 hcd g' j₁ j₂ h1 h2
  have hwf1 : L0C1NodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; split
      · exact Or.inr (Or.inr (Or.inr ⟨g, rfl, (hbitOr g).mpr (Or.inr rfl)⟩))
      · rcases hwf.1 j with h0 | h1 | h2 | ⟨g', h3, hbit⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr ⟨g', h3, (hbitOr g').mpr (Or.inl hbit)⟩))
    · rw [hc1r j₁] at h1; rw [hc1r j₂] at h2
      have hnoG : ∀ j : Fin P.p, nd.raw j ≠ BitVec.ofNat 8 (3 + g.val) := by
        intro j hj
        rcases hwf.1 j with h0 | h1 | h2 | ⟨g0, h3, hbit⟩
        · rw [h0] at hj; exact (bv8_3_add_ne g).1 hj.symm
        · rw [h1] at hj; exact (bv8_3_add_ne g).2.1 hj.symm
        · rw [h2] at hj; exact (bv8_3_add_ne g).2.2 hj.symm
        · have heq : g0 = g := bv8_3_add_inj (h3.symm.trans hj)
          subst heq; rw [hgFree] at hbit; exact absurd hbit (by decide)
      split at h1
      · rename_i hS1
        have hgg : g = g' := bv8_3_add_inj h1
        subst hgg
        split at h2
        · rename_i hS2; exact hSComp hcd j₁ j₂ hS1 hS2
        · exact False.elim (hnoG j₂ h2)
      · split at h2
        · have hgg : g = g' := bv8_3_add_inj h2
          subst hgg; exact False.elim (hnoG j₁ h1)
        · exact hwf.2 hcd g' j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hex : ∃ j : Fin P.p, S j = true ∧ β j ≠ 0
        · obtain ⟨jS, hSjS, hnzS⟩ := hex
          refine ⟨c1, List.mem_cons_self .., ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj; split at hj
            · exact False.elim ((bv8_3_add_ne g).2.1 hj)
            · exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj; split at hj
            · exact False.elim ((bv8_3_add_ne g).2.2 hj)
            · exact hcons.2.1 j hj
          · intro g' hg'; rw [hc1m, hbitOr] at hg'
            rcases hg' with hbit | rfl
            · obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hbit
              refine ⟨j0, ?_, hnz0⟩; rw [hc1r j0]
              have hSf : S j0 = false := by
                cases h : S j0
                · rfl
                · exfalso; rw [hSUndec j0 h] at hj0; exact (bv8_3_add_ne g').1 hj0.symm
              simp [hSf, hj0]
            · exact ⟨jS, by rw [hc1r jS]; simp [hSjS], hnzS⟩
        · refine ⟨c0, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; split at hj
            · rename_i hSj; exact Classical.byContradiction fun hnz => hex ⟨j, hSj, hnz⟩
            · exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; split at hj
            · exact absurd hj (by decide)
            · exact hcons.2.1 j hj
          · intro g' hg'; rw [hc0m] at hg'
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
            refine ⟨j0, ?_, hnz0⟩; rw [hc0r j0]
            have hSf : S j0 = false := by
              cases h : S j0
              · rfl
              · exfalso; rw [hSUndec j0 h] at hj0; exact (bv8_3_add_ne g').1 hj0.symm
            simp [hSf, hj0]
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_SOS1_SPLIT` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_sos1_split {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd c0 c1 : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {g : Fin 64} {S : Fin P.p → Bool} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hgAct : ((nd.mm >>> g.val) &&& 1#64) = 1#64)
    (hSInG : ∀ j : Fin P.p, S j = true → nd.raw j = BitVec.ofNat 8 (3 + g.val))
    (hc0m : c0.mm = nd.mm) (hc1m : c1.mm = nd.mm)
    (hc0r : ∀ j : Fin P.p, c0.raw j = if S j then 1#8 else nd.raw j)
    (hc1r : ∀ j : Fin P.p, c1.raw j =
      if S j then BitVec.ofNat 8 (3 + g.val)
      else if nd.raw j = BitVec.ofNat 8 (3 + g.val) then
        (if l0c1HasCompDist flags then 1#8 else 0#8)
      else nd.raw j) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (c1 :: c0 :: rest) tile extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hwf0 : L0C1NodeWf flags compId c0 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc0r j, hc0m]; split
      · exact Or.inr (Or.inl rfl)
      · exact hwf.1 j
    · rw [hc0r j₁] at h1; rw [hc0r j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g').2.1 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g').2.1 h2.symm)
        · exact hwf.2 hcd g' j₁ j₂ h1 h2
  have hwf1 : L0C1NodeWf flags compId c1 := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hc1r j, hc1m]; split
      · exact Or.inr (Or.inr (Or.inr ⟨g, rfl, hgAct⟩))
      · split
        · split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · exact hwf.1 j
    · have hnd_of_c1 : ∀ j, c1.raw j = BitVec.ofNat 8 (3 + g'.val) →
          nd.raw j = BitVec.ofNat 8 (3 + g'.val) := by
        intro j hj; rw [hc1r j] at hj
        split at hj
        · rename_i hS; rw [hSInG j hS]; exact hj
        · split at hj
          · exact False.elim ((bv8_3_add_ne g').2.1 hj.symm)
          · exact hj
      exact hwf.2 hcd g' j₁ j₂ (hnd_of_c1 j₁ h1) (hnd_of_c1 j₂ h2)
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hr
    · exact hwf1
    · exact hwf0
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left
        by_cases hex : ∃ j : Fin P.p, S j = true ∧ β j ≠ 0
        · obtain ⟨jS, hSjS, hnzS⟩ := hex
          refine ⟨c1, List.mem_cons_self .., ?_, ?_, ?_⟩
          · intro j hj; rw [hc1r j] at hj
            split at hj
            · exact False.elim ((bv8_3_add_ne g).2.1 hj)
            · rename_i hSn
              split at hj
              · rename_i hrawg
                split at hj
                · rename_i hcd
                  have hne : j ≠ jS := fun he => by subst he; exact hSn hSjS
                  have hce : compId j = compId jS := hwf.2 hcd g j jS hrawg (hSInG jS hSjS)
                  rcases hβ.2.2.2 hcd j jS hne hce with h0 | h0
                  · exact h0
                  · exact absurd h0 hnzS
                · exact absurd hj (by decide)
              · exact hcons.1 j hj
          · intro j hj; rw [hc1r j] at hj
            split at hj
            · exact False.elim ((bv8_3_add_ne g).2.2 hj)
            · split at hj
              · split at hj <;> exact absurd hj (by decide)
              · exact hcons.2.1 j hj
          · intro g' hg'; rw [hc1m] at hg'
            by_cases hgg : g' = g
            · subst hgg; exact ⟨jS, by rw [hc1r jS]; simp [hSjS], hnzS⟩
            · obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
              refine ⟨j0, ?_, hnz0⟩; rw [hc1r j0]
              have hneG : x.raw j0 ≠ BitVec.ofNat 8 (3 + g.val) := fun h =>
                hgg (bv8_3_add_inj (hj0.symm.trans h))
              have hSf : S j0 = false := by
                cases h : S j0
                · rfl
                · exact False.elim (hneG (hSInG j0 h))
              rw [ite_eq_right (by rw [hSf]; decide), ite_eq_right hneG]; exact hj0
        · refine ⟨c0, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_, ?_⟩
          · intro j hj; rw [hc0r j] at hj; split at hj
            · rename_i hSj; exact Classical.byContradiction fun hnz => hex ⟨j, hSj, hnz⟩
            · exact hcons.1 j hj
          · intro j hj; rw [hc0r j] at hj; split at hj
            · exact absurd hj (by decide)
            · exact hcons.2.1 j hj
          · intro g' hg'; rw [hc0m] at hg'
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'
            refine ⟨j0, ?_, hnz0⟩; rw [hc0r j0]
            have hSf : S j0 = false := by
              cases h : S j0
              · rfl
              · exact False.elim (hex ⟨j0, h, hnz0⟩)
            simp [hSf, hj0]
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_SOS1_SINGLETON` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_sos1_singleton {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {g : Fin 64} {idx : Fin P.p} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hgAct : ((nd.mm >>> g.val) &&& 1#64) = 1#64)
    (hidx : nd.raw idx = BitVec.ofNat 8 (3 + g.val))
    (huniq : ∀ j : Fin P.p, j ≠ idx → nd.raw j ≠ BitVec.ofNat 8 (3 + g.val))
    (hm' : nd'.mm = nd.mm &&& ~~~(1#64 <<< g.val))
    (hr' : ∀ j : Fin P.p, nd'.raw j = if j = idx then 2#8 else nd.raw j) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd' :: rest) tile extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hbitAnd : ∀ g' : Fin 64,
      (((nd.mm &&& ~~~(1#64 <<< g.val)) >>> g'.val) &&& 1#64) = 1#64 ↔
        (((nd.mm >>> g'.val) &&& 1#64) = 1#64 ∧ g' ≠ g) := by
    intro g'
    have hlt := g.isLt; have hlt' := g'.isLt
    constructor
    · intro h
      have h0 := congrArg (fun bv => bv.getLsbD 0) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero] at h0
      have hne : g' ≠ g := by intro he; subst he; simp [hlt] at h0
      refine ⟨?_, hne⟩
      apply BitVec.eq_of_getLsbD_eq; intro k
      cases k with
      | zero =>
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, Nat.add_zero]
        cases hm : nd.mm.getLsbD g'.val
        · simp at hm; simp [hm, hlt'] at h0
        · simp
      | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
    · rintro ⟨h1, hne⟩
      have h1' := congrArg (fun bv => bv.getLsbD 0) h1
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
        Nat.add_zero] at h1'
      have hmmT : nd.mm.getLsbD g'.val = true := by simpa [hlt'] using h1'
      apply BitVec.eq_of_getLsbD_eq; intro k
      cases k with
      | zero =>
        have hneV : g'.val ≠ g.val := fun hv => hne (Fin.ext hv)
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.add_zero]
        by_cases hltg : g'.val < g.val
        · simp [hlt', hltg, hmmT]
        · have hsub : g'.val - g.val ≠ 0 := by omega
          have : ¬ (g'.val - g.val = 0) := hsub
          simp [hlt', hltg, hmmT, this]
      | succ k' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g' j₁ j₂ h1 h2 => ?_⟩
    · rw [hr' j, hm']; split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rename_i hne
        rcases hwf.1 j with h0 | h1 | h2 | ⟨g', h3, hbit⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · have hgg : g' ≠ g := fun he => by subst he; exact huniq j hne h3
          exact Or.inr (Or.inr (Or.inr ⟨g', h3, (hbitAnd g').mpr ⟨hbit, hgg⟩⟩))
    · rw [hr' j₁] at h1; rw [hr' j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g').2.2 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g').2.2 h2.symm)
        · exact hwf.2 hcd g' j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; split at hj
          · exact absurd hj (by decide)
          · exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; split at hj
          · rename_i hjeq; rw [hjeq]
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hgAct
            by_cases he : j0 = idx
            · rw [he] at hnz0; exact hnz0
            · exact False.elim (huniq j0 he hj0)
          · exact hcons.2.1 j hj
        · intro g' hg'; rw [hm', hbitAnd] at hg'
          obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g' hg'.1
          have hne : j0 ≠ idx := fun he => by
            subst he; exact hg'.2 (bv8_3_add_inj (hj0.symm.trans hidx))
          exact ⟨j0, by rw [hr' j0]; simp [hne, hj0], hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- Support upper bound: `supportCount β ≤ k1 + n_und` for any `β` consistent with `nd`. -/
theorem l0c1_supportCount_le_k1_add_und {p : Nat} {nd : L0C1Node p} {β : RVec p}
    (hcons : L0C1NodeConsistent nd β) :
    supportCount β ≤
      finCount (fun j : Fin p => nd.raw j == 2#8) +
      finCount (fun j : Fin p => nd.raw j != 1#8 && nd.raw j != 2#8) := by
  have hcast : ∀ (q : Fin p → Bool),
      (finCount q : Rat) = finSum (fun i : Fin p => if q i then (1 : Rat) else 0) :=
    fun q => finCount_cast_rat q
  have hle_rat : (supportCount β : Rat) ≤
      (finCount (fun j : Fin p => nd.raw j == 2#8) : Rat) +
      (finCount (fun j : Fin p => nd.raw j != 1#8 && nd.raw j != 2#8) : Rat) := by
    unfold supportCount
    rw [hcast, hcast, hcast, ← finSum_add]
    refine finSum_le fun j => ?_
    by_cases h1 : nd.raw j = 1#8
    · have hz := hcons.1 j h1
      simp [h1, hz]; grind
    · by_cases h2 : nd.raw j = 2#8
      · by_cases hnz : β j ≠ 0 <;> simp [h2, hnz] <;> grind
      · by_cases hnz : β j ≠ 0 <;> simp [h1, h2, hnz] <;> grind
  have hcastAdd : (supportCount β : Rat) ≤
      ((finCount (fun j : Fin p => nd.raw j == 2#8) +
        finCount (fun j : Fin p => nd.raw j != 1#8 && nd.raw j != 2#8) : Nat) : Rat) := by
    simpa [Rat.natCast_add] using hle_rat
  exact Rat.natCast_le_natCast.mp hcastAdd

/-- `OP_INFEAS` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_infeas {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hinf : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → ¬ L0C1NodeConsistent nd β) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol rest tile extra := by
  refine ⟨hinv.1, fun x hx => hinv.2.1 x (List.mem_cons_of_mem _ hx), hinv.2.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
  · exact Or.inl h1
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact False.elim (hinf β hβ hcons)
    · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_COLLAPSE0` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_collapse0 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hfull : finCount (fun j : Fin P.p => nd.raw j == 2#8) +
      finCount (fun g : Fin 64 => bit64Test nd.mm g.val) = K)
    (hm' : nd'.mm = nd.mm)
    (hr' : ∀ j : Fin P.p, nd'.raw j = if nd.raw j = 0#8 then 1#8 else nd.raw j) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd' :: rest) tile extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hr' j, hm']; split
      · exact Or.inr (Or.inl rfl)
      · exact hwf.1 j
    · rw [hr' j₁] at h1; rw [hr' j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g).2.1 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g).2.1 h2.symm)
        · exact hwf.2 hcd g j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; split at hj
          · rename_i h0
            refine Classical.byContradiction fun hnz => ?_
            have hcard : supportCount β ≤ K := by
              have hc := hβ.2.1; unfold l0c1CardMode at hc
              split at hc
              · simp [CardFeas] at hc; omega
              · simpa [CardFeas] using hc
            let β0 : RVec P.p := fun i => if i = j then 0 else β i
            have hcons0 : L0C1NodeConsistent x β0 := by
              refine ⟨(fun i hi => by
                  dsimp only [β0]; by_cases he : i = j
                  · simp [he]
                  · simp [he]; exact hcons.1 i hi),
                (fun i hi => by
                  dsimp only [β0]
                  have hne : i ≠ j := fun he =>
                    by subst he; rw [h0] at hi; exact absurd hi (by decide)
                  simp [hne, hcons.2.1 i hi]),
                (fun g hg => by
                  obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
                  have hne : j0 ≠ j := fun he => by
                    subst he; rw [h0] at hj0; exact (bv8_3_add_ne g).1 hj0.symm
                  exact ⟨j0, hj0, by dsimp only [β0]; simp [hne, hnz0]⟩)⟩
            have hge0 := l0c1_fixed1_add_mp_le_support hcons0
            have hinc : supportCount β0 + 1 = supportCount β := by
              have hcast : ∀ v : RVec P.p,
                  (supportCount v : Rat) = finSum (fun i : Fin P.p =>
                    if (if v i = 0 then false else true) then (1 : Rat) else 0) :=
                fun v => by unfold supportCount; exact finCount_cast_rat _
              have h1s : (1 : Rat) = finSum (fun i : Fin P.p => if i = j then (1 : Rat) else 0) :=
                (finSum_ite_eq j 1).symm
              have hrat : (supportCount β0 : Rat) + 1 = (supportCount β : Rat) := by
                rw [hcast, hcast]
                conv => lhs; rhs; rw [h1s]
                rw [← finSum_add]
                refine finSum_congr fun i => ?_
                dsimp only [β0]
                by_cases he : i = j
                · subst he; simp [hnz]; exact Rat.zero_add 1
                · by_cases hnzI : β i = 0 <;> simp [he, hnzI] <;> exact Rat.add_zero _
              have hnat : ((supportCount β0 + 1 : Nat) : Rat) = (supportCount β : Rat) := by
                simpa [Rat.natCast_add] using hrat
              exact Rat.natCast_inj.mp hnat
            omega
          · exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; split at hj
          · exact absurd hj (by decide)
          · exact hcons.2.1 j hj
        · intro g hg; rw [hm'] at hg
          obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
          have hne0 : x.raw j0 ≠ 0#8 := by rw [hj0]; exact (bv8_3_add_ne g).1
          exact ⟨j0, by rw [hr' j0, ite_eq_right hne0]; exact hj0, hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_COLLAPSE1` preservation of `L0C1PoolInv`. -/
theorem l0c1_poolInv_collapse1 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hex : l0c1HasExactK flags = true)
    (hnoMp : ∀ j : Fin P.p, nd.raw j = 0#8 ∨ nd.raw j = 1#8 ∨ nd.raw j = 2#8)
    (hfull : finCount (fun j : Fin P.p => nd.raw j == 2#8) +
      finCount (fun j : Fin P.p => nd.raw j == 0#8) = K)
    (hm' : nd'.mm = 0#64)
    (hr' : ∀ j : Fin P.p, nd'.raw j = if nd.raw j = 0#8 then 2#8 else nd.raw j) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd' :: rest) tile extra := by
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun _ g j₁ _ h1 _ => ?_⟩
    · rw [hr' j]; rcases hnoMp j with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    · rw [hr' j₁] at h1; rcases hnoMp j₁ with h0 | h1' | h2'
      · simp only [h0, ↓reduceIte] at h1; exact False.elim ((bv8_3_add_ne g).2.2 h1.symm)
      · have hne : (1#8 : BitVec 8) ≠ 0#8 := by decide
        simp only [h1', hne, ↓reduceIte] at h1; exact False.elim ((bv8_3_add_ne g).2.1 h1.symm)
      · have hne : (2#8 : BitVec 8) ≠ 0#8 := by decide
        simp only [h2', hne, ↓reduceIte] at h1; exact False.elim ((bv8_3_add_ne g).2.2 h1.symm)
  refine ⟨hinv.1, ?_, hinv.2.2.1, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3 | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · right; left; refine ⟨nd', List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro j hj; rw [hr' j] at hj; split at hj
          · exact absurd hj (by decide)
          · exact hcons.1 j hj
        · intro j hj; rw [hr' j] at hj; split at hj
          · rename_i h0
            intro hz
            have hcard : supportCount β = K := by
              have hc := hβ.2.1; unfold l0c1CardMode at hc; simp [hex, CardFeas] at hc; exact hc
            let nd0 : L0C1Node P.p := ⟨fun i => if i = j then 1#8 else x.raw i, 0#64⟩
            have hcons0 : L0C1NodeConsistent nd0 β := by
              refine ⟨(fun i hi => by
                  dsimp only [nd0] at hi; by_cases he : i = j
                  · rw [he]; exact hz
                  · rw [ite_eq_right he] at hi; exact hcons.1 i hi),
                (fun i hi => by
                  dsimp only [nd0] at hi; by_cases he : i = j
                  · rw [ite_eq_left he] at hi; exact absurd hi (by decide)
                  · rw [ite_eq_right he] at hi; exact hcons.2.1 i hi),
                (fun g hg => by dsimp only [nd0] at hg; simp at hg)⟩
            have hle0 := l0c1_supportCount_le_k1_add_und hcons0
            have hdec : finCount (fun i : Fin P.p => nd0.raw i == 2#8) +
                finCount (fun i : Fin P.p => nd0.raw i != 1#8 && nd0.raw i != 2#8) + 1 = K := by
              rw [← hfull]
              have hcast : ∀ (q : Fin P.p → Bool),
                  (finCount q : Rat) = finSum (fun i : Fin P.p => if q i then (1 : Rat) else 0) :=
                fun q => finCount_cast_rat q
              have h1s : (1 : Rat) = finSum (fun i : Fin P.p => if i = j then (1 : Rat) else 0) :=
                (finSum_ite_eq j 1).symm
              have hrat : (finCount (fun i : Fin P.p => nd0.raw i == 2#8) : Rat) +
                  (finCount (fun i : Fin P.p => nd0.raw i != 1#8 && nd0.raw i != 2#8) : Rat) + 1 =
                  (finCount (fun i : Fin P.p => x.raw i == 2#8) : Rat) +
                  (finCount (fun i : Fin P.p => x.raw i == 0#8) : Rat) := by
                rw [hcast, hcast, hcast, hcast]
                conv => lhs; rhs; rw [h1s]
                rw [← finSum_add, ← finSum_add, ← finSum_add]
                refine finSum_congr fun i => ?_
                by_cases he : i = j
                · subst he
                  have h1 : nd0.raw i = 1#8 := by dsimp only [nd0]; simp
                  rw [h1, h0]
                  have : ((1#8 == 2#8) = false) ∧ ((1#8 != 1#8 && 1#8 != 2#8) = false) ∧
                      ((0#8 == 2#8) = false) ∧ ((0#8 == 0#8) = true) := by decide
                  simp [this]; grind
                · have hraw : nd0.raw i = x.raw i := by dsimp only [nd0]; simp [he]
                  rw [hraw]
                  rcases hnoMp i with ha | hb | hc
                  · rw [ha]
                    have : ((0#8 == 2#8) = false) ∧ ((0#8 != 1#8 && 0#8 != 2#8) = true) ∧
                        ((0#8 == 0#8) = true) := by decide
                    simp [he, this]; grind
                  · rw [hb]
                    have : ((1#8 == 2#8) = false) ∧ ((1#8 != 1#8 && 1#8 != 2#8) = false) ∧
                        ((1#8 == 0#8) = false) := by decide
                    simp [he, this]; grind
                  · rw [hc]
                    have : ((2#8 == 2#8) = true) ∧ ((2#8 != 1#8 && 2#8 != 2#8) = false) ∧
                        ((2#8 == 0#8) = false) := by decide
                    simp [he, this]; grind
              have hnat : ((finCount (fun i : Fin P.p => nd0.raw i == 2#8) +
                  finCount (fun i : Fin P.p =>
                    nd0.raw i != 1#8 && nd0.raw i != 2#8) + 1 : Nat) : Rat) =
                  ((finCount (fun i : Fin P.p => x.raw i == 2#8) +
                    finCount (fun i : Fin P.p => x.raw i == 0#8) : Nat) : Rat) := by
                simpa [Rat.natCast_add] using hrat
              exact Rat.natCast_inj.mp hnat
            omega
          · exact hcons.2.1 j hj
        · intro g hg; rw [hm'] at hg; simp at hg
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- Buffering top-of-stack node into `tile` preserves `L0C1PoolInv`. -/
theorem l0c1_poolInv_buffer_leaf {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {tile : List (L0C1TileLeaf P.p)} {lf : L0C1TileLeaf P.p} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) tile extra)
    (hnd : lf.nd = nd)
    (hlv : L0C1TileLeafValid M K pool lf) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol rest (tile ++ [lf]) extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  refine ⟨hinv.1, fun x hx => hinv.2.1 x (List.mem_cons_of_mem _ hx), ?_, fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ht | rfl
    · exact hinv.2.2.1 x ht
    · exact ⟨hnd ▸ hwf, hlv⟩
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | ⟨x, hx, hcons⟩ | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · exact Or.inr (Or.inr (Or.inl ⟨lf, List.mem_append_right _ (List.mem_singleton_self _),
          hnd ▸ hcons⟩))
      · exact Or.inr (Or.inl ⟨x, hr, hcons⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, hcons⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

/-- `OP_SCREEN` preservation of `L0C1PoolInv` (bulk `FIXED0` screening on stack top). -/
theorem l0c1_poolInv_screen_fix0 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {nd nd' : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {S : Fin P.p → Bool} {extra : RVec P.p → Prop}
    (hinv : L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd :: rest) [] extra)
    (hfull : pool.len = M) (hM : 0 < M)
    (hSUndec : ∀ j : Fin P.p, S j = true → nd.raw j = 0#8)
    (hm' : nd'.mm = nd.mm)
    (hr' : ∀ j : Fin P.p, nd'.raw j = if S j then 1#8 else nd.raw j)
    (hscr : ∀ β : RVec P.p, L0C1Feas P flags K dmin compId β → L0C1NodeConsistent nd β →
      (∃ j : Fin P.p, S j = true ∧ β j ≠ 0) →
      pool.pHi (M - 1) - unifiedL0Obj P lam0 β ≤ tol) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (nd' :: rest) [] extra := by
  have hwf := hinv.2.1 nd (List.mem_cons_self ..)
  have hwf' : L0C1NodeWf flags compId nd' := by
    refine ⟨fun j => ?_, fun hcd g j₁ j₂ h1 h2 => ?_⟩
    · rw [hr' j, hm']; split
      · exact Or.inr (Or.inl rfl)
      · exact hwf.1 j
    · rw [hr' j₁] at h1; rw [hr' j₂] at h2
      split at h1
      · exact False.elim ((bv8_3_add_ne g).2.1 h1.symm)
      · split at h2
        · exact False.elim ((bv8_3_add_ne g).2.1 h2.symm)
        · exact hwf.2 hcd g j₁ j₂ h1 h2
  refine ⟨hinv.1, ?_, (fun _ hm => by cases hm), fun β hβ => ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwf'
    · exact hinv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hinv.2.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | ⟨_, hm, _⟩ | h4 | hex
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · by_cases hex : ∃ j : Fin P.p, S j = true ∧ β j ≠ 0
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfull, hM, hscr β hβ hcons hex⟩)))
        · right; left; refine ⟨nd', List.mem_cons_self .., ?_, ?_, ?_⟩
          · intro j hj; rw [hr' j] at hj; split at hj
            · rename_i hSj; exact Classical.byContradiction fun hnz => hex ⟨j, hSj, hnz⟩
            · exact hcons.1 j hj
          · intro j hj; rw [hr' j] at hj; split at hj
            · exact absurd hj (by decide)
            · exact hcons.2.1 j hj
          · intro g hg; rw [hm'] at hg
            obtain ⟨j0, hj0, hnz0⟩ := hcons.2.2 g hg
            have hSf : S j0 = false := by
              cases h : S j0
              · rfl
              · exfalso; rw [hSUndec j0 h] at hj0; exact (bv8_3_add_ne g).1 hj0.symm
            exact ⟨j0, by rw [hr' j0]; simp [hSf, hj0], hnz0⟩
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · cases hm
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hex)))

end

#assert_std3 l0c1_poolInv_pool_insert
#assert_std3 l0c1_poolInv_branch
#assert_std3 l0c1_poolInv_sos1_branch
#assert_std3 l0c1_poolInv_sos1_split
#assert_std3 l0c1_poolInv_sos1_singleton
#assert_std3 l0c1_supportCount_le_k1_add_und
#assert_std3 l0c1_poolInv_infeas
#assert_std3 l0c1_poolInv_collapse0
#assert_std3 l0c1_poolInv_collapse1
#assert_std3 l0c1_poolInv_buffer_leaf
#assert_std3 l0c1_poolInv_screen_fix0

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
