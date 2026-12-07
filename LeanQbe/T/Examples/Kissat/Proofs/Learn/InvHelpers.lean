/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Witness Invariant Preservation Helpers for `Proofs.Learn` (`Proofs.Learn.InvHelpers`)

Provides small-footprint preservation theorems for `LearnOtfsCoreInvW`, `LearnCutCoreInvW`,
`LearnSparseCoreInvW`, and `ReduceSparseCoreInvW` under:
1. Unassigned-literal trail-length pigeonhole (`learnOtfs_vals_zero_iff`,
   `learnOtfs_trail_end_lt_of_unassigned`).
2. `kissat_assign_at_level` (`chronoAssign_preserves_learnSparse`).
3. Clause literal swap (`swapCl_preserves_learnCutCore`).
4. Setting `used` bits (`31 << 27`) on learned clauses (`orUsed31_preserves_reduceSparse`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `vals_zero_iff` & `trail_end_lt_of_unassigned` -/

private theorem list_nodup_map_of_inj {α β : Type _} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, list_nodup_map_of_inj f hnd.2 fun a ha b hb =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    exact hnd.1 (hxy ▸ hy)

private theorem nodup_range_le_of_lt {m : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < m) → xs.length ≤ m := by
  induction m with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hperm : xs.Perm (m :: xs.erase m) := List.perm_cons_erase hm
      have hnd' : (xs.erase m).Nodup := hnd.erase m
      have hnin : m ∉ xs.erase m := hnd.not_mem_erase
      have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hxm : x ≠ m := fun heq => hnin (heq ▸ hx)
        have := hlt x (List.mem_of_mem_erase hx); omega
      have hle := ih hnd' hlt'
      have hlen : xs.length = (xs.erase m).length + 1 := by simpa using hperm.length_eq
      omega
    · have hlt' : ∀ x ∈ xs, x < m := fun x hx => by
        have hxm : x ≠ m := fun heq => hm (heq ▸ hx)
        have := hlt x hx; omega
      exact Nat.le_trans (ih hnd hlt') (Nat.le_succ m)

private theorem inj_lt_of_missing {n m v : Nat} (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hlt : ∀ i < n, f i < m) (hv : v < m) (hmiss : ∀ i < n, f i ≠ v) : n < m := by
  let g : Nat → Nat := fun x => if x < v then x else x - 1
  let xs : List Nat := (List.range n).map (fun i => g (f i))
  have hnd : xs.Nodup := by
    refine list_nodup_map_of_inj (fun i => g (f i)) List.nodup_range fun i hi j hj heq => ?_
    rw [List.mem_range] at hi hj
    have hfi := hmiss i hi; have hfj := hmiss j hj
    have hfeq : f i = f j := by
      dsimp only [g] at heq
      split at heq <;> split at heq <;> omega
    exact hinj i j hi hj hfeq
  have hxs_lt : ∀ x ∈ xs, x < m - 1 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.mem_range] at hi
    have := hlt i hi; have := hmiss i hi
    dsimp only [g]; split <;> omega
  have hle := nodup_range_le_of_lt hnd hxs_lt
  have hlen : xs.length = n := by simp [xs]
  omega

public theorem learnOtfs_vals_zero_iff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnOtfsCoreInvW F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 →
      ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro hz i hi heqv
  have hcases : (vs.trail[i]?.getD 0#32).toNat = l ∨
      (vs.trail[i]?.getD 0#32).toNat = l ^^^ 1 := by
    have hx := nat_xor1_div2 l
    have hne := nat_xor1_ne_self l
    omega
  rcases hcases with h1 | h2
  · have ht := hw.trail_vals_true i hi; rw [h1, hz] at ht; cases ht
  · have hf := hw.trail_vals_true i hi
    have hneg := (hw.vals_neg_iff l hl).mpr (by rw [← h2]; exact hf)
    rw [hz] at hneg; cases hneg

public theorem learnOtfs_trail_end_lt_of_unassigned {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : LearnOtfsCoreInvW F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (v := l / 2) (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega)
    (by omega) (learnOtfs_vals_zero_iff hw hl hun)

/-! ## 2. `kissat_assign_at_level` Preservation (`chronoAssign_preserves_learnSparse`) -/

/-- Small-footprint preservation of `LearnSparseCoreInvW` under `kissat_assign_at_level`. -/
public theorem chronoAssign_preserves_learnSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : LearnSparseCoreInvW F0 F_cur h vs)
    (hlen : AssignLvlLengthsOk h vs) {lit rsn alvl : BitVec 32}
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)} {unass' : BitVec 64}
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (halvl_le : alvl.toNat ≤ h.cur_level.toNat)
    (hpos_rsn : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32)
    (hl0 : alvl = 0#32 → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hrsn : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ alvl.toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧
        arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = lit.toNat ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat)
    (hrsn_mem : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      lit.toNat ∈ arenaClauseLits vs.arena rsn.toNat) :
    let h' := assignLvlHdr h alvl unass'
    let vs' := assignLvlArrVals h vs lit rsn alvl flags' phases'
    LearnSparseCoreInvW F0 F_cur h' vs' := by
  intro h' vs'
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hlen.cur_vars_le
  have hte_lt := learnOtfs_trail_end_lt_of_unassigned hw.toLearnOtfsCoreInvW hlit hun
  have hnot_var := learnOtfs_vals_zero_iff hw.toLearnOtfsCoreInvW hlit hun
  have hnlit_lt := nat_xor1_lt hlit
  have hne_lit := nat_xor1_ne_self lit.toNat
  let v := lit.toNat / 2
  let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else rsn
  have hv_lt : v < h.max_vars.toNat := by omega
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hte_lt32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hte_eq : h'.trail_end.toNat = h.trail_end.toNat + 1 := bv64_add1_toNat (by omega)
  have htrl_get : ∀ i < h'.trail_end.toNat, (vs'.trail[i]?.getD 0#32).toNat =
      if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := fun i _ => by
    dsimp only [vs', assignLvlArrVals]
    by_cases he : i = h.trail_end.toNat
    · subst he
      rw [ite_eq_left rfl, List.getElem?_set_self (by rw [hlen.trail_len]; exact hte_max),
        Option.getD_some]
    · rw [ite_eq_right he, List.getElem?_set_ne (Ne.symm he)]
  have hlvl_get : ∀ w < h.cur_vars.toNat, (vs'.level[w]?.getD 0#32).toNat =
      if w = v then alvl.toNat else (vs.level[w]?.getD 0#32).toNat := fun w _ => by
    dsimp only [vs', assignLvlArrVals]
    by_cases he : w = v
    · subst he
      rw [ite_eq_left rfl, List.getElem?_set_self (by rw [hlen.level_len]; exact hv_lt),
        Option.getD_some]
    · rw [ite_eq_right he, List.getElem?_set_ne (Ne.symm he)]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat, vs'.values[l]?.getD 0#8 =
      if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
      else vs.values[l]?.getD 0#8 := fun l hl => by
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; dsimp only [vs', assignLvlArrVals]; simp only [↓reduceIte]
      rw [List.getElem?_set_self (by simp [hlen.values_len]; omega)]; rfl
    · dsimp only [vs', assignLvlArrVals]; simp only [h1, ↓reduceIte]
      rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = lit.toNat
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem?_set_self (by rw [hlen.values_len]; omega)]; rfl
      · simp only [h2, ↓reduceIte]; rw [List.getElem?_set_ne (Ne.symm h2)]
  have hrsn_get : ∀ w < h.cur_vars.toNat, vs'.reason[w]?.getD 0xFFFFFFFF#32 =
      if w = v then rsn' else vs.reason[w]?.getD 0xFFFFFFFF#32 := fun w _ => by
    dsimp only [vs', assignLvlArrVals]
    by_cases he : w = v
    · subst he
      rw [ite_eq_left rfl, List.getElem?_set_self (by rw [hlen.reason_len]; exact hv_lt),
        Option.getD_some]
    · rw [ite_eq_right he, List.getElem?_set_ne (Ne.symm he)]
  have hrsn_step : ∀ {idx p : Nat} {rsn_i : BitVec 32} {lim : Nat},
      lim ≤ idx → idx < h'.trail_end.toNat → p < 2 * h.cur_vars.toNat → rsn_i ≠ 0xFFFFFFFF#32 →
      (if (rsn_i &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn_i &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < lim, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat)
      else
        rsn_i.toNat ∈ arenaClauseRefs h vs.arena ∧
        arenaClauseGarb vs.arena rsn_i.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn_i.toNat,
          q = p ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < lim, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat) →
      if (rsn_i &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn_i &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vs'.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs'.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs'.level[ot / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat)
      else
        rsn_i.toNat ∈ arenaClauseRefs h' vs'.arena ∧
        arenaClauseGarb vs'.arena rsn_i.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs'.arena rsn_i.toNat,
          q = p ∨
          ((vs'.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < idx, (vs'.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs'.level[q / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat := by
    intro idx p rsn_i lim hlim hidx hp _ hsrc
    have hm_le : lim ≤ h.trail_end.toNat := by omega
    have hstep_lv0 : ∀ q, q < 2 * h.cur_vars.toNat →
        (vs.level[q / 2]?.getD 0#32).toNat = 0 → vs.values[q]?.getD 0#8 = 0xFF#8 →
        (vs'.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[q]?.getD 0#8 = 0xFF#8 := by
      intro q hq_lt hl0_q hf_q
      have hq_ne1 : q ≠ lit.toNat ^^^ 1 := by
        intro hq1
        have hv1 := (hw.vals_neg_iff q hq_lt).mp hf_q
        rw [hq1, nat_xor1_xor1] at hv1
        rw [hun] at hv1; exact absurd hv1 (by decide)
      have hq_ne0 : q ≠ lit.toNat := fun hq0 => by
        rw [hq0, hun] at hf_q; exact absurd hf_q (by decide)
      have hqv : q / 2 ≠ v := by have := nat_xor1_div2 lit.toNat; omega
      refine ⟨?_, ?_⟩
      · rw [hlvl_get _ (by omega), ite_eq_right hqv]; exact hl0_q
      · rw [hvals_get q hq_lt, ite_eq_right hq_ne1, ite_eq_right hq_ne0]; exact hf_q
    by_cases hbin : (rsn_i &&& 0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at hsrc ⊢
      obtain ⟨hot, hent, ⟨hl0_ot, hf_ot⟩ | ⟨m, hm, hmeq, hle⟩⟩ := hsrc
      · exact ⟨hot, hent, Or.inl (hstep_lv0 _ hot hl0_ot hf_ot)⟩
      · have hot_v : (rsn_i &&& 0x7FFFFFFF#32).toNat / 2 ≠ v := by
          intro heqv; have hme := hnot_var m (by omega); rw [hmeq] at hme
          exact hme (by simpa [nat_xor1_div2] using heqv)
        refine ⟨hot, hent, Or.inr ⟨m, by omega, ?_, ?_⟩⟩
        · rw [htrl_get m (by omega)]; simp [show m ≠ h.trail_end.toNat by omega, hmeq]
        · rw [hlvl_get _ (by omega), ite_eq_right hot_v]; exact hle
    · rw [ite_eq_right hbin] at hsrc ⊢
      refine ⟨hsrc.1, hsrc.2.1, fun q hq => ?_⟩
      rcases hsrc.2.2 q hq with rfl | ⟨hl0_q, hf_q⟩ | ⟨m, hm, hmeq, hle⟩
      · exact Or.inl rfl
      · have hq_lt : q < 2 * h.cur_vars.toNat := hw.arena.lits_lt _ hsrc.1 hsrc.2.1 q hq
        exact Or.inr (Or.inl (hstep_lv0 q hq_lt hl0_q hf_q))
      · refine Or.inr (Or.inr ⟨m, by omega, ?_, ?_⟩)
        · rw [htrl_get m (by omega)]; simp [show m ≠ h.trail_end.toNat by omega, hmeq]
        · have hq_lt : q < 2 * h.cur_vars.toNat := hw.arena.lits_lt _ hsrc.1 hsrc.2.1 q hq
          have hqv : q / 2 ≠ v := by
            intro heqv; have hme := hnot_var m (by omega); rw [hmeq] at hme
            exact hme (by simpa [nat_xor1_div2] using heqv)
          rw [hlvl_get _ (by omega), ite_eq_right hqv]; exact hle
  have hreason_all : ∀ idx < h'.trail_end.toNat,
      let p := (vs'.trail[idx]?.getD 0#32).toNat
      let rsn_i := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn_i ≠ 0xFFFFFFFF#32 →
        if (rsn_i &&& 0x80000000#32) ≠ 0#32 then
          let ot := (rsn_i &&& 0x7FFFFFFF#32).toNat
          ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
          (((vs'.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[ot]?.getD 0#8 = 0xFF#8) ∨
            ∃ m < idx, (vs'.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
              (vs'.level[ot / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat)
        else
          rsn_i.toNat ∈ arenaClauseRefs h' vs'.arena ∧
          arenaClauseGarb vs'.arena rsn_i.toNat = false ∧
          ∀ q ∈ arenaClauseLits vs'.arena rsn_i.toNat,
            q = p ∨
            ((vs'.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[q]?.getD 0#8 = 0xFF#8) ∨
            ∃ m < idx, (vs'.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
              (vs'.level[q / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat := by
    intro idx hidx; dsimp only; intro hne
    rw [htrl_get idx hidx] at hne ⊢
    by_cases hie : idx = h.trail_end.toNat
    · subst hie; simp only [↓reduceIte] at hne ⊢
      rw [hrsn_get v (by omega)] at hne ⊢; simp only [↓reduceIte] at hne ⊢
      by_cases hal0 : alvl = 0#32
      · simp [rsn', hal0] at hne
      · have halpos : 0 < alvl.toNat := Nat.pos_of_ne_zero fun h0 => hal0 (BitVec.eq_of_toNat_eq h0)
        simp only [rsn', hal0, ↓reduceIte] at hne ⊢
        refine hrsn_step (lim := h.trail_end.toNat) (Nat.le_refl _) hidx hlit hne ?_
        rw [hlvl_get v (by omega), ite_eq_left rfl]; exact hrsn halpos hne
    · have hilt : idx < h.trail_end.toNat := by omega
      simp only [hie, ↓reduceIte] at hne ⊢; have hnv := hnot_var idx hilt
      have hlt_p := hw.trail_lits_lt idx hilt
      rw [hrsn_get _ (by omega), ite_eq_right hnv] at hne ⊢
      refine hrsn_step (lim := idx) (Nat.le_refl _) hidx hlt_p hne ?_
      rw [hlvl_get _ (by omega), ite_eq_right hnv]; exact hw.reason_inv idx hilt hne
  have hreason_mem_all : ∀ idx < h'.trail_end.toNat,
      let p := (vs'.trail[idx]?.getD 0#32).toNat
      let rsn_i := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn_i ≠ 0xFFFFFFFF#32 → (rsn_i &&& 0x80000000#32) = 0#32 →
        p ∈ arenaClauseLits vs'.arena rsn_i.toNat := by
    intro idx hidx; dsimp only; intro hne hlg
    rw [htrl_get idx hidx] at hne hlg ⊢
    by_cases hie : idx = h.trail_end.toNat
    · subst hie; simp only [↓reduceIte] at hne hlg ⊢
      rw [hrsn_get v (by omega)] at hne hlg ⊢; simp only [↓reduceIte] at hne hlg ⊢
      by_cases hal0 : alvl = 0#32
      · simp [rsn', hal0] at hne
      · have halpos : 0 < alvl.toNat := Nat.pos_of_ne_zero fun h0 => hal0 (BitVec.eq_of_toNat_eq h0)
        simp only [rsn', hal0, ↓reduceIte] at hne hlg ⊢
        exact hrsn_mem halpos hne hlg
    · have hilt : idx < h.trail_end.toNat := by omega
      simp only [hie, ↓reduceIte] at hne hlg ⊢; have hnv := hnot_var idx hilt
      have hlt_p := hw.trail_lits_lt idx hilt
      rw [hrsn_get _ (by omega), ite_eq_right hnv] at hne hlg ⊢
      exact hw.reason_lit_mem idx hilt hne hlg
  exact {
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero
    arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
      hw.arena.lits_lt, hw.arena.entails⟩
    arena_nodup := hw.arena_nodup
    watches := sparseWatches_of_refs_subset hw.watches rfl rfl (fun _ hr => hr)
      hw.watches.srch_ok (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩)
    cur_level_le := by
      change h.cur_level.toNat ≤ h'.trail_end.toNat
      rw [hte_eq]; have := hw.cur_level_le; omega
    trail_lits_lt := fun i hi => by
      rw [htrl_get i hi]; split
      · exact hlit
      · exact hw.trail_lits_lt i (by omega)
    trail_vars_nodup := fun i j hi hj hveq => by
      rw [htrl_get i hi, htrl_get j hj] at hveq
      split at hveq <;> split at hveq
      · omega
      · exact absurd hveq.symm (hnot_var j (by omega))
      · exact absurd hveq (hnot_var i (by omega))
      · exact hw.trail_vars_nodup i j (by omega) (by omega) hveq
    vals_domain := fun l hl => by
      rw [hvals_get l hl]; split
      · exact Or.inr (Or.inr rfl)
      · split
        · exact Or.inr (Or.inl rfl)
        · exact hw.vals_domain l hl
    vals_neg_iff := fun l hl => by
      have hcv_eq : h'.cur_vars = h.cur_vars := rfl
      rw [hcv_eq] at hl
      have hl_opp : l ^^^ 1 < 2 * h.cur_vars.toNat := nat_xor1_lt hl
      rw [hvals_get l hl, hvals_get (l ^^^ 1) hl_opp]
      by_cases hneg : l = lit.toNat ^^^ 1
      · have hpos : l ^^^ 1 = lit.toNat := by rw [hneg, nat_xor1_xor1]
        have hxx := nat_xor1_xor1 lit.toNat
        simp [hneg, hxx, hne_lit.symm]
      · by_cases hpos : l = lit.toNat
        · simp [hpos, hne_lit.symm]
        · have hneg' : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun hx => by
            have := congrArg (· ^^^ 1) hx
            rw [nat_xor1_xor1, nat_xor1_xor1] at this; exact hpos this
          have hpos' : l ^^^ 1 ≠ lit.toNat := fun hx => by
            have := congrArg (· ^^^ 1) hx; rw [nat_xor1_xor1] at this; exact hneg this
          simp only [hneg, hpos, hneg', hpos', ↓reduceIte]
          exact hw.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
      · simp only [hie, ↓reduceIte]
        rw [hvals_get _ hlit, ite_eq_right hne_lit.symm, ite_eq_left rfl]
      · have hilt : i < h.trail_end.toNat := by omega
        simp only [hie, ↓reduceIte]
        have hlt_p := hw.trail_lits_lt i hilt
        have hnv := hnot_var i hilt
        have h1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun hx =>
          hnv (by rw [hx, nat_xor1_div2])
        have h2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun hx => hnv (by rw [hx])
        rw [hvals_get _ hlt_p, ite_eq_right h1, ite_eq_right h2]
        exact hw.trail_vals_true i hilt
    vals_pos_on_trail := fun l hl hv1 hlvpos => by
      have hcv_eq : h'.cur_vars = h.cur_vars := rfl
      rw [hcv_eq] at hl
      rw [hvals_get l hl] at hv1
      by_cases hneg : l = lit.toNat ^^^ 1
      · simp [hneg] at hv1
      · simp only [hneg, ↓reduceIte] at hv1
        by_cases hpos : l = lit.toNat
        · exact ⟨h.trail_end.toNat, by omega, by rw [htrl_get _ (by omega)]; simp [hpos]⟩
        · simp only [hpos, ↓reduceIte] at hv1
          have hv1_old := hv1
          have hv_ne : l / 2 ≠ v := fun hdv => by
            dsimp only [v] at hdv
            have := nat_xor1_div2 lit.toNat; have := nat_xor1_ne_self lit.toNat
            omega
          rw [hlvl_get _ (by omega), ite_eq_right hv_ne] at hlvpos
          obtain ⟨i, hi, heq⟩ := hw.vals_pos_on_trail l hl hv1_old hlvpos
          exact ⟨i, by omega, by
            rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
    vals_lvl_le := fun l hl hv1 => by
      have hcv_eq : h'.cur_vars = h.cur_vars := rfl
      rw [hcv_eq] at hl
      rw [hvals_get l hl] at hv1
      by_cases hneg : l = lit.toNat ^^^ 1
      · simp [hneg] at hv1
      · simp only [hneg, ↓reduceIte] at hv1
        by_cases hpos : l = lit.toNat
        · subst hpos; rw [hlvl_get v (by omega), ite_eq_left rfl]; exact halvl_le
        · simp only [hpos, ↓reduceIte] at hv1
          have hv_ne : l / 2 ≠ v := fun hdv => by
            dsimp only [v] at hdv
            have := nat_xor1_div2 lit.toNat; have := nat_xor1_ne_self lit.toNat
            omega
          rw [hlvl_get _ (by omega), ite_eq_right hv_ne]
          exact hw.vals_lvl_le l hl hv1
    dec_earliest := fun i j hi hj hleq hdec => by
      rw [htrl_get i hi] at hleq; rw [htrl_get j hj] at hleq hdec
      by_cases hje : j = h.trail_end.toNat
      · subst hje; simp only [↓reduceIte] at hleq hdec
        rw [hlvl_get v (by omega), hrsn_get v (by omega)] at hdec; simp only [↓reduceIte] at hdec
        have hal0 : alvl ≠ 0#32 := fun hx => by rw [hx] at hdec; exact Nat.lt_irrefl 0 hdec.1
        exact absurd (by simpa [rsn', hal0] using hdec.2) (hpos_rsn hdec.1)
      · by_cases hie : i = h.trail_end.toNat
        · omega
        · have hilt : i < h.trail_end.toNat := by omega
          have hjlt : j < h.trail_end.toNat := by omega
          simp only [hie, hje, ↓reduceIte] at hleq hdec
          rw [hlvl_get _ (by have := hw.trail_lits_lt i hilt; omega),
            hlvl_get _ (by have := hw.trail_lits_lt j hjlt; omega),
            ite_eq_right (hnot_var i hilt), ite_eq_right (hnot_var j hjlt)] at hleq
          rw [hlvl_get _ (by have := hw.trail_lits_lt j hjlt; omega),
            hrsn_get _ (by have := hw.trail_lits_lt j hjlt; omega),
            ite_eq_right (hnot_var j hjlt), ite_eq_right (hnot_var j hjlt)] at hdec
          exact hw.dec_earliest i j hilt hjlt hleq hdec
    levels_inhabited := fun L hL1 hLle => by
      obtain ⟨i, hi, hli⟩ := hw.levels_inhabited L hL1 hLle
      refine ⟨i, by omega, ?_⟩; rw [htrl_get i (by omega)]
      simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
      rw [hlvl_get _ (by have := hw.trail_lits_lt i hi; omega), ite_eq_right (hnot_var i hi)]
      exact hli
    vals_level0_sound := fun l hl hv1 hli => by
      have hcv_eq : h'.cur_vars = h.cur_vars := rfl
      rw [hcv_eq] at hl
      rw [hvals_get l hl] at hv1
      by_cases hneg : l = lit.toNat ^^^ 1
      · simp [hneg] at hv1
      · simp only [hneg, ↓reduceIte] at hv1
        by_cases hpos : l = lit.toNat
        · subst hpos; rw [hlvl_get v (by omega), ite_eq_left rfl] at hli
          exact hl0 (BitVec.eq_of_toNat_eq hli)
        · simp only [hpos, ↓reduceIte] at hv1
          have hv_ne : l / 2 ≠ v := fun hdv => by
            dsimp only [v] at hdv
            have := nat_xor1_div2 lit.toNat; have := nat_xor1_ne_self lit.toNat
            omega
          rw [hlvl_get _ (by omega), ite_eq_right hv_ne] at hli
          exact hw.vals_level0_sound l hl hv1 hli
    trail_pos_inv := fun i hi => by
      rw [htrl_get i hi]; by_cases hie : i = h.trail_end.toNat
      · subst hie; simp only [↓reduceIte]; dsimp only [vs', assignLvlArrVals]
        rw [List.getElem?_set_self (by rw [hlen.trail_pos_len]; exact hv_lt),
          Option.getD_some, bv32_ofNat_toNat hte_lt32]
      · have hilt : i < h.trail_end.toNat := by omega
        simp only [hie, ↓reduceIte]; dsimp only [vs', assignLvlArrVals]
        rw [List.getElem?_set_ne (Ne.symm (hnot_var i hilt))]; exact hw.trail_pos_inv i hilt
    vals_level0_rsn_none := fun l hl hv1 hli => by
      have hcv_eq : h'.cur_vars = h.cur_vars := rfl
      rw [hcv_eq] at hl
      rw [hvals_get l hl] at hv1
      by_cases hneg : l = lit.toNat ^^^ 1
      · simp [hneg] at hv1
      · simp only [hneg, ↓reduceIte] at hv1
        by_cases hpos : l = lit.toNat
        · subst hpos; rw [hlvl_get v (by omega), ite_eq_left rfl] at hli
          have hal0 : alvl = 0#32 := BitVec.eq_of_toNat_eq hli
          rw [hrsn_get v (by omega), ite_eq_left rfl]; simp [rsn', hal0]
        · simp only [hpos, ↓reduceIte] at hv1
          have hv_ne : l / 2 ≠ v := fun hdv => by
            dsimp only [v] at hdv
            have := nat_xor1_div2 lit.toNat; have := nat_xor1_ne_self lit.toNat
            omega
          rw [hlvl_get _ (by omega), ite_eq_right hv_ne] at hli
          rw [hrsn_get _ (by omega), ite_eq_right hv_ne]
          exact hw.vals_level0_rsn_none l hl hv1 hli
    frame_trail_lt := fun L hL => Nat.le_trans (hw.frame_trail_lt L hL) (by omega)
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := fun L hL1 hLle i hi => by
      have hltL := hw.frame_trail_lt L hLle
      simp only [show L ≠ 0 by omega, ↓reduceIte] at hltL
      have hi_le := Nat.lt_of_lt_of_le hi hltL
      have hb := hw.frame_trail_before_lt L hL1 hLle i hi
      rw [htrl_get i (by omega), ite_eq_right (by omega)]
      rw [hlvl_get _ (by have := hw.trail_lits_lt i hi_le; omega), ite_eq_right (hnot_var i hi_le)]
      exact hb
    reason_inv_below := fun idx hidx _ hne => hreason_all idx hidx hne
    reason_lit_mem_below := fun idx hidx _ hne hlg => hreason_mem_all idx hidx hne hlg
    reason_inv := hreason_all
    reason_lit_mem := hreason_mem_all }

/-! ## 3. Arena Clause-Literal Swap & `OR (31 << 27)` Preservation -/

private theorem list_countP_set {α : Type _} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (y : α) (_ : i < xs.length),
      (xs.set i y).countP p + (if p xs[i] then 1 else 0) = xs.countP p + (if p y then 1 else 0)
  | [], _, _, hi => by simp at hi
  | x :: xs, 0, y, _ => by
    simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]
    by_cases hpx : p x <;> by_cases hpy : p y <;> simp [hpx, hpy] <;> omega
  | x :: xs, i + 1, y, hi => by
    have ih := list_countP_set p xs i y (by simpa using hi)
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
    by_cases hpx : p x <;> simp [hpx] <;> omega

private theorem list_swap_perm {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i (xs[j]'hj)).set j (xs[i]'hi)).Perm xs := by
  by_cases hij : j = i
  · subst hij; simp [List.set_getElem_self]
  · rw [List.perm_iff_count]; intro a
    have hc1 := list_countP_set (· == a) (xs.set i (xs[j]'hj)) j (xs[i]'hi) (by simpa using hj)
    have hc2 := list_countP_set (· == a) xs i (xs[j]'hj) hi
    simp only [List.count] at hc1 hc2 ⊢
    rw [List.getElem_set_ne (Ne.symm hij)] at hc1; omega

/-- Swapping two literals inside a clause in `vs.arena` preserves `ArenaClausesInv`,
`SparseWatchSlicesInv`, `srch_ok`, and yields a `LearnCutCoreInvW` builder for any post-watch
state `(h_w, wv', ws')`. -/
public theorem swapCl_preserves_slices_parts {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hw : LearnCutCoreInvW F0 F_cur cut h vs) {cref i j : Nat}
    (hcref : cref ∈ arenaClauseRefs h vs.arena)
    (hi : i < arenaClauseSize vs.arena cref) (hj : j < arenaClauseSize vs.arena cref) :
    let lits := vs.arena
    let li := lits[cref + 3 + i]?.getD 0#32
    let lj := lits[cref + 3 + j]?.getD 0#32
    let arena' := (lits.set (cref + 3 + i) lj).set (cref + 3 + j) li
    SparseWatchSlicesInv F_cur h arena' vs.watch_vec vs.watch_stk ∧
    arenaLargeSrchOk (arenaClauseRefs h arena') arena' ∧
    arenaClauseRefs h arena' = arenaClauseRefs h lits ∧
    arenaClauseSize arena' cref = arenaClauseSize lits cref ∧
    arenaClauseGarb arena' cref = arenaClauseGarb lits cref ∧
    (arenaClauseLits arena' cref).Perm (arenaClauseLits lits cref) ∧
    (∀ r ∈ arenaClauseRefs h lits, r ≠ cref →
      arenaClauseSize arena' r = arenaClauseSize lits r ∧
      arenaClauseGarb arena' r = arenaClauseGarb lits r ∧
      arenaClauseLits arena' r = arenaClauseLits lits r) ∧
    (∀ {h_w : FullHdr} {wv' ws' : List (BitVec 32)},
      h_w.cur_vars = h.cur_vars → h_w.inconsistent = h.inconsistent →
      h_w.dense_mode = h.dense_mode → h_w.arena_len = h.arena_len →
      h_w.cur_level = h.cur_level → h_w.trail_end = h.trail_end →
      SparseWatchesInv F_cur h_w arena' wv' ws' →
      LearnCutCoreInvW F0 F_cur cut h_w
        { vs with arena := arena', watch_vec := wv', watch_stk := ws' }) := by
  intro lits li lj arena'
  change h.arena_len.toNat ≤ lits.length at hal_le
  change i < arenaClauseSize lits cref at hi
  change j < arenaClauseSize lits cref at hj
  have ha : ArenaClausesInv F_cur h lits := hw.arena
  have hst : ArenaStructInv h lits := Spec.Learn.ArenaClausesInv.toStruct ha
  have hwf := ha.refs_wf cref hcref
  have hwf_bd : cref + 3 + arenaClauseSize lits cref ≤ arenaNextOff lits h.arena_len.toNat cref :=
    hwf.2.2.1
  have hwf_le : arenaNextOff lits h.arena_len.toNat cref ≤ h.arena_len.toNat := hwf.2.2.2.1
  have hbd : cref + 3 + arenaClauseSize lits cref ≤ lits.length := by omega
  have har'_len : arena'.length = lits.length := by simp [arena']
  have hout : ∀ idx, idx < cref + 3 ∨ cref + 3 + arenaClauseSize lits cref ≤ idx →
      arena'[idx]? = lits[idx]? := fun idx hidx => by
    dsimp [arena']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hnxt : ∀ r ∈ arenaClauseRefs h lits,
      arenaNextOff arena' h.arena_len.toNat r = arenaNextOff lits h.arena_len.toNat r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      exact arenaNextOff_congr_block (hout _ (Or.inl (by omega)))
        (hout _ (Or.inl (by omega))) (fun q hq1 _ => hout q (Or.inr hq1))
    · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
      · have hdisj := arenaStruct_disjoint hst hr hcref hlt
        have hdn : arenaNextOff lits h.arena_len.toNat r ≤ cref :=
          arenaScanRefs_disjoint hr hcref hlt
        have hr_wf := ha.refs_wf r hr
        have hr_bd := hr_wf.2.2.1
        exact arenaNextOff_congr_block (hout _ (Or.inl (by omega)))
          (hout _ (Or.inl (by omega))) fun q _ hq2 => hout q (Or.inl (by omega))
      · have hgt_d := arenaStruct_disjoint hst hcref hr hgt
        exact arenaNextOff_congr_block (hout _ (Or.inr hgt_d))
          (hout _ (Or.inr (by omega))) fun q hq1 _ => hout q (Or.inr (by omega))
  have hrefs : arenaClauseRefs h arena' = arenaClauseRefs h lits := arenaClauseRefs_congr hnxt
  have hsz_c : arenaClauseSize arena' cref = arenaClauseSize lits cref := by
    unfold arenaClauseSize; rw [hout (cref + 2) (Or.inl (by omega))]
  have hng_c : arenaClauseGarb arena' cref = arenaClauseGarb lits cref := by
    unfold arenaClauseGarb arenaHdr; rw [hout cref (Or.inl (by omega))]
  have hperm : (arenaClauseLits arena' cref).Perm (arenaClauseLits lits cref) := by
    let xs := (lits.drop (cref + 3)).take (arenaClauseSize lits cref)
    have hxs_len : xs.length = arenaClauseSize lits cref := by
      simp [xs, List.length_take, List.length_drop]; omega
    have hli : li = xs[i]'(by omega) := by
      dsimp only [li]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp [xs, List.getElem_take, List.getElem_drop]
    have hlj : lj = xs[j]'(by omega) := by
      dsimp only [lj]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp [xs, List.getElem_take, List.getElem_drop]
    have hswap : (arena'.drop (cref + 3)).take (arenaClauseSize lits cref) =
        (xs.set i lj).set j li := by
      apply List.ext_getElem
      · simp [xs, arena', List.length_take, List.length_drop]
      · intro p hp1 hp2
        have hplt : p < arenaClauseSize lits cref := by
          simp [List.length_take, List.length_drop] at hp1; omega
        rw [List.getElem_take, List.getElem_drop]
        have hopt : arena'[cref + 3 + p]? = some (((xs.set i lj).set j li)[p]'hp2) := by
          dsimp only [arena']
          by_cases hpj : p = j
          · subst p; rw [List.getElem?_set_self (by simp [List.length_set]; omega),
              List.getElem_set_self (by simp [List.length_set, hxs_len]; omega), hli]
          · rw [List.getElem?_set_ne (by omega), List.getElem_set_ne (Ne.symm hpj)]
            by_cases hpi : p = i
            · subst p; rw [List.getElem?_set_self (by omega),
                List.getElem_set_self (by rw [List.length_set, hxs_len]; exact hi), hlj]
            · rw [List.getElem?_set_ne (by omega), List.getElem_set_ne (Ne.symm hpi),
                List.getElem?_eq_getElem (by omega)]
              simp [xs, List.getElem_take, List.getElem_drop]
        have hopt0 := List.getElem?_eq_getElem (show cref + 3 + p < arena'.length by omega)
        rw [hopt0] at hopt; exact Option.some.inj hopt
    unfold arenaClauseLits; rw [hsz_c, hswap]
    have hsw : ((xs.set i lj).set j li).Perm xs := by
      simpa only [hli, hlj] using list_swap_perm xs (hxs_len ▸ hi) (hxs_len ▸ hj)
    exact hsw.map BitVec.toNat
  have hother : ∀ r ∈ arenaClauseRefs h lits, r ≠ cref →
      arenaClauseSize arena' r = arenaClauseSize lits r ∧
      arenaClauseGarb arena' r = arenaClauseGarb lits r ∧
      arenaClauseLits arena' r = arenaClauseLits lits r := by
    intro r hr hne
    have hdisj : r + 3 + arenaClauseSize lits r ≤ cref ∨
        cref + 3 + arenaClauseSize lits cref ≤ r := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (arenaStruct_disjoint hst hr hcref hlt)
      · exact Or.inr (arenaStruct_disjoint hst hcref hr hgt)
    have hrwf := ha.refs_wf r hr
    have hszr : arenaClauseSize arena' r = arenaClauseSize lits r := by
      unfold arenaClauseSize
      rcases hdisj with h1 | h2
      · rw [hout (r + 2) (Or.inl (by omega))]
      · rw [hout (r + 2) (Or.inr (by omega))]
    have hgar : arenaClauseGarb arena' r = arenaClauseGarb lits r := by
      unfold arenaClauseGarb arenaHdr
      rcases hdisj with h1 | h2
      · rw [hout r (Or.inl (by omega))]
      · rw [hout r (Or.inr h2)]
    have hbd_r : r + 3 + arenaClauseSize lits r ≤ lits.length := by
      have := hrwf.2.2.1; have := hrwf.2.2.2.1; omega
    refine ⟨hszr, hgar, arenaClauseLits_eq_of_hold hbd_r (by rw [hszr, har'_len]; exact hbd_r) hszr
      fun q hq => ?_⟩
    rcases hdisj with h1 | h2
    · exact hout (r + 3 + q) (Or.inl (by omega))
    · exact hout (r + 3 + q) (Or.inr (by omega))
  have harena' : ArenaClausesInv F_cur h arena' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr]
      by_cases hrc : r = cref
      · subst r; rw [hsz_c]; exact ha.refs_wf cref hr
      · rw [(hother r hr hrc).1]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      have hr_out : r < cref + 3 ∨ cref + 3 + arenaClauseSize lits cref ≤ r := by
        by_cases hrc : r = cref
        · subst r; exact Or.inl (by omega)
        · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
          · have := arenaStruct_disjoint hst hr hcref hlt; exact Or.inl (by omega)
          · exact Or.inr (arenaStruct_disjoint hst hcref hr hgt)
      have hsh0 : (arenaHdr lits r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢; rwa [hout r hr_out] at hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      by_cases hrc : r = cref
      · subst r; rw [hsz_c]; exact ⟨t, ht1, ht2, by rwa [hout t (Or.inr ht1)]⟩
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have hnxt_lt := arenaScanRefs_disjoint hr hcref hlt
          have hr3 := (ha.refs_wf r hr).1
          obtain ⟨t0, ht0_lo, _, ht0_nxt, ht0_sent⟩ :=
            arenaNextOff_hits_sentinel hr3 hsh0 ht1 ht2 hsent
          rw [(hother r hr hrc).1]
          exact ⟨t0, ht0_lo, by omega, by rw [hout t0 (Or.inl (by omega))]; exact ht0_sent⟩
        · have hdisj := arenaStruct_disjoint hst hcref hr hgt
          rw [(hother r hr hrc).1]
          exact ⟨t, ht1, ht2, by rw [hout t (Or.inr (by omega))]; exact hsent⟩
    · intro r hr hng l hl; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hng_c] at hng; exact ha.lits_lt cref hr hng l (hperm.mem_iff.mp hl)
      · rw [(hother r hr hrc).2.1] at hng; rw [(hother r hr hrc).2.2] at hl
        exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hng_c] at hng
        exact entails_of_mem_or_false (ha.entails cref hr hng) fun l hl =>
          Or.inl (hperm.symm.mem_iff.mp hl)
      · rw [(hother r hr hrc).2.1] at hng; rw [(hother r hr hrc).2.2] at *
        exact ha.entails r hr hng
  have hnodup' : ArenaVarsNodup h arena' := fun r hr hng => by
    rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst r; rw [hng_c] at hng
      exact (hperm.map (· / 2)).nodup_iff.mpr (hw.arena_nodup cref hr hng)
    · rw [(hother r hr hrc).2.1] at hng; rw [(hother r hr hrc).2.2]
      exact hw.arena_nodup r hr hng
  have hact : ∀ r ∈ arenaClauseRefs h lits, arenaClauseGarb lits r = false →
      arenaClauseGarb arena' r = false ∧
        (arenaClauseLits arena' r).Perm (arenaClauseLits lits r) := by
    intro r hr hng
    by_cases hrc : r = cref
    · subst r; exact ⟨hng_c.trans hng, hperm⟩
    · have ho := hother r hr hrc; exact ⟨ho.2.1.trans hng, ho.2.2 ▸ List.Perm.refl _⟩
  have hslices : SparseWatchSlicesInv F_cur h arena' vs.watch_vec vs.watch_stk :=
    sparseWatchSlices_of_same_slices hw.watches.toSlices rfl
      ⟨hw.watches.bounds, hw.watches.pos_off, hw.watches.disjoint, hw.watches.no_sentinel⟩
      (fun r hr => hrefs ▸ hr) (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)
  have hsrch : arenaLargeSrchOk (arenaClauseRefs h arena') arena' := by
    intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst r
      have hng0 : ((lits[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        have := hng_c; unfold arenaClauseGarb arenaHdr at this; rwa [← this]
      have h1 := hout (cref + 1) (Or.inl (by omega))
      have h2 := hout (cref + 2) (Or.inl (by omega))
      rw [h1, h2]; exact hw.watches.srch_ok cref hr hng0
    · have ho := hother r hr hrc
      have hng0 : ((lits[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        have := ho.2.1; unfold arenaClauseGarb arenaHdr at this; rwa [← this]
      have hdisj : r + 3 + arenaClauseSize lits r ≤ cref ∨
          cref + 3 + arenaClauseSize lits cref ≤ r := by
        rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · exact Or.inl (arenaStruct_disjoint hst hr hcref hlt)
        · exact Or.inr (arenaStruct_disjoint hst hcref hr hgt)
      rcases hdisj with _ | _
      · have h1 := hout (r + 1) (Or.inl (by omega))
        have h2 := hout (r + 2) (Or.inl (by omega))
        rw [h1, h2]; exact hw.watches.srch_ok r hr hng0
      · have h1 := hout (r + 1) (Or.inr (by omega))
        have h2 := hout (r + 2) (Or.inr (by omega))
        rw [h1, h2]; exact hw.watches.srch_ok r hr hng0
  refine ⟨hslices, hsrch, hrefs, hsz_c, hng_c, hperm, hother, ?_⟩
  intro h_w wv' ws' hcv_w hinc_w hdm_w hal_w hcl_w hte_w hwat_w
  have hrefs_w : arenaClauseRefs h_w arena' = arenaClauseRefs h lits := by
    rw [← hrefs]; unfold arenaClauseRefs; rw [hal_w]
  refine
    { toLearnOtfsCoreInvW :=
        { ext_sound := hcv_w ▸ hw.ext_sound
          inconsistent_sound := hinc_w ▸ hw.inconsistent_sound
          dense_zero := hdm_w ▸ hw.dense_zero
          arena := ⟨hal_w ▸ harena'.len_ok,
            fun r hr => by rw [hrefs_w, ← hrefs] at hr; rw [hal_w]; exact harena'.refs_wf r hr,
            fun r hr hsh => by
              rw [hrefs_w, ← hrefs] at hr; rw [hal_w]; exact harena'.shrk_term r hr hsh,
            fun r hr hng => by
              rw [hrefs_w, ← hrefs] at hr; rw [hcv_w]; exact harena'.lits_lt r hr hng,
            fun r hr hng => by rw [hrefs_w, ← hrefs] at hr; exact harena'.entails r hr hng⟩
          arena_nodup := fun r hr hng => by
            rw [hrefs_w, ← hrefs] at hr; exact hnodup' r hr hng
          watches := hwat_w
          cur_level_le := by rw [hcl_w, hte_w]; exact hw.cur_level_le
          trail_lits_lt := by rw [hte_w, hcv_w]; exact hw.trail_lits_lt
          trail_vars_nodup := by rw [hte_w]; exact hw.trail_vars_nodup
          vals_domain := by rw [hcv_w]; exact hw.vals_domain
          vals_neg_iff := by rw [hcv_w]; exact hw.vals_neg_iff
          trail_vals_true := by rw [hte_w]; exact hw.trail_vals_true
          vals_pos_on_trail := by rw [hcv_w, hte_w]; exact hw.vals_pos_on_trail
          vals_lvl_le := by rw [hcv_w, hcl_w]; exact hw.vals_lvl_le
          dec_earliest := by rw [hte_w]; exact hw.dec_earliest
          levels_inhabited := by rw [hcl_w, hte_w]; exact hw.levels_inhabited
          vals_level0_sound := by rw [hcv_w]; exact hw.vals_level0_sound
          trail_pos_inv := by rw [hte_w]; exact hw.trail_pos_inv
          vals_level0_rsn_none := by rw [hcv_w]; exact hw.vals_level0_rsn_none
          frame_trail_lt := by rw [hcl_w, hte_w]; exact hw.frame_trail_lt
          frame_trail_mono := by rw [hcl_w]; exact hw.frame_trail_mono
          frame_trail_before_lt := by rw [hcl_w]; exact hw.frame_trail_before_lt
          reason_inv_below := fun idx hidx hlv hne => by
            rw [hte_w] at hidx; rw [hcl_w] at hlv
            have hrs := hw.reason_inv_below idx hidx hlv hne
            dsimp only at hrs ⊢
            by_cases hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                0x80000000#32) = 0#32
            · simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs ⊢
              have ha' := hact _ hrs.1 hrs.2.1
              exact ⟨hrefs_w ▸ hrs.1, ha'.1, fun q hq => hrs.2.2 q (ha'.2.mem_iff.mp hq)⟩
            · simp only [hlg, ne_eq, not_false_eq_true, ↓reduceIte] at hrs ⊢
              simpa only [hcv_w] using hrs
          reason_lit_mem_below := fun idx hidx hlv hne hlg => by
            rw [hte_w] at hidx; rw [hcl_w] at hlv
            have hrs := hw.reason_inv_below idx hidx hlv hne
            dsimp only at hrs
            simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs
            exact (hact _ hrs.1 hrs.2.1).2.symm.mem_iff.mp
              (hw.reason_lit_mem_below idx hidx hlv hne hlg) }
      cut_le := by rw [hte_w]; exact hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only at hrs ⊢
        by_cases hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) = 0#32
        · simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs ⊢
          have ha' := hact _ hrs.1 hrs.2.1
          exact ⟨hrefs_w ▸ hrs.1, ha'.1, fun q hq => hrs.2.2 q (ha'.2.mem_iff.mp hq)⟩
        · simp only [hlg, ne_eq, not_false_eq_true, ↓reduceIte] at hrs ⊢
          simpa only [hcv_w] using hrs
      reason_lit_mem_cut := fun idx hidx hne hlg => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only at hrs
        simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs
        exact (hact _ hrs.1 hrs.2.1).2.symm.mem_iff.mp (hw.reason_lit_mem_cut idx hidx hne hlg) }

/-- Swapping two watched literals (`i < 2`, `j < 2`) inside a clause preserves
`LearnCutCoreInvW` and `SparseWatchLargePairs0`. -/
public theorem swapCl_preserves_learnCutCore {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hw : LearnCutCoreInvW F0 F_cur cut h vs) {cref i j : Nat}
    (hcref : cref ∈ arenaClauseRefs h vs.arena)
    (hi : i < arenaClauseSize vs.arena cref) (hj : j < arenaClauseSize vs.arena cref)
    (hi2 : i < 2) (hj2 : j < 2) :
    let lits := vs.arena
    let li := lits[cref + 3 + i]?.getD 0#32
    let lj := lits[cref + 3 + j]?.getD 0#32
    let arena' := (lits.set (cref + 3 + i) lj).set (cref + 3 + j) li
    let vs' := vs.set .arena arena'
    LearnCutCoreInvW F0 F_cur cut h vs' ∧
    (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h vs') ∧
    arenaClauseRefs h arena' = arenaClauseRefs h lits ∧
    arenaClauseSize arena' cref = arenaClauseSize lits cref ∧
    arenaClauseGarb arena' cref = arenaClauseGarb lits cref ∧
    (arenaClauseLits arena' cref).Perm (arenaClauseLits lits cref) ∧
    (∀ r ∈ arenaClauseRefs h lits, r ≠ cref →
      arenaClauseSize arena' r = arenaClauseSize lits r ∧
      arenaClauseGarb arena' r = arenaClauseGarb lits r ∧
      arenaClauseLits arena' r = arenaClauseLits lits r) := by
  intro lits li lj arena' vs'
  obtain ⟨hslices, hsrch, hrefs, hsz_c, hng_c, hperm, hother, hbuild⟩ :=
    swapCl_preserves_slices_parts hal_le hw hcref hi hj
  have hwf := hw.arena.refs_wf cref hcref
  have hbd : cref + 3 + arenaClauseSize lits cref ≤ lits.length := by
    have h1 : cref + 3 + arenaClauseSize lits cref ≤ arenaNextOff lits h.arena_len.toNat cref :=
      hwf.2.2.1
    have h2 : arenaNextOff lits h.arena_len.toNat cref ≤ h.arena_len.toNat := hwf.2.2.2.1
    have h3 : h.arena_len.toNat ≤ lits.length := hal_le
    omega
  have hdisj_or : ∀ r ∈ arenaClauseRefs h lits, r ≠ cref →
      r + 3 + arenaClauseSize lits r ≤ cref ∨ cref + 3 + arenaClauseSize lits cref ≤ r := by
    intro r hr hne
    have hst := Spec.Learn.ArenaClausesInv.toStruct hw.arena
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (arenaStruct_disjoint hst hr hcref hlt)
    · exact Or.inr (arenaStruct_disjoint hst hcref hr hgt)
  have hslot_swap : ∀ (x : Nat),
      (arena'[cref + 3]?.getD 0#32).toNat = x ∨ (arena'[cref + 4]?.getD 0#32).toNat = x ↔
      (lits[cref + 3]?.getD 0#32).toNat = x ∨ (lits[cref + 4]?.getD 0#32).toNat = x := by
    intro x
    have hsz3 : 3 ≤ arenaClauseSize lits cref := hwf.2.1
    have hc3_lt : cref + 3 < lits.length := by omega
    have hc4_lt : cref + 4 < lits.length := by omega
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [arena', li, lj, List.getElem?_set_self hc3_lt, List.getElem?_set_ne (by
          omega : cref + 3 ≠ cref + 4)]
    · have hc3_4 : cref + 3 ≠ cref + 4 := by omega
      have hne' : cref + 3 + 0 ≠ cref + 3 + 1 := by omega
      have ha3 : arena'[cref + 3]? = some lj := by
        dsimp only [arena']; rw [List.getElem?_set_ne hne'.symm, List.getElem?_set_self hc3_lt]
      have ha4 : arena'[cref + 4]? = some li := by
        dsimp only [arena']; rw [List.getElem?_set_self (by simp; exact hc4_lt)]
      rw [ha3, ha4, Option.getD_some, Option.getD_some]; exact Or.comm
    · have hne' : cref + 3 + 1 ≠ cref + 3 + 0 := by omega
      have ha3 : arena'[cref + 3]? = some li := by
        dsimp only [arena']; rw [List.getElem?_set_self (by simp; exact hc3_lt)]
      have ha4 : arena'[cref + 4]? = some lj := by
        dsimp only [arena']; rw [List.getElem?_set_ne hne'.symm, List.getElem?_set_self hc4_lt]
      rw [ha3, ha4, Option.getD_some, Option.getD_some]; exact Or.comm
    · simp [arena', li, lj, List.getElem?_set_self hc4_lt, List.getElem?_set_ne (by
          omega : cref + 4 ≠ cref + 3)]
  have hlp_pres : ∀ (oom0 : BitVec 64),
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs h lits) lits oom0 h.cur_vars.toNat l
          (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
            →
      ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs h arena') arena' oom0 h.cur_vars.toNat l
          (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) := by
    intro oom0 hprev l hl
    obtain ⟨hnd, hall⟩ := hprev l hl
    refine ⟨hnd, fun pr hmem => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall pr hmem
    refine ⟨h1, hrefs ▸ h2, fun ho hng => ?_⟩
    by_cases hrc : pr.2.toNat = cref
    · have hng0 : ((lits[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        rw [hrc]; have := hng_c; unfold arenaClauseGarb arenaHdr at this; rw [hrc] at hng
        rwa [← this]
      rw [hrc] at hng ⊢
      exact (hslot_swap l).mpr (by simpa [hrc] using h3 ho hng0)
    · have ho' := hother _ h2 hrc
      have hng0 : ((lits[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        have := ho'.2.1; unfold arenaClauseGarb arenaHdr at this; rwa [← this]
      have ha_eq : arena'[pr.2.toNat + 3]? = lits[pr.2.toNat + 3]? ∧
          arena'[pr.2.toNat + 4]? = lits[pr.2.toNat + 4]? := by
        rcases hdisj_or _ h2 hrc with _ | _
        · have hr3 := (hw.arena.refs_wf _ h2).2.1
          exact ⟨by
              dsimp [arena']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
            by dsimp [arena']; rw [List.getElem?_set_ne (by
                omega), List.getElem?_set_ne (by omega)]⟩
        · exact ⟨by
              dsimp [arena']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
            by dsimp [arena']; rw [List.getElem?_set_ne (by
                omega), List.getElem?_set_ne (by omega)]⟩
      rw [ha_eq.1, ha_eq.2]; exact h3 ho hng0
  have hwat' : SparseWatchesInv F_cur h arena' vs.watch_vec vs.watch_stk :=
    ⟨hslices.bounds, hslices.pos_off, hslices.disjoint, hslices.no_sentinel, hslices.slices,
     hsrch, hlp_pres h.oom hw.watches.large_pairs_ok⟩
  exact ⟨hbuild rfl rfl rfl rfl rfl rfl hwat', fun hlp hdm l hl => hlp_pres 0#64 (hlp hdm) l hl,
    hrefs, hsz_c, hng_c, hperm, hother⟩

/-- Setting the `used` bits (`31 << 27`) on `ar[cref]` preserves `ReduceSparseCoreInvW` and all
clause refs, garbage flags, and literal lists verbatim. -/
public theorem orUsed31_preserves_reduceSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hw : ReduceSparseCoreInvW F0 F_cur h vs) {cref : Nat}
    (hcref : cref ∈ arenaClauseRefs h vs.arena) (hng_c : arenaClauseGarb vs.arena cref = false) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| (31#32 <<< 27))
    let vs' := vs.set .arena ar'
    ReduceSparseCoreInvW F0 F_cur h vs' ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r) := by
  intro ar' vs'
  have ha := hw.arena
  have hst := Spec.Learn.ArenaClausesInv.toStruct ha
  have hwf_c := ha.refs_wf cref hcref
  have hc_lt : cref < vs.arena.length := by omega
  have hshrk_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      (arenaHdr ar' r &&& 0x00800000#32) = (arenaHdr vs.arena r &&& 0x00800000#32) := by
    intro r _; unfold arenaHdr ar'
    by_cases hr : r = cref
    · subst hr; rw [List.getElem?_set_self hc_lt, Option.getD_some]; exact bv32_or_used31_shrk _
    · rw [List.getElem?_set_ne (Ne.symm hr)]
  have hgarb_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := by
    intro r _; unfold arenaClauseGarb arenaHdr; dsimp only [ar']
    by_cases hr : r = cref
    · subst hr
      rw [List.getElem?_set_self hc_lt, Option.getD_some, bv32_or_used31_garb]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm hr)]
  have hsz_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r := by
    intro r hr; unfold arenaClauseSize ar'
    have hne : r + 2 ≠ cref := by
      by_cases hrc : r = cref
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaStruct_disjoint hst hr hcref hlt; omega
        · omega
    rw [List.getElem?_set_ne hne.symm]
  have hnxt_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaNextOff ar' h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr
    refine arenaNextOff_congr_shrk (hshrk_eq r hr) ?_ ?_
    · have hne : r + 2 ≠ cref := by
        by_cases hrc : r = cref
        · omega
        · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
          · have := arenaStruct_disjoint hst hr hcref hlt; omega
          · omega
      exact List.getElem?_set_ne hne.symm
    · intro k _ hk2
      have hne : k ≠ cref := by
        by_cases hrc : r = cref
        · omega
        · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
          · have := arenaScanRefs_disjoint hr hcref hlt; omega
          · omega
      exact List.getElem?_set_ne hne.symm
  have hrefs_eq : arenaClauseRefs h ar' = arenaClauseRefs h vs.arena :=
    arenaClauseRefs_congr hnxt_eq
  have hlits_eq : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr; have hwf := ha.refs_wf r hr
    have hbd_r : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
      have := hwf.2.2.1; have := hwf.2.2.2.1; omega
    have hbd_r' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz_eq r hr]; simp [ar']; exact hbd_r
    refine arenaClauseLits_eq_of_hold hbd_r hbd_r' (hsz_eq r hr) fun q hq => ?_
    have hne : r + 3 + q ≠ cref := by
      by_cases hrc : r = cref
      · omega
      · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
        · have := arenaStruct_disjoint hst hr hcref hlt; omega
        · omega
    exact List.getElem?_set_ne hne.symm
  have hsent : ∀ t < h.arena_len.toNat,
      vs.arena[t]? = some 0xFFFFFFFF#32 → ar'[t]? = some 0xFFFFFFFF#32 := by
    intro t _ ht
    by_cases htc : t = cref
    · subst htc
      have : arenaClauseGarb vs.arena t = true := by
        unfold arenaClauseGarb arenaHdr; rw [ht, Option.getD_some]; decide
      rw [hng_c] at this; cases this
    · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm htc)]; exact ht
  have harena' : ArenaClausesInv F_cur h ar' := {
    len_ok := ha.len_ok
    refs_wf := fun r hr => by
      rw [hrefs_eq] at hr; rw [hsz_eq r hr, hnxt_eq r hr]; exact ha.refs_wf r hr
    shrk_term := fun r hr hsh => by
      rw [hrefs_eq] at hr; rw [hshrk_eq r hr] at hsh
      obtain ⟨t, ht1, ht2, ht3⟩ := ha.shrk_term r hr hsh
      exact ⟨t, hsz_eq r hr ▸ ht1, ht2, hsent t ht2 ht3⟩
    lits_lt := fun r hr hng => by
      rw [hrefs_eq] at hr; rw [hgarb_eq r hr] at hng; rw [hlits_eq r hr]
      exact ha.lits_lt r hr hng
    entails := fun r hr hng => by
      rw [hrefs_eq] at hr; rw [hgarb_eq r hr] at hng; rw [hlits_eq r hr]
      exact ha.entails r hr hng }
  refine ⟨{
    hw with
    arena := harena'
    arena_nodup := fun r hr hng => by
      dsimp only [vs', ArrVals.set] at hr hng ⊢
      rw [hrefs_eq] at hr; rw [hgarb_eq r hr] at hng; rw [hlits_eq r hr]
      exact hw.arena_nodup r hr hng
    watches := sparseWatches_of_refs_subset hw.watches rfl rfl (fun r hr => hrefs_eq ▸ hr)
      (fun r hr hng => by
        dsimp only [vs', ArrVals.set] at hr hng ⊢
        rw [hrefs_eq] at hr
        have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          have := hgarb_eq r hr; unfold arenaClauseGarb arenaHdr at this; rwa [← this]
        have hs0 := hw.watches.srch_ok r hr hng0
        by_cases hrc : r = cref
        · subst hrc
          have hc1 : ar'[r + 1]? = vs.arena[r + 1]? := List.getElem?_set_ne (by omega)
          have hc2 : ar'[r + 2]? = vs.arena[r + 2]? := List.getElem?_set_ne (by omega)
          rwa [hc1, hc2]
        · have hdisj : r + 3 + arenaClauseSize vs.arena r ≤ cref ∨ cref + 3 ≤ r := by
            rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
            · exact Or.inl (arenaStruct_disjoint hst hr hcref hlt)
            · have := arenaScanRefs_disjoint hcref hr hgt; omega
          have hr3 := (ha.refs_wf r hr).2.1
          rcases hdisj with _ | _ <;>
            · have hc1 : ar'[r + 1]? = vs.arena[r + 1]? := List.getElem?_set_ne (by omega)
              have hc2 : ar'[r + 2]? = vs.arena[r + 2]? := List.getElem?_set_ne (by omega)
              rwa [hc1, hc2])
      (fun r hr hoom hng => by
        have hng0 : ((vs.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          have := hgarb_eq r hr; unfold arenaClauseGarb arenaHdr at this; rwa [← this]
        by_cases hrc : r = cref
        · subst hrc
          exact ⟨hoom, hng0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)⟩
        · have hdisj : r + 3 + arenaClauseSize vs.arena r ≤ cref ∨ cref + 3 ≤ r := by
            rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
            · exact Or.inl (arenaStruct_disjoint hst hr hcref hlt)
            · have := arenaScanRefs_disjoint hcref hr hgt; omega
          have hr3 := (ha.refs_wf r hr).2.1
          rcases hdisj with _ | _ <;>
            exact ⟨hoom, hng0, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)⟩)
    last_learned := lastLearnedWf_of_refs_subset hw.last_learned (fun r hr => hrefs_eq ▸ hr)
    reason_inv := fun idx hidx hne => by
      dsimp only [vs', ArrVals.set] at hne ⊢
      have hrs := hw.reason_inv idx hidx hne
      dsimp only at hrs ⊢
      by_cases hlg : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) = 0#32
      · simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs ⊢
        exact ⟨hrefs_eq ▸ hrs.1, (hgarb_eq _ hrs.1).trans hrs.2.1,
          fun q hq => hrs.2.2 q (hlits_eq _ hrs.1 ▸ hq)⟩
      · simp only [hlg, ne_eq, not_false_eq_true, ↓reduceIte] at hrs ⊢; exact hrs
    reason_lit_mem := fun idx hidx hne hlg => by
      dsimp only [vs', ArrVals.set] at hne hlg ⊢
      have hrs := hw.reason_inv idx hidx hne
      dsimp only at hrs
      simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hrs
      rw [hlits_eq _ hrs.1]
      exact hw.reason_lit_mem idx hidx hne hlg },
    hrefs_eq, fun r hr => ⟨hgarb_eq r hr, hlits_eq r hr⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
