/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Entails
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas

/-!
# Pure Lean Pigeonhole & AMO-Clique UNSAT Soundness (`Vibesat.Proofs.Cardinality.Pigeonhole`)

Pure mathematical foundation (`<= std3`, zero `T`/FrameCalc/C0 imports):
1. `list_nodup_subset_length_le`, `list_nodup_subset_mem_of_length_eq`,
   `fin_inj_list_le`, `fin_inj_fin_le` (finite pigeonhole principle).
2. `entails_neg_bin_amo` and `clique_amo_of_deg`: exact-degree `deg[u] = |C| - 1` cliques of
   entailed binary negative clauses `[2*u+1, 2*v+1]` enforce at-most-one true variable per hole.
3. `amo_pigeonhole_unsat` and `pigeon_clause_exists_true`: `pigeons > holes` pairwise-disjoint
   positive pigeon clauses (modulo level-0 falsified literals) certify `(cnfOfClauses F_cur).Unsat`
   and hence `F0.Unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Finite List & `Fin` Pigeonhole Principle -/

/-- Any duplicate-free list contained in `t` has length at most `t.length`. -/
public theorem list_nodup_subset_length_le {α : Type _} [DecidableEq α] :
    ∀ {s t : List α}, s.Nodup → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: s, t, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ t := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ s, x ∈ t.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (.tail _ hx))
    have hle := list_nodup_subset_length_le hnd.2 hsub'
    have her : (t.erase a).length = t.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < t.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- A duplicate-free sublist of `t` of equal length contains every element of `t`. -/
public theorem list_nodup_subset_mem_of_length_eq {α : Type _} [DecidableEq α]
    {s t : List α} (hs : s.Nodup) (hsub : ∀ x ∈ s, x ∈ t) (hlen : s.length = t.length) :
    ∀ x ∈ t, x ∈ s := by
  intro x hxt
  exact Classical.byContradiction fun hxs => by
    have hnd : (x :: s).Nodup := List.nodup_cons.mpr ⟨hxs, hs⟩
    have hsub' : ∀ y ∈ x :: s, y ∈ t := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hxt
      · exact hsub y hys
    have hle := list_nodup_subset_length_le hnd hsub'
    simp only [List.length_cons] at hle
    omega

private theorem nodup_map_of_inj {α β : Type _} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact hnd.1 (hf b a hfab ▸ hb)

/-- Pure pigeonhole principle into an arbitrary target list `holes`. -/
public theorem fin_inj_list_le {α : Type _} [DecidableEq α] {p : Nat} {holes : List α}
    (f : Fin p → α) (hf_mem : ∀ i, f i ∈ holes) (hf_inj : ∀ i j, f i = f j → i = j) :
    p ≤ holes.length := by
  let s : List α := (List.finRange p).map f
  have hnd : s.Nodup := nodup_map_of_inj hf_inj (List.nodup_finRange p)
  have hsub : ∀ x ∈ s, x ∈ holes := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact hf_mem i
  have hle := list_nodup_subset_length_le hnd hsub
  simpa [s, List.length_map, List.length_finRange] using hle

/-- Pure `Fin p ↪ Fin m → p ≤ m` pigeonhole theorem. -/
public theorem fin_inj_fin_le {p m : Nat} (f : Fin p → Fin m)
    (hf_inj : ∀ i j, f i = f j → i = j) : p ≤ m := by
  have hle := fin_inj_list_le (holes := List.finRange m) f (fun i => List.mem_finRange (f i)) hf_inj
  simpa [List.length_finRange] using hle

/-! ## 2. CNF Evaluation, AMO Clique & Level-0 Pigeon-Clause Bridges -/

/-- An entailed binary negative clause `[2*u + 1, 2*v + 1]` forbids `ρ u = true ∧ ρ v = true`. -/
public theorem entails_neg_bin_amo {F_cur : List (List Nat)} {u v : Nat}
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u + 1, 2 * v + 1]))
    {ρ : Nat → Bool} (hSat : (cnfOfClauses F_cur).Sat ρ)
    (hu : ρ u = true) (hv : ρ v = true) : False := by
  have hc := (CNF.entails_clause_def.mp hEnt) ρ hSat
  rw [clause_sat_cnfClause_iff] at hc
  rcases hc with ⟨l, hl, hsat⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simp [litVar, litSign, show (2 * u + 1) / 2 = u by omega,
      show (2 * u + 1) % 2 = 1 by omega, hu] at hsat
  · simp [litVar, litSign, show (2 * v + 1) / 2 = v by omega,
      show (2 * v + 1) % 2 = 1 by omega, hv] at hsat

/-- Every component `C` whose vertices each have `|C| - 1` distinct entailed negative-binary
neighbors inside `C \ {u}` is an exact at-most-one (`AMO`) hole under any satisfying assignment. -/
public theorem clique_amo_of_deg {F_cur : List (List Nat)} {C : List Nat}
    (hDeg : ∀ u ∈ C, ∃ S : List Nat, S.Nodup ∧ S.length = C.length - 1 ∧
      ∀ v ∈ S, v ∈ C ∧ v ≠ u ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u + 1, 2 * v + 1]))
    {ρ : Nat → Bool} (hSat : (cnfOfClauses F_cur).Sat ρ) :
    ∀ u ∈ C, ∀ v ∈ C, ρ u = true → ρ v = true → u = v := by
  intro u hu v hv hru hrv
  exact Classical.byContradiction fun hne => by
    obtain ⟨S, hSnd, hSlen, hSmem⟩ := hDeg u hu
    have hsub : ∀ w ∈ S, w ∈ C.erase u := by
      intro w hw
      obtain ⟨hwC, hwne, _⟩ := hSmem w hw
      exact (List.mem_erase_of_ne hwne).mpr hwC
    have her_len : (C.erase u).length = C.length - 1 := List.length_erase_of_mem hu
    have hv_er : v ∈ C.erase u := (List.mem_erase_of_ne (Ne.symm hne)).mpr hv
    have hv_S : v ∈ S :=
      list_nodup_subset_mem_of_length_eq hSnd hsub (hSlen.trans her_len.symm) v hv_er
    exact entails_neg_bin_amo (hSmem v hv_S).2.2 hSat hru hrv

/-- An entailed clause whose literals are either level-0 false (`vals[l] = 0xFF`) or unassigned
positive literals `2 * v` (`v ∈ P`) requires at least one `v ∈ P` to be true under any model `ρ`. -/
public theorem pigeon_clause_exists_true {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) {lits P : List Nat}
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause lits))
    (hLitOk : ∀ l ∈ lits, l < 2 * h.cur_vars.toNat ∧
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∨ (l % 2 = 0 ∧ l / 2 ∈ P)))
    {ρ : Nat → Bool} (hSat : (cnfOfClauses F_cur).Sat ρ) :
    ∃ v ∈ P, ρ v = true := by
  have hc := (CNF.entails_clause_def.mp hEnt) ρ hSat
  rw [clause_sat_cnfClause_iff] at hc
  rcases hc with ⟨l, hl, hsat_l⟩
  rcases hLitOk l hl with ⟨hlt, hfalse | ⟨heven, hmem⟩⟩
  · exfalso
    have hlt_neg : litNeg l < 2 * h.cur_vars.toNat := by
      rw [litNeg_eq]; split <;> omega
    have htrue : vs.values[litNeg l]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hlt).mp hfalse
    have hlv := hw.vals_lvl_le (litNeg l) hlt_neg htrue
    have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
    have hlvl0 : (vs.level[litNeg l / 2]?.getD 0#32).toNat = 0 := by omega
    have hs := (CNF.entails_clause_def.mp (hw.vals_level0_sound (litNeg l) hlt_neg htrue hlvl0))
      ρ hSat
    rw [sat_cnfClause_litNeg_iff, sat_cnfClause_singleton] at hs
    exact hs hsat_l
  · refine ⟨l / 2, hmem, ?_⟩
    unfold litVar litSign at hsat_l
    simpa [heven] using hsat_l

/-! ## 3. Main AMO-Clique / Pigeonhole UNSAT Soundness Theorem -/

/-- Main AMO-clique pigeonhole UNSAT theorem: if `pigeons` pairwise-disjoint positive pigeon
clauses each require at least one true variable belonging to a valid AMO hole in `validHoles`,
and `validHoles.length < pigeons.length`, then `(cnfOfClauses F_cur).Unsat`. -/
public theorem amo_pigeonhole_unsat {F_cur : List (List Nat)} {cv : Nat}
    {validHoles : List Nat} {holeOf : Nat → Nat} {pigeons : List (List Nat)}
    (hAmo : ∀ r ∈ validHoles, ∀ ρ, (cnfOfClauses F_cur).Sat ρ →
      ∀ u v, u < cv → v < cv → holeOf u = r → holeOf v = r →
        ρ u = true → ρ v = true → u = v)
    (hDisj : ∀ i j (hi : i < pigeons.length) (hj : j < pigeons.length),
      i ≠ j → ∀ v ∈ pigeons[i], v ∉ pigeons[j])
    (hInHoles : ∀ P ∈ pigeons, ∀ v ∈ P, v < cv ∧ holeOf v ∈ validHoles)
    (hEntails : ∀ P ∈ pigeons, ∀ ρ, (cnfOfClauses F_cur).Sat ρ → ∃ v ∈ P, ρ v = true)
    (hGt : validHoles.length < pigeons.length) :
    (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro ρ hSat
  have hex : ∀ i : Fin pigeons.length, ∃ v ∈ pigeons[i.1], ρ v = true :=
    fun i => hEntails pigeons[i.1] (List.getElem_mem i.2) ρ hSat
  let pick : Fin pigeons.length → Nat := fun i => Classical.choose (hex i)
  have hpick_mem : ∀ i, pick i ∈ pigeons[i.1] := fun i => (Classical.choose_spec (hex i)).1
  have hpick_true : ∀ i, ρ (pick i) = true := fun i => (Classical.choose_spec (hex i)).2
  let f : Fin pigeons.length → Nat := fun i => holeOf (pick i)
  have hf_mem : ∀ i, f i ∈ validHoles := fun i =>
    (hInHoles pigeons[i.1] (List.getElem_mem i.2) (pick i) (hpick_mem i)).2
  have hf_inj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    have hi_lt : pick i < cv :=
      (hInHoles pigeons[i.1] (List.getElem_mem i.2) (pick i) (hpick_mem i)).1
    have hj_lt : pick j < cv :=
      (hInHoles pigeons[j.1] (List.getElem_mem j.2) (pick j) (hpick_mem j)).1
    have hveq : pick i = pick j :=
      hAmo (f i) (hf_mem i) ρ hSat (pick i) (pick j) hi_lt hj_lt rfl hij.symm
        (hpick_true i) (hpick_true j)
    exact Classical.byContradiction fun hne => by
      have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      exact hDisj i.1 j.1 i.2 j.2 hne_val (pick i) (hpick_mem i) (hveq ▸ hpick_mem j)
  have hle := fin_inj_list_le f hf_mem hf_inj
  omega

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
