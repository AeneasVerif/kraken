/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena

/-!
# Pure Pass-Transition Lemmas for `vibesat_card_refute`
(`Vibesat.Proofs.Cardinality.PassHelpers`)

Pure transition lemmas factoring out all non-FrameCalc reasoning from Stages 0–4 of
`vibesat_card_refute_wp`:
1. `CardDegSound` & `CardCszInv` preservation across `uf_find`, vertex activation, root union,
   and `deg[u]` increment.
2. `List.set` no-op lemma for Pass 2 flattening (`list_set_eq_self_of_getElem?`).
3. `List.range` filter-count step for Pass 3 (`filter_range_succ_length`).
4. Signed `i8` literal-value classification (`vals_i8_cases`) and `P_new` clause extraction for
   Pass 4.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-! ## 1. General `List` & `BitVec` Helpers -/

public theorem list_set_eq_self_of_getElem? {α : Type _} {l : List α} {i : Nat} {v : α}
    (h : l[i]? = some v) : l.set i v = l := by
  have hi : i < l.length := by
    by_cases hlt : i < l.length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_eq_getElem hi] at h
  have hv : l[i] = v := Option.some.inj h
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  by_cases hji : j = i
  · subst hji; simp [hv]
  · rw [List.getElem_set_ne (Ne.symm hji)]

public theorem filter_range_succ_length (p : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter p).length =
      ((List.range n).filter p).length + if p n then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p n <;> simp

public theorem cardSameRoot_of_iff {cv : Nat} {par par' : List (BitVec 32)} {u v : Nat}
    (hiff : ∀ w r, w < cv → (CardHasRoot cv par' w r ↔ CardHasRoot cv par w r))
    (hs : CardSameRoot cv par u v) : CardSameRoot cv par' u v := by
  rcases hs with ⟨r, hu, hv⟩
  exact ⟨r, (hiff u r (cardHasRoot_lt_left hu)).mpr hu,
    (hiff v r (cardHasRoot_lt_left hv)).mpr hv⟩

public theorem cardDegSound_of_sameRoot_mono {F_cur : List (List Nat)} {cv : Nat}
    {par par' deg : List (BitVec 32)} {u : Nat}
    (hmono : ∀ a b, CardSameRoot cv par a b → CardSameRoot cv par' a b)
    (hd : CardDegSound F_cur cv par deg u) :
    CardDegSound F_cur cv par' deg u := by
  rcases hd with ⟨S, hnd, hlen, hmem⟩
  exact ⟨S, hnd, hlen, fun v hv =>
    let ⟨h1, h2, h3, h4⟩ := hmem v hv
    ⟨h1, h2, h3, hmono u v h4⟩⟩

public theorem cardDegSound_set_deg_ne {F_cur : List (List Nat)} {cv : Nat}
    {par deg : List (BitVec 32)} {u w : Nat} {val : BitVec 32} (hne : w ≠ u)
    (hd : CardDegSound F_cur cv par deg u) :
    CardDegSound F_cur cv par (deg.set w val) u := by
  rcases hd with ⟨S, hnd, hlen, hmem⟩
  exact ⟨S, hnd, by rw [List.getElem?_set_ne hne]; exact hlen, hmem⟩

public theorem cardDegSound_zero {F_cur : List (List Nat)} {cv : Nat}
    {par deg : List (BitVec 32)} {u : Nat} (hz : deg[u]? = some 0#32) :
    CardDegSound F_cur cv par deg u :=
  ⟨[], List.nodup_nil, by simp [hz], fun _ h => nomatch h⟩

/-! ## 2. Pass-1 `CardCszInv` & `CardDegSound` Transitions -/

/-- `vibesat_card_uf_find` preserves `CardCszInv` and `CardSameRoot`. -/
public theorem cardCszInv_of_uf_find {cv : Nat} {par par' csz : List (BitVec 32)}
    (hIff : ∀ u r', u < cv → (CardHasRoot cv par' u r' ↔ CardHasRoot cv par u r'))
    (hCsz : CardCszInv cv par csz) :
    CardCszInv cv par' csz := by
  intro r hr hself'
  have hr_has' : CardHasRoot cv par' r r := cardHasRoot_of_self hr hself'
  have hr_has : CardHasRoot cv par r r := (hIff r r hr).mp hr_has'
  have hself : par[r]? = some (BitVec.ofNat 32 r) := cardHasRoot_root_self hr_has
  rw [hCsz r hr hself]
  exact congrArg List.length (compNodes_eq_of_iff (fun u hu => (hIff u r hu).symm))

/-- Activating an inactive vertex `u` (`par[u] := u`, `csz[u] := 1`) preserves `CardCszInv` and
`CardSameRoot`. -/
public theorem card_activate_step {cv : Nat} {par csz : List (BitVec 32)} {u : Nat}
    (hFor : CardUfForest cv par) (hCsz : CardCszInv cv par csz)
    (hCszLen : cv ≤ csz.length) (hu_lt : u < cv) (hu_sent : par[u]? = some 0xFFFFFFFF#32) :
    let par' := par.set u (BitVec.ofNat 32 u)
    let csz' := csz.set u 1#32
    CardUfForest cv par' ∧
    CardCszInv cv par' csz' ∧
    (∀ a b, CardSameRoot cv par a b → CardSameRoot cv par' a b) ∧
    (∃ r, CardHasRoot cv par' u r) := by
  intro par' csz'
  obtain ⟨hFor', _, hIff, hCompU, hCompNe⟩ := cardUfForest_set_activate hFor hu_lt hu_sent
  have hCvLt := hFor.2.1
  have hMono : ∀ a b, CardSameRoot cv par a b → CardSameRoot cv par' a b := by
    rintro a b ⟨r, ha, hb⟩
    have ha_lt := cardHasRoot_lt_left ha
    have hb_lt := cardHasRoot_lt_left hb
    have hau : a ≠ u := fun h => cardHasRoot_ne_sentinel hCvLt (h ▸ ha) hu_sent
    have hbu : b ≠ u := fun h => cardHasRoot_ne_sentinel hCvLt (h ▸ hb) hu_sent
    exact ⟨r, (hIff a r ha_lt).mpr (.inr ⟨hau, ha⟩), (hIff b r hb_lt).mpr (.inr ⟨hbu, hb⟩)⟩
  have hCsz' : CardCszInv cv par' csz' := by
    intro r hr hself'
    by_cases hru : r = u
    · subst hru
      rw [hCompU, List.getElem?_set_self (by omega)]; rfl
    · have hself : par[r]? = some (BitVec.ofNat 32 r) := by
        rwa [List.getElem?_set_ne (Ne.symm hru)] at hself'
      rw [List.getElem?_set_ne (Ne.symm hru), hCompNe r hr hru, hCsz r hr hself]
  exact ⟨hFor', hCsz', hMono, ⟨u, (hIff u u hu_lt).mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- Merging distinct roots `ra ≠ rb` via `par[rb] := ra`, `csz[ra] := csz[ra] + csz[rb]` preserves
`CardUfForest`, `CardCszInv`, `CardSameRoot`, and establishes `CardSameRoot cv par' ra rb`. -/
public theorem card_union_step {cv : Nat} {par csz : List (BitVec 32)} {ra rb : Nat}
    (hFor : CardUfForest cv par) (hCsz : CardCszInv cv par csz)
    (hCszLen : cv ≤ csz.length) (hra_lt : ra < cv) (hrb_lt : rb < cv) (hneq : ra ≠ rb)
    (hra_self : par[ra]? = some (BitVec.ofNat 32 ra))
    (hrb_self : par[rb]? = some (BitVec.ofNat 32 rb)) :
    let par' := par.set rb (BitVec.ofNat 32 ra)
    let csz' := csz.set ra ((csz[ra]?.getD 0#32) + (csz[rb]?.getD 0#32))
    CardUfForest cv par' ∧
    CardCszInv cv par' csz' ∧
    (∀ a b, CardSameRoot cv par a b → CardSameRoot cv par' a b) ∧
    CardSameRoot cv par' ra rb := by
  intro par' csz'
  obtain ⟨hFor', _, _, hMono, hMerged, hCompRa, hCompOther⟩ :=
    cardUfForest_set_union hFor hra_lt hrb_lt hneq hra_self hrb_self
  have hCvLt := hFor.2.1
  have hCsz' : CardCszInv cv par' csz' := by
    intro r hr hself'
    by_cases hrb : r = rb
    · rw [hrb] at hself'
      exfalso
      have hset : par'[rb]? = some (BitVec.ofNat 32 ra) :=
        List.getElem?_set_self (by have := hFor.1; omega)
      rw [hset] at hself'
      have ht := congrArg BitVec.toNat (Option.some.inj hself')
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      exact hneq ht
    · by_cases hra : r = ra
      · rw [hra]
        rw [List.getElem?_set_self (by omega), Option.getD_some, hCompRa]
        have ha_len := hCsz ra hra_lt hra_self
        have hb_len := hCsz rb hrb_lt hrb_self
        have hle_cv : (compNodes cv par' ra).length ≤ cv := compNodes_length_le cv par' ra
        rw [hCompRa] at hle_cv
        rw [BitVec.toNat_add, ha_len, hb_len, Nat.mod_eq_of_lt (by omega)]
      · have hself : par[r]? = some (BitVec.ofNat 32 r) := by
          rwa [List.getElem?_set_ne (Ne.symm hrb)] at hself'
        rw [List.getElem?_set_ne (Ne.symm hra), hCompOther r hr hra hrb, hCsz r hr hself]
  exact ⟨hFor', hCsz', hMono, hMerged⟩

/-- Length bound on a duplicate-free list `S ⊆ List.range cv` missing an element `v < cv`. -/
public theorem nodup_range_lt_of_not_mem {cv v : Nat} {S : List Nat}
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x < cv) (hv : v < cv) (hnm : v ∉ S) :
    S.length < cv := by
  have hnd' : (v :: S).Nodup := List.nodup_cons.mpr ⟨hnm, hnd⟩
  have hsub' : ∀ x ∈ v :: S, x ∈ List.range cv := by
    intro x hx
    rw [List.mem_range]
    rcases List.mem_cons.mp hx with rfl | hxS
    · exact hv
    · exact hsub x hxS
  have hle := list_nodup_subset_length_le hnd' hsub'
  simp only [List.length_cons, List.length_range] at hle
  omega

/-- `CardSameRoot` from `CardHasRoot u ra` and `CardHasRoot v rb` when `CardSameRoot ra rb`. -/
public theorem cardSameRoot_of_roots {cv : Nat} {par : List (BitVec 32)}
    {u v ra rb : Nat}
    (hu : CardHasRoot cv par u ra) (hv : CardHasRoot cv par v rb)
    (hr : CardSameRoot cv par ra rb) :
    CardSameRoot cv par u v := by
  rcases hr with ⟨r, hra, hrb⟩
  have h1 : CardHasRoot cv par u r := by
    rcases hu with ⟨du, hu⟩
    rcases hra with ⟨da, hra⟩
    have : ∀ {x y d1 d2}, CardUfReach cv par x y d1 → CardUfReach cv par y r d2 →
        CardHasRoot cv par x r := by
      intro x y d1 d2 hxy hyr
      induction hxy with
      | refl _ _ => exact ⟨d2, hyr⟩
      | step hx hy hne hpar _ ih =>
        rcases ih hyr with ⟨d', h'⟩
        exact ⟨d' + 1, .step hx hy hne hpar h'⟩
    exact this hu hra
  have h2 : CardHasRoot cv par v r := by
    rcases hv with ⟨dv, hv⟩
    rcases hrb with ⟨db, hrb⟩
    have : ∀ {x y d1 d2}, CardUfReach cv par x y d1 → CardUfReach cv par y r d2 →
        CardHasRoot cv par x r := by
      intro x y d1 d2 hxy hyr
      induction hxy with
      | refl _ _ => exact ⟨d2, hyr⟩
      | step hx hy hne hpar _ ih =>
        rcases ih hyr with ⟨d', h'⟩
        exact ⟨d' + 1, .step hx hy hne hpar h'⟩
    exact this hv hrb
  exact ⟨r, h1, h2⟩

/-! ## 3. Pass-4 Signed `i8` Classification & Pigeon Variable Extraction -/

/-- Under `vals_domain`, a literal value `lv : BitVec 8` that is neither signed-positive
(`0#8.slt lv`) nor zero (`lv = 0#8`) must equal `0xFF#8`. -/
public theorem vals_eq_ff_of_not_pos_not_zero {lv : BitVec 8}
    (hdom : lv = 0#8 ∨ lv = 1#8 ∨ lv = 0xFF#8)
    (hnotpos : ¬ ((0#8 : BitVec 8).slt lv = true))
    (hne0 : lv ≠ 0#8) :
    lv = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd rfl hne0
  · exfalso; exact hnotpos (by decide)
  · rfl

/-- Extract unassigned positive variable indices from an arena clause. -/
@[expose] public def clausePigeonVars (vals : List (BitVec 8)) (lits : List Nat) : List Nat :=
  lits.filterMap fun l => if vals[l]?.getD 0#8 == 0#8 then some (l / 2) else none

public theorem mem_clausePigeonVars_iff {vals : List (BitVec 8)} {lits : List Nat} {v : Nat} :
    v ∈ clausePigeonVars vals lits ↔
      ∃ l ∈ lits, vals[l]?.getD 0#8 = 0#8 ∧ l / 2 = v := by
  unfold clausePigeonVars
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hsome⟩
    split at hsome
    · rename_i h0
      exact ⟨l, hl, beq_iff_eq.mp h0, Option.some.inj hsome⟩
    · cases hsome
  · rintro ⟨l, hl, h0, rfl⟩
    exact ⟨l, hl, by simp [h0]⟩

/-- Bridge from Pass-4 check-loop success on an arena clause at `cref` to
`pigeon_clause_exists_true`
and `cardPigeonInv_snoc` freshness. -/
public theorem pass4_clause_valid {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {par csz pused : List (BitVec 32)}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {cref sz : Nat}
    (hCrefIn : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref = false)
    (hSzEq : sz = arenaClauseSize vs.arena cref)
    (hBound : cref + 3 + sz ≤ vs.arena.length)
    (hCheck : ∀ k < sz,
      let lit := (vs.arena[cref + 3 + k]?.getD 0#32).toNat
      lit < 2 * h.cur_vars.toNat ∧
      (vs.values[lit]?.getD 0#8 = 0xFF#8 ∨
       (vs.values[lit]?.getD 0#8 = 0#8 ∧ lit % 2 = 0 ∧
        (par[lit / 2]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles h.cur_vars.toNat par csz ∧
        pused[lit / 2]? = some 0#32))) :
    let P_new := clausePigeonVars vs.values (arenaClauseLits vs.arena cref)
    (∀ v ∈ P_new, v < h.cur_vars.toNat ∧
      (par[v]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles h.cur_vars.toNat par csz ∧
      pused[v]? = some 0#32) ∧
    (∀ ρ, (cnfOfClauses F_cur).Sat ρ → ∃ v ∈ P_new, ρ v = true) := by
  intro P_new
  have hBound' : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length := hSzEq ▸ hBound
  have hEnt := hw.arena.entails cref hCrefIn hNotGarb
  have hAllLits : ∀ l ∈ arenaClauseLits vs.arena cref,
      l < 2 * h.cur_vars.toNat ∧
      (vs.values[l]?.getD 0#8 = 0xFF#8 ∨
       (vs.values[l]?.getD 0#8 = 0#8 ∧ l % 2 = 0 ∧
        (par[l / 2]?.getD 0xFFFFFFFF#32).toNat ∈ ValidHoles h.cur_vars.toNat par csz ∧
        pused[l / 2]? = some 0#32)) := by
    intro l hl
    obtain ⟨k, hk, hl_eq⟩ := (arenaClauseLits_mem_iff hBound').mp hl
    subst hl_eq
    exact hCheck k (hSzEq ▸ hk)
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨l, hl, h0, rfl⟩ := mem_clausePigeonVars_iff.mp hv
    obtain ⟨hlt, hff | ⟨_, _, hvh, hpu⟩⟩ := hAllLits l hl
    · rw [h0] at hff; cases hff
    · exact ⟨by omega, hvh, hpu⟩
  · intro ρ hSat
    refine pigeon_clause_exists_true hw hl0 hEnt ?_ hSat
    intro l hl
    obtain ⟨hlt, hff | ⟨h0, heven, _, _⟩⟩ := hAllLits l hl
    · exact ⟨hlt, .inl hff⟩
    · exact ⟨hlt, .inr ⟨heven, mem_clausePigeonVars_iff.mpr ⟨l, hl, h0, rfl⟩⟩⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
