/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.Base

/-!
# Pure Union-Find Forest & Component-Size Lemmas (`Vibesat.Proofs.Cardinality.Uf`)

Pure lemmas over `CardUfReach` / `CardHasRoot` / `CardSameRoot` / `CardUfForest`:
1. Determinism and bounds (`cardUfReach_det`, `cardHasRoot_det`, `cardUfReach_ne_sentinel`).
2. Single-step path compression (`cardUfForest_set_compress`, `cardHasRoot_set_compress_fwd`).
3. Vertex activation (`cardUfForest_set_activate`).
4. Root union (`cardUfForest_set_union`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

/-! ## 1. Basic `CardUfReach` & `CardHasRoot` Properties -/

public theorem cardUfReach_lt_left {cv : Nat} {par : List (BitVec 32)} {x r d : Nat}
    (h : CardUfReach cv par x r d) : x < cv := by
  cases h with
  | refl hx _ => exact hx
  | step hx _ _ _ _ => exact hx

public theorem cardUfReach_lt_right {cv : Nat} {par : List (BitVec 32)} {x r d : Nat}
    (h : CardUfReach cv par x r d) : r < cv := by
  induction h with
  | refl hx _ => exact hx
  | step _ _ _ _ _ ih => exact ih

public theorem cardUfReach_root_self {cv : Nat} {par : List (BitVec 32)} {x r d : Nat}
    (h : CardUfReach cv par x r d) : par[r]? = some (BitVec.ofNat 32 r) := by
  induction h with
  | refl _ hpar => exact hpar
  | step _ _ _ _ _ ih => exact ih

public theorem cardHasRoot_lt_left {cv : Nat} {par : List (BitVec 32)} {x r : Nat}
    (h : CardHasRoot cv par x r) : x < cv := by
  rcases h with ⟨_, h⟩; exact cardUfReach_lt_left h

public theorem cardHasRoot_lt_right {cv : Nat} {par : List (BitVec 32)} {x r : Nat}
    (h : CardHasRoot cv par x r) : r < cv := by
  rcases h with ⟨_, h⟩; exact cardUfReach_lt_right h

public theorem cardHasRoot_root_self {cv : Nat} {par : List (BitVec 32)} {x r : Nat}
    (h : CardHasRoot cv par x r) : par[r]? = some (BitVec.ofNat 32 r) := by
  rcases h with ⟨_, h⟩; exact cardUfReach_root_self h

private theorem bv32_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (heq : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  exact ht

public theorem bv32_ofNat_ne_sentinel {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.ofNat 32 a ≠ 0xFFFFFFFF#32 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  have hs : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
  omega

public theorem cardUfReach_det {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {x r1 r2 d1 d2 : Nat}
    (h1 : CardUfReach cv par x r1 d1) (h2 : CardUfReach cv par x r2 d2) :
    r1 = r2 ∧ d1 = d2 := by
  induction h1 generalizing r2 d2 with
  | refl hx hpar =>
    cases h2 with
    | refl _ _ => exact ⟨rfl, rfl⟩
    | step _ hy hne hpar2 _ =>
      rw [hpar] at hpar2
      have := bv32_ofNat_inj (by omega) (by omega) (Option.some.inj hpar2)
      exact absurd this.symm hne
  | step hx hy hne hpar hrest ih =>
    cases h2 with
    | refl _ hpar2 =>
      rw [hpar] at hpar2
      have := bv32_ofNat_inj (by omega) (by omega) (Option.some.inj hpar2)
      exact absurd this hne
    | step _ hy2 _ hpar2 hrest2 =>
      rw [hpar] at hpar2
      have heq := bv32_ofNat_inj (by omega) (by omega) (Option.some.inj hpar2)
      subst heq
      obtain ⟨hr, hd⟩ := ih hrest2
      exact ⟨hr, by omega⟩

public theorem cardHasRoot_det {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {x r1 r2 : Nat} (h1 : CardHasRoot cv par x r1) (h2 : CardHasRoot cv par x r2) :
    r1 = r2 := by
  rcases h1 with ⟨_, h1⟩
  rcases h2 with ⟨_, h2⟩
  exact (cardUfReach_det hcv h1 h2).1

public theorem cardUfReach_ne_sentinel {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {x r d : Nat} (h : CardUfReach cv par x r d) : par[x]? ≠ some 0xFFFFFFFF#32 := by
  cases h with
  | refl hx hpar =>
    rw [hpar]; intro hs
    exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hs)
  | step _ hy _ hpar _ =>
    rw [hpar]; intro hs
    exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hs)

public theorem cardHasRoot_ne_sentinel {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {x r : Nat} (h : CardHasRoot cv par x r) : par[x]? ≠ some 0xFFFFFFFF#32 := by
  rcases h with ⟨_, h⟩; exact cardUfReach_ne_sentinel hcv h

public theorem cardUfReach_zero_iff {cv : Nat} {par : List (BitVec 32)} {x r : Nat} :
    CardUfReach cv par x r 0 ↔ x < cv ∧ r = x ∧ par[x]? = some (BitVec.ofNat 32 x) := by
  constructor
  · intro h; cases h with | refl hx hp => exact ⟨hx, rfl, hp⟩
  · rintro ⟨hx, rfl, hp⟩; exact .refl hx hp

public theorem cardHasRoot_of_self {cv : Nat} {par : List (BitVec 32)} {x : Nat}
    (hx : x < cv) (hpar : par[x]? = some (BitVec.ofNat 32 x)) : CardHasRoot cv par x x :=
  ⟨0, .refl hx hpar⟩

public theorem cardUfReach_ne_root_of_pos {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {x r d : Nat} (h : CardUfReach cv par x r (d + 1)) : x ≠ r := by
  intro heq; subst heq
  have h0 : CardUfReach cv par x x 0 := .refl (cardUfReach_lt_left h) (cardUfReach_root_self h)
  have ⟨_, hd⟩ := cardUfReach_det hcv h h0
  omega

/-! ## 2. Single-Step Path Compression (`par.set x (ofNat 32 r)`) -/

private theorem getElem?_set_ne {α : Type _} {l : List α} {i j : Nat} {v : α} (hne : i ≠ j) :
    (l.set i v)[j]? = l[j]? := by
  rw [List.getElem?_set_ne hne]

private theorem getElem?_set_self {α : Type _} {l : List α} {i : Nat} {v : α} (hi : i < l.length) :
    (l.set i v)[i]? = some v := by
  rw [List.getElem?_set_self hi]

/-- Updating `par[x] := r` where `x` reaches `r` in `d + 1` steps preserves any shorter path
`y ↝ r'` of length `d' ≤ d`. -/
public theorem cardUfReach_set_compress_tail {cv : Nat} (hcv : cv < 2 ^ 31)
    {par : List (BitVec 32)} {x r d y r' d' : Nat}
    (hx : CardUfReach cv par x r (d + 1)) (hy : CardUfReach cv par y r' d') (hle : d' ≤ d) :
    CardUfReach cv (par.set x (BitVec.ofNat 32 r)) y r' d' := by
  induction hy with
  | refl hy_lt hpar =>
    rename_i y0
    have hne : x ≠ y0 := by
      intro heq; subst heq
      have ⟨_, hd⟩ := cardUfReach_det hcv hx (.refl hy_lt hpar)
      omega
    exact .refl hy_lt (by rw [getElem?_set_ne hne]; exact hpar)
  | step hy_lt hz_lt hzy hpar hrest ih =>
    rename_i y0 z0 r0 d0
    have hne : x ≠ y0 := by
      intro heq; subst heq
      have ⟨_, hd⟩ := cardUfReach_det hcv hx (.step hy_lt hz_lt hzy hpar hrest)
      omega
    exact .step hy_lt hz_lt hzy (by rw [getElem?_set_ne hne]; exact hpar) (ih (by omega))

/-- Path compression `par[x] := r` preserves `CardHasRoot cv · u r'` for every vertex `u`. -/
public theorem cardHasRoot_set_compress_fwd {cv : Nat} (hcv : cv < 2 ^ 31)
    {par : List (BitVec 32)} (hlen : cv ≤ par.length) {x r d u r' : Nat}
    (hx : CardUfReach cv par x r (d + 1)) (hu : CardHasRoot cv par u r') :
    CardHasRoot cv (par.set x (BitVec.ofNat 32 r)) u r' := by
  rcases hu with ⟨du, hu⟩
  induction hu with
  | refl hu_lt hpar =>
    rename_i u0
    have hne : x ≠ u0 := by
      intro heq; subst heq
      have ⟨_, hd⟩ := cardUfReach_det hcv hx (.refl hu_lt hpar)
      omega
    exact ⟨0, .refl hu_lt (by rw [getElem?_set_ne hne]; exact hpar)⟩
  | step hu_lt hv_lt hvu hpar hrest ih =>
    rename_i u0 v0 r0 d0
    by_cases hux : u0 = x
    · have hr0 : r0 = r := by
        rw [hux] at hu_lt hpar hvu
        exact (cardUfReach_det hcv (.step hu_lt hv_lt hvu hpar hrest) hx).1
      have hxr : x ≠ r := cardUfReach_ne_root_of_pos hcv hx
      have hr_lt : r < cv := cardUfReach_lt_right hx
      have hr_self : (par.set x (BitVec.ofNat 32 r))[r]? = some (BitVec.ofNat 32 r) := by
        rw [getElem?_set_ne hxr]
        exact cardUfReach_root_self hx
      have hx_set : (par.set x (BitVec.ofNat 32 r))[x]? = some (BitVec.ofNat 32 r) :=
        getElem?_set_self (by have := cardUfReach_lt_left hx; omega)
      rw [hux, hr0]
      exact ⟨1, .step (cardUfReach_lt_left hx) hr_lt hxr.symm hx_set (.refl hr_lt hr_self)⟩
    · rcases ih with ⟨d', hrest'⟩
      have hu_set : (par.set x (BitVec.ofNat 32 r))[u0]? = some (BitVec.ofNat 32 v0) := by
        rw [getElem?_set_ne (Ne.symm hux)]; exact hpar
      exact ⟨d' + 1, .step hu_lt hv_lt hvu hu_set hrest'⟩

/-- Full preservation bundle for one path-compression write `par[x] := r`. -/
public theorem cardUfForest_set_compress {cv : Nat} {par : List (BitVec 32)} {x r d : Nat}
    (hf : CardUfForest cv par) (hx : CardUfReach cv par x r (d + 1)) :
    let par' := par.set x (BitVec.ofNat 32 r)
    CardUfForest cv par' ∧
    (∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) ∧
    (∀ u r', u < cv → (CardHasRoot cv par' u r' ↔ CardHasRoot cv par u r')) := by
  intro par'
  rcases hf with ⟨hlen, hcv, hall⟩
  have hx_lt : x < cv := cardUfReach_lt_left hx
  have hr_lt : r < cv := cardUfReach_lt_right hx
  have hsent : ∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32 := by
    intro u hu
    by_cases hux : u = x
    · rw [hux]
      have h1 : par'[x]? ≠ some 0xFFFFFFFF#32 := by
        rw [show par'[x]? = some (BitVec.ofNat 32 r) from getElem?_set_self (by omega)]
        intro hs; exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hs)
      have h2 : par[x]? ≠ some 0xFFFFFFFF#32 := cardUfReach_ne_sentinel hcv hx
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · rw [show par'[u]? = par[u]? from getElem?_set_ne (Ne.symm hux)]
  have hf' : CardUfForest cv par' := by
    refine ⟨by simpa [par'] using hlen, hcv, fun u hu => ?_⟩
    rcases hall u hu with hs | ⟨r0, hr0⟩
    · exact .inl ((hsent u hu).mpr hs)
    · exact .inr ⟨r0, cardHasRoot_set_compress_fwd hcv hlen hx hr0⟩
  refine ⟨hf', hsent, fun u r' hu => ?_⟩
  constructor
  · intro hr'
    have hns' : par'[u]? ≠ some 0xFFFFFFFF#32 := cardHasRoot_ne_sentinel hcv hr'
    have hns : par[u]? ≠ some 0xFFFFFFFF#32 := fun hs => hns' ((hsent u hu).mpr hs)
    rcases hall u hu with hs | ⟨r0, hr0⟩
    · exact absurd hs hns
    · have hr0' := cardHasRoot_set_compress_fwd hcv hlen hx hr0
      have heq := cardHasRoot_det hcv hr' hr0'
      exact heq ▸ hr0
  · intro hr
    exact cardHasRoot_set_compress_fwd hcv hlen hx hr

/-! ## 3. Component Node Lists & Sizes -/

private theorem nodup_filter {α : Type _} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nodup_filter p hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter p hnd.2⟩

/-- Classical list of all active vertices `u < cv` whose union-find root is `r`. -/
@[expose] public noncomputable def compNodes (cv : Nat) (par : List (BitVec 32))
    (r : Nat) : List Nat :=
  (List.range cv).filter (fun u => @decide (CardHasRoot cv par u r) (Classical.propDecidable _))

public theorem mem_compNodes_iff {cv : Nat} {par : List (BitVec 32)} {r u : Nat} :
    u ∈ compNodes cv par r ↔ u < cv ∧ CardHasRoot cv par u r := by
  unfold compNodes
  simp [List.mem_filter, List.mem_range]

public theorem compNodes_nodup (cv : Nat) (par : List (BitVec 32)) (r : Nat) :
    (compNodes cv par r).Nodup := by
  unfold compNodes
  exact nodup_filter _ List.nodup_range

public theorem compNodes_length_le (cv : Nat) (par : List (BitVec 32)) (r : Nat) :
    (compNodes cv par r).length ≤ cv := by
  unfold compNodes
  calc ((List.range cv).filter _).length ≤ (List.range cv).length := List.length_filter_le _ _
    _ = cv := List.length_range

public theorem compNodes_eq_of_iff {cv : Nat} {par1 par2 : List (BitVec 32)} {r : Nat}
    (hiff : ∀ u < cv, CardHasRoot cv par1 u r ↔ CardHasRoot cv par2 u r) :
    compNodes cv par1 r = compNodes cv par2 r := by
  unfold compNodes
  refine List.filter_congr fun u hu => ?_
  have hlt : u < cv := List.mem_range.mp hu
  simp [hiff u hlt]

public theorem compNodes_pos_of_self {cv : Nat} {par : List (BitVec 32)} {r : Nat}
    (hr : r < cv) (hpar : par[r]? = some (BitVec.ofNat 32 r)) :
    0 < (compNodes cv par r).length :=
  List.length_pos_of_mem (mem_compNodes_iff.mpr ⟨hr, cardHasRoot_of_self hr hpar⟩)

private theorem filter_length_add_of_disjoint {α : Type _} (p q r : α → Bool) :
    ∀ (xs : List α),
      (∀ x ∈ xs, ¬(p x = true ∧ q x = true)) →
      (∀ x ∈ xs, r x = (p x || q x)) →
      (xs.filter r).length = (xs.filter p).length + (xs.filter q).length
  | [], _, _ => rfl
  | x :: xs, hdisj, hor => by
    have ih := filter_length_add_of_disjoint p q r xs
      (fun y hy => hdisj y (.tail _ hy)) (fun y hy => hor y (.tail _ hy))
    have hx_or := hor x List.mem_cons_self
    have hx_disj := hdisj x List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp [hx_or, hp, hq, ih]
    · simp [hx_or, hp, hq, ih]; omega
    · simp [hx_or, hp, hq, ih]; omega
    · exact absurd ⟨hp, hq⟩ hx_disj

private theorem filter_singleton_range {cv u : Nat} (hu : u < cv) (p : Nat → Bool)
    (hp : ∀ x < cv, p x = true ↔ x = u) :
    ((List.range cv).filter p).length = 1 := by
  have hcongr : (List.range cv).filter p = (List.range cv).filter (· == u) := by
    refine List.filter_congr fun x hx => ?_
    have hxlt := List.mem_range.mp hx
    cases hpx : p x
    · simp only [Bool.false_eq, beq_eq_false_iff_ne]
      intro h; exact Bool.false_ne_true (hpx ▸ (hp x hxlt).mpr h)
    · simp only [Bool.true_eq, beq_iff_eq]
      exact (hp x hxlt).mp hpx
  rw [hcongr]
  have hnd : ((List.range cv).filter (· == u)).Nodup := nodup_filter _ List.nodup_range
  have hmem : u ∈ (List.range cv).filter (· == u) := by
    simp [List.mem_filter, List.mem_range, hu]
  have hall : ∀ y ∈ (List.range cv).filter (· == u), y = u := by
    intro y hy; simp [List.mem_filter] at hy; exact hy.2
  cases hfl : (List.range cv).filter (· == u) with
  | nil => rw [hfl] at hmem; cases hmem
  | cons a tl =>
    rw [hfl] at hnd hall
    cases tl with
    | nil => rfl
    | cons b tl' =>
      rw [List.nodup_cons] at hnd
      have ha : a = u := hall a List.mem_cons_self
      have hb : b = u := hall b (.tail _ List.mem_cons_self)
      subst ha; subst hb
      exact absurd List.mem_cons_self hnd.1

/-! ## 4. Vertex Activation (`par[u] := u` when `par[u] = 0xFFFFFFFF`) -/

private theorem cardUfReach_set_activate_fwd {cv : Nat} (hcv : cv < 2 ^ 31)
    {par : List (BitVec 32)} {u x r d : Nat}
    (hu_sent : par[u]? = some 0xFFFFFFFF#32) (hx : CardUfReach cv par x r d) :
    CardUfReach cv (par.set u (BitVec.ofNat 32 u)) x r d := by
  induction hx with
  | refl hx_lt hpar =>
    rename_i x0
    have hne : u ≠ x0 := by
      intro h; subst h; rw [hu_sent] at hpar
      exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hpar).symm
    exact .refl hx_lt (by rw [getElem?_set_ne hne]; exact hpar)
  | @step x0 _ _ _ hx_lt hy_lt hne_xy hpar _ ih =>
    have hne : u ≠ x0 := by
      intro h; subst h; rw [hu_sent] at hpar
      exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hpar).symm
    exact .step hx_lt hy_lt hne_xy (by rw [getElem?_set_ne hne]; exact hpar) ih

/-- Full preservation bundle for activating an inactive vertex `u` (`par[u] := u`). -/
public theorem cardUfForest_set_activate {cv : Nat} {par : List (BitVec 32)} {u : Nat}
    (hf : CardUfForest cv par) (hu_lt : u < cv) (hu_sent : par[u]? = some 0xFFFFFFFF#32) :
    let par' := par.set u (BitVec.ofNat 32 u)
    CardUfForest cv par' ∧
    (∀ w < cv, w ≠ u → (par'[w]? = some 0xFFFFFFFF#32 ↔ par[w]? = some 0xFFFFFFFF#32)) ∧
    (∀ w r, w < cv →
      (CardHasRoot cv par' w r ↔ (w = u ∧ r = u) ∨ (w ≠ u ∧ CardHasRoot cv par w r))) ∧
    (compNodes cv par' u).length = 1 ∧
    (∀ r < cv, r ≠ u → compNodes cv par' r = compNodes cv par r) := by
  intro par'
  rcases hf with ⟨hlen, hcv, hall⟩
  have hsent_ne :
      ∀ w < cv, w ≠ u → (par'[w]? = some 0xFFFFFFFF#32 ↔ par[w]? = some 0xFFFFFFFF#32) := by
    intro w _ hne; rw [show par'[w]? = par[w]? from getElem?_set_ne (Ne.symm hne)]
  have hu_root : CardHasRoot cv par' u u :=
    cardHasRoot_of_self hu_lt (getElem?_set_self (by omega))
  have hf' : CardUfForest cv par' := by
    refine ⟨by simpa [par'] using hlen, hcv, fun w hw => ?_⟩
    by_cases hwu : w = u
    · rw [hwu]; exact .inr ⟨u, hu_root⟩
    · rcases hall w hw with hs | ⟨r0, ⟨d0, hr0⟩⟩
      · exact .inl ((hsent_ne w hw hwu).mpr hs)
      · exact .inr ⟨r0, d0, cardUfReach_set_activate_fwd hcv hu_sent hr0⟩
  have hiff : ∀ w r, w < cv →
      (CardHasRoot cv par' w r ↔ (w = u ∧ r = u) ∨ (w ≠ u ∧ CardHasRoot cv par w r)) := by
    intro w r hw
    constructor
    · intro hr'
      by_cases hwu : w = u
      · rw [hwu] at hr' ⊢
        exact .inl ⟨rfl, cardHasRoot_det hcv hr' hu_root⟩
      · have hns' : par'[w]? ≠ some 0xFFFFFFFF#32 := cardHasRoot_ne_sentinel hcv hr'
        have hns : par[w]? ≠ some 0xFFFFFFFF#32 := fun hs => hns' ((hsent_ne w hw hwu).mpr hs)
        rcases hall w hw with hs | ⟨r0, ⟨d0, hr0⟩⟩
        · exact absurd hs hns
        · have hr0' : CardHasRoot cv par' w r0 := ⟨d0, cardUfReach_set_activate_fwd hcv hu_sent hr0⟩
          have heq := cardHasRoot_det hcv hr' hr0'
          exact .inr ⟨hwu, heq ▸ ⟨d0, hr0⟩⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, ⟨d0, hr0⟩⟩)
      · exact hu_root
      · exact ⟨d0, cardUfReach_set_activate_fwd hcv hu_sent hr0⟩
  have hcomp_u : (compNodes cv par' u).length = 1 := by
    unfold compNodes
    refine filter_singleton_range hu_lt _ fun x hx => ?_
    simp only [decide_eq_true_eq, hiff x u hx]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, hxu⟩)
      · rfl
      · exfalso
        have := cardHasRoot_root_self hxu
        rw [hu_sent] at this
        exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj this).symm
    · intro h; exact .inl ⟨h, trivial⟩
  have hcomp_ne : ∀ r < cv, r ≠ u → compNodes cv par' r = compNodes cv par r := by
    intro r hr hru
    refine compNodes_eq_of_iff fun w hw => ?_
    rw [hiff w r hw]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, hrw⟩)
      · exact absurd h hru
      · exact hrw
    · intro hrw
      have hwu : w ≠ u := by
        intro h; rw [h] at hrw
        exact cardHasRoot_ne_sentinel hcv hrw hu_sent
      exact .inr ⟨hwu, hrw⟩
  exact ⟨hf', hsent_ne, hiff, hcomp_u, hcomp_ne⟩

/-! ## 5. Root Union (`par[rb] := ra` for distinct roots `ra ≠ rb`) -/

private theorem cardUfReach_set_union_ne {cv : Nat} (hcv : cv < 2 ^ 31)
    {par : List (BitVec 32)} {ra rb x r d : Nat}
    (hrb_self : par[rb]? = some (BitVec.ofNat 32 rb)) (hrne : r ≠ rb)
    (hx : CardUfReach cv par x r d) :
    CardUfReach cv (par.set rb (BitVec.ofNat 32 ra)) x r d := by
  induction hx with
  | refl hx_lt hpar =>
    exact .refl hx_lt (by rw [getElem?_set_ne (Ne.symm hrne)]; exact hpar)
  | step hx_lt hy_lt hne_xy hpar hrest ih =>
    rename_i x0 y0 r0 d0
    have hxb : rb ≠ x0 := by
      intro h; subst h
      have h0 : CardUfReach cv par rb rb 0 := .refl hx_lt hrb_self
      have ⟨hrr, _⟩ := cardUfReach_det hcv (.step hx_lt hy_lt hne_xy hpar hrest) h0
      exact hrne hrr
    exact .step hx_lt hy_lt hne_xy (by rw [getElem?_set_ne hxb]; exact hpar) (ih hrne)

private theorem cardUfReach_set_union_eq {cv : Nat} (hcv : cv < 2 ^ 31)
    {par : List (BitVec 32)} (hlen : cv ≤ par.length) {ra rb x d : Nat}
    (hra_lt : ra < cv) (hrb_lt : rb < cv) (hneq : ra ≠ rb)
    (hra_self : par[ra]? = some (BitVec.ofNat 32 ra))
    (hrb_self : par[rb]? = some (BitVec.ofNat 32 rb))
    (hx : CardUfReach cv par x rb d) :
    CardUfReach cv (par.set rb (BitVec.ofNat 32 ra)) x ra (d + 1) := by
  generalize hr_eq : rb = r_end at hx
  induction hx with
  | refl hx_lt _ =>
    subst hr_eq
    have hra' : (par.set rb (BitVec.ofNat 32 ra))[ra]? = some (BitVec.ofNat 32 ra) := by
      rw [getElem?_set_ne (Ne.symm hneq)]; exact hra_self
    have hrb' : (par.set rb (BitVec.ofNat 32 ra))[rb]? = some (BitVec.ofNat 32 ra) :=
      getElem?_set_self (by omega)
    exact .step hrb_lt hra_lt hneq hrb' (.refl hra_lt hra')
  | step hx_lt hy_lt hne_xy hpar hrest ih =>
    rename_i x0 y0 r0 d0
    subst hr_eq
    have hxb : rb ≠ x0 := by
      intro h; subst h
      have h0 : CardUfReach cv par rb rb 0 := .refl hx_lt hrb_self
      have ⟨_, hd⟩ := cardUfReach_det hcv (.step hx_lt hy_lt hne_xy hpar hrest) h0
      omega
    exact .step hx_lt hy_lt hne_xy (by rw [getElem?_set_ne hxb]; exact hpar) (ih rfl)

/-- Full preservation bundle for merging distinct roots `ra ≠ rb` via `par[rb] := ra`. -/
public theorem cardUfForest_set_union {cv : Nat} {par : List (BitVec 32)} {ra rb : Nat}
    (hf : CardUfForest cv par) (hra_lt : ra < cv) (hrb_lt : rb < cv) (hneq : ra ≠ rb)
    (hra_self : par[ra]? = some (BitVec.ofNat 32 ra))
    (hrb_self : par[rb]? = some (BitVec.ofNat 32 rb)) :
    let par' := par.set rb (BitVec.ofNat 32 ra)
    CardUfForest cv par' ∧
    (∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) ∧
    (∀ u r', u < cv →
      (CardHasRoot cv par' u r' ↔
        r' ≠ rb ∧ (CardHasRoot cv par u r' ∨ (r' = ra ∧ CardHasRoot cv par u rb)))) ∧
    (∀ u v, CardSameRoot cv par u v → CardSameRoot cv par' u v) ∧
    CardSameRoot cv par' ra rb ∧
    (compNodes cv par' ra).length =
      (compNodes cv par ra).length + (compNodes cv par rb).length ∧
    (∀ r < cv, r ≠ ra → r ≠ rb → compNodes cv par' r = compNodes cv par r) := by
  intro par'
  rcases hf with ⟨hlen, hcv, hall⟩
  have hsent : ∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32 := by
    intro u hu
    by_cases hub : u = rb
    · rw [hub]
      have h1 : par'[rb]? ≠ some 0xFFFFFFFF#32 := by
        rw [show par'[rb]? = some (BitVec.ofNat 32 ra) from getElem?_set_self (by omega)]
        intro hs; exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hs)
      have h2 : par[rb]? ≠ some 0xFFFFFFFF#32 := by
        rw [hrb_self]; intro hs; exact bv32_ofNat_ne_sentinel (by omega) (Option.some.inj hs)
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · rw [show par'[u]? = par[u]? from getElem?_set_ne (Ne.symm hub)]
  have hfwd : ∀ u r, CardHasRoot cv par u r →
      CardHasRoot cv par' u (if r = rb then ra else r) := by
    intro u r ⟨d, hu⟩
    by_cases hrrb : r = rb
    · rw [hrrb] at hu ⊢
      simp only [↓reduceIte]
      exact ⟨d + 1, cardUfReach_set_union_eq hcv hlen hra_lt hrb_lt hneq hra_self hrb_self hu⟩
    · simp only [hrrb, ↓reduceIte]
      exact ⟨d, cardUfReach_set_union_ne hcv hrb_self hrrb hu⟩
  have hf' : CardUfForest cv par' := by
    refine ⟨by simpa [par'] using hlen, hcv, fun u hu => ?_⟩
    rcases hall u hu with hs | ⟨r0, hr0⟩
    · exact .inl ((hsent u hu).mpr hs)
    · exact .inr ⟨if r0 = rb then ra else r0, hfwd u r0 hr0⟩
  have hiff : ∀ u r', u < cv →
      (CardHasRoot cv par' u r' ↔
        r' ≠ rb ∧ (CardHasRoot cv par u r' ∨ (r' = ra ∧ CardHasRoot cv par u rb))) := by
    intro u r' hu
    constructor
    · intro hr'
      have hns' : par'[u]? ≠ some 0xFFFFFFFF#32 := cardHasRoot_ne_sentinel hcv hr'
      have hns : par[u]? ≠ some 0xFFFFFFFF#32 := fun hs => hns' ((hsent u hu).mpr hs)
      rcases hall u hu with hs | ⟨r0, hr0⟩
      · exact absurd hs hns
      · have hr0' := hfwd u r0 hr0
        have heq := cardHasRoot_det hcv hr' hr0'
        by_cases hrrb : r0 = rb
        · rw [hrrb] at hr0 heq
          simp only [↓reduceIte] at heq
          rw [heq]
          exact ⟨hneq, .inr ⟨rfl, hr0⟩⟩
        · simp only [hrrb, ↓reduceIte] at heq
          rw [heq]
          exact ⟨hrrb, .inl hr0⟩
    · rintro ⟨hr'ne, h1 | ⟨rfl, h2⟩⟩
      · simpa [hr'ne] using hfwd u r' h1
      · simpa using hfwd u rb h2
  have hmono : ∀ u v, CardSameRoot cv par u v → CardSameRoot cv par' u v := by
    rintro u v ⟨r, hu, hv⟩
    exact ⟨if r = rb then ra else r, hfwd u r hu, hfwd v r hv⟩
  have hmerged : CardSameRoot cv par' ra rb :=
    ⟨ra, by simpa [hneq] using hfwd ra ra (cardHasRoot_of_self hra_lt hra_self),
      by simpa using hfwd rb rb (cardHasRoot_of_self hrb_lt hrb_self)⟩
  have hcomp_ra : (compNodes cv par' ra).length =
      (compNodes cv par ra).length + (compNodes cv par rb).length := by
    unfold compNodes
    refine filter_length_add_of_disjoint _ _ _ (List.range cv) ?_ ?_
    · intro x _ ⟨ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb
      exact hneq (cardHasRoot_det hcv ha hb)
    · intro x hx
      have hxlt := List.mem_range.mp hx
      classical
      cases h1 : @decide (CardHasRoot cv par' x ra) (Classical.propDecidable _)
      · symm; rw [Bool.or_eq_false_iff]
        constructor
        · rw [decide_eq_false_iff_not]; intro ha
          have := (hiff x ra hxlt).mpr ⟨hneq, .inl ha⟩
          exact Bool.false_ne_true (h1 ▸ decide_eq_true this)
        · rw [decide_eq_false_iff_not]; intro hb
          have := (hiff x ra hxlt).mpr ⟨hneq, .inr ⟨rfl, hb⟩⟩
          exact Bool.false_ne_true (h1 ▸ decide_eq_true this)
      · symm; rw [Bool.or_eq_true]
        have := (hiff x ra hxlt).mp (of_decide_eq_true h1)
        rcases this.2 with ha | ⟨_, hb⟩
        · exact .inl (decide_eq_true ha)
        · exact .inr (decide_eq_true hb)
  have hcomp_other : ∀ r < cv, r ≠ ra → r ≠ rb → compNodes cv par' r = compNodes cv par r := by
    intro r _ hne_a hne_b
    refine compNodes_eq_of_iff fun u hu => ?_
    rw [hiff u r hu]
    constructor
    · rintro ⟨_, h1 | ⟨h2, _⟩⟩
      · exact h1
      · exact absurd h2 hne_a
    · intro h1; exact ⟨hne_b, .inl h1⟩
  exact ⟨hf', hsent, hiff, hmono, hmerged, hcomp_ra, hcomp_other⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
