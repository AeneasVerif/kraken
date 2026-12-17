/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelUniv

/-!
# Setoid-over-ZFSet Semantic Layer (`LeanKernel/Spec/ModelSetoid`)

Derived ZFC constructions and Setoid semantic types over any `H : SemHierarchy InBound`
(`0` `sorry`, `<= std3`):
- Derived ZFC operations: `singleton`, `pair`, `fst`, `snd`, `prod`, `diag`, `union`, `natVal`,
  `rawApp`, `rawLam`, `rawPi`, plus Grothendieck closure and `U_mono` / `U_mem_U`,
- Setoid encoding `mkSetoid A R = pair A R`, `car`, `rel`, `IsEquivRel`, `IsSetoid`, `sEq`,
- Propositions `propFalse`, `propTrue`, `propSet`, and cumulative universes `USetoid k`,
- Setoid dependent products `sPi` with automatic `Prop` collapse (`imax`), `beta` (`sApp_sLam`),
  `eta` (`sLam_sApp`), and nonempty codomain injectivity (`sPi_inj_codomain`),
- Canonical representatives (`canon`), discrete/total setoids (`sDisc`, `sTotal`), and setoid
  quotients (`sQuot`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

public section

section DerivedZFC

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-! ## 1. Derived ZFC Operations on `SemHierarchy` -/

/-- Singleton `{a}`. -/
@[expose] def SemHierarchy.singleton (a : H.Val) : H.Val :=
  H.insert a H.empty

theorem SemHierarchy.mem_singleton {z a : H.Val} :
    H.mem z (H.singleton a) ↔ z = a := by
  simp [SemHierarchy.singleton, H.mem_insert, H.not_mem_empty]

theorem SemHierarchy.singleton_inj {a b : H.Val} (h : H.singleton a = H.singleton b) : a = b := by
  have hm : H.mem a (H.singleton b) := by rw [← h]; exact H.mem_singleton.mpr rfl
  exact H.mem_singleton.mp hm

/-- Kuratowski ordered pair `⟨a, b⟩`. -/
@[expose] def SemHierarchy.pair (a b : H.Val) : H.Val :=
  H.insert (H.singleton a) (H.singleton (H.insert a (H.singleton b)))

theorem SemHierarchy.pair_ne_empty (a b : H.Val) : H.pair a b ≠ H.empty := by
  intro h
  have hm : H.mem (H.singleton a) (H.pair a b) := H.mem_insert.mpr (Or.inl rfl)
  rw [h] at hm
  exact H.not_mem_empty _ hm

theorem SemHierarchy.pair_inj {a1 b1 a2 b2 : H.Val}
    (h : H.pair a1 b1 = H.pair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have h1 : H.mem (H.singleton a1) (H.pair a2 b2) := by
    rw [← h]; exact H.mem_insert.mpr (Or.inl rfl)
  have h2 : H.mem (H.insert a1 (H.singleton b1)) (H.pair a2 b2) := by
    rw [← h]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
  simp only [SemHierarchy.pair, H.mem_insert, H.mem_singleton] at h1 h2
  have ha : a1 = a2 := by
    rcases h1 with hs | hs
    · exact H.singleton_inj hs
    · have hm : H.mem a2 (H.singleton a1) := by rw [hs]; exact H.mem_insert.mpr (Or.inl rfl)
      exact (H.mem_singleton.mp hm).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases h2 with hs | hs
  · have hm : H.mem b1 (H.singleton a1) := by
      rw [← hs]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    have hb1 : b1 = a1 := H.mem_singleton.mp hm
    have h3 : H.mem (H.insert a1 (H.singleton b2)) (H.pair a1 b1) := by
      rw [h]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rw [hb1] at h3 ⊢
    simp only [SemHierarchy.pair, H.mem_insert, H.mem_singleton] at h3
    have hb2m : H.mem b2 (H.insert a1 (H.singleton b2)) :=
      H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rcases h3 with he | he
    · rw [he, H.mem_singleton] at hb2m; exact hb2m.symm
    · rw [he, H.mem_insert, H.mem_singleton] at hb2m
      rcases hb2m with rfl | rfl <;> rfl
  · have hb1m : H.mem b1 (H.insert a1 (H.singleton b2)) := by
      rw [← hs]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    rw [H.mem_insert, H.mem_singleton] at hb1m
    rcases hb1m with heq1 | heq2
    · have hb2m : H.mem b2 (H.insert a1 (H.singleton b1)) := by
        rw [hs]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
      rw [heq1, H.mem_insert, H.mem_singleton] at hb2m
      rcases hb2m with h2a | h2b
      · exact heq1.trans h2a.symm
      · exact heq1.trans h2b.symm
    · exact heq2

/-- First projection of a Kuratowski pair. -/
@[expose] noncomputable def SemHierarchy.fst (p : H.Val) : H.Val :=
  @dite _ (∃ a b, p = H.pair a b) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => H.empty)

/-- Second projection of a Kuratowski pair. -/
@[expose] noncomputable def SemHierarchy.snd (p : H.Val) : H.Val :=
  @dite _ (∃ a b, p = H.pair a b) (Classical.propDecidable _)
    (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => H.empty)

theorem SemHierarchy.fst_pair (a b : H.Val) : H.fst (H.pair a b) = a := by
  unfold SemHierarchy.fst
  rw [dite_eq_left ⟨a, b, rfl⟩]
  obtain ⟨_, h⟩ := Classical.choose_spec (⟨a, b, rfl⟩ : ∃ x y, H.pair a b = H.pair x y)
  exact (H.pair_inj h).1.symm

theorem SemHierarchy.snd_pair (a b : H.Val) : H.snd (H.pair a b) = b := by
  unfold SemHierarchy.snd
  rw [dite_eq_left ⟨a, b, rfl⟩]
  have h := Classical.choose_spec
    (Classical.choose_spec (⟨a, b, rfl⟩ : ∃ x y, H.pair a b = H.pair x y))
  exact (H.pair_inj h).2.symm

/-- Binary union `a ∪ b`. -/
@[expose] def SemHierarchy.union (a b : H.Val) : H.Val :=
  H.sUnion (H.insert a (H.singleton b))

theorem SemHierarchy.mem_union {z a b : H.Val} :
    H.mem z (H.union a b) ↔ H.mem z a ∨ H.mem z b := by
  simp only [SemHierarchy.union, H.mem_sUnion, H.mem_insert, H.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, hz⟩
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, Or.inl rfl, hz⟩
    · exact ⟨b, Or.inr rfl, hz⟩

/-- Raw application `app g x = { z | ⟨x, z⟩ ∈ g }`. -/
@[expose] def SemHierarchy.rawApp (g x : H.Val) : H.Val :=
  H.sep (fun z => H.mem (H.pair x z) g) (H.sUnion (H.sUnion g))

theorem SemHierarchy.mem_rawApp {z g x : H.Val} :
    H.mem z (H.rawApp g x) ↔ H.mem (H.pair x z) g := by
  rw [SemHierarchy.rawApp, H.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [H.mem_sUnion]
  refine ⟨H.insert x (H.singleton z), ?_, H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))⟩
  rw [H.mem_sUnion]
  exact ⟨H.pair x z, h, H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))⟩

theorem SemHierarchy.rawApp_empty (x : H.Val) : H.rawApp H.empty x = H.empty := by
  apply H.ext
  intro z
  simp [H.mem_rawApp, H.not_mem_empty]

/-- Raw lambda `lam A f = { ⟨x, z⟩ | x ∈ A ∧ z ∈ f x }`. -/
@[expose] def SemHierarchy.rawLam (A : H.Val) (f : H.Val → H.Val) : H.Val :=
  H.sUnion (H.image (fun x => H.image (fun z => H.pair x z) (f x)) A)

theorem SemHierarchy.mem_rawLam {p A : H.Val} {f : H.Val → H.Val} :
    H.mem p (H.rawLam A f) ↔
      ∃ x, H.mem x A ∧ ∃ z, H.mem z (f x) ∧ p = H.pair x z := by
  rw [SemHierarchy.rawLam, H.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hpy⟩
    obtain ⟨x, hx, rfl⟩ := H.mem_image.mp hy
    obtain ⟨z, hz, hp⟩ := H.mem_image.mp hpy
    exact ⟨x, hx, z, hz, hp.symm⟩
  · rintro ⟨x, hx, z, hz, rfl⟩
    exact ⟨H.image (fun z => H.pair x z) (f x),
      H.mem_image.mpr ⟨x, hx, rfl⟩,
      H.mem_image.mpr ⟨z, hz, rfl⟩⟩

theorem SemHierarchy.rawLam_congr {A : H.Val} {f1 f2 : H.Val → H.Val}
    (h : ∀ x, H.mem x A → f1 x = f2 x) : H.rawLam A f1 = H.rawLam A f2 := by
  apply H.ext
  intro p
  simp only [H.mem_rawLam]
  constructor
  · rintro ⟨x, hx, z, hz, rfl⟩; exact ⟨x, hx, z, h x hx ▸ hz, rfl⟩
  · rintro ⟨x, hx, z, hz, rfl⟩; exact ⟨x, hx, z, (h x hx).symm ▸ hz, rfl⟩

theorem SemHierarchy.rawApp_rawLam {A a : H.Val} {f : H.Val → H.Val}
    (ha : H.mem a A) : H.rawApp (H.rawLam A f) a = f a := by
  apply H.ext
  intro z
  rw [H.mem_rawApp, H.mem_rawLam]
  constructor
  · rintro ⟨x, _, z', hz', hp⟩
    obtain ⟨rfl, rfl⟩ := H.pair_inj hp
    exact hz'
  · intro hz
    exact ⟨a, ha, z, hz, rfl⟩

theorem SemHierarchy.rawLam_const_empty (A : H.Val) :
    H.rawLam A (fun _ => H.empty) = H.empty := by
  apply H.ext
  intro p
  rw [H.mem_rawLam]
  refine ⟨fun ⟨_, _, z, hz, _⟩ => False.elim (H.not_mem_empty z hz),
    fun h => False.elim (H.not_mem_empty p h)⟩

/-- Raw dependent product `rawPi A B`. -/
@[expose] def SemHierarchy.rawPi (A : H.Val) (B : H.Val → H.Val) : H.Val :=
  H.sep (fun g => ∀ x, H.mem x A → H.mem (H.rawApp g x) (B x))
    (H.powerset (H.rawLam A fun x => H.sUnion (B x)))

theorem SemHierarchy.mem_rawPi {g A : H.Val} {B : H.Val → H.Val} :
    H.mem g (H.rawPi A B) ↔
      (∀ p, H.mem p g → ∃ x, H.mem x A ∧ ∃ z, H.mem z (H.sUnion (B x)) ∧
        p = H.pair x z) ∧
      (∀ x, H.mem x A → H.mem (H.rawApp g x) (B x)) := by
  simp only [SemHierarchy.rawPi, H.mem_sep, H.mem_powerset, H.mem_rawLam]

theorem SemHierarchy.rawLam_mem_rawPi {A : H.Val} {f B : H.Val → H.Val}
    (hf : ∀ x, H.mem x A → H.mem (f x) (B x)) :
    H.mem (H.rawLam A f) (H.rawPi A B) := by
  rw [H.mem_rawPi]
  refine ⟨fun p hp => ?_, fun x hx => by rw [H.rawApp_rawLam hx]; exact hf x hx⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := H.mem_rawLam.mp hp
  exact ⟨x, hx, z, H.mem_sUnion.mpr ⟨f x, hf x hx, hz⟩, rfl⟩

theorem SemHierarchy.rawLam_rawApp {g A : H.Val} {B : H.Val → H.Val}
    (hg : H.mem g (H.rawPi A B)) : H.rawLam A (fun x => H.rawApp g x) = g := by
  apply H.ext
  intro p
  rw [H.mem_rawLam]
  constructor
  · rintro ⟨x, _, z, hz, rfl⟩; exact H.mem_rawApp.mp hz
  · intro hp
    obtain ⟨x, hx, z, _, rfl⟩ := (H.mem_rawPi.mp hg).1 p hp
    exact ⟨x, hx, z, H.mem_rawApp.mpr hp, rfl⟩

/-- Cartesian product `A × B`. -/
@[expose] def SemHierarchy.prod (A B : H.Val) : H.Val :=
  H.rawLam A fun _ => B

theorem SemHierarchy.mem_prod {p A B : H.Val} :
    H.mem p (H.prod A B) ↔ ∃ a, H.mem a A ∧ ∃ b, H.mem b B ∧ p = H.pair a b :=
  H.mem_rawLam

theorem SemHierarchy.pair_mem_prod {a b A B : H.Val} :
    H.mem (H.pair a b) (H.prod A B) ↔ H.mem a A ∧ H.mem b B := by
  rw [H.mem_prod]
  constructor
  · rintro ⟨a', ha', b', hb', hp⟩
    obtain ⟨rfl, rfl⟩ := H.pair_inj hp
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- Diagonal relation `{ ⟨x, x⟩ | x ∈ A }`. -/
@[expose] def SemHierarchy.diag (A : H.Val) : H.Val :=
  H.image (fun x => H.pair x x) A

theorem SemHierarchy.mem_diag {p A : H.Val} :
    H.mem p (H.diag A) ↔ ∃ x, H.mem x A ∧ p = H.pair x x := by
  rw [SemHierarchy.diag, H.mem_image]
  constructor
  · rintro ⟨x, hx, hp⟩; exact ⟨x, hx, hp.symm⟩
  · rintro ⟨x, hx, hp⟩; exact ⟨x, hx, hp.symm⟩

theorem SemHierarchy.pair_mem_diag {x y A : H.Val} :
    H.mem (H.pair x y) (H.diag A) ↔ H.mem x A ∧ x = y := by
  rw [H.mem_diag]
  constructor
  · rintro ⟨z, hz, hp⟩
    obtain ⟨rfl, rfl⟩ := H.pair_inj hp
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Finite von Neumann naturals inside `H.Val` (used as canonical constructor tags). -/
@[expose] def SemHierarchy.natVal (n : Nat) : H.Val :=
  match n with
  | 0 => H.empty
  | k + 1 => H.insert (natVal k) (natVal k)

private theorem SemHierarchy.mem_natVal_of_lt {m n : Nat} (h : m < n) :
    H.mem (H.natVal m) (H.natVal n) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ k ih =>
    rw [SemHierarchy.natVal, H.mem_insert]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Or.inr (ih hlt)
    · exact Or.inl rfl

private theorem SemHierarchy.natVal_not_mem_of_le :
    ∀ {m n : Nat}, n ≤ m → ¬ H.mem (H.natVal m) (H.natVal n) := by
  intro m n hle
  induction n generalizing m with
  | zero => exact H.not_mem_empty _
  | succ k ih =>
    intro h
    rw [SemHierarchy.natVal, H.mem_insert] at h
    rcases h with heq | hm
    · have hlt : H.mem (H.natVal k) (H.natVal m) := H.mem_natVal_of_lt hle
      rw [heq] at hlt
      exact ih (Nat.le_refl k) hlt
    · exact ih (Nat.le_of_succ_le hle) hm

theorem SemHierarchy.natVal_inj {m n : Nat} (h : H.natVal m = H.natVal n) : m = n := by
  by_cases hlt : m < n
  · have hm := H.mem_natVal_of_lt hlt
    rw [h] at hm
    exact False.elim (H.natVal_not_mem_of_le (Nat.le_refl n) hm)
  · by_cases hgt : n < m
    · have hm := H.mem_natVal_of_lt hgt
      rw [← h] at hm
      exact False.elim (H.natVal_not_mem_of_le (Nat.le_refl m) hm)
    · omega

/-! ## 2. Grothendieck Closure & Universe Monotonicity -/

/-- Shorthand for Grothendieck closure of a universe set `Uset` in `H`. -/
@[expose] def SemHierarchy.Groth (Uset : H.Val) : Prop :=
  (∀ x y, H.mem x y → H.mem y Uset → H.mem x Uset) ∧
  H.mem H.empty Uset ∧
  (∀ a s, H.mem a Uset → H.mem s Uset → H.mem (H.insert a s) Uset) ∧
  (∀ s, H.mem s Uset → H.mem (H.sUnion s) Uset) ∧
  (∀ s, H.mem s Uset → H.mem (H.powerset s) Uset) ∧
  (∀ (p : H.Val → Prop) s, H.mem s Uset → H.mem (H.sep p s) Uset) ∧
  (∀ (f : H.Val → H.Val) s, H.mem s Uset →
    (∀ x, H.mem x s → H.mem (f x) Uset) → H.mem (H.image f s) Uset)

theorem SemHierarchy.groth_UTop : H.Groth H.UTop := H.isGroth_UTop

theorem SemHierarchy.groth_U (k : Nat) (hk : 1 ≤ k) (hb : InBound k) :
    H.Groth (H.U k hk hb) := H.U_groth k hk hb

theorem SemHierarchy.Groth.singleton_mem {H : SemHierarchy InBound} {Uset a : H.Val}
    (hG : H.Groth Uset) (ha : H.mem a Uset) : H.mem (H.singleton a) Uset :=
  hG.2.2.1 a H.empty ha hG.2.1

theorem SemHierarchy.Groth.pair_mem {H : SemHierarchy InBound} {Uset a b : H.Val}
    (hG : H.Groth Uset) (ha : H.mem a Uset) (hb : H.mem b Uset) : H.mem (H.pair a b) Uset :=
  hG.2.2.1 _ _ (hG.singleton_mem ha) (hG.singleton_mem (hG.2.2.1 a _ ha (hG.singleton_mem hb)))

theorem SemHierarchy.Groth.union_mem {H : SemHierarchy InBound} {Uset a b : H.Val}
    (hG : H.Groth Uset) (ha : H.mem a Uset) (hb : H.mem b Uset) : H.mem (H.union a b) Uset :=
  hG.2.2.2.1 _ (hG.2.2.1 a _ ha (hG.singleton_mem hb))

theorem SemHierarchy.Groth.rawLam_mem {H : SemHierarchy InBound} {Uset A : H.Val}
    {f : H.Val → H.Val} (hG : H.Groth Uset)
    (hA : H.mem A Uset) (hf : ∀ x, H.mem x A → H.mem (f x) Uset) :
    H.mem (H.rawLam A f) Uset := by
  apply hG.2.2.2.1
  apply hG.2.2.2.2.2.2 _ A hA
  intro x hx
  apply hG.2.2.2.2.2.2 _ (f x) (hf x hx)
  intro z hz
  exact hG.pair_mem (hG.1 x A hx hA) (hG.1 z (f x) hz (hf x hx))

theorem SemHierarchy.Groth.prod_mem {H : SemHierarchy InBound} {Uset A B : H.Val}
    (hG : H.Groth Uset) (hA : H.mem A Uset) (hB : H.mem B Uset) : H.mem (H.prod A B) Uset :=
  hG.rawLam_mem hA fun _ _ => hB

theorem SemHierarchy.Groth.diag_mem {H : SemHierarchy InBound} {Uset A : H.Val}
    (hG : H.Groth Uset) (hA : H.mem A Uset) : H.mem (H.diag A) Uset :=
  hG.2.2.2.2.2.2 _ A hA fun x hx => hG.pair_mem (hG.1 x A hx hA) (hG.1 x A hx hA)

theorem SemHierarchy.Groth.rawPi_mem {H : SemHierarchy InBound} {Uset A : H.Val}
    {B : H.Val → H.Val} (hG : H.Groth Uset)
    (hA : H.mem A Uset) (hB : ∀ x, H.mem x A → H.mem (B x) Uset) :
    H.mem (H.rawPi A B) Uset := by
  apply hG.2.2.2.2.2.1
  apply hG.2.2.2.2.1
  exact hG.rawLam_mem hA fun x hx => hG.2.2.2.1 _ (hB x hx)

theorem SemHierarchy.Groth.natVal_mem {H : SemHierarchy InBound} {Uset : H.Val}
    (hG : H.Groth Uset) (n : Nat) : H.mem (H.natVal n) Uset := by
  induction n with
  | zero => exact hG.2.1
  | succ k ih => exact hG.2.2.1 _ _ ih ih

theorem SemHierarchy.U_mono {k1 k2 : Nat} (hk1 : 1 ≤ k1) (hle : k1 ≤ k2)
    (hb1 : InBound k1) (hb2 : InBound k2) {x : H.Val} (hx : H.mem x (H.U k1 hk1 hb1)) :
    H.mem x (H.U k2 (Nat.le_trans hk1 hle) hb2) := by
  induction hle with
  | refl => exact hx
  | @step m h1m ih =>
    have hbm : InBound m := H.inBound_down (Nat.le_succ m) hb2
    have hxm : H.mem x (H.U m (Nat.le_trans hk1 h1m) hbm) := ih hbm
    have hsucc := H.U_succ m (Nat.le_trans hk1 h1m) hbm hb2
    exact (H.U_groth (m + 1) _ hb2).1 x _ hxm hsucc

theorem SemHierarchy.U_mem_U {k1 k2 : Nat} (hk1 : 1 ≤ k1) (hlt : k1 < k2)
    (hb1 : InBound k1) (hb2 : InBound k2) :
    H.mem (H.U k1 hk1 hb1) (H.U k2 (Nat.le_trans hk1 (Nat.le_of_lt hlt)) hb2) := by
  have hb1s : InBound (k1 + 1) := H.inBound_down hlt hb2
  have hs := H.U_succ k1 hk1 hb1 hb1s
  exact H.U_mono (Nat.le_succ_of_le hk1) hlt hb1s hb2 hs

/-! ## 3. Setoids, Propositions, & Cumulative Universes `USetoid` -/

/-- Setoid encoded as a Kuratowski pair `⟨A, R⟩`. -/
@[expose] def SemHierarchy.mkSetoid (A R : H.Val) : H.Val :=
  H.pair A R

/-- Carrier set of a setoid. -/
@[expose] noncomputable def SemHierarchy.car (S : H.Val) : H.Val :=
  H.fst S

/-- Equivalence relation graph of a setoid. -/
@[expose] noncomputable def SemHierarchy.rel (S : H.Val) : H.Val :=
  H.snd S

theorem SemHierarchy.car_mkSetoid (A R : H.Val) : H.car (H.mkSetoid A R) = A :=
  H.fst_pair A R

theorem SemHierarchy.rel_mkSetoid (A R : H.Val) : H.rel (H.mkSetoid A R) = R :=
  H.snd_pair A R

/-- Equivalence relation predicate on `R ⊆ A × A`. -/
@[expose] def SemHierarchy.IsEquivRel (A R : H.Val) : Prop :=
  (∀ p, H.mem p R → H.mem p (H.prod A A)) ∧
  (∀ x, H.mem x A → H.mem (H.pair x x) R) ∧
  (∀ x y, H.mem (H.pair x y) R → H.mem (H.pair y x) R) ∧
  (∀ x y z, H.mem (H.pair x y) R → H.mem (H.pair y z) R → H.mem (H.pair x z) R)

/-- Valid setoid predicate: `S = mkSetoid A R` for an equivalence relation `R` on `A`, living in
the ambient Grothendieck universe `H.UTop`. -/
@[expose] def SemHierarchy.IsSetoid (S : H.Val) : Prop :=
  ∃ A R, S = H.mkSetoid A R ∧ H.IsEquivRel A R ∧ H.mem S H.UTop

theorem SemHierarchy.IsSetoid.ne_empty {H : SemHierarchy InBound} {S : H.Val}
    (h : H.IsSetoid S) : S ≠ H.empty := by
  obtain ⟨A, R, rfl, _, _⟩ := h
  exact H.pair_ne_empty A R

theorem SemHierarchy.IsSetoid.mem_UTop {H : SemHierarchy InBound} {S : H.Val}
    (h : H.IsSetoid S) : H.mem S H.UTop := by
  obtain ⟨_, _, _, _, hm⟩ := h
  exact hm

theorem SemHierarchy.IsSetoid.car_mem_UTop {H : SemHierarchy InBound} {S : H.Val}
    (h : H.IsSetoid S) : H.mem (H.car S) H.UTop := by
  obtain ⟨A, R, rfl, _, hm⟩ := h
  rw [H.car_mkSetoid]
  have h1 : H.mem (H.singleton A) H.UTop :=
    H.groth_UTop.1 _ _ (H.mem_insert.mpr (Or.inl rfl)) hm
  exact H.groth_UTop.1 A _ (H.mem_singleton.mpr rfl) h1

theorem SemHierarchy.IsSetoid.eq_mk {H : SemHierarchy InBound} {S : H.Val}
    (h : H.IsSetoid S) : S = H.mkSetoid (H.car S) (H.rel S) := by
  obtain ⟨A, R, rfl, _, _⟩ := h
  rw [H.car_mkSetoid, H.rel_mkSetoid]

theorem SemHierarchy.IsSetoid.isEquivRel {H : SemHierarchy InBound} {S : H.Val}
    (h : H.IsSetoid S) : H.IsEquivRel (H.car S) (H.rel S) := by
  obtain ⟨A, R, rfl, hr, _⟩ := h
  simpa [H.car_mkSetoid, H.rel_mkSetoid] using hr

/-- Setoid equivalence `x ≈_S y`. -/
@[expose] noncomputable def SemHierarchy.sEq (S x y : H.Val) : Prop :=
  H.mem (H.pair x y) (H.rel S)

theorem SemHierarchy.sEq_mkSetoid {A R x y : H.Val} :
    H.sEq (H.mkSetoid A R) x y ↔ H.mem (H.pair x y) R := by
  simp [SemHierarchy.sEq, H.rel_mkSetoid]

theorem SemHierarchy.IsSetoid.sEq_mem_left {H : SemHierarchy InBound} {S x y : H.Val}
    (hS : H.IsSetoid S) (h : H.sEq S x y) : H.mem x (H.car S) :=
  (H.pair_mem_prod.mp (hS.isEquivRel.1 _ h)).1

theorem SemHierarchy.IsSetoid.sEq_mem_right {H : SemHierarchy InBound} {S x y : H.Val}
    (hS : H.IsSetoid S) (h : H.sEq S x y) : H.mem y (H.car S) :=
  (H.pair_mem_prod.mp (hS.isEquivRel.1 _ h)).2

theorem SemHierarchy.IsSetoid.sEq_refl {H : SemHierarchy InBound} {S x : H.Val}
    (hS : H.IsSetoid S) (hx : H.mem x (H.car S)) : H.sEq S x x :=
  hS.isEquivRel.2.1 x hx

theorem SemHierarchy.IsSetoid.sEq_symm {H : SemHierarchy InBound} {S x y : H.Val}
    (hS : H.IsSetoid S) (h : H.sEq S x y) : H.sEq S y x :=
  hS.isEquivRel.2.2.1 x y h

theorem SemHierarchy.IsSetoid.sEq_trans {H : SemHierarchy InBound} {S x y z : H.Val}
    (hS : H.IsSetoid S) (h1 : H.sEq S x y) (h2 : H.sEq S y z) : H.sEq S x z :=
  hS.isEquivRel.2.2.2 x y z h1 h2

theorem SemHierarchy.IsSetoid.ext {H : SemHierarchy InBound} {S1 S2 : H.Val}
    (h1 : H.IsSetoid S1) (h2 : H.IsSetoid S2)
    (hcar : H.car S1 = H.car S2) (hrel : ∀ x y, H.sEq S1 x y ↔ H.sEq S2 x y) : S1 = S2 := by
  rw [h1.eq_mk, h2.eq_mk, hcar]
  congr 1
  apply H.ext
  intro p
  constructor
  · intro hp
    obtain ⟨a, _, b, _, rfl⟩ := H.mem_prod.mp (h1.isEquivRel.1 p hp)
    exact (hrel a b).mp hp
  · intro hp
    obtain ⟨a, _, b, _, rfl⟩ := H.mem_prod.mp (h2.isEquivRel.1 p hp)
    exact (hrel a b).mpr hp

/-- Discrete setoid `(A, =)` on carrier `A`. -/
@[expose] def SemHierarchy.sDisc (A : H.Val) : H.Val :=
  H.mkSetoid A (H.diag A)

theorem SemHierarchy.isSetoid_sDisc {A : H.Val} (hA : H.mem A H.UTop) :
    H.IsSetoid (H.sDisc A) := by
  refine ⟨A, H.diag A, rfl, ⟨?_, ?_, ?_, ?_⟩,
    H.groth_UTop.pair_mem hA (H.groth_UTop.diag_mem hA)⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := H.mem_diag.mp hp
    exact H.pair_mem_prod.mpr ⟨hx, hx⟩
  · intro x hx; exact H.pair_mem_diag.mpr ⟨hx, rfl⟩
  · intro x y h
    obtain ⟨hx, rfl⟩ := H.pair_mem_diag.mp h
    exact H.pair_mem_diag.mpr ⟨hx, rfl⟩
  · intro x y z h1 h2
    obtain ⟨hx, rfl⟩ := H.pair_mem_diag.mp h1
    obtain ⟨_, rfl⟩ := H.pair_mem_diag.mp h2
    exact H.pair_mem_diag.mpr ⟨hx, rfl⟩

theorem SemHierarchy.sEq_sDisc {A x y : H.Val} :
    H.sEq (H.sDisc A) x y ↔ H.mem x A ∧ x = y := by
  rw [SemHierarchy.sDisc, H.sEq_mkSetoid, H.pair_mem_diag]

/-- Total (indiscrete) setoid `(A, A × A)` on carrier `A` (all elements equivalent). -/
@[expose] def SemHierarchy.sTotal (A : H.Val) : H.Val :=
  H.mkSetoid A (H.prod A A)

theorem SemHierarchy.isSetoid_sTotal {A : H.Val} (hA : H.mem A H.UTop) :
    H.IsSetoid (H.sTotal A) := by
  refine ⟨A, H.prod A A, rfl, ⟨fun _ h => h, fun x hx => H.pair_mem_prod.mpr ⟨hx, hx⟩, ?_, ?_⟩,
    H.groth_UTop.pair_mem hA (H.groth_UTop.prod_mem hA hA)⟩
  · intro x y h; obtain ⟨hx, hy⟩ := H.pair_mem_prod.mp h; exact H.pair_mem_prod.mpr ⟨hy, hx⟩
  · intro x y z h1 h2
    exact H.pair_mem_prod.mpr ⟨(H.pair_mem_prod.mp h1).1, (H.pair_mem_prod.mp h2).2⟩

theorem SemHierarchy.sEq_sTotal {A x y : H.Val} :
    H.sEq (H.sTotal A) x y ↔ H.mem x A ∧ H.mem y A := by
  rw [SemHierarchy.sTotal, H.sEq_mkSetoid, H.pair_mem_prod]

/-- Semantic false proposition `(∅, ∅)`. -/
@[expose] def SemHierarchy.propFalse : H.Val :=
  H.sDisc H.empty

/-- Semantic true proposition `({∅}, {⟨∅, ∅⟩})`. -/
@[expose] def SemHierarchy.propTrue : H.Val :=
  H.sDisc (H.singleton H.empty)

/-- Two-element set of propositions `{propFalse, propTrue}`. -/
@[expose] def SemHierarchy.propSet : H.Val :=
  H.insert H.propFalse (H.singleton H.propTrue)

theorem SemHierarchy.propFalse_ne_propTrue : H.propFalse ≠ H.propTrue := by
  intro h
  have hc : H.empty = H.singleton H.empty := by
    have := congrArg H.car h
    simpa [SemHierarchy.propFalse, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid]
      using this
  have hm : H.mem H.empty (H.singleton H.empty) := H.mem_singleton.mpr rfl
  rw [← hc] at hm
  exact H.not_mem_empty _ hm

theorem SemHierarchy.mem_propSet {p : H.Val} :
    H.mem p H.propSet ↔ p = H.propFalse ∨ p = H.propTrue := by
  simp [SemHierarchy.propSet, H.mem_insert, H.mem_singleton]

theorem SemHierarchy.isSetoid_propFalse : H.IsSetoid H.propFalse :=
  H.isSetoid_sDisc H.groth_UTop.2.1

theorem SemHierarchy.isSetoid_propTrue : H.IsSetoid H.propTrue :=
  H.isSetoid_sDisc (H.groth_UTop.singleton_mem H.groth_UTop.2.1)

theorem SemHierarchy.prop_isSetoid {p : H.Val} (hp : H.mem p H.propSet) : H.IsSetoid p := by
  rcases H.mem_propSet.mp hp with rfl | rfl
  · exact H.isSetoid_propFalse
  · exact H.isSetoid_propTrue

theorem SemHierarchy.prop_proof_irrel {p h1 h2 : H.Val}
    (hp : H.mem p H.propSet) (h1m : H.mem h1 (H.car p)) (h2m : H.mem h2 (H.car p)) :
    h1 = H.empty ∧ h2 = H.empty ∧ p = H.propTrue := by
  rcases H.mem_propSet.mp hp with rfl | rfl
  · rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at h1m
    exact False.elim (H.not_mem_empty _ h1m)
  · rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at h1m h2m
    exact ⟨h1m, h2m, rfl⟩

/-- Semantic universe `USetoid k` modeling `Sort k` (`0` = `Prop`, `n + 1` = setoids in `U`). -/
@[expose] def SemHierarchy.USetoid : (k : Nat) → InBound k → H.Val
  | 0, _ => H.sDisc H.propSet
  | n + 1, hk => H.sDisc (H.sep H.IsSetoid (H.U (n + 1) (Nat.succ_pos n) hk))

theorem SemHierarchy.Groth.propSet_mem {H : SemHierarchy InBound} {Uset : H.Val}
    (hG : H.Groth Uset) : H.mem H.propSet Uset := by
  have hf : H.mem H.propFalse Uset := hG.pair_mem hG.2.1 (hG.diag_mem hG.2.1)
  have ht : H.mem H.propTrue Uset :=
    hG.pair_mem (hG.singleton_mem hG.2.1) (hG.diag_mem (hG.singleton_mem hG.2.1))
  exact hG.2.2.1 _ _ hf (hG.singleton_mem ht)

theorem SemHierarchy.isSetoid_USetoid (k : Nat) (hk : InBound k) :
    H.IsSetoid (H.USetoid k hk) := by
  cases k with
  | zero => exact H.isSetoid_sDisc H.groth_UTop.propSet_mem
  | succ n =>
    exact H.isSetoid_sDisc (H.groth_UTop.2.2.2.2.2.1 H.IsSetoid _
      (H.U_mem_UTop (n + 1) (Nat.succ_pos n) hk))

theorem SemHierarchy.sEq_USetoid {k : Nat} {hk : InBound k} {S1 S2 : H.Val} :
    H.sEq (H.USetoid k hk) S1 S2 ↔ H.mem S1 (H.car (H.USetoid k hk)) ∧ S1 = S2 := by
  cases k with
  | zero =>
    simp only [SemHierarchy.USetoid]
    rw [H.sEq_sDisc, SemHierarchy.sDisc, H.car_mkSetoid]
  | succ n =>
    simp only [SemHierarchy.USetoid]
    rw [H.sEq_sDisc, SemHierarchy.sDisc, H.car_mkSetoid]

theorem SemHierarchy.mem_USetoid_zero {S : H.Val} {h0 : InBound 0} :
    H.mem S (H.car (H.USetoid 0 h0)) ↔ H.mem S H.propSet := by
  simp [SemHierarchy.USetoid, SemHierarchy.sDisc, H.car_mkSetoid]

theorem SemHierarchy.mem_USetoid_succ {n : Nat} {hk : InBound (n + 1)} {S : H.Val} :
    H.mem S (H.car (H.USetoid (n + 1) hk)) ↔
      H.mem S (H.U (n + 1) (Nat.succ_pos n) hk) ∧ H.IsSetoid S := by
  simp [SemHierarchy.USetoid, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep]

theorem SemHierarchy.isSetoid_of_mem_USetoid {k : Nat} {hk : InBound k} {S : H.Val}
    (h : H.mem S (H.car (H.USetoid k hk))) : H.IsSetoid S := by
  cases k with
  | zero => exact H.prop_isSetoid (H.mem_USetoid_zero.mp h)
  | succ n => exact (H.mem_USetoid_succ.mp h).2

theorem SemHierarchy.mem_USetoid_of_le {k1 k2 : Nat} (hle : k1 ≤ k2)
    {hk1 : InBound k1} {hk2 : InBound k2} {S : H.Val}
    (hS : H.mem S (H.car (H.USetoid k1 hk1))) : H.mem S (H.car (H.USetoid k2 hk2)) := by
  cases k1 with
  | zero =>
    cases k2 with
    | zero => exact hS
    | succ n =>
      rw [H.mem_USetoid_succ]
      have hp := H.mem_USetoid_zero.mp hS
      have hG := H.groth_U (n + 1) (Nat.succ_pos n) hk2
      exact ⟨hG.1 S H.propSet hp hG.propSet_mem, H.prop_isSetoid hp⟩
  | succ m =>
    cases k2 with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ n =>
      rw [H.mem_USetoid_succ] at hS ⊢
      exact ⟨H.U_mono (Nat.succ_pos m) hle hk1 hk2 hS.1, hS.2⟩

theorem SemHierarchy.USetoid_mem_succ (k : Nat) (hk : InBound k) (hks : InBound (k + 1)) :
    H.mem (H.USetoid k hk) (H.car (H.USetoid (k + 1) hks)) := by
  rw [H.mem_USetoid_succ]
  refine ⟨?_, H.isSetoid_USetoid k hk⟩
  cases k with
  | zero =>
    have hG := H.groth_U 1 (Nat.le_refl 1) hks
    exact hG.pair_mem hG.propSet_mem (hG.diag_mem hG.propSet_mem)
  | succ n =>
    have hG := H.groth_U (n + 2) (Nat.succ_pos _) hks
    have hU : H.mem (H.U (n + 1) (Nat.succ_pos n) hk) (H.U (n + 2) (Nat.succ_pos _) hks) :=
      H.U_succ (n + 1) (Nat.succ_pos n) hk hks
    have hC := hG.2.2.2.2.2.1 H.IsSetoid _ hU
    exact hG.pair_mem hC (hG.diag_mem hC)

theorem SemHierarchy.mem_UTop_of_mem_USetoid {k : Nat} {hk : InBound k} {S : H.Val}
    (hS : H.mem S (H.car (H.USetoid k hk))) : H.mem S H.UTop := by
  cases k with
  | zero =>
    exact H.groth_UTop.1 S H.propSet (H.mem_USetoid_zero.mp hS) H.groth_UTop.propSet_mem
  | succ n =>
    exact H.groth_UTop.1 S _ (H.mem_USetoid_succ.mp hS).1 (H.U_mem_UTop (n + 1) (Nat.succ_pos n) hk)

/-! ## 4. Setoid Dependent Products `sPi`, `beta`, `eta`, `imax`, & Codomain Injectivity -/

/-- Respectful family predicate for building `sPi S B`. -/
@[expose] noncomputable def SemHierarchy.IsRespFam (S : H.Val) (B : H.Val → H.Val) : Prop :=
  H.IsSetoid S ∧
  (∀ x, H.mem x (H.car S) → H.IsSetoid (B x)) ∧
  (∀ x y, H.sEq S x y → B x = B y)

/-- Carrier of respectful functions `S → B`. -/
@[expose] noncomputable def SemHierarchy.sPiCar (S : H.Val) (B : H.Val → H.Val) : H.Val :=
  H.sep (fun g => ∀ x y, H.sEq S x y → H.sEq (B x) (H.rawApp g x) (H.rawApp g y))
    (H.rawPi (H.car S) fun x => H.car (B x))

/-- Pointwise equivalence relation on `sPiCar S B`. -/
@[expose] noncomputable def SemHierarchy.sPiRel (S : H.Val) (B : H.Val → H.Val) : H.Val :=
  let C := H.sPiCar S B
  H.sep (fun p => ∀ x, H.mem x (H.car S) →
    H.sEq (B x) (H.rawApp (H.fst p) x) (H.rawApp (H.snd p) x)) (H.prod C C)

/-- Setoid dependent product `Π (x : S), B x`. Returns `H.empty` (not a setoid) if `¬ IsRespFam`. -/
@[expose] noncomputable def SemHierarchy.sPi (S : H.Val) (B : H.Val → H.Val) : H.Val :=
  @dite _ (H.IsRespFam S B) (Classical.propDecidable _)
    (fun _ => H.mkSetoid (H.sPiCar S B) (H.sPiRel S B))
    (fun _ => H.empty)

theorem SemHierarchy.isSetoid_sPi_of_resp {S : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) : H.IsSetoid (H.sPi S B) := by
  rw [SemHierarchy.sPi, dite_eq_left hR]
  have hCmem : H.mem (H.sPiCar S B) H.UTop :=
    H.groth_UTop.2.2.2.2.2.1 _ _
      (H.groth_UTop.rawPi_mem hR.1.car_mem_UTop fun x hx => (hR.2.1 x hx).car_mem_UTop)
  have hRmem : H.mem (H.sPiRel S B) H.UTop :=
    H.groth_UTop.2.2.2.2.2.1 _ _ (H.groth_UTop.prod_mem hCmem hCmem)
  refine ⟨H.sPiCar S B, H.sPiRel S B, rfl, ⟨?_, ?_, ?_, ?_⟩,
    H.groth_UTop.pair_mem hCmem hRmem⟩
  · intro p hp; exact (H.mem_sep.mp hp).1
  · intro g hg
    rw [SemHierarchy.sPiRel, H.mem_sep]
    refine ⟨H.pair_mem_prod.mpr ⟨hg, hg⟩, fun x hx => ?_⟩
    rw [H.fst_pair, H.snd_pair]
    exact (hR.2.1 x hx).sEq_refl ((H.mem_rawPi.mp (H.mem_sep.mp hg).1).2 x hx)
  · intro g1 g2 h
    rw [SemHierarchy.sPiRel, H.mem_sep] at h ⊢
    obtain ⟨h1, h2⟩ := H.pair_mem_prod.mp h.1
    refine ⟨H.pair_mem_prod.mpr ⟨h2, h1⟩, fun x hx => ?_⟩
    rw [H.fst_pair, H.snd_pair]
    have h12 := h.2 x hx
    rw [H.fst_pair, H.snd_pair] at h12
    exact (hR.2.1 x hx).sEq_symm h12
  · intro g1 g2 g3 h12 h23
    rw [SemHierarchy.sPiRel, H.mem_sep] at h12 h23 ⊢
    refine ⟨H.pair_mem_prod.mpr ⟨(H.pair_mem_prod.mp h12.1).1, (H.pair_mem_prod.mp h23.1).2⟩,
      fun x hx => ?_⟩
    rw [H.fst_pair, H.snd_pair]
    have ha := h12.2 x hx
    have hb := h23.2 x hx
    rw [H.fst_pair, H.snd_pair] at ha hb
    exact (hR.2.1 x hx).sEq_trans ha hb

theorem SemHierarchy.isSetoid_sPi_iff {S : H.Val} {B : H.Val → H.Val} :
    H.IsSetoid (H.sPi S B) ↔ H.IsRespFam S B := by
  constructor
  · intro hS
    by_cases hR : H.IsRespFam S B
    · exact hR
    · rw [SemHierarchy.sPi, dite_eq_right hR] at hS
      exact False.elim (hS.ne_empty rfl)
  · exact H.isSetoid_sPi_of_resp

theorem SemHierarchy.mem_car_sPi {S g : H.Val} {B : H.Val → H.Val} (hR : H.IsRespFam S B) :
    H.mem g (H.car (H.sPi S B)) ↔
      H.mem g (H.rawPi (H.car S) fun x => H.car (B x)) ∧
      ∀ x y, H.sEq S x y → H.sEq (B x) (H.rawApp g x) (H.rawApp g y) := by
  rw [SemHierarchy.sPi, dite_eq_left hR, H.car_mkSetoid, SemHierarchy.sPiCar, H.mem_sep]

theorem SemHierarchy.sEq_sPi {S g1 g2 : H.Val} {B : H.Val → H.Val} (hR : H.IsRespFam S B) :
    H.sEq (H.sPi S B) g1 g2 ↔
      H.mem g1 (H.car (H.sPi S B)) ∧ H.mem g2 (H.car (H.sPi S B)) ∧
      ∀ x, H.mem x (H.car S) → H.sEq (B x) (H.rawApp g1 x) (H.rawApp g2 x) := by
  rw [SemHierarchy.sPi, dite_eq_left hR, H.sEq_mkSetoid, SemHierarchy.sPiRel, H.mem_sep,
    H.pair_mem_prod, H.car_mkSetoid]
  simp only [H.fst_pair, H.snd_pair, and_assoc]

theorem SemHierarchy.sPi_congr {S1 S2 : H.Val} {B1 B2 : H.Val → H.Val}
    (hS : S1 = S2) (hB : ∀ x, H.mem x (H.car S1) → B1 x = B2 x) :
    H.sPi S1 B1 = H.sPi S2 B2 := by
  subst hS
  have hRiff : H.IsRespFam S1 B1 ↔ H.IsRespFam S1 B2 := by
    refine ⟨fun ⟨hs, h1, h2⟩ => ⟨hs, fun x hx => hB x hx ▸ h1 x hx, fun x y hxy => ?_⟩,
      fun ⟨hs, h1, h2⟩ => ⟨hs, fun x hx => (hB x hx).symm ▸ h1 x hx, fun x y hxy => ?_⟩⟩
    · rw [← hB x (hs.sEq_mem_left hxy), ← hB y (hs.sEq_mem_right hxy)]; exact h2 x y hxy
    · rw [hB x (hs.sEq_mem_left hxy), hB y (hs.sEq_mem_right hxy)]; exact h2 x y hxy
  by_cases hR1 : H.IsRespFam S1 B1
  · have hR2 : H.IsRespFam S1 B2 := hRiff.mp hR1
    apply (H.isSetoid_sPi_of_resp hR1).ext (H.isSetoid_sPi_of_resp hR2)
    · apply H.ext
      intro g
      rw [H.mem_car_sPi hR1, H.mem_car_sPi hR2, H.mem_rawPi, H.mem_rawPi]
      constructor
      · rintro ⟨⟨hsub, happ⟩, hresp⟩
        refine ⟨⟨fun p hp => ?_, fun x hx => hB x hx ▸ happ x hx⟩, fun x y hxy => ?_⟩
        · obtain ⟨x, hx, z, hz, rfl⟩ := hsub p hp
          exact ⟨x, hx, z, hB x hx ▸ hz, rfl⟩
        · rw [← hB x (hR1.1.sEq_mem_left hxy)]; exact hresp x y hxy
      · rintro ⟨⟨hsub, happ⟩, hresp⟩
        refine ⟨⟨fun p hp => ?_, fun x hx => (hB x hx).symm ▸ happ x hx⟩, fun x y hxy => ?_⟩
        · obtain ⟨x, hx, z, hz, rfl⟩ := hsub p hp
          exact ⟨x, hx, z, (hB x hx).symm ▸ hz, rfl⟩
        · rw [hB x (hR1.1.sEq_mem_left hxy)]; exact hresp x y hxy
    · intro g1 g2
      rw [H.sEq_sPi hR1, H.sEq_sPi hR2]
      have hcarEq : H.car (H.sPi S1 B1) = H.car (H.sPi S1 B2) := by
        apply H.ext
        intro g
        rw [H.mem_car_sPi hR1, H.mem_car_sPi hR2, H.mem_rawPi, H.mem_rawPi]
        constructor
        · rintro ⟨⟨hsub, happ⟩, hresp⟩
          refine ⟨⟨fun p hp => ?_, fun x hx => hB x hx ▸ happ x hx⟩, fun x y hxy => ?_⟩
          · obtain ⟨x, hx, z, hz, rfl⟩ := hsub p hp
            exact ⟨x, hx, z, hB x hx ▸ hz, rfl⟩
          · rw [← hB x (hR1.1.sEq_mem_left hxy)]; exact hresp x y hxy
        · rintro ⟨⟨hsub, happ⟩, hresp⟩
          refine ⟨⟨fun p hp => ?_, fun x hx => (hB x hx).symm ▸ happ x hx⟩, fun x y hxy => ?_⟩
          · obtain ⟨x, hx, z, hz, rfl⟩ := hsub p hp
            exact ⟨x, hx, z, (hB x hx).symm ▸ hz, rfl⟩
          · rw [hB x (hR1.1.sEq_mem_left hxy)]; exact hresp x y hxy
      rw [hcarEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x hx => hB x hx ▸ h3 x hx⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x hx => (hB x hx).symm ▸ h3 x hx⟩
  · have hR2 : ¬ H.IsRespFam S1 B2 := fun h => hR1 (hRiff.mpr h)
    rw [SemHierarchy.sPi, dite_eq_right hR1, SemHierarchy.sPi, dite_eq_right hR2]

/-- Automatic impredicative collapse of `sPi S B` into `{propFalse, propTrue}` when every `B x`
is a proposition! -/
theorem SemHierarchy.sPi_prop_collapse {S : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hB : ∀ x, H.mem x (H.car S) → H.mem (B x) H.propSet) :
    H.mem (H.sPi S B) H.propSet ∧
    (H.sPi S B = H.propTrue ↔ ∀ x, H.mem x (H.car S) → B x = H.propTrue) := by
  by_cases hall : ∀ x, H.mem x (H.car S) → B x = H.propTrue
  · have heq : H.sPi S B = H.propTrue := by
      apply (H.isSetoid_sPi_of_resp hR).ext H.isSetoid_propTrue
      · apply H.ext
        intro g
        rw [H.mem_car_sPi hR]
        change _ ↔ H.mem g (H.car H.propTrue)
        rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
        constructor
        · rintro ⟨hgp, _⟩
          apply H.ext
          intro p
          refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty p h)⟩
          obtain ⟨x, hx, z, hz, rfl⟩ := (H.mem_rawPi.mp hgp).1 p hp
          rw [hall x hx, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid] at hz
          obtain ⟨y, hy, hzy⟩ := H.mem_sUnion.mp hz
          rw [H.mem_singleton] at hy
          subst hy
          exact False.elim (H.not_mem_empty z hzy)
        · rintro rfl
          refine ⟨H.mem_rawPi.mpr ⟨fun _ h => False.elim (H.not_mem_empty _ h), fun x hx => ?_⟩,
            fun x y hxy => ?_⟩
          · rw [H.rawApp_empty, hall x hx, SemHierarchy.propTrue, SemHierarchy.sDisc,
              H.car_mkSetoid, H.mem_singleton]
          · rw [H.rawApp_empty, H.rawApp_empty, hall x (hR.1.sEq_mem_left hxy),
              SemHierarchy.propTrue, H.sEq_sDisc]
            exact ⟨H.mem_singleton.mpr rfl, rfl⟩
      · intro g1 g2
        rw [H.sEq_sPi hR]
        change _ ↔ H.sEq H.propTrue g1 g2
        rw [SemHierarchy.propTrue, H.sEq_sDisc]
        constructor
        · rintro ⟨hg1, hg2, _⟩
          have he1 : g1 = H.empty := by
            apply H.ext; intro p
            refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty p h)⟩
            obtain ⟨x, hx, z, hz, rfl⟩ := (H.mem_rawPi.mp (H.mem_car_sPi hR |>.mp hg1).1).1 p hp
            rw [hall x hx, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid] at hz
            obtain ⟨y, hy, hzy⟩ := H.mem_sUnion.mp hz
            rw [H.mem_singleton] at hy; subst hy; exact False.elim (H.not_mem_empty z hzy)
          have he2 : g2 = H.empty := by
            apply H.ext; intro p
            refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty p h)⟩
            obtain ⟨x, hx, z, hz, rfl⟩ := (H.mem_rawPi.mp (H.mem_car_sPi hR |>.mp hg2).1).1 p hp
            rw [hall x hx, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid] at hz
            obtain ⟨y, hy, hzy⟩ := H.mem_sUnion.mp hz
            rw [H.mem_singleton] at hy; subst hy; exact False.elim (H.not_mem_empty z hzy)
          rw [he1, he2]; exact ⟨H.mem_singleton.mpr rfl, rfl⟩
        · rintro ⟨h1, rfl⟩
          rw [H.mem_singleton] at h1; subst h1
          have hm : H.mem H.empty (H.car (H.sPi S B)) := by
            rw [H.mem_car_sPi hR]
            refine ⟨H.mem_rawPi.mpr ⟨fun _ h => False.elim (H.not_mem_empty _ h), fun x hx => ?_⟩,
              fun x y hxy => ?_⟩
            · rw [H.rawApp_empty, hall x hx, SemHierarchy.propTrue, SemHierarchy.sDisc,
                H.car_mkSetoid, H.mem_singleton]
            · rw [H.rawApp_empty, H.rawApp_empty, hall x (hR.1.sEq_mem_left hxy),
                SemHierarchy.propTrue, H.sEq_sDisc]
              exact ⟨H.mem_singleton.mpr rfl, rfl⟩
          exact ⟨hm, hm, fun x hx => by
            rw [H.rawApp_empty, hall x hx, SemHierarchy.propTrue, H.sEq_sDisc]
            exact ⟨H.mem_singleton.mpr rfl, rfl⟩⟩
    exact ⟨H.mem_propSet.mpr (Or.inr heq), ⟨fun _ => hall, fun _ => heq⟩⟩
  · have hex : ∃ x, H.mem x (H.car S) ∧ B x = H.propFalse := by
      have hnot : ¬ ∀ x, H.mem x (H.car S) → B x = H.propTrue := hall
      by_cases h1 : ∃ x, H.mem x (H.car S) ∧ B x = H.propFalse
      · exact h1
      · exfalso; apply hnot; intro x hx
        rcases H.mem_propSet.mp (hB x hx) with hf | ht
        · exact False.elim (h1 ⟨x, hx, hf⟩)
        · exact ht
    obtain ⟨x0, hx0, hBx0⟩ := hex
    have heq : H.sPi S B = H.propFalse := by
      apply (H.isSetoid_sPi_of_resp hR).ext H.isSetoid_propFalse
      · apply H.ext
        intro g
        rw [H.mem_car_sPi hR]
        change _ ↔ H.mem g (H.car H.propFalse)
        rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid]
        refine ⟨fun ⟨hgp, _⟩ => ?_, fun h => False.elim (H.not_mem_empty g h)⟩
        have h0 := (H.mem_rawPi.mp hgp).2 x0 hx0
        rw [hBx0, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at h0
        exact False.elim (H.not_mem_empty _ h0)
      · intro g1 g2
        rw [H.sEq_sPi hR]
        change _ ↔ H.sEq H.propFalse g1 g2
        rw [SemHierarchy.propFalse, H.sEq_sDisc]
        refine ⟨fun ⟨hg1, _, _⟩ => ?_, fun ⟨h, _⟩ => False.elim (H.not_mem_empty _ h)⟩
        have h0 := (H.mem_rawPi.mp (H.mem_car_sPi hR |>.mp hg1).1).2 x0 hx0
        rw [hBx0, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at h0
        exact False.elim (H.not_mem_empty _ h0)
    exact ⟨H.mem_propSet.mpr (Or.inl heq),
      ⟨fun ht => False.elim (H.propFalse_ne_propTrue (heq.symm.trans ht)),
       fun h => False.elim (hall h)⟩⟩

/-- Universe membership for `sPi` matching Lean 4's `imax u v` rule! -/
theorem SemHierarchy.sPi_mem_USetoid {u v : Nat} {hu : InBound u} {hv : InBound v}
    {himax : InBound (if v = 0 then 0 else Nat.max u v)}
    {S : H.Val} {B : H.Val → H.Val}
    (hS : H.mem S (H.car (H.USetoid u hu)))
    (hB : ∀ x, H.mem x (H.car S) → H.mem (B x) (H.car (H.USetoid v hv)))
    (hresp : ∀ x y, H.sEq S x y → B x = B y) :
    H.mem (H.sPi S B) (H.car (H.USetoid (if v = 0 then 0 else Nat.max u v) himax)) := by
  have hR : H.IsRespFam S B :=
    ⟨H.isSetoid_of_mem_USetoid hS, fun x hx => H.isSetoid_of_mem_USetoid (hB x hx), hresp⟩
  cases v with
  | zero =>
    simp only [↓reduceIte]
    rw [H.mem_USetoid_zero]
    exact (H.sPi_prop_collapse hR (fun x hx => H.mem_USetoid_zero.mp (hB x hx))).1
  | succ m =>
    have hpos : 0 < Nat.max u (m + 1) := Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_max_right _ _)
    obtain ⟨k, hmax⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    change Nat.max u (m + 1) = k + 1 at hmax
    have hle1 : u ≤ k + 1 := by rw [← hmax]; exact Nat.le_max_left u (m + 1)
    have hle2 : m + 1 ≤ k + 1 := by rw [← hmax]; exact Nat.le_max_right u (m + 1)
    have himaxk : InBound (k + 1) := by simpa [hmax] using himax
    have hS' := H.mem_USetoid_of_le hle1 (hk2 := himaxk) hS
    have hB' : ∀ x, H.mem x (H.car S) →
        H.mem (B x) (H.car (H.USetoid (k + 1) himaxk)) := fun x hx =>
      H.mem_USetoid_of_le hle2 (hk2 := himaxk) (hB x hx)
    have hG := H.groth_U (k + 1) (Nat.succ_pos k) himaxk
    have hSU : H.mem S (H.U (k + 1) (Nat.succ_pos k) himaxk) := (H.mem_USetoid_succ.mp hS').1
    have hcarS : H.mem (H.car S) (H.U (k + 1) (Nat.succ_pos k) himaxk) := by
      obtain ⟨A, R, hEq, _, _⟩ := hR.1
      rw [hEq, H.car_mkSetoid]
      rw [hEq] at hSU
      have h1 : H.mem (H.singleton A) (H.U (k + 1) (Nat.succ_pos k) himaxk) :=
        hG.1 _ _ (H.mem_insert.mpr (Or.inl rfl)) hSU
      exact hG.1 A _ (H.mem_singleton.mpr rfl) h1
    have hcarB : ∀ x, H.mem x (H.car S) →
        H.mem (H.car (B x)) (H.U (k + 1) (Nat.succ_pos k) himaxk) := by
      intro x hx
      have hBxU : H.mem (B x) (H.U (k + 1) (Nat.succ_pos k) himaxk) :=
        (H.mem_USetoid_succ.mp (hB' x hx)).1
      obtain ⟨A, R, hEq, _, _⟩ := hR.2.1 x hx
      rw [hEq, H.car_mkSetoid]
      rw [hEq] at hBxU
      have h1 : H.mem (H.singleton A) (H.U (k + 1) (Nat.succ_pos k) himaxk) :=
        hG.1 _ _ (H.mem_insert.mpr (Or.inl rfl)) hBxU
      exact hG.1 A _ (H.mem_singleton.mpr rfl) h1
    have hC : H.mem (H.sPiCar S B) (H.U (k + 1) (Nat.succ_pos k) himaxk) :=
      hG.2.2.2.2.2.1 _ _ (hG.rawPi_mem hcarS hcarB)
    have hRel : H.mem (H.sPiRel S B) (H.U (k + 1) (Nat.succ_pos k) himaxk) :=
      hG.2.2.2.2.2.1 _ _ (hG.prod_mem hC hC)
    have hmem : H.mem (H.sPi S B) (H.car (H.USetoid (k + 1) himaxk)) := by
      rw [H.mem_USetoid_succ]
      refine ⟨?_, H.isSetoid_sPi_of_resp hR⟩
      rw [SemHierarchy.sPi, dite_eq_left hR]
      exact hG.pair_mem hC hRel
    have hUSetEq : H.USetoid (if m + 1 = 0 then 0 else Nat.max u (m + 1)) himax =
        H.USetoid (k + 1) himaxk := by
      have hite : (if m + 1 = 0 then 0 else Nat.max u (m + 1)) = k + 1 := by simp [hmax]
      congr 1
    rw [hUSetEq]
    exact hmem

/-- Nonempty `sPi` codomain injectivity: if `sPi S B1 = sPi S B2` is inhabited, then `B1 = B2`
pointwise on `car S`! (Key lemma for `appDF` soundness!) -/
theorem SemHierarchy.sPi_inj_codomain {S g0 : H.Val} {B1 B2 : H.Val → H.Val}
    (h1 : H.IsSetoid (H.sPi S B1)) (h2 : H.IsSetoid (H.sPi S B2))
    (heq : H.sPi S B1 = H.sPi S B2)
    (hg0 : H.mem g0 (H.car (H.sPi S B1))) :
    ∀ x, H.mem x (H.car S) → B1 x = B2 x := by
  have hR1 : H.IsRespFam S B1 := H.isSetoid_sPi_iff.mp h1
  have hR2 : H.IsRespFam S B2 := H.isSetoid_sPi_iff.mp h2
  have hg0m := (H.mem_car_sPi hR1).mp hg0
  intro x hx
  -- Helper: patch `g0` on the equivalence class of `x` with `y ∈ car (B1 x)`
  have hpatch : ∀ {F : H.Val → H.Val} (hRF : H.IsRespFam S F) (g : H.Val),
      H.mem g (H.car (H.sPi S F)) → ∀ y, H.mem y (H.car (F x)) →
      let g' := H.rawLam (H.car S) fun z =>
        @dite _ (H.sEq S x z) (Classical.propDecidable _)
          (fun _ => y) (fun _ => H.rawApp g z)
      H.mem g' (H.car (H.sPi S F)) ∧ H.rawApp g' x = y := by
    intro F hRF g hg y hy g'
    have hgm := (H.mem_car_sPi hRF).mp hg
    have happ : H.rawApp g' x = y := by
      rw [H.rawApp_rawLam hx, dite_eq_left (hRF.1.sEq_refl hx)]
    refine ⟨(H.mem_car_sPi hRF).mpr ⟨?_, ?_⟩, happ⟩
    · apply H.rawLam_mem_rawPi
      intro z hz
      by_cases hxz : H.sEq S x z
      · rw [dite_eq_left hxz, ← hRF.2.2 x z hxz]; exact hy
      · rw [dite_eq_right hxz]; exact (H.mem_rawPi.mp hgm.1).2 z hz
    · intro z1 z2 hz12
      have hz1 := hRF.1.sEq_mem_left hz12
      have hz2 := hRF.1.sEq_mem_right hz12
      rw [H.rawApp_rawLam hz1, H.rawApp_rawLam hz2]
      by_cases hx1 : H.sEq S x z1
      · have hx2 : H.sEq S x z2 := hRF.1.sEq_trans hx1 hz12
        rw [dite_eq_left hx1, dite_eq_left hx2, ← hRF.2.2 x z1 hx1]
        exact (hRF.2.1 x hx).sEq_refl hy
      · have hx2 : ¬ H.sEq S x z2 := fun h => hx1 (hRF.1.sEq_trans h (hRF.1.sEq_symm hz12))
        rw [dite_eq_right hx1, dite_eq_right hx2]
        exact hgm.2 z1 z2 hz12
  have hg02 : H.mem g0 (H.car (H.sPi S B2)) := heq ▸ hg0
  have hcarEq : H.car (B1 x) = H.car (B2 x) := by
    apply H.ext
    intro y
    constructor
    · intro hy
      obtain ⟨hg', happ⟩ := hpatch hR1 g0 hg0 y hy
      rw [heq] at hg'
      have h2m := (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hg').1).2 x hx
      rwa [happ] at h2m
    · intro hy
      obtain ⟨hg', happ⟩ := hpatch hR2 g0 hg02 y hy
      rw [← heq] at hg'
      have h1m := (H.mem_rawPi.mp ((H.mem_car_sPi hR1).mp hg').1).2 x hx
      rwa [happ] at h1m
  apply (hR1.2.1 x hx).ext (hR2.2.1 x hx) hcarEq
  intro y1 y2
  constructor
  · intro hy12
    have hy1 := (hR1.2.1 x hx).sEq_mem_left hy12
    have hy2 := (hR1.2.1 x hx).sEq_mem_right hy12
    obtain ⟨hg1, ha1⟩ := hpatch hR1 g0 hg0 y1 hy1
    obtain ⟨hg2, ha2⟩ := hpatch hR1 g0 hg0 y2 hy2
    have hgsEq : H.sEq (H.sPi S B1)
        (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
          (fun _ => y1) (fun _ => H.rawApp g0 z))
        (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
          (fun _ => y2) (fun _ => H.rawApp g0 z)) := by
      rw [H.sEq_sPi hR1]
      refine ⟨hg1, hg2, fun z hz => ?_⟩
      rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
      by_cases hxz : H.sEq S x z
      · rw [dite_eq_left hxz, dite_eq_left hxz, ← hR1.2.2 x z hxz]; exact hy12
      · rw [dite_eq_right hxz, dite_eq_right hxz]
        exact (hR1.2.1 z hz).sEq_refl ((H.mem_rawPi.mp hg0m.1).2 z hz)
    rw [heq, H.sEq_sPi hR2] at hgsEq
    have h2x := hgsEq.2.2 x hx
    rwa [ha1, ha2] at h2x
  · intro hy12
    have hy1 := (hR2.2.1 x hx).sEq_mem_left hy12
    have hy2 := (hR2.2.1 x hx).sEq_mem_right hy12
    obtain ⟨hg1, ha1⟩ := hpatch hR2 g0 hg02 y1 hy1
    obtain ⟨hg2, ha2⟩ := hpatch hR2 g0 hg02 y2 hy2
    have hgsEq : H.sEq (H.sPi S B2)
        (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
          (fun _ => y1) (fun _ => H.rawApp g0 z))
        (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
          (fun _ => y2) (fun _ => H.rawApp g0 z)) := by
      rw [H.sEq_sPi hR2]
      refine ⟨hg1, hg2, fun z hz => ?_⟩
      rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
      by_cases hxz : H.sEq S x z
      · rw [dite_eq_left hxz, dite_eq_left hxz, ← hR2.2.2 x z hxz]; exact hy12
      · rw [dite_eq_right hxz, dite_eq_right hxz]
        exact (hR2.2.1 z hz).sEq_refl ((H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hg02).1).2 z hz)
    rw [← heq, H.sEq_sPi hR1] at hgsEq
    have h1x := hgsEq.2.2 x hx
    rwa [ha1, ha2] at h1x

theorem SemHierarchy.sLam_mem_sPi {S : H.Val} {f B : H.Val → H.Val} (hR : H.IsRespFam S B)
    (hf : ∀ x y, H.sEq S x y → H.sEq (B x) (f x) (f y)) :
    H.mem (H.rawLam (H.car S) f) (H.car (H.sPi S B)) := by
  rw [H.mem_car_sPi hR]
  refine ⟨H.rawLam_mem_rawPi fun x hx =>
    (hR.2.1 x hx).sEq_mem_left (hf x x (hR.1.sEq_refl hx)), ?_⟩
  intro x y hxy
  rw [H.rawApp_rawLam (hR.1.sEq_mem_left hxy), H.rawApp_rawLam (hR.1.sEq_mem_right hxy)]
  exact hf x y hxy

theorem SemHierarchy.sLam_sEq_sPi {S : H.Val} {f1 f2 B : H.Val → H.Val} (hR : H.IsRespFam S B)
    (h12 : ∀ x y, H.sEq S x y → H.sEq (B x) (f1 x) (f2 y)) :
    H.sEq (H.sPi S B) (H.rawLam (H.car S) f1) (H.rawLam (H.car S) f2) := by
  have hf1 : ∀ x y, H.sEq S x y → H.sEq (B x) (f1 x) (f1 y) := fun x y hxy => by
    have h1 := h12 x y hxy
    have h2 := h12 y y (hR.1.sEq_refl (hR.1.sEq_mem_right hxy))
    rw [← hR.2.2 x y hxy] at h2
    exact (hR.2.1 x (hR.1.sEq_mem_left hxy)).sEq_trans h1
      ((hR.2.1 x (hR.1.sEq_mem_left hxy)).sEq_symm h2)
  have hf2 : ∀ x y, H.sEq S x y → H.sEq (B x) (f2 x) (f2 y) := fun x y hxy => by
    have h1 := h12 x x (hR.1.sEq_refl (hR.1.sEq_mem_left hxy))
    have h2 := h12 x y hxy
    exact (hR.2.1 x (hR.1.sEq_mem_left hxy)).sEq_trans
      ((hR.2.1 x (hR.1.sEq_mem_left hxy)).sEq_symm h1) h2
  rw [H.sEq_sPi hR]
  refine ⟨H.sLam_mem_sPi hR hf1, H.sLam_mem_sPi hR hf2, fun x hx => ?_⟩
  rw [H.rawApp_rawLam hx, H.rawApp_rawLam hx]
  exact h12 x x (hR.1.sEq_refl hx)

theorem SemHierarchy.sApp_sEq {S f1 f2 a1 a2 : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hf : H.sEq (H.sPi S B) f1 f2) (ha : H.sEq S a1 a2) :
    H.sEq (B a1) (H.rawApp f1 a1) (H.rawApp f2 a2) := by
  obtain ⟨_, hf2, hpt⟩ := (H.sEq_sPi hR).mp hf
  have h1 := hpt a1 (hR.1.sEq_mem_left ha)
  have h2 := ((H.mem_car_sPi hR).mp hf2).2 a1 a2 ha
  exact (hR.2.1 a1 (hR.1.sEq_mem_left ha)).sEq_trans h1 h2

/-! ## 5. Canonical Representatives (`canon`) & Setoid Quotients (`sQuot`) -/

/-- Equivalence class `{ y ∈ car S | x ≈_S y }`. -/
@[expose] noncomputable def SemHierarchy.eqClass (S x : H.Val) : H.Val :=
  H.sep (fun y => H.sEq S x y) (H.car S)

/-- Canonical representative of `x` in setoid `S` (constant across `≈_S`). -/
@[expose] noncomputable def SemHierarchy.canon (S x : H.Val) : H.Val :=
  @dite _ (∃ y, H.mem y (H.eqClass S x)) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => H.empty)

theorem SemHierarchy.canon_sEq {S x : H.Val} (hS : H.IsSetoid S) (hx : H.mem x (H.car S)) :
    H.sEq S x (H.canon S x) := by
  have hex : ∃ y, H.mem y (H.eqClass S x) := ⟨x, H.mem_sep.mpr ⟨hx, hS.sEq_refl hx⟩⟩
  unfold SemHierarchy.canon
  rw [dite_eq_left hex]
  exact (H.mem_sep.mp (Classical.choose_spec hex)).2

theorem SemHierarchy.canon_mem {S x : H.Val} (hS : H.IsSetoid S) (hx : H.mem x (H.car S)) :
    H.mem (H.canon S x) (H.car S) :=
  hS.sEq_mem_right (H.canon_sEq hS hx)

theorem SemHierarchy.canon_eq_of_sEq {S x y : H.Val} (hS : H.IsSetoid S) (hxy : H.sEq S x y) :
    H.canon S x = H.canon S y := by
  have hcls : H.eqClass S x = H.eqClass S y := by
    apply H.ext
    intro z
    simp only [SemHierarchy.eqClass, H.mem_sep]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, hS.sEq_trans (hS.sEq_symm hxy) hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, hS.sEq_trans hxy hyz⟩⟩
  unfold SemHierarchy.canon
  rw [hcls]

theorem SemHierarchy.canon_idemp {S x : H.Val} (hS : H.IsSetoid S) (hx : H.mem x (H.car S)) :
    H.canon S (H.canon S x) = H.canon S x :=
  (H.canon_eq_of_sEq hS (H.canon_sEq hS hx)).symm

/-- Equivalence closure of `R0` on carrier `A` (inductive in `Prop`). -/
inductive SemHierarchy.EqvGen (R0 : H.Val → H.Val → Prop) : H.Val → H.Val → Prop where
  | base {x y : H.Val} : R0 x y → SemHierarchy.EqvGen R0 x y
  | refl (x : H.Val) : SemHierarchy.EqvGen R0 x x
  | symm {x y : H.Val} : SemHierarchy.EqvGen R0 x y → SemHierarchy.EqvGen R0 y x
  | trans {x y z : H.Val} :
      SemHierarchy.EqvGen R0 x y → SemHierarchy.EqvGen R0 y z → SemHierarchy.EqvGen R0 x z

/-- Discreteness of a setoid `S`: setoid equivalence coincides with literal equality `=`. -/
@[expose] def SemHierarchy.IsDiscrete (S : H.Val) : Prop :=
  ∀ x y, H.sEq S x y → x = y

theorem SemHierarchy.isDiscrete_sDisc (A : H.Val) : H.IsDiscrete (H.sDisc A) :=
  fun _ _ h => (H.sEq_sDisc.mp h).2

theorem SemHierarchy.isDiscrete_propFalse : H.IsDiscrete H.propFalse :=
  H.isDiscrete_sDisc H.empty

theorem SemHierarchy.isDiscrete_propTrue : H.IsDiscrete H.propTrue :=
  H.isDiscrete_sDisc (H.singleton H.empty)

theorem SemHierarchy.isDiscrete_USetoid (k : Nat) (hk : InBound k) :
    H.IsDiscrete (H.USetoid k hk) :=
  fun _ _ h => (H.sEq_USetoid.mp h).2

theorem SemHierarchy.isDiscrete_sPi {S : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hB : ∀ x, H.mem x (H.car S) → H.IsDiscrete (B x)) :
    H.IsDiscrete (H.sPi S B) := by
  intro g1 g2 h12
  obtain ⟨hg1, hg2, hpt⟩ := (H.sEq_sPi hR).mp h12
  have hr1 := ((H.mem_car_sPi hR).mp hg1).1
  have hr2 := ((H.mem_car_sPi hR).mp hg2).1
  rw [← H.rawLam_rawApp hr1, ← H.rawLam_rawApp hr2]
  exact H.rawLam_congr fun x hx => hB x hx _ _ (hpt x hx)

/-- Equivalence class `{ y ∈ car S | EqvGen (≈_S ∨ r) a y }` for discrete quotient `Quot S r`. -/
@[expose] noncomputable def SemHierarchy.quotClass (S r a : H.Val) : H.Val :=
  H.sep (fun y => H.EqvGen (fun u v => H.sEq S u v ∨
    H.rawApp (H.rawApp r u) v = H.propTrue) a y) (H.car S)

theorem SemHierarchy.mem_quotClass {S r a y : H.Val} :
    H.mem y (H.quotClass S r a) ↔
      H.mem y (H.car S) ∧
      H.EqvGen (fun u v => H.sEq S u v ∨ H.rawApp (H.rawApp r u) v = H.propTrue) a y :=
  H.mem_sep

theorem SemHierarchy.mem_quotClass_self {S r a : H.Val} (ha : H.mem a (H.car S)) :
    H.mem a (H.quotClass S r a) :=
  H.mem_quotClass.mpr ⟨ha, .refl a⟩

theorem SemHierarchy.quotClass_eq_of_eqvGen {S r a b : H.Val}
    (hab : H.EqvGen (fun u v => H.sEq S u v ∨ H.rawApp (H.rawApp r u) v = H.propTrue) a b) :
    H.quotClass S r a = H.quotClass S r b := by
  apply H.ext; intro y
  simp only [H.mem_quotClass]
  exact ⟨fun ⟨hy, hay⟩ => ⟨hy, .trans (.symm hab) hay⟩,
         fun ⟨hy, hby⟩ => ⟨hy, .trans hab hby⟩⟩

/-- Choose an arbitrary element from a nonempty set `q` (returning `H.empty` if empty). -/
@[expose] noncomputable def SemHierarchy.chooseElem (q : H.Val) : H.Val :=
  @dite _ (∃ x, H.mem x q) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => H.empty)

theorem SemHierarchy.chooseElem_mem {q : H.Val} (h : ∃ x, H.mem x q) :
    H.mem (H.chooseElem q) q := by
  unfold SemHierarchy.chooseElem
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem SemHierarchy.chooseElem_quotClass {S r a : H.Val} (ha : H.mem a (H.car S)) :
    H.mem (H.chooseElem (H.quotClass S r a)) (H.car S) ∧
    H.EqvGen (fun u v => H.sEq S u v ∨ H.rawApp (H.rawApp r u) v = H.propTrue)
      a (H.chooseElem (H.quotClass S r a)) :=
  H.mem_quotClass.mp (H.chooseElem_mem ⟨a, H.mem_quotClass_self ha⟩)

/-- Discrete quotient setoid `Quot S r`: equivalence classes `{ [a]_r | a ∈ car S }` with
discrete equality (`sDisc`), so every quotient type satisfies `H.IsDiscrete (H.sQuot S r)`. -/
@[expose] noncomputable def SemHierarchy.sQuot (S r : H.Val) : H.Val :=
  H.sDisc (H.image (H.quotClass S r) (H.car S))

theorem SemHierarchy.mem_car_sQuot {S r q : H.Val} :
    H.mem q (H.car (H.sQuot S r)) ↔ ∃ a, H.mem a (H.car S) ∧ H.quotClass S r a = q := by
  simp only [SemHierarchy.sQuot, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_image]

theorem SemHierarchy.quotClass_mem_car_sQuot {S r a : H.Val} (ha : H.mem a (H.car S)) :
    H.mem (H.quotClass S r a) (H.car (H.sQuot S r)) :=
  H.mem_car_sQuot.mpr ⟨a, ha, rfl⟩

theorem SemHierarchy.isDiscrete_sQuot (S r : H.Val) : H.IsDiscrete (H.sQuot S r) :=
  H.isDiscrete_sDisc _

theorem SemHierarchy.isSetoid_sQuot {S : H.Val} (hS : H.IsSetoid S) (r : H.Val) :
    H.IsSetoid (H.sQuot S r) :=
  H.isSetoid_sDisc
    (H.groth_UTop.2.2.2.2.2.2 _ _ hS.car_mem_UTop fun _ _ =>
      H.groth_UTop.2.2.2.2.2.1 _ _ hS.car_mem_UTop)

theorem SemHierarchy.sQuot_mem_USetoid_max_one {k : Nat} {hk : InBound k}
    {hmax : InBound (Nat.max 1 k)} {S r : H.Val}
    (hS : H.mem S (H.car (H.USetoid k hk))) :
    H.mem (H.sQuot S r) (H.car (H.USetoid (Nat.max 1 k) hmax)) := by
  have hSs := H.isSetoid_of_mem_USetoid hS
  have hpos : 0 < Nat.max 1 k := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  change Nat.max 1 k = m + 1 at hm
  have hmB : InBound (m + 1) := by simpa [hm] using hmax
  have hS' : H.mem S (H.car (H.USetoid (m + 1) hmB)) :=
    H.mem_USetoid_of_le (by rw [← hm]; exact Nat.le_max_right 1 k) (hk2 := hmB) hS
  have hSU : H.mem S (H.U (m + 1) (Nat.succ_pos m) hmB) := (H.mem_USetoid_succ.mp hS').1
  have hG := H.groth_U (m + 1) (Nat.succ_pos m) hmB
  have hcar : H.mem (H.car S) (H.U (m + 1) (Nat.succ_pos m) hmB) := by
    obtain ⟨A, R, hEq, _, _⟩ := hSs
    rw [hEq, H.car_mkSetoid]
    rw [hEq] at hSU
    have h1 := hG.1 _ _ (H.mem_insert.mpr (Or.inl rfl)) hSU
    exact hG.1 A _ (H.mem_singleton.mpr rfl) h1
  have hImg : H.mem (H.image (H.quotClass S r) (H.car S)) (H.U (m + 1) (Nat.succ_pos m) hmB) :=
    hG.2.2.2.2.2.2 _ _ hcar fun _ _ => hG.2.2.2.2.2.1 _ _ hcar
  have hMem : H.mem (H.sQuot S r) (H.car (H.USetoid (m + 1) hmB)) := by
    rw [H.mem_USetoid_succ]
    exact ⟨hG.pair_mem hImg (hG.diag_mem hImg), H.isSetoid_sQuot hSs r⟩
  have hUeq : H.USetoid (Nat.max 1 k) hmax = H.USetoid (m + 1) hmB := by congr 1
  rwa [hUeq]

end DerivedZFC

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
