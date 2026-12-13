/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Semantic Universe Hierarchy (`LeanKernel/Spec/ModelUniv`)

Self-contained ZFC-style Aczel set hierarchy (`PSet.{u}`, `ZFSet.{u}`) and parametric
`SemHierarchy InBound` interface (`0` imports, `0` `sorry`, `<= std3`):
- Universe-polymorphic Aczel sets `PSet.{u}` / `ZFSet.{u}` with extensionality, `empty`,
  `insert`, `pair`, `sUnion`, `sep`, `powerset`, `image`, Carneiro-style `rawLam`/`rawApp`/`rawPi`,
  and W-type closure `wSet`,
- Cumulative universe lifting `lift : ZFSet.{u} → ZFSet.{u + 1}` and Grothendieck universes
  `univSet.{u} : ZFSet.{u + 1}`,
- Unified `SemHierarchy (InBound : Nat → Prop)` interface instantiated:
  - unconditionally in `<= std3` (`0` extra axioms) as `boundedHierarchy6` for `InBound k := k ≤ 6`
    inside `ZFSet.{7}`,
  - parametrically as `UnboundedUnivModel := SemHierarchy (fun _ => True)` for unbounded universes.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

public section

/-! ## 1. Universe-Polymorphic Aczel Sets (`PSet`, `ZFSet`) -/

/-- Aczel's well-founded iterative pre-sets at universe `u`. -/
inductive PSet.{u} : Type (u + 1) where
  | mk (α : Type u) (A : α → PSet) : PSet

/-- Bisimulation equivalence on `PSet.{u}`. -/
@[expose] def PSet.Equiv.{u} : PSet.{u} → PSet.{u} → Prop
  | .mk α A, .mk β B =>
    (∀ a : α, ∃ b : β, PSet.Equiv (A a) (B b)) ∧
    (∀ b : β, ∃ a : α, PSet.Equiv (A a) (B b))

theorem PSet.Equiv.refl.{u} : ∀ x : PSet.{u}, PSet.Equiv x x
  | .mk _ A => ⟨fun a => ⟨a, PSet.Equiv.refl (A a)⟩, fun b => ⟨b, PSet.Equiv.refl (A b)⟩⟩

theorem PSet.Equiv.symm.{u} : ∀ {x y : PSet.{u}}, PSet.Equiv x y → PSet.Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
    ⟨fun b => let ⟨a, h⟩ := h2 b; ⟨a, PSet.Equiv.symm h⟩,
     fun a => let ⟨b, h⟩ := h1 a; ⟨b, PSet.Equiv.symm h⟩⟩

theorem PSet.Equiv.trans.{u} :
    ∀ {x y z : PSet.{u}}, PSet.Equiv x y → PSet.Equiv y z → PSet.Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
    ⟨fun a =>
      let ⟨b, hab⟩ := h1 a
      let ⟨c, hbc⟩ := h3 b
      ⟨c, PSet.Equiv.trans hab hbc⟩,
     fun c =>
      let ⟨b, hbc⟩ := h4 c
      let ⟨a, hab⟩ := h2 b
      ⟨a, PSet.Equiv.trans hab hbc⟩⟩

/-- Setoid of bisimilar `PSet`s. -/
@[expose] def PSet.setoid.{u} : Setoid PSet.{u} where
  r := PSet.Equiv
  iseqv := ⟨PSet.Equiv.refl, PSet.Equiv.symm, PSet.Equiv.trans⟩

/-- Membership in a `PSet`. -/
@[expose] def PSet.Mem.{u} (x : PSet.{u}) : PSet.{u} → Prop
  | .mk _ B => ∃ b, PSet.Equiv x (B b)

theorem PSet.Mem.congr_left.{u} {x1 x2 y : PSet.{u}}
    (hx : PSet.Equiv x1 x2) : PSet.Mem x1 y → PSet.Mem x2 y := by
  cases y with
  | mk _ B =>
    rintro ⟨b, hb⟩
    exact ⟨b, PSet.Equiv.trans (PSet.Equiv.symm hx) hb⟩

theorem PSet.Mem.congr_right.{u} {x y1 y2 : PSet.{u}}
    (hy : PSet.Equiv y1 y2) : PSet.Mem x y1 → PSet.Mem x y2 := by
  cases y1 with
  | mk _ B1 =>
    cases y2 with
    | mk _ B2 =>
      rintro ⟨b1, hb1⟩
      obtain ⟨b2, h12⟩ := hy.1 b1
      exact ⟨b2, PSet.Equiv.trans hb1 h12⟩

theorem PSet.equiv_iff_mem.{u} :
    ∀ {x y : PSet.{u}}, PSet.Equiv x y ↔ ∀ z, PSet.Mem z x ↔ PSet.Mem z y
  | .mk _ A, .mk _ B => by
    constructor
    · intro h z
      exact ⟨PSet.Mem.congr_right h, PSet.Mem.congr_right (PSet.Equiv.symm h)⟩
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have hm : PSet.Mem (A a) (.mk _ A) := ⟨a, PSet.Equiv.refl _⟩
        exact (h (A a)).mp hm
      · have hm : PSet.Mem (B b) (.mk _ B) := ⟨b, PSet.Equiv.refl _⟩
        obtain ⟨a, ha⟩ := (h (B b)).mpr hm
        exact ⟨a, PSet.Equiv.symm ha⟩

/-- Index type of a `PSet`. -/
@[expose] def PSet.Idx.{u} : PSet.{u} → Type u
  | .mk α _ => α

/-- Child function of a `PSet`. -/
@[expose] def PSet.Func.{u} : (x : PSet.{u}) → x.Idx → PSet.{u}
  | .mk _ A => A

/-- Aczel ZF sets at universe `u`, living in `Type (u + 1)`. -/
@[expose] def ZFSet.{u} : Type (u + 1) :=
  Quotient PSet.setoid.{u}

/-- Quotient map from `PSet` to `ZFSet`. -/
@[expose] def ZFSet.mk.{u} (x : PSet.{u}) : ZFSet.{u} :=
  Quotient.mk PSet.setoid.{u} x

private theorem ZFSet.mk_sound.{u} {x y : PSet.{u}} (h : PSet.Equiv x y) :
    ZFSet.mk x = ZFSet.mk y :=
  Quotient.sound h

private theorem ZFSet.mk_exact.{u} {x y : PSet.{u}} (h : ZFSet.mk x = ZFSet.mk y) :
    PSet.Equiv x y :=
  Quotient.exact h

/-- Membership relation on `ZFSet.{u}`. -/
@[expose] def ZFSet.mem.{u} : ZFSet.{u} → ZFSet.{u} → Prop :=
  Quotient.lift₂ PSet.Mem fun _ _ _ _ hx hy =>
    propext ⟨fun h => PSet.Mem.congr_right hy (PSet.Mem.congr_left hx h),
      fun h => PSet.Mem.congr_right (PSet.Equiv.symm hy)
        (PSet.Mem.congr_left (PSet.Equiv.symm hx) h)⟩

theorem ZFSet.ind.{u} {P : ZFSet.{u} → Prop} (h : ∀ x : PSet.{u}, P (ZFSet.mk x))
    (z : ZFSet.{u}) : P z :=
  Quotient.ind h z

theorem ZFSet.ext.{u} {x y : ZFSet.{u}} (h : ∀ z, ZFSet.mem z x ↔ ZFSet.mem z y) : x = y := by
  induction x using ZFSet.ind with
  | _ px =>
    induction y using ZFSet.ind with
    | _ py =>
      apply ZFSet.mk_sound
      rw [PSet.equiv_iff_mem]
      intro pz
      exact h (ZFSet.mk pz)

theorem ZFSet.mem_mk.{u} {x y : PSet.{u}} :
    ZFSet.mem (ZFSet.mk x) (ZFSet.mk y) ↔ PSet.Mem x y :=
  Iff.rfl

/-- Canonical representative of a `ZFSet` via `Classical.choice`. -/
@[expose] noncomputable def ZFSet.rep.{u} (x : ZFSet.{u}) : PSet.{u} :=
  Classical.choose (Quotient.exists_rep x)

theorem ZFSet.mk_rep.{u} (x : ZFSet.{u}) : ZFSet.mk (ZFSet.rep x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-! ## 2. Standard ZFC Operations on `ZFSet.{u}` -/

/-- Empty set `∅`. -/
@[expose] def ZFSet.empty.{u} : ZFSet.{u} :=
  ZFSet.mk (.mk PEmpty fun e => nomatch e)

theorem ZFSet.not_mem_empty.{u} (x : ZFSet.{u}) : ¬ ZFSet.mem x ZFSet.empty := by
  induction x using ZFSet.ind with
  | _ px => rintro ⟨e, _⟩; exact nomatch e

/-- Insert element `a` into set `s`. -/
@[expose] def ZFSet.insert.{u} : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} :=
  Quotient.lift₂
    (fun a s => match s with
      | .mk β B => ZFSet.mk (.mk (Option β) fun o => match o with | none => a | some b => B b))
    (fun a1 s1 a2 s2 ha hs => by
      cases s1 with | mk β1 B1 =>
      cases s2 with | mk β2 B2 =>
      apply Quotient.sound
      refine ⟨fun o => ?_, fun o => ?_⟩
      · cases o with
        | none => exact ⟨none, ha⟩
        | some b1 => let ⟨b2, hb⟩ := hs.1 b1; exact ⟨some b2, hb⟩
      · cases o with
        | none => exact ⟨none, ha⟩
        | some b2 => let ⟨b1, hb⟩ := hs.2 b2; exact ⟨some b1, hb⟩)

theorem ZFSet.mem_insert.{u} {z a s : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.insert a s) ↔ z = a ∨ ZFSet.mem z s := by
  induction z using ZFSet.ind with | _ pz =>
  induction a using ZFSet.ind with | _ pa =>
  induction s using ZFSet.ind with | _ ps =>
  cases ps with | mk β B =>
  change (∃ o : Option β, PSet.Equiv pz (match o with | none => pa | some b => B b)) ↔ _
  constructor
  · rintro ⟨o, ho⟩
    cases o with
    | none => exact Or.inl (Quotient.sound ho)
    | some b => exact Or.inr ⟨b, ho⟩
  · rintro (heq | ⟨b, hb⟩)
    · exact ⟨none, Quotient.exact heq⟩
    · exact ⟨some b, hb⟩

/-- Singleton set `{a}`. -/
@[expose] def ZFSet.singleton.{u} (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.insert a ZFSet.empty

theorem ZFSet.mem_singleton.{u} {z a : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.singleton a) ↔ z = a := by
  simp [ZFSet.singleton, ZFSet.mem_insert, ZFSet.not_mem_empty]

/-- Kuratowski ordered pair `⟨a, b⟩ = {{a}, {a, b}}`. -/
@[expose] def ZFSet.pair.{u} (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.insert (ZFSet.singleton a) (ZFSet.singleton (ZFSet.insert a (ZFSet.singleton b)))

theorem ZFSet.pair_ne_empty.{u} (a b : ZFSet.{u}) : ZFSet.pair a b ≠ ZFSet.empty := by
  intro h
  have hm : ZFSet.mem (ZFSet.singleton a) (ZFSet.pair a b) :=
    ZFSet.mem_insert.mpr (Or.inl rfl)
  rw [h] at hm
  exact ZFSet.not_mem_empty _ hm

theorem ZFSet.singleton_inj.{u} {a b : ZFSet.{u}}
    (h : ZFSet.singleton a = ZFSet.singleton b) : a = b := by
  have hm : ZFSet.mem a (ZFSet.singleton b) := by
    rw [← h]; exact ZFSet.mem_singleton.mpr rfl
  exact ZFSet.mem_singleton.mp hm

theorem ZFSet.pair_inj.{u} {a1 b1 a2 b2 : ZFSet.{u}}
    (h : ZFSet.pair a1 b1 = ZFSet.pair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have h1 : ZFSet.mem (ZFSet.singleton a1) (ZFSet.pair a2 b2) := by
    rw [← h]; exact ZFSet.mem_insert.mpr (Or.inl rfl)
  have h2 : ZFSet.mem (ZFSet.insert a1 (ZFSet.singleton b1)) (ZFSet.pair a2 b2) := by
    rw [← h]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  simp only [ZFSet.pair, ZFSet.mem_insert, ZFSet.mem_singleton] at h1 h2
  have ha : a1 = a2 := by
    rcases h1 with hs | hs
    · exact ZFSet.singleton_inj hs
    · have hm : ZFSet.mem a2 (ZFSet.singleton a1) := by
        rw [hs]; exact ZFSet.mem_insert.mpr (Or.inl rfl)
      exact (ZFSet.mem_singleton.mp hm).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases h2 with hs | hs
  · have hm : ZFSet.mem b1 (ZFSet.singleton a1) := by
      rw [← hs]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
    have hb1 : b1 = a1 := ZFSet.mem_singleton.mp hm
    have h3 : ZFSet.mem (ZFSet.insert a1 (ZFSet.singleton b2)) (ZFSet.pair a1 b1) := by
      rw [h]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
    rw [hb1] at h3 ⊢
    simp only [ZFSet.pair, ZFSet.mem_insert, ZFSet.mem_singleton] at h3
    have hb2m : ZFSet.mem b2 (ZFSet.insert a1 (ZFSet.singleton b2)) :=
      ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
    rcases h3 with he | he
    · rw [he, ZFSet.mem_singleton] at hb2m; exact hb2m.symm
    · rw [he, ZFSet.mem_insert, ZFSet.mem_singleton] at hb2m
      rcases hb2m with rfl | rfl <;> rfl
  · have hb1m : ZFSet.mem b1 (ZFSet.insert a1 (ZFSet.singleton b2)) := by
      rw [← hs]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
    rw [ZFSet.mem_insert, ZFSet.mem_singleton] at hb1m
    rcases hb1m with heq1 | heq2
    · have hb2m : ZFSet.mem b2 (ZFSet.insert a1 (ZFSet.singleton b1)) := by
        rw [hs]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
      rw [heq1, ZFSet.mem_insert, ZFSet.mem_singleton] at hb2m
      rcases hb2m with h2a | h2b
      · exact heq1.trans h2a.symm
      · exact heq1.trans h2b.symm
    · exact heq2

private theorem PSet.equiv_idx.{u} : ∀ {x y : PSet.{u}}, PSet.Equiv x y →
    (∀ i : x.Idx, ∃ j : y.Idx, PSet.Equiv (x.Func i) (y.Func j)) ∧
    (∀ j : y.Idx, ∃ i : x.Idx, PSet.Equiv (x.Func i) (y.Func j))
  | .mk _ _, .mk _ _, h => h

private theorem PSet.mem_iff_idx.{u} (z : PSet.{u}) :
    ∀ (y : PSet.{u}), PSet.Mem z y ↔ ∃ i : y.Idx, PSet.Equiv z (y.Func i)
  | .mk _ _ => Iff.rfl

/-- Union `⋃ s` of a family of sets. -/
@[expose] def ZFSet.sUnion.{u} : ZFSet.{u} → ZFSet.{u} :=
  Quotient.lift
    (fun s => match s with
      | .mk α A => ZFSet.mk (.mk (Σ a : α, (A a).Idx) fun p => (A p.1).Func p.2))
    (fun s1 s2 hs => by
      cases s1 with | mk α1 A1 =>
      cases s2 with | mk α2 A2 =>
      apply ZFSet.mk_sound
      refine ⟨fun ⟨a1, b1⟩ => ?_, fun ⟨a2, b2⟩ => ?_⟩
      · obtain ⟨a2, ha⟩ := hs.1 a1
        obtain ⟨b2, hb⟩ := (PSet.equiv_idx ha).1 b1
        exact ⟨⟨a2, b2⟩, hb⟩
      · obtain ⟨a1, ha⟩ := hs.2 a2
        obtain ⟨b1, hb⟩ := (PSet.equiv_idx ha).2 b2
        exact ⟨⟨a1, b1⟩, hb⟩)

theorem ZFSet.mem_sUnion.{u} {z s : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.sUnion s) ↔ ∃ y, ZFSet.mem y s ∧ ZFSet.mem z y := by
  induction z using ZFSet.ind with | _ pz =>
  induction s using ZFSet.ind with | _ ps =>
  cases ps with | mk α A =>
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨ZFSet.mk (A a), ⟨a, PSet.Equiv.refl _⟩, ?_⟩
    exact (PSet.mem_iff_idx pz (A a)).mpr ⟨b, h⟩
  · rintro ⟨y, hy, hzy⟩
    induction y using ZFSet.ind with | _ py =>
    obtain ⟨a, ha⟩ := hy
    have hza : PSet.Mem pz (A a) := PSet.Mem.congr_right ha hzy
    obtain ⟨b, hb⟩ := (PSet.mem_iff_idx pz (A a)).mp hza
    exact ⟨⟨a, b⟩, hb⟩

/-- Separation `{ x ∈ s | p x }`. -/
@[expose] def ZFSet.sep.{u} (p : ZFSet.{u} → Prop) : ZFSet.{u} → ZFSet.{u} :=
  Quotient.lift
    (fun s => match s with
      | .mk α A => ZFSet.mk (.mk { a : α // p (ZFSet.mk (A a)) } fun x => A x.1))
    (fun s1 s2 hs => by
      cases s1 with | mk α1 A1 =>
      cases s2 with | mk α2 A2 =>
      apply Quotient.sound
      refine ⟨fun ⟨a1, hp1⟩ => ?_, fun ⟨a2, hp2⟩ => ?_⟩
      · obtain ⟨a2, ha⟩ := hs.1 a1
        have heq : ZFSet.mk (A1 a1) = ZFSet.mk (A2 a2) := Quotient.sound ha
        exact ⟨⟨a2, heq ▸ hp1⟩, ha⟩
      · obtain ⟨a1, ha⟩ := hs.2 a2
        have heq : ZFSet.mk (A1 a1) = ZFSet.mk (A2 a2) := Quotient.sound ha
        exact ⟨⟨a1, heq.symm ▸ hp2⟩, ha⟩)

theorem ZFSet.mem_sep.{u} {p : ZFSet.{u} → Prop} {z s : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.sep p s) ↔ ZFSet.mem z s ∧ p z := by
  induction z using ZFSet.ind with | _ pz =>
  induction s using ZFSet.ind with | _ ps =>
  cases ps with | mk α A =>
  constructor
  · rintro ⟨⟨a, hp⟩, ha⟩
    have heq : ZFSet.mk pz = ZFSet.mk (A a) := Quotient.sound ha
    exact ⟨⟨a, ha⟩, heq.symm ▸ hp⟩
  · rintro ⟨⟨a, ha⟩, hp⟩
    have heq : ZFSet.mk pz = ZFSet.mk (A a) := Quotient.sound ha
    exact ⟨⟨a, heq ▸ hp⟩, ha⟩

/-- Powerset `𝒫(s)`. -/
@[expose] def ZFSet.powerset.{u} : ZFSet.{u} → ZFSet.{u} :=
  Quotient.lift
    (fun s => match s with
      | .mk α A => ZFSet.mk (.mk (α → Prop) fun q => .mk { a : α // q a } fun x => A x.1))
    (fun s1 s2 hs => by
      cases s1 with | mk α1 A1 =>
      cases s2 with | mk α2 A2 =>
      apply Quotient.sound
      refine ⟨fun q1 => ?_, fun q2 => ?_⟩
      · refine ⟨fun a2 => ∃ a1, q1 a1 ∧ PSet.Equiv (A1 a1) (A2 a2), ?_, ?_⟩
        · rintro ⟨a1, hq1⟩
          obtain ⟨a2, ha⟩ := hs.1 a1
          exact ⟨⟨a2, a1, hq1, ha⟩, ha⟩
        · rintro ⟨a2, a1, hq1, ha⟩
          exact ⟨⟨a1, hq1⟩, ha⟩
      · refine ⟨fun a1 => ∃ a2, q2 a2 ∧ PSet.Equiv (A1 a1) (A2 a2), ?_, ?_⟩
        · rintro ⟨a1, a2, hq2, ha⟩
          exact ⟨⟨a2, hq2⟩, ha⟩
        · rintro ⟨a2, hq2⟩
          obtain ⟨a1, ha⟩ := hs.2 a2
          exact ⟨⟨a1, a2, hq2, ha⟩, ha⟩)

theorem ZFSet.mem_powerset.{u} {z s : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.powerset s) ↔ ∀ x, ZFSet.mem x z → ZFSet.mem x s := by
  induction z using ZFSet.ind with | _ pz =>
  induction s using ZFSet.ind with | _ ps =>
  cases ps with | mk α A =>
  constructor
  · rintro ⟨q, hq⟩ x hx
    have hx' : PSet.Mem (ZFSet.rep x) (.mk { a : α // q a } fun t => A t.1) := by
      have h1 : ZFSet.mem (ZFSet.mk (ZFSet.rep x)) (ZFSet.mk pz) := by
        rw [ZFSet.mk_rep]; exact hx
      exact PSet.Mem.congr_right hq h1
    obtain ⟨⟨a, _⟩, ha⟩ := hx'
    have h2 : ZFSet.mem (ZFSet.mk (ZFSet.rep x)) (ZFSet.mk (.mk α A)) := ⟨a, ha⟩
    rwa [ZFSet.mk_rep] at h2
  · intro hsub
    refine ⟨fun a => ZFSet.mem (ZFSet.mk (A a)) (ZFSet.mk pz), ?_⟩
    rw [PSet.equiv_iff_mem]
    intro w
    constructor
    · intro hw
      have hws : PSet.Mem w (.mk α A) := hsub (ZFSet.mk w) hw
      obtain ⟨a, ha⟩ := hws
      have hma : ZFSet.mem (ZFSet.mk (A a)) (ZFSet.mk pz) :=
        PSet.Mem.congr_left ha hw
      exact ⟨⟨a, hma⟩, ha⟩
    · rintro ⟨⟨a, hma⟩, ha⟩
      exact PSet.Mem.congr_left (PSet.Equiv.symm ha) hma

/-- Replacement / image `{ f x | x ∈ s }`. -/
@[expose] noncomputable def ZFSet.image.{u} (f : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} → ZFSet.{u} :=
  Quotient.lift
    (fun s => match s with
      | .mk α A => ZFSet.mk (.mk α fun a => ZFSet.rep (f (ZFSet.mk (A a)))))
    (fun s1 s2 hs => by
      cases s1 with | mk α1 A1 =>
      cases s2 with | mk α2 A2 =>
      apply ZFSet.mk_sound
      refine ⟨fun a1 => ?_, fun a2 => ?_⟩
      · obtain ⟨a2, ha⟩ := hs.1 a1
        have heq : ZFSet.mk (A1 a1) = ZFSet.mk (A2 a2) := ZFSet.mk_sound ha
        refine ⟨a2, ZFSet.mk_exact ?_⟩
        rw [ZFSet.mk_rep, ZFSet.mk_rep, heq]
      · obtain ⟨a1, ha⟩ := hs.2 a2
        have heq : ZFSet.mk (A1 a1) = ZFSet.mk (A2 a2) := ZFSet.mk_sound ha
        refine ⟨a1, ZFSet.mk_exact ?_⟩
        rw [ZFSet.mk_rep, ZFSet.mk_rep, heq])

theorem ZFSet.mem_image.{u} {f : ZFSet.{u} → ZFSet.{u}} {z s : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.image f s) ↔ ∃ x, ZFSet.mem x s ∧ f x = z := by
  induction z using ZFSet.ind with | _ pz =>
  induction s using ZFSet.ind with | _ ps =>
  cases ps with | mk α A =>
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨ZFSet.mk (A a), ⟨a, PSet.Equiv.refl _⟩, ?_⟩
    have h1 : ZFSet.mk pz = ZFSet.mk (ZFSet.rep (f (ZFSet.mk (A a)))) := ZFSet.mk_sound ha
    rw [ZFSet.mk_rep] at h1
    exact h1.symm
  · rintro ⟨x, hx, hfx⟩
    induction x using ZFSet.ind with | _ px =>
    obtain ⟨a, ha⟩ := hx
    have heq : ZFSet.mk px = ZFSet.mk (A a) := ZFSet.mk_sound ha
    refine ⟨a, ZFSet.mk_exact ?_⟩
    rw [ZFSet.mk_rep, ← heq, hfx]

/-- Carneiro-style raw function application `app g x = { z | ⟨x, z⟩ ∈ g }`. -/
@[expose] def ZFSet.rawApp.{u} (g x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ZFSet.mem (ZFSet.pair x z) g) (ZFSet.sUnion (ZFSet.sUnion g))

theorem ZFSet.mem_rawApp.{u} {z g x : ZFSet.{u}} :
    ZFSet.mem z (ZFSet.rawApp g x) ↔ ZFSet.mem (ZFSet.pair x z) g := by
  rw [ZFSet.rawApp, ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [ZFSet.mem_sUnion]
  refine ⟨ZFSet.insert x (ZFSet.singleton z), ?_,
    ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair x z, h, ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩

/-- Carneiro-style raw lambda `lam A f = { ⟨x, z⟩ | x ∈ A ∧ z ∈ f x }`. -/
@[expose] noncomputable def ZFSet.rawLam.{u} (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.image (fun x => ZFSet.image (fun z => ZFSet.pair x z) (f x)) A)

theorem ZFSet.mem_rawLam.{u} {p A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}} :
    ZFSet.mem p (ZFSet.rawLam A f) ↔
      ∃ x, ZFSet.mem x A ∧ ∃ z, ZFSet.mem z (f x) ∧ p = ZFSet.pair x z := by
  rw [ZFSet.rawLam, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hpy⟩
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
    obtain ⟨z, hz, hp⟩ := ZFSet.mem_image.mp hpy
    exact ⟨x, hx, z, hz, hp.symm⟩
  · rintro ⟨x, hx, z, hz, rfl⟩
    exact ⟨ZFSet.image (fun z => ZFSet.pair x z) (f x),
      ZFSet.mem_image.mpr ⟨x, hx, rfl⟩,
      ZFSet.mem_image.mpr ⟨z, hz, rfl⟩⟩

theorem ZFSet.rawApp_rawLam.{u} {A a : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}}
    (ha : ZFSet.mem a A) : ZFSet.rawApp (ZFSet.rawLam A f) a = f a := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_rawApp, ZFSet.mem_rawLam]
  constructor
  · rintro ⟨x, _, z', hz', hpair⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj hpair
    exact hz'
  · intro hz
    exact ⟨a, ha, z, hz, rfl⟩

/-- Carneiro-style raw dependent product `Pi A B`. -/
@[expose] noncomputable def ZFSet.rawPi.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} :=
  ZFSet.sep (fun g => ∀ x, ZFSet.mem x A → ZFSet.mem (ZFSet.rawApp g x) (B x))
    (ZFSet.powerset (ZFSet.rawLam A (fun x => ZFSet.sUnion (B x))))

theorem ZFSet.mem_rawPi.{u} {g A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    ZFSet.mem g (ZFSet.rawPi A B) ↔
      (∀ p, ZFSet.mem p g → ∃ x, ZFSet.mem x A ∧ ∃ z, ZFSet.mem z (ZFSet.sUnion (B x)) ∧
        p = ZFSet.pair x z) ∧
      (∀ x, ZFSet.mem x A → ZFSet.mem (ZFSet.rawApp g x) (B x)) := by
  simp only [ZFSet.rawPi, ZFSet.mem_sep, ZFSet.mem_powerset, ZFSet.mem_rawLam]

theorem ZFSet.rawLam_mem_rawPi.{u} {A : ZFSet.{u}} {f B : ZFSet.{u} → ZFSet.{u}}
    (hf : ∀ x, ZFSet.mem x A → ZFSet.mem (f x) (B x)) :
    ZFSet.mem (ZFSet.rawLam A f) (ZFSet.rawPi A B) := by
  rw [ZFSet.mem_rawPi]
  refine ⟨fun p hp => ?_, fun x hx => by rw [ZFSet.rawApp_rawLam hx]; exact hf x hx⟩
  rw [ZFSet.mem_rawLam] at hp
  obtain ⟨x, hx, z, hz, rfl⟩ := hp
  exact ⟨x, hx, z, ZFSet.mem_sUnion.mpr ⟨f x, hf x hx, hz⟩, rfl⟩

theorem ZFSet.rawLam_rawApp.{u} {g A : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (hg : ZFSet.mem g (ZFSet.rawPi A B)) :
    ZFSet.rawLam A (fun x => ZFSet.rawApp g x) = g := by
  apply ZFSet.ext
  intro p
  rw [ZFSet.mem_rawLam]
  constructor
  · rintro ⟨x, _, z, hz, rfl⟩
    exact ZFSet.mem_rawApp.mp hz
  · intro hp
    obtain ⟨x, hx, z, _, rfl⟩ := (ZFSet.mem_rawPi.mp hg).1 p hp
    exact ⟨x, hx, z, ZFSet.mem_rawApp.mpr hp, rfl⟩

/-! ## 3. Small Element Domain & W-Type Closure Inside `ZFSet.{u}` -/

/-- Canonical `Type u` index type enumerating elements of `S : ZFSet.{u}`. -/
@[expose] noncomputable def ZFSet.Idx.{u} (S : ZFSet.{u}) : Type u :=
  (ZFSet.rep S).Idx

/-- Map from `Idx S` to `ZFSet.{u}`. -/
@[expose] noncomputable def ZFSet.idxVal.{u} (S : ZFSet.{u}) : ZFSet.Idx S → ZFSet.{u} :=
  fun i => ZFSet.mk ((ZFSet.rep S).Func i)

theorem ZFSet.mem_iff_idxVal.{u} {x S : ZFSet.{u}} :
    ZFSet.mem x S ↔ ∃ i : ZFSet.Idx S, ZFSet.idxVal S i = x := by
  have hmem : ZFSet.mem x S ↔ PSet.Mem (ZFSet.rep x) (ZFSet.rep S) := by
    rw [← ZFSet.mem_mk, ZFSet.mk_rep, ZFSet.mk_rep]
  rw [hmem, PSet.mem_iff_idx]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change ZFSet.mk ((ZFSet.rep S).Func i) = x
    rw [← ZFSet.mk_rep x]
    exact (ZFSet.mk_sound hi).symm
  · rintro ⟨i, hi⟩
    refine ⟨i, ZFSet.mk_exact ?_⟩
    rw [ZFSet.mk_rep]
    exact hi.symm

/-- Quotient of `Idx S` by extensional equality, giving a `Type u` copy of `{x // x ∈ S}`. -/
@[expose] noncomputable def ZFSet.domSetoid.{u} (S : ZFSet.{u}) : Setoid (ZFSet.Idx S) where
  r i j := ZFSet.idxVal S i = ZFSet.idxVal S j
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- `Type u` carrier bijective with `{x : ZFSet.{u} // ZFSet.mem x S}`. -/
@[expose] noncomputable def ZFSet.Dom.{u} (S : ZFSet.{u}) : Type u :=
  Quotient (ZFSet.domSetoid S)

@[expose] noncomputable def ZFSet.Dom.val.{u} {S : ZFSet.{u}} : ZFSet.Dom S → ZFSet.{u} :=
  Quotient.lift (ZFSet.idxVal S) (fun _ _ h => h)

theorem ZFSet.Dom.val_mem.{u} {S : ZFSet.{u}} (d : ZFSet.Dom S) : ZFSet.mem d.val S := by
  induction d using Quotient.ind with
  | _ i => exact ZFSet.mem_iff_idxVal.mpr ⟨i, rfl⟩

theorem ZFSet.Dom.val_inj.{u} {S : ZFSet.{u}} {d1 d2 : ZFSet.Dom S}
    (h : d1.val = d2.val) : d1 = d2 := by
  induction d1 using Quotient.ind with | _ i1 =>
  induction d2 using Quotient.ind with | _ i2 =>
  exact Quotient.sound h

/-- Inverse map from `x ∈ S` to `Dom S`. -/
@[expose] noncomputable def ZFSet.Dom.ofMem.{u} {S x : ZFSet.{u}} (hx : ZFSet.mem x S) :
    ZFSet.Dom S :=
  Quotient.mk (ZFSet.domSetoid S) (Classical.choose (ZFSet.mem_iff_idxVal.mp hx))

theorem ZFSet.Dom.val_ofMem.{u} {S x : ZFSet.{u}} (hx : ZFSet.mem x S) :
    (ZFSet.Dom.ofMem hx).val = x :=
  Classical.choose_spec (ZFSet.mem_iff_idxVal.mp hx)

/-- Well-founded W-tree living in `Type u` for `S : ZFSet.{u}` and `B : ZFSet.{u} → ZFSet.{u}`. -/
inductive ZFSet.WTree.{u} (S : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) : Type u where
  | mk (s : ZFSet.Dom S) (f : ZFSet.Dom (B s.val) → WTree S B) : WTree S B

/-- Canonical encoding of a `WTree` as an element of `ZFSet.{u}`. -/
@[expose] noncomputable def ZFSet.encodeW.{u} {S : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    ZFSet.WTree S B → ZFSet.{u}
  | .mk s f =>
    ZFSet.pair s.val (ZFSet.rawLam (B s.val) fun b =>
      @dite _ (ZFSet.mem b (B s.val)) (Classical.propDecidable _)
        (fun h => ZFSet.encodeW (f (ZFSet.Dom.ofMem h))) (fun _ => ZFSet.empty))

/-- The W-type set `W S B` as an element of `ZFSet.{u}`. -/
@[expose] noncomputable def ZFSet.wSet.{u} (S : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} :=
  ZFSet.mk (.mk (ZFSet.WTree S B) fun t => ZFSet.rep (ZFSet.encodeW t))

theorem ZFSet.mem_wSet_iff.{u} {S : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {w : ZFSet.{u}} :
    ZFSet.mem w (ZFSet.wSet S B) ↔ ∃ t : ZFSet.WTree S B, ZFSet.encodeW t = w := by
  induction w using ZFSet.ind with | _ pw =>
  change (∃ t : ZFSet.WTree S B, PSet.Equiv pw (ZFSet.rep (ZFSet.encodeW t))) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    have h1 : ZFSet.mk pw = ZFSet.mk (ZFSet.rep (ZFSet.encodeW t)) := ZFSet.mk_sound ht
    rw [ZFSet.mk_rep] at h1
    exact ⟨t, h1.symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ZFSet.mk_exact ?_⟩
    rw [ZFSet.mk_rep, ht]

private theorem ZFSet.wSet_intro_dom.{u} {S : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (ds : ZFSet.Dom S) {f : ZFSet.{u}}
    (hf : ZFSet.mem f (ZFSet.rawPi (B ds.val) fun _ => ZFSet.wSet S B)) :
    ZFSet.mem (ZFSet.pair ds.val f) (ZFSet.wSet S B) := by
  rw [ZFSet.mem_wSet_iff]
  let child : ZFSet.Dom (B ds.val) → ZFSet.WTree S B := fun b =>
    Classical.choose (ZFSet.mem_wSet_iff.mp ((ZFSet.mem_rawPi.mp hf).2 b.val b.val_mem))
  refine ⟨.mk ds child, ?_⟩
  simp only [ZFSet.encodeW]
  congr 1
  have hlam : ZFSet.rawLam (B ds.val) (fun b =>
      @dite _ (ZFSet.mem b (B ds.val)) (Classical.propDecidable _)
        (fun h => ZFSet.encodeW (child (ZFSet.Dom.ofMem h))) (fun _ => ZFSet.empty)) =
      ZFSet.rawLam (B ds.val) (fun b => ZFSet.rawApp f b) := by
    apply ZFSet.ext
    intro p
    simp only [ZFSet.mem_rawLam]
    constructor
    · rintro ⟨b, hb, z, hz, rfl⟩
      rw [dite_eq_left hb] at hz
      have hspec : ZFSet.encodeW (child (ZFSet.Dom.ofMem hb)) = ZFSet.rawApp f b := by
        have hch := Classical.choose_spec
          (ZFSet.mem_wSet_iff.mp ((ZFSet.mem_rawPi.mp hf).2
            (ZFSet.Dom.ofMem hb).val (ZFSet.Dom.ofMem hb).val_mem))
        simpa [child, ZFSet.Dom.val_ofMem hb] using hch
      rw [hspec] at hz
      exact ⟨b, hb, z, hz, rfl⟩
    · rintro ⟨b, hb, z, hz, rfl⟩
      have hspec : ZFSet.encodeW (child (ZFSet.Dom.ofMem hb)) = ZFSet.rawApp f b := by
        have hch := Classical.choose_spec
          (ZFSet.mem_wSet_iff.mp ((ZFSet.mem_rawPi.mp hf).2
            (ZFSet.Dom.ofMem hb).val (ZFSet.Dom.ofMem hb).val_mem))
        simpa [child, ZFSet.Dom.val_ofMem hb] using hch
      refine ⟨b, hb, z, ?_, rfl⟩
      rw [dite_eq_left hb, hspec]
      exact hz
  rw [hlam, ZFSet.rawLam_rawApp hf]

theorem ZFSet.wSet_intro.{u} {S : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} {s f : ZFSet.{u}}
    (hs : ZFSet.mem s S)
    (hf : ZFSet.mem f (ZFSet.rawPi (B s) fun _ => ZFSet.wSet S B)) :
    ZFSet.mem (ZFSet.pair s f) (ZFSet.wSet S B) := by
  have hds : (ZFSet.Dom.ofMem hs).val = s := ZFSet.Dom.val_ofMem hs
  rw [← hds] at hf ⊢
  exact ZFSet.wSet_intro_dom (ZFSet.Dom.ofMem hs) hf

theorem ZFSet.wSet_ind.{u} {S : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}}
    (P : ZFSet.{u} → Prop)
    (hstep : ∀ s f, ZFSet.mem s S →
      ZFSet.mem f (ZFSet.rawPi (B s) fun _ => ZFSet.wSet S B) →
      (∀ b, ZFSet.mem b (B s) → P (ZFSet.rawApp f b)) → P (ZFSet.pair s f)) :
    ∀ w, ZFSet.mem w (ZFSet.wSet S B) → P w := by
  intro w hw
  obtain ⟨t, rfl⟩ := ZFSet.mem_wSet_iff.mp hw
  induction t with
  | mk s f ih =>
    let g := ZFSet.rawLam (B s.val) fun b =>
      @dite _ (ZFSet.mem b (B s.val)) (Classical.propDecidable _)
        (fun h => ZFSet.encodeW (f (ZFSet.Dom.ofMem h))) (fun _ => ZFSet.empty)
    have hg : ZFSet.mem g (ZFSet.rawPi (B s.val) fun _ => ZFSet.wSet S B) := by
      apply ZFSet.rawLam_mem_rawPi
      intro b hb
      rw [dite_eq_left hb]
      exact ZFSet.mem_wSet_iff.mpr ⟨f (ZFSet.Dom.ofMem hb), rfl⟩
    apply hstep s.val g s.val_mem hg
    intro b hb
    rw [ZFSet.rawApp_rawLam hb, dite_eq_left hb]
    exact ih (ZFSet.Dom.ofMem hb) (ZFSet.mem_wSet_iff.mpr ⟨_, rfl⟩)

/-! ## 4. Universe Lifting `lift : ZFSet.{u} → ZFSet.{u + 1}` & Grothendieck Universes -/

/-- Lift a `PSet.{u}` into `PSet.{u + 1}` via `ULift`. -/
@[expose] def PSet.lift.{u} : PSet.{u} → PSet.{u + 1}
  | .mk α A => .mk (ULift.{u + 1, u} α) fun x => PSet.lift (A x.down)

theorem PSet.lift_equiv_iff.{u} :
    ∀ {x y : PSet.{u}}, PSet.Equiv (PSet.lift x) (PSet.lift y) ↔ PSet.Equiv x y
  | .mk α A, .mk β B => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a => ?_, fun b => ?_⟩
      · obtain ⟨⟨b⟩, hb⟩ := h1 ⟨a⟩
        exact ⟨b, (PSet.lift_equiv_iff).mp hb⟩
      · obtain ⟨⟨a⟩, ha⟩ := h2 ⟨b⟩
        exact ⟨a, (PSet.lift_equiv_iff).mp ha⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun ⟨a⟩ => ?_, fun ⟨b⟩ => ?_⟩
      · obtain ⟨b, hb⟩ := h1 a
        exact ⟨⟨b⟩, (PSet.lift_equiv_iff).mpr hb⟩
      · obtain ⟨a, ha⟩ := h2 b
        exact ⟨⟨a⟩, (PSet.lift_equiv_iff).mpr ha⟩

/-- Universe-lifting embedding `ZFSet.{u} → ZFSet.{u + 1}`. -/
@[expose] def ZFSet.lift.{u} : ZFSet.{u} → ZFSet.{u + 1} :=
  Quotient.lift (fun x => ZFSet.mk (PSet.lift x))
    (fun _ _ h => Quotient.sound (PSet.lift_equiv_iff.mpr h))

theorem ZFSet.lift_inj.{u} {x y : ZFSet.{u}} (h : ZFSet.lift x = ZFSet.lift y) : x = y := by
  induction x using ZFSet.ind with | _ px =>
  induction y using ZFSet.ind with | _ py =>
  exact Quotient.sound (PSet.lift_equiv_iff.mp (Quotient.exact h))

theorem ZFSet.mem_lift_iff.{u} {x y : ZFSet.{u}} :
    ZFSet.mem (ZFSet.lift x) (ZFSet.lift y) ↔ ZFSet.mem x y := by
  induction x using ZFSet.ind with | _ px =>
  induction y using ZFSet.ind with | _ py =>
  cases py with | mk β B =>
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    exact ⟨b, PSet.lift_equiv_iff.mp hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨b⟩, PSet.lift_equiv_iff.mpr hb⟩

theorem ZFSet.mem_lift_exists.{u} {z : ZFSet.{u + 1}} {y : ZFSet.{u}}
    (h : ZFSet.mem z (ZFSet.lift y)) : ∃ x : ZFSet.{u}, ZFSet.mem x y ∧ ZFSet.lift x = z := by
  induction z using ZFSet.ind with | _ pz =>
  induction y using ZFSet.ind with | _ py =>
  cases py with | mk β B =>
  obtain ⟨⟨b⟩, hb⟩ := h
  exact ⟨ZFSet.mk (B b), ⟨b, PSet.Equiv.refl _⟩, (Quotient.sound hb).symm⟩

theorem ZFSet.lift_empty.{u} : ZFSet.lift ZFSet.empty.{u} = ZFSet.empty.{u + 1} := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := ZFSet.mem_lift_exists h
    exact False.elim (ZFSet.not_mem_empty x hx)
  · intro h
    exact False.elim (ZFSet.not_mem_empty z h)

theorem ZFSet.lift_insert.{u} (a s : ZFSet.{u}) :
    ZFSet.lift (ZFSet.insert a s) = ZFSet.insert (ZFSet.lift a) (ZFSet.lift s) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_insert]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists h
    rw [ZFSet.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ZFSet.mem_lift_iff.mpr hx)
  · rintro (rfl | h)
    · exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_insert.mpr (Or.inl rfl))
    · obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists h
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_insert.mpr (Or.inr hx))

theorem ZFSet.lift_pair.{u} (a b : ZFSet.{u}) :
    ZFSet.lift (ZFSet.pair a b) = ZFSet.pair (ZFSet.lift a) (ZFSet.lift b) := by
  simp only [ZFSet.pair, ZFSet.singleton, ZFSet.lift_insert, ZFSet.lift_empty]

theorem ZFSet.lift_sUnion.{u} (s : ZFSet.{u}) :
    ZFSet.lift (ZFSet.sUnion s) = ZFSet.sUnion (ZFSet.lift s) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sUnion]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hx
    exact ⟨ZFSet.lift y, ZFSet.mem_lift_iff.mpr hy, ZFSet.mem_lift_iff.mpr hxy⟩
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨y0, hy0, rfl⟩ := ZFSet.mem_lift_exists hy
    obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hzy
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_sUnion.mpr ⟨y0, hy0, hx0⟩)

theorem ZFSet.lift_sep.{u} (p : ZFSet.{u + 1} → Prop) (s : ZFSet.{u}) :
    ZFSet.lift (ZFSet.sep (fun x => p (ZFSet.lift x)) s) = ZFSet.sep p (ZFSet.lift s) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨hxs, hpx⟩ := ZFSet.mem_sep.mp hx
    exact ⟨ZFSet.mem_lift_iff.mpr hxs, hpx⟩
  · rintro ⟨hz, hpz⟩
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists hz
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_sep.mpr ⟨hx, hpz⟩)

theorem ZFSet.lift_powerset.{u} (s : ZFSet.{u}) :
    ZFSet.lift (ZFSet.powerset s) = ZFSet.powerset (ZFSet.lift s) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_powerset]
  constructor
  · intro h x hx
    obtain ⟨z0, hz0, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hx
    exact ZFSet.mem_lift_iff.mpr ((ZFSet.mem_powerset.mp hz0) x0 hx0)
  · intro hsub
    let z0 := ZFSet.sep (fun x => ZFSet.mem (ZFSet.lift x) z) s
    have hz0 : ZFSet.lift z0 = z := by
      apply ZFSet.ext
      intro w
      constructor
      · intro hw
        obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists hw
        exact (ZFSet.mem_sep.mp hx).2
      · intro hw
        obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists (hsub w hw)
        exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_sep.mpr ⟨hx, hw⟩)
    rw [← hz0]
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_powerset.mpr fun x hx => (ZFSet.mem_sep.mp hx).1)

theorem ZFSet.lift_image.{u} (f : ZFSet.{u} → ZFSet.{u}) (g : ZFSet.{u + 1} → ZFSet.{u + 1})
    (s : ZFSet.{u}) (hfg : ∀ x, ZFSet.mem x s → g (ZFSet.lift x) = ZFSet.lift (f x)) :
    ZFSet.lift (ZFSet.image f s) = ZFSet.image g (ZFSet.lift s) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_image]
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_image.mp hy
    exact ⟨ZFSet.lift x, ZFSet.mem_lift_iff.mpr hx, hfg x hx⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := ZFSet.mem_lift_exists hw
    rw [hfg x hx]
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_image.mpr ⟨x, hx, rfl⟩)

theorem ZFSet.lift_rawApp.{u} (g x : ZFSet.{u}) :
    ZFSet.lift (ZFSet.rawApp g x) = ZFSet.rawApp (ZFSet.lift g) (ZFSet.lift x) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_rawApp]
  constructor
  · intro h
    obtain ⟨z0, hz0, rfl⟩ := ZFSet.mem_lift_exists h
    rw [← ZFSet.lift_pair]
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_rawApp.mp hz0)
  · intro h
    obtain ⟨p0, hp0, hp⟩ := ZFSet.mem_lift_exists h
    have hzmem : ZFSet.mem z (ZFSet.sUnion (ZFSet.sUnion (ZFSet.lift g))) := by
      rw [ZFSet.mem_sUnion]
      refine ⟨ZFSet.insert (ZFSet.lift x) (ZFSet.singleton z), ?_,
        ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
      rw [ZFSet.mem_sUnion]
      exact ⟨ZFSet.pair (ZFSet.lift x) z, h,
        ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩
    rw [← ZFSet.lift_sUnion, ← ZFSet.lift_sUnion] at hzmem
    obtain ⟨z0, _, rfl⟩ := ZFSet.mem_lift_exists hzmem
    rw [← ZFSet.lift_pair] at h
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_rawApp.mpr (ZFSet.mem_lift_iff.mp h))

theorem ZFSet.lift_rawLam.{u} (A : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u})
    (g : ZFSet.{u + 1} → ZFSet.{u + 1})
    (hfg : ∀ x, ZFSet.mem x A → g (ZFSet.lift x) = ZFSet.lift (f x)) :
    ZFSet.lift (ZFSet.rawLam A f) = ZFSet.rawLam (ZFSet.lift A) g := by
  apply ZFSet.ext
  intro p
  rw [ZFSet.mem_rawLam]
  constructor
  · intro h
    obtain ⟨p0, hp0, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨x, hx, z, hz, rfl⟩ := ZFSet.mem_rawLam.mp hp0
    refine ⟨ZFSet.lift x, ZFSet.mem_lift_iff.mpr hx, ZFSet.lift z, ?_, ZFSet.lift_pair x z⟩
    rw [hfg x hx]
    exact ZFSet.mem_lift_iff.mpr hz
  · rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hx
    rw [hfg x0 hx0] at hz
    obtain ⟨z0, hz0, rfl⟩ := ZFSet.mem_lift_exists hz
    rw [← ZFSet.lift_pair]
    exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_rawLam.mpr ⟨x0, hx0, z0, hz0, rfl⟩)

theorem ZFSet.lift_rawPi.{u} (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (B' : ZFSet.{u + 1} → ZFSet.{u + 1})
    (hB : ∀ x, ZFSet.mem x A → B' (ZFSet.lift x) = ZFSet.lift (B x)) :
    ZFSet.lift (ZFSet.rawPi A B) = ZFSet.rawPi (ZFSet.lift A) B' := by
  apply ZFSet.ext
  intro g
  rw [ZFSet.mem_rawPi]
  constructor
  · intro h
    obtain ⟨g0, hg0, rfl⟩ := ZFSet.mem_lift_exists h
    obtain ⟨hsub, happ⟩ := ZFSet.mem_rawPi.mp hg0
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · obtain ⟨p0, hp0, rfl⟩ := ZFSet.mem_lift_exists hp
      obtain ⟨x0, hx0, z0, hz0, rfl⟩ := hsub p0 hp0
      refine ⟨ZFSet.lift x0, ZFSet.mem_lift_iff.mpr hx0, ZFSet.lift z0, ?_, ZFSet.lift_pair _ _⟩
      rw [hB x0 hx0, ← ZFSet.lift_sUnion]
      exact ZFSet.mem_lift_iff.mpr hz0
    · obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hx
      rw [← ZFSet.lift_rawApp, hB x0 hx0]
      exact ZFSet.mem_lift_iff.mpr (happ x0 hx0)
  · rintro ⟨hsub, happ⟩
    have hpow : ZFSet.mem g (ZFSet.powerset (ZFSet.lift (ZFSet.rawLam A (fun x =>
        ZFSet.sUnion (B x))))) := by
      rw [ZFSet.mem_powerset]
      intro p hp
      obtain ⟨x, hx, z, hz, rfl⟩ := hsub p hp
      obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hx
      rw [hB x0 hx0, ← ZFSet.lift_sUnion] at hz
      obtain ⟨z0, hz0, rfl⟩ := ZFSet.mem_lift_exists hz
      rw [← ZFSet.lift_pair]
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_rawLam.mpr ⟨x0, hx0, z0, hz0, rfl⟩)
    rw [← ZFSet.lift_powerset] at hpow
    obtain ⟨g0, _, rfl⟩ := ZFSet.mem_lift_exists hpow
    apply ZFSet.mem_lift_iff.mpr
    rw [ZFSet.mem_rawPi]
    refine ⟨fun p0 hp0 => ?_, fun x0 hx0 => ?_⟩
    · obtain ⟨x, hx, z, hz, hp⟩ := hsub (ZFSet.lift p0) (ZFSet.mem_lift_iff.mpr hp0)
      obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hx
      rw [hB x0 hx0, ← ZFSet.lift_sUnion] at hz
      obtain ⟨z0, hz0, rfl⟩ := ZFSet.mem_lift_exists hz
      rw [← ZFSet.lift_pair] at hp
      exact ⟨x0, hx0, z0, hz0, ZFSet.lift_inj hp⟩
    · have h1 := happ (ZFSet.lift x0) (ZFSet.mem_lift_iff.mpr hx0)
      rw [← ZFSet.lift_rawApp, hB x0 hx0] at h1
      exact ZFSet.mem_lift_iff.mp h1

/-- Grothendieck universe predicate on `U : ZFSet.{u}` (including W-type closure). -/
@[expose] def ZFSet.IsGroth.{u} (U : ZFSet.{u}) : Prop :=
  (∀ x y, ZFSet.mem x y → ZFSet.mem y U → ZFSet.mem x U) ∧
  ZFSet.mem ZFSet.empty U ∧
  (∀ a s, ZFSet.mem a U → ZFSet.mem s U → ZFSet.mem (ZFSet.insert a s) U) ∧
  (∀ s, ZFSet.mem s U → ZFSet.mem (ZFSet.sUnion s) U) ∧
  (∀ s, ZFSet.mem s U → ZFSet.mem (ZFSet.powerset s) U) ∧
  (∀ (p : ZFSet.{u} → Prop) s, ZFSet.mem s U → ZFSet.mem (ZFSet.sep p s) U) ∧
  (∀ (f : ZFSet.{u} → ZFSet.{u}) s, ZFSet.mem s U →
    (∀ x, ZFSet.mem x s → ZFSet.mem (f x) U) → ZFSet.mem (ZFSet.image f s) U) ∧
  (∀ (S : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u}),
    ZFSet.mem S U → (∀ s, ZFSet.mem s S → ZFSet.mem (B s) U) →
    ∃ W, ZFSet.mem W U ∧
      (∀ s f, ZFSet.mem s S → ZFSet.mem f (ZFSet.rawPi (B s) fun _ => W) →
        ZFSet.mem (ZFSet.pair s f) W) ∧
      (∀ P : ZFSet.{u} → Prop,
        (∀ s f, ZFSet.mem s S → ZFSet.mem f (ZFSet.rawPi (B s) fun _ => W) →
          (∀ b, ZFSet.mem b (B s) → P (ZFSet.rawApp f b)) → P (ZFSet.pair s f)) →
        ∀ w, ZFSet.mem w W → P w))

/-- The canonical Grothendieck universe `univSet.{u} : ZFSet.{u + 1}` collecting all `ZFSet.{u}`. -/
@[expose] noncomputable def ZFSet.univSet.{u} : ZFSet.{u + 1} :=
  ZFSet.mk (.mk ZFSet.{u} fun x => ZFSet.rep (ZFSet.lift x))

theorem ZFSet.mem_univSet_iff.{u} {z : ZFSet.{u + 1}} :
    ZFSet.mem z ZFSet.univSet.{u} ↔ ∃ x : ZFSet.{u}, ZFSet.lift x = z := by
  induction z using ZFSet.ind with | _ pz =>
  change (∃ x : ZFSet.{u}, PSet.Equiv pz (ZFSet.rep (ZFSet.lift x))) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    have h1 : ZFSet.mk pz = ZFSet.mk (ZFSet.rep (ZFSet.lift x)) := ZFSet.mk_sound hx
    rw [ZFSet.mk_rep] at h1
    exact ⟨x, h1.symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ZFSet.mk_exact ?_⟩
    rw [ZFSet.mk_rep, hx]

theorem ZFSet.isGroth_univSet.{u} : ZFSet.IsGroth ZFSet.univSet.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hy
    obtain ⟨y0, rfl⟩ := ZFSet.mem_univSet_iff.mp hy
    obtain ⟨x0, _, rfl⟩ := ZFSet.mem_lift_exists hxy
    exact ZFSet.mem_univSet_iff.mpr ⟨x0, rfl⟩
  · exact ZFSet.mem_univSet_iff.mpr ⟨ZFSet.empty, ZFSet.lift_empty⟩
  · intro a s ha hs
    obtain ⟨a0, rfl⟩ := ZFSet.mem_univSet_iff.mp ha
    obtain ⟨s0, rfl⟩ := ZFSet.mem_univSet_iff.mp hs
    exact ZFSet.mem_univSet_iff.mpr ⟨ZFSet.insert a0 s0, ZFSet.lift_insert a0 s0⟩
  · intro s hs
    obtain ⟨s0, rfl⟩ := ZFSet.mem_univSet_iff.mp hs
    exact ZFSet.mem_univSet_iff.mpr ⟨ZFSet.sUnion s0, ZFSet.lift_sUnion s0⟩
  · intro s hs
    obtain ⟨s0, rfl⟩ := ZFSet.mem_univSet_iff.mp hs
    exact ZFSet.mem_univSet_iff.mpr ⟨ZFSet.powerset s0, ZFSet.lift_powerset s0⟩
  · intro p s hs
    obtain ⟨s0, rfl⟩ := ZFSet.mem_univSet_iff.mp hs
    exact ZFSet.mem_univSet_iff.mpr
      ⟨ZFSet.sep (fun x => p (ZFSet.lift x)) s0, ZFSet.lift_sep p s0⟩
  · intro f s hs hf
    obtain ⟨s0, rfl⟩ := ZFSet.mem_univSet_iff.mp hs
    let f0 : ZFSet.{u} → ZFSet.{u} := fun x =>
      @dite _ (ZFSet.mem x s0) (Classical.propDecidable _)
        (fun h => Classical.choose (ZFSet.mem_univSet_iff.mp
          (hf (ZFSet.lift x) (ZFSet.mem_lift_iff.mpr h))))
        (fun _ => ZFSet.empty)
    refine ZFSet.mem_univSet_iff.mpr ⟨ZFSet.image f0 s0, ZFSet.lift_image f0 f s0 fun x hx => ?_⟩
    simp only [f0, dite_eq_left hx]
    exact (Classical.choose_spec
      (ZFSet.mem_univSet_iff.mp (hf (ZFSet.lift x) (ZFSet.mem_lift_iff.mpr hx)))).symm
  · intro S B hS hB
    obtain ⟨S0, rfl⟩ := ZFSet.mem_univSet_iff.mp hS
    let B0 : ZFSet.{u} → ZFSet.{u} := fun s =>
      @dite _ (ZFSet.mem s S0) (Classical.propDecidable _)
        (fun h => Classical.choose (ZFSet.mem_univSet_iff.mp
          (hB (ZFSet.lift s) (ZFSet.mem_lift_iff.mpr h))))
        (fun _ => ZFSet.empty)
    have hB0 : ∀ s, ZFSet.mem s S0 → B (ZFSet.lift s) = ZFSet.lift (B0 s) := by
      intro s hs
      simp only [B0, dite_eq_left hs]
      exact (Classical.choose_spec
        (ZFSet.mem_univSet_iff.mp (hB (ZFSet.lift s) (ZFSet.mem_lift_iff.mpr hs)))).symm
    let W0 := ZFSet.wSet S0 B0
    refine ⟨ZFSet.lift W0, ZFSet.mem_univSet_iff.mpr ⟨W0, rfl⟩, ?_, ?_⟩
    · intro s f hs hf
      obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
      rw [hB0 s0 hs0] at hf
      rw [← ZFSet.lift_rawPi (B0 s0) (fun _ => W0) (fun _ => ZFSet.lift W0) (fun _ _ => rfl)] at hf
      obtain ⟨f0, hf0, rfl⟩ := ZFSet.mem_lift_exists hf
      rw [← ZFSet.lift_pair]
      exact ZFSet.mem_lift_iff.mpr (ZFSet.wSet_intro hs0 hf0)
    · intro P hstep w hw
      obtain ⟨w0, hw0, rfl⟩ := ZFSet.mem_lift_exists hw
      refine ZFSet.wSet_ind (fun x => P (ZFSet.lift x)) ?_ w0 hw0
      intro s0 f0 hs0 hf0 ih
      rw [ZFSet.lift_pair]
      apply hstep (ZFSet.lift s0) (ZFSet.lift f0) (ZFSet.mem_lift_iff.mpr hs0)
      · rw [hB0 s0 hs0,
          ← ZFSet.lift_rawPi (B0 s0) (fun _ => W0) (fun _ => ZFSet.lift W0) (fun _ _ => rfl)]
        exact ZFSet.mem_lift_iff.mpr hf0
      · intro b hb
        rw [hB0 s0 hs0] at hb
        obtain ⟨b0, hb0, rfl⟩ := ZFSet.mem_lift_exists hb
        rw [← ZFSet.lift_rawApp]
        exact ih b0 hb0

theorem ZFSet.isGroth_lift.{u} {U : ZFSet.{u}} (hU : ZFSet.IsGroth U) :
    ZFSet.IsGroth (ZFSet.lift U) := by
  obtain ⟨htrans, hempty, hinsert, hsUnion, hpow, hsep, himg, hw⟩ := hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hy
    obtain ⟨y0, hy0, rfl⟩ := ZFSet.mem_lift_exists hy
    obtain ⟨x0, hx0, rfl⟩ := ZFSet.mem_lift_exists hxy
    exact ZFSet.mem_lift_iff.mpr (htrans x0 y0 hx0 hy0)
  · rw [← ZFSet.lift_empty]; exact ZFSet.mem_lift_iff.mpr hempty
  · intro a s ha hs
    obtain ⟨a0, ha0, rfl⟩ := ZFSet.mem_lift_exists ha
    obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
    rw [← ZFSet.lift_insert]; exact ZFSet.mem_lift_iff.mpr (hinsert a0 s0 ha0 hs0)
  · intro s hs
    obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
    rw [← ZFSet.lift_sUnion]; exact ZFSet.mem_lift_iff.mpr (hsUnion s0 hs0)
  · intro s hs
    obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
    rw [← ZFSet.lift_powerset]; exact ZFSet.mem_lift_iff.mpr (hpow s0 hs0)
  · intro p s hs
    obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
    rw [← ZFSet.lift_sep p s0]; exact ZFSet.mem_lift_iff.mpr (hsep _ s0 hs0)
  · intro f s hs hf
    obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
    let f0 : ZFSet.{u} → ZFSet.{u} := fun x =>
      @dite _ (ZFSet.mem x s0) (Classical.propDecidable _)
        (fun h => Classical.choose (ZFSet.mem_lift_exists
          (hf (ZFSet.lift x) (ZFSet.mem_lift_iff.mpr h))))
        (fun _ => ZFSet.empty)
    have hfg : ∀ x, ZFSet.mem x s0 → f (ZFSet.lift x) = ZFSet.lift (f0 x) := by
      intro x hx
      simp only [f0, dite_eq_left hx]
      exact (Classical.choose_spec
        (ZFSet.mem_lift_exists (hf (ZFSet.lift x) (ZFSet.mem_lift_iff.mpr hx)))).2.symm
    rw [← ZFSet.lift_image f0 f s0 hfg]
    apply ZFSet.mem_lift_iff.mpr
    apply himg f0 s0 hs0
    intro x hx
    simp only [f0, dite_eq_left hx]
    exact (Classical.choose_spec
      (ZFSet.mem_lift_exists (hf (ZFSet.lift x) (ZFSet.mem_lift_iff.mpr hx)))).1
  · intro S B hS hB
    obtain ⟨S0, hS0, rfl⟩ := ZFSet.mem_lift_exists hS
    let B0 : ZFSet.{u} → ZFSet.{u} := fun s =>
      @dite _ (ZFSet.mem s S0) (Classical.propDecidable _)
        (fun h => Classical.choose (ZFSet.mem_lift_exists
          (hB (ZFSet.lift s) (ZFSet.mem_lift_iff.mpr h))))
        (fun _ => ZFSet.empty)
    have hB0 : ∀ s, ZFSet.mem s S0 → B (ZFSet.lift s) = ZFSet.lift (B0 s) := by
      intro s hs
      simp only [B0, dite_eq_left hs]
      exact (Classical.choose_spec
        (ZFSet.mem_lift_exists (hB (ZFSet.lift s) (ZFSet.mem_lift_iff.mpr hs)))).2.symm
    have hB0mem : ∀ s, ZFSet.mem s S0 → ZFSet.mem (B0 s) U := by
      intro s hs
      simp only [B0, dite_eq_left hs]
      exact (Classical.choose_spec
        (ZFSet.mem_lift_exists (hB (ZFSet.lift s) (ZFSet.mem_lift_iff.mpr hs)))).1
    obtain ⟨W0, hW0U, hW0intro, hW0ind⟩ := hw S0 B0 hS0 hB0mem
    refine ⟨ZFSet.lift W0, ZFSet.mem_lift_iff.mpr hW0U, ?_, ?_⟩
    · intro s f hs hf
      obtain ⟨s0, hs0, rfl⟩ := ZFSet.mem_lift_exists hs
      rw [hB0 s0 hs0,
        ← ZFSet.lift_rawPi (B0 s0) (fun _ => W0) (fun _ => ZFSet.lift W0) (fun _ _ => rfl)] at hf
      obtain ⟨f0, hf0, rfl⟩ := ZFSet.mem_lift_exists hf
      rw [← ZFSet.lift_pair]
      exact ZFSet.mem_lift_iff.mpr (hW0intro s0 f0 hs0 hf0)
    · intro P hstep w hw'
      obtain ⟨w0, hw0, rfl⟩ := ZFSet.mem_lift_exists hw'
      refine hW0ind (fun x => P (ZFSet.lift x)) ?_ w0 hw0
      intro s0 f0 hs0 hf0 ih
      rw [ZFSet.lift_pair]
      apply hstep (ZFSet.lift s0) (ZFSet.lift f0) (ZFSet.mem_lift_iff.mpr hs0)
      · rw [hB0 s0 hs0,
          ← ZFSet.lift_rawPi (B0 s0) (fun _ => W0) (fun _ => ZFSet.lift W0) (fun _ _ => rfl)]
        exact ZFSet.mem_lift_iff.mpr hf0
      · intro b hb
        rw [hB0 s0 hs0] at hb
        obtain ⟨b0, hb0, rfl⟩ := ZFSet.mem_lift_exists hb
        rw [← ZFSet.lift_rawApp]
        exact ih b0 hb0

/-! ## 5. Unified `SemHierarchy`, Bounded Instance (`N = 6`), & Unbounded Model -/

/-- Abstract set-theoretic hierarchy of Grothendieck universes parameterized by `InBound`.
`U k` (for `1 ≤ k`, `InBound k`) models `Sort k` (`Type (k - 1)`), while `UTop` is an ambient
Grothendieck universe containing every `U k` (used for impredicative `Prop` inductive trees). -/
structure SemHierarchy.{u} (InBound : Nat → Prop) where
  Val : Type u
  mem : Val → Val → Prop
  ext : ∀ {x y}, (∀ z, mem z x ↔ mem z y) → x = y
  empty : Val
  not_mem_empty : ∀ x, ¬ mem x empty
  insert : Val → Val → Val
  mem_insert : ∀ {z a s}, mem z (insert a s) ↔ z = a ∨ mem z s
  sUnion : Val → Val
  mem_sUnion : ∀ {z s}, mem z (sUnion s) ↔ ∃ y, mem y s ∧ mem z y
  sep : (Val → Prop) → Val → Val
  mem_sep : ∀ {p : Val → Prop} {z s}, mem z (sep p s) ↔ mem z s ∧ p z
  powerset : Val → Val
  mem_powerset : ∀ {z s}, mem z (powerset s) ↔ ∀ x, mem x z → mem x s
  image : (Val → Val) → Val → Val
  mem_image : ∀ {f : Val → Val} {z s}, mem z (image f s) ↔ ∃ x, mem x s ∧ f x = z
  inBound_down : ∀ {k1 k2}, k1 ≤ k2 → InBound k2 → InBound k1
  inBound_zero : InBound 0
  inBound_one : InBound 1
  U : (k : Nat) → 1 ≤ k → InBound k → Val
  UTop : Val
  isGroth_UTop :
    (∀ x y, mem x y → mem y UTop → mem x UTop) ∧
    mem empty UTop ∧
    (∀ a s, mem a UTop → mem s UTop → mem (insert a s) UTop) ∧
    (∀ s, mem s UTop → mem (sUnion s) UTop) ∧
    (∀ s, mem s UTop → mem (powerset s) UTop) ∧
    (∀ (p : Val → Prop) s, mem s UTop → mem (sep p s) UTop) ∧
    (∀ (f : Val → Val) s, mem s UTop → (∀ x, mem x s → mem (f x) UTop) → mem (image f s) UTop)
  U_mem_UTop : ∀ k hk hb, mem (U k hk hb) UTop
  U_groth : ∀ k hk hb,
    (∀ x y, mem x y → mem y (U k hk hb) → mem x (U k hk hb)) ∧
    mem empty (U k hk hb) ∧
    (∀ a s, mem a (U k hk hb) → mem s (U k hk hb) → mem (insert a s) (U k hk hb)) ∧
    (∀ s, mem s (U k hk hb) → mem (sUnion s) (U k hk hb)) ∧
    (∀ s, mem s (U k hk hb) → mem (powerset s) (U k hk hb)) ∧
    (∀ (p : Val → Prop) s, mem s (U k hk hb) → mem (sep p s) (U k hk hb)) ∧
    (∀ (f : Val → Val) s, mem s (U k hk hb) →
      (∀ x, mem x s → mem (f x) (U k hk hb)) → mem (image f s) (U k hk hb))
  U_succ : ∀ k hk hb hks, mem (U k hk hb) (U (k + 1) (Nat.le_succ_of_le hk) hks)
  wtype_exists : ∀ (Uset : Val),
    (Uset = UTop ∨ ∃ k hk hb, Uset = U k hk hb) →
    ∀ (S : Val) (B : Val → Val),
      mem S Uset → (∀ s, mem s S → mem (B s) Uset) →
      ∃ W, mem W Uset ∧
        (∀ s f, mem s S →
          (∀ p, mem p f → ∃ b, mem b (B s) ∧ ∃ z, mem z (sUnion W) ∧
            p = insert (insert b empty) (insert (insert b (insert z empty)) empty)) →
          (∀ b, mem b (B s) →
            mem (sep (fun z => mem (insert (insert b empty)
              (insert (insert b (insert z empty)) empty)) f) (sUnion (sUnion f))) W) →
          mem (insert (insert s empty) (insert (insert s (insert f empty)) empty)) W) ∧
        (∀ P : Val → Prop,
          (∀ s f, mem s S →
            (∀ p, mem p f → ∃ b, mem b (B s) ∧ ∃ z, mem z (sUnion W) ∧
              p = insert (insert b empty) (insert (insert b (insert z empty)) empty)) →
            (∀ b, mem b (B s) →
              mem (sep (fun z => mem (insert (insert b empty)
                (insert (insert b (insert z empty)) empty)) f) (sUnion (sUnion f))) W) →
            (∀ b, mem b (B s) →
              P (sep (fun z => mem (insert (insert b empty)
                (insert (insert b (insert z empty)) empty)) f) (sUnion (sUnion f)))) →
            P (insert (insert s empty) (insert (insert s (insert f empty)) empty))) →
          ∀ w, mem w W → P w)

/-- Explicit hypothesis for unbounded-universe consistency (exact Gödel 2nd Incompleteness
boundary: `0` `axiom` declarations, just a `structure` parameter!). -/
abbrev UnboundedUnivModel.{u} := SemHierarchy.{u} (fun _ => True)

/-- Helper to package any `ZFSet.{u}` Grothendieck witness into `SemHierarchy`'s `wtype_exists`. -/
private theorem zfset_groth_to_wtype.{u} {Uset : ZFSet.{u}} (hG : ZFSet.IsGroth Uset)
    (S : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (hS : ZFSet.mem S Uset) (hB : ∀ s, ZFSet.mem s S → ZFSet.mem (B s) Uset) :
    ∃ W, ZFSet.mem W Uset ∧
      (∀ s f, ZFSet.mem s S →
        (∀ p, ZFSet.mem p f → ∃ b, ZFSet.mem b (B s) ∧ ∃ z, ZFSet.mem z (ZFSet.sUnion W) ∧
          p = ZFSet.insert (ZFSet.insert b ZFSet.empty)
            (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) →
        (∀ b, ZFSet.mem b (B s) →
          ZFSet.mem (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
            (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
            (ZFSet.sUnion (ZFSet.sUnion f))) W) →
        ZFSet.mem (ZFSet.insert (ZFSet.insert s ZFSet.empty)
          (ZFSet.insert (ZFSet.insert s (ZFSet.insert f ZFSet.empty)) ZFSet.empty)) W) ∧
      (∀ P : ZFSet.{u} → Prop,
        (∀ s f, ZFSet.mem s S →
          (∀ p, ZFSet.mem p f → ∃ b, ZFSet.mem b (B s) ∧ ∃ z, ZFSet.mem z (ZFSet.sUnion W) ∧
            p = ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) →
          (∀ b, ZFSet.mem b (B s) →
            ZFSet.mem (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
              (ZFSet.sUnion (ZFSet.sUnion f))) W) →
          (∀ b, ZFSet.mem b (B s) →
            P (ZFSet.sep (fun z => ZFSet.mem (ZFSet.insert (ZFSet.insert b ZFSet.empty)
              (ZFSet.insert (ZFSet.insert b (ZFSet.insert z ZFSet.empty)) ZFSet.empty)) f)
              (ZFSet.sUnion (ZFSet.sUnion f)))) →
          P (ZFSet.insert (ZFSet.insert s ZFSet.empty)
            (ZFSet.insert (ZFSet.insert s (ZFSet.insert f ZFSet.empty)) ZFSet.empty))) →
        ∀ w, ZFSet.mem w W → P w) := by
  obtain ⟨W, hWU, hWintro, hWind⟩ := hG.2.2.2.2.2.2.2 S B hS hB
  refine ⟨W, hWU, ?_, ?_⟩
  · intro s f hs hsub happ
    exact hWintro s f hs (ZFSet.mem_rawPi.mpr ⟨hsub, happ⟩)
  · intro P hstep w hw
    exact hWind P (fun s f hs hf ih =>
      let ⟨hsub, happ⟩ := ZFSet.mem_rawPi.mp hf
      hstep s f hs hsub happ ih) w hw

@[expose] noncomputable def u6_1 : ZFSet.{7} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{0})))))

@[expose] noncomputable def u6_2 : ZFSet.{7} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{1}))))

@[expose] noncomputable def u6_3 : ZFSet.{7} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{2})))

@[expose] noncomputable def u6_4 : ZFSet.{7} :=
  ZFSet.lift (ZFSet.lift (ZFSet.lift ZFSet.univSet.{3}))

@[expose] noncomputable def u6_5 : ZFSet.{7} :=
  ZFSet.lift (ZFSet.lift ZFSet.univSet.{4})

@[expose] noncomputable def u6_6 : ZFSet.{7} :=
  ZFSet.lift ZFSet.univSet.{5}

@[expose] noncomputable def u6_top : ZFSet.{7} :=
  ZFSet.univSet.{6}

@[expose] noncomputable def boundedU6 (k : Nat) (_ : 1 ≤ k) (_ : k ≤ 6) : ZFSet.{7} :=
  match k with
  | 1 => u6_1
  | 2 => u6_2
  | 3 => u6_3
  | 4 => u6_4
  | 5 => u6_5
  | _ => u6_6

private theorem boundedU6_groth (k : Nat) (hk : 1 ≤ k) (hb : k ≤ 6) :
    ZFSet.IsGroth (boundedU6 k hk hb) := by
  have h1 : ZFSet.IsGroth u6_1 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))))
  have h2 : ZFSet.IsGroth u6_2 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift ZFSet.isGroth_univSet))))
  have h3 : ZFSet.IsGroth u6_3 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))
  have h4 : ZFSet.IsGroth u6_4 :=
    ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet))
  have h5 : ZFSet.IsGroth u6_5 := ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)
  have h6 : ZFSet.IsGroth u6_6 := ZFSet.isGroth_lift ZFSet.isGroth_univSet
  match k, hk, hb with
  | 1, _, _ => exact h1
  | 2, _, _ => exact h2
  | 3, _, _ => exact h3
  | 4, _, _ => exact h4
  | 5, _, _ => exact h5
  | 6, _, _ => exact h6

private theorem mem_lift_univSet.{u} (x : ZFSet.{u + 1}) :
    ZFSet.mem (ZFSet.lift x) ZFSet.univSet.{u + 1} :=
  ZFSet.mem_univSet_iff.mpr ⟨x, rfl⟩

/-- Unconditional concrete `SemHierarchy` for universe levels `0 .. 6` inside `ZFSet.{7}`
(`<= std3`, `0` extra axioms, `0` `sorry`). -/
@[expose] noncomputable def boundedHierarchy6 : SemHierarchy.{8} (fun k => k ≤ 6) where
  Val := ZFSet.{7}
  mem := ZFSet.mem
  ext := ZFSet.ext
  empty := ZFSet.empty
  not_mem_empty := ZFSet.not_mem_empty
  insert := ZFSet.insert
  mem_insert := ZFSet.mem_insert
  sUnion := ZFSet.sUnion
  mem_sUnion := ZFSet.mem_sUnion
  sep := ZFSet.sep
  mem_sep := ZFSet.mem_sep
  powerset := ZFSet.powerset
  mem_powerset := ZFSet.mem_powerset
  image := ZFSet.image
  mem_image := ZFSet.mem_image
  inBound_down := fun h12 h2 => Nat.le_trans h12 h2
  inBound_zero := Nat.zero_le 6
  inBound_one := by decide
  U := boundedU6
  UTop := u6_top
  isGroth_UTop := by
    have h := ZFSet.isGroth_univSet.{6}
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  U_mem_UTop := fun k hk hb => by
    match k, hk, hb with
    | 1, _, _ => show ZFSet.mem u6_1 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 2, _, _ => show ZFSet.mem u6_2 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 3, _, _ => show ZFSet.mem u6_3 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 4, _, _ => show ZFSet.mem u6_4 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 5, _, _ => show ZFSet.mem u6_5 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
    | 6, _, _ => show ZFSet.mem u6_6 u6_top; exact ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩
  U_groth := fun k hk hb => by
    have h := boundedU6_groth k hk hb
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  U_succ := fun k hk hb hks => by
    match k, hk, hb, hks with
    | 1, _, _, _ =>
      show ZFSet.mem u6_1 u6_2
      unfold u6_1 u6_2
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)))))
    | 2, _, _, _ =>
      show ZFSet.mem u6_2 u6_3
      unfold u6_2 u6_3
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩))))
    | 3, _, _, _ =>
      show ZFSet.mem u6_3 u6_4
      unfold u6_3 u6_4
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr
        (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)))
    | 4, _, _, _ =>
      show ZFSet.mem u6_4 u6_5
      unfold u6_4 u6_5
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩))
    | 5, _, _, _ =>
      show ZFSet.mem u6_5 u6_6
      unfold u6_5 u6_6
      exact ZFSet.mem_lift_iff.mpr (ZFSet.mem_univSet_iff.mpr ⟨_, rfl⟩)
  wtype_exists := fun Uset hU S B hS hB => by
    rcases hU with rfl | ⟨k, hk, hb, rfl⟩
    · exact zfset_groth_to_wtype ZFSet.isGroth_univSet.{6} S B hS hB
    · exact zfset_groth_to_wtype (boundedU6_groth k hk hb) S B hS hB

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
