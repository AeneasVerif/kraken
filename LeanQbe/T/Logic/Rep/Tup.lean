/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP

/-!
# Tuple Append, Split, Cast, and Membership Algebra (`Logic.Rep.Tup`)

Pure right-nested `Tup` concatenation/splitting operations and `@[simp]` lemmas used across
representation-polymorphic signatures (`AbiClass.valTys`, `FunctorSpec`, `Rep.prod`, `RepPack`).
Projection-based definitions ensure `Tup.append` and `Tup.split` reduce definitionally on concrete
type lists even when the tuple argument is an opaque variable.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-- Concatenate two right-nested tuples along `as ++ bs`. -/
def Tup.append {α : Type} {f : α → Type} :
    {as bs : List α} → Tup f as → Tup f bs → Tup f (as ++ bs)
  | [], _, _, ys => ys
  | _ :: _, _, xs, ys => (xs.1, xs.2.append ys)

/-- Split a right-nested tuple over `as ++ bs` into its `as` prefix and `bs` suffix. -/
def Tup.split {α : Type} {f : α → Type} :
    {as bs : List α} → Tup f (as ++ bs) → Tup f as × Tup f bs
  | [], _, ys => ((), ys)
  | _ :: _, _, zs =>
    let p := Tup.split zs.2
    ((zs.1, p.1), p.2)

/-- Transport a tuple along a signature equality. -/
def Tup.cast {α : Type} {f : α → Type} {as bs : List α} (h : as = bs)
    (xs : Tup f as) : Tup f bs :=
  h ▸ xs

/-- Lift membership evidence in `as` to `as ++ bs`. -/
def Member.appendLeft {α : Type} {a : α} :
    {as bs : List α} → Member a as → Member a (as ++ bs)
  | _ :: _, _, .here => .here
  | _ :: _, _, .there i => .there i.appendLeft

/-- Lift membership evidence in `bs` to `as ++ bs`. -/
def Member.appendRight {α : Type} {a : α} :
    {as bs : List α} → Member a bs → Member a (as ++ bs)
  | [], _, i => i
  | _ :: _, _, i => .there i.appendRight

end

public section

@[simp] theorem Tup.nil_append {α : Type} {f : α → Type} {bs : List α}
    (u : Tup f []) (ys : Tup f bs) : u.append ys = ys := rfl

@[simp] theorem Tup.cons_append {α : Type} {f : α → Type} {a : α} {as bs : List α}
    (x : f a) (xs : Tup f as) (ys : Tup f bs) :
    Tup.append (as := a :: as) (x, xs) ys = (x, xs.append ys) := rfl

@[simp] theorem Tup.split_nil {α : Type} {f : α → Type} {bs : List α}
    (ys : Tup f ([] ++ bs)) : Tup.split (as := []) ys = ((), ys) := rfl

@[simp] theorem Tup.split_cons {α : Type} {f : α → Type} {a : α} {as bs : List α}
    (x : f a) (zs : Tup f (as ++ bs)) :
    Tup.split (as := a :: as) (x, zs) = ((x, (Tup.split zs).1), (Tup.split zs).2) := rfl

@[simp] theorem Tup.split_append {α : Type} {f : α → Type} :
    {as bs : List α} → (xs : Tup f as) → (ys : Tup f bs) →
    (xs.append ys).split = (xs, ys)
  | [], _, (), _ => rfl
  | _ :: _, _, xs, ys => by
    dsimp only [Tup.append, Tup.split]
    rw [Tup.split_append xs.2 ys]

@[simp] theorem Tup.append_split {α : Type} {f : α → Type} :
    {as bs : List α} → (zs : Tup f (as ++ bs)) →
    (Tup.split zs).1.append (Tup.split zs).2 = zs
  | [], _, _ => rfl
  | _ :: _, _, (z, zs) => by
    dsimp only [List.cons_append, Tup.split, Tup.append]
    rw [Tup.append_split zs]

theorem Tup.split_eq_iff {α : Type} {f : α → Type} {as bs : List α}
    {zs : Tup f (as ++ bs)} {xs : Tup f as} {ys : Tup f bs} :
    Tup.split zs = (xs, ys) ↔ zs = xs.append ys := by
  constructor
  · intro h
    rw [← Tup.append_split zs, h]
  · rintro rfl
    exact Tup.split_append xs ys

@[simp] theorem Tup.map_append {α : Type} {f g : α → Type} (h : ∀ a, f a → g a) :
    {as bs : List α} → (xs : Tup f as) → (ys : Tup f bs) →
    (xs.append ys).map h = (xs.map h).append (ys.map h)
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys => by
    dsimp only [List.cons_append, Tup.append, Tup.map]
    rw [Tup.map_append h xs ys]

@[simp] theorem Tup.map_split {α : Type} {f g : α → Type} (h : ∀ a, f a → g a) :
    {as bs : List α} → (zs : Tup f (as ++ bs)) →
    Tup.split (as := as) (bs := bs) (zs.map h) =
      ((Tup.split zs).1.map h, (Tup.split zs).2.map h)
  | [], _, _ => rfl
  | _ :: _, _, (z, zs) => by
    dsimp only [List.cons_append, Tup.map, Tup.split]
    rw [Tup.map_split h zs]

@[simp] theorem Tup.vals_append :
    {as bs : List Ty} → (xs : Tup (Arg Val) as) → (ys : Tup (Arg Val) bs) →
    vals (xs.append ys) = (vals xs).append (vals ys)
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys => by
    dsimp only [List.cons_append, Tup.append, vals]
    rw [Tup.vals_append xs ys]

@[simp] theorem Tup.tupVars_append {V : Ty → Type} :
    {as bs : List Ty} → (xs : Tup (Arg V) as) → (ys : Tup (Arg V) bs) →
    tupVars (xs.append ys) = tupVars xs ++ tupVars ys
  | [], _, (), _ => rfl
  | _ :: _, _, (x, xs), ys => by
    dsimp only [List.cons_append, Tup.append, tupVars]
    rw [Tup.tupVars_append xs ys, List.append_assoc]

@[simp] theorem Tup.units_append {α : Type} :
    (as bs : List α) → Tup.units (as ++ bs) = (Tup.units as).append (Tup.units bs)
  | [], _ => rfl
  | _ :: as, bs => by
    dsimp only [List.cons_append, Tup.units, Tup.append]
    rw [Tup.units_append as bs]

@[simp] theorem Tup.levels_append {α : Type} :
    (as bs : List α) → (n : Nat) →
    Tup.levels (as ++ bs) n = (Tup.levels as n).append (Tup.levels bs (n + as.length))
  | [], _, n => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, Tup.levels, Tup.nil_append]
  | _ :: as, bs, n => by
    dsimp only [List.cons_append, Tup.levels, Tup.append]
    rw [Tup.levels_append as bs (n + 1)]
    have hlen : n + 1 + as.length = n + (as.length + 1) := by omega
    rw [List.length_cons, hlen]

@[simp] theorem Tup.zip_append {α : Type} {f g : α → Type} :
    {as bs : List α} → (xs₁ : Tup f as) → (xs₂ : Tup f bs) →
    (ys₁ : Tup g as) → (ys₂ : Tup g bs) →
    (xs₁.append xs₂).zip (ys₁.append ys₂) = xs₁.zip ys₁ ++ xs₂.zip ys₂
  | [], _, (), _, (), _ => rfl
  | _ :: _, _, xs₁, xs₂, ys₁, ys₂ => by
    dsimp only [Tup.append, Tup.zip, List.cons_append]
    rw [Tup.zip_append xs₁.2 xs₂ ys₁.2 ys₂]

@[simp] theorem Tup.get_append_left {α : Type} {f : α → Type} {a : α} :
    {as bs : List α} → (xs : Tup f as) → (ys : Tup f bs) → (i : Member a as) →
    (xs.append ys).get (i.appendLeft (bs := bs)) = xs.get i
  | _ :: _, _, _, _, .here => rfl
  | _ :: _, _, xs, ys, .there i => Tup.get_append_left xs.2 ys i

@[simp] theorem Tup.get_append_right {α : Type} {f : α → Type} {a : α} :
    {as bs : List α} → (xs : Tup f as) → (ys : Tup f bs) → (i : Member a bs) →
    (xs.append ys).get (i.appendRight (as := as)) = ys.get i
  | [], _, (), _, _ => rfl
  | _ :: _, _, xs, ys, i => Tup.get_append_right xs.2 ys i

@[simp] theorem Tup.cast_rfl {α : Type} {f : α → Type} {as : List α} (xs : Tup f as) :
    xs.cast rfl = xs := rfl

@[simp] theorem Tup.cast_trans {α : Type} {f : α → Type} {as bs cs : List α}
    (h₁ : as = bs) (h₂ : bs = cs) (xs : Tup f as) :
    (xs.cast h₁).cast h₂ = xs.cast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

private theorem cast_cons {α : Type} {f : α → Type} {a : α} {us vs : List α}
    (h : us = vs) (x : f a) (ys : Tup f us) :
    Tup.cast (as := a :: us) (bs := a :: vs) (congrArg (a :: ·) h) (x, ys) = (x, ys.cast h) := by
  subst h; rfl

theorem Tup.append_nil_cast {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) →
    (xs.append ()).cast (List.append_nil as) = xs
  | [], () => rfl
  | a :: as, (x, xs) => by
    change Tup.cast (congrArg (a :: ·) (List.append_nil as)) (x, xs.append ()) = (x, xs)
    rw [cast_cons (List.append_nil as) x (xs.append ()), Tup.append_nil_cast xs]

theorem TRel.append {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    {as bs : List α} → {xs₁ : Tup f as} → {ys₁ : Tup g as} →
    {xs₂ : Tup f bs} → {ys₂ : Tup g bs} →
    TRel R xs₁ ys₁ → TRel R xs₂ ys₂ → TRel R (xs₁.append xs₂) (ys₁.append ys₂)
  | [], _, _, _, _, _, .nil, h₂ => h₂
  | _ :: _, _, _, _, _, _, .cons hr hrs, h₂ => .cons hr (hrs.append h₂)

theorem TRel.split {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    {as bs : List α} → {zs₁ : Tup f (as ++ bs)} → {zs₂ : Tup g (as ++ bs)} →
    TRel R zs₁ zs₂ →
    TRel R (Tup.split (as := as) zs₁).1 (Tup.split (as := as) zs₂).1 ∧
      TRel R (Tup.split (as := as) zs₁).2 (Tup.split (as := as) zs₂).2
  | [], _, _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _, _, .cons hr hrs =>
    let ⟨h₁, h₂⟩ := TRel.split (as := _) hrs
    ⟨.cons hr h₁, h₂⟩

end

end LeanQbe.T
