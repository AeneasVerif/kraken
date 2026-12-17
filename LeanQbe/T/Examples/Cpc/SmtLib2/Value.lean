/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
import Init.Omega

/-!
# SMT-LIB 2.6 Semantic Value Domain (`SmtLib2/Value.lean`)

Pure L0 specification of the sort-indexed value domain `Value R U D : SmtSort → Type`,
following Ruling 5 of `final_cpc_phased_plan_fable.md`:

- `Value R U D .bool := Prop` (single Boolean sort, no `.prop`/`.bool` split, no
  `EqSort`, no `holds`). Two-valuedness follows from `propext` + `Classical.em`.
- `Value R U D .real := R` for an abstract `R : Type` (equipped with `RealField R`
  in models; `Rat` is never hardcoded here).
- `SmtChar := Fin 0x30000` (all `196,608` SMT-LIB 2.6 code points `0x00000..0x2FFFF`,
  including UTF-16 surrogates `0xD800..0xDFFF`), with a verified embedding from
  Lean's `Char` for in-range scalar values.
- Uninterpreted sorts (`U : Nat → Type`), abstract datatype sorts (`D : Nat → Type`),
  curried function values (`FunVal`), and heterogeneous argument tuples (`ArgsVal`).
- Zero LeanQbe compiler imports; all data definitions are computable and choice-free.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.SmtLib2

/-! ## SMT-LIB 2.6 Characters, Strings, and Regular Languages -/

/-- Exclusive upper bound on SMT-LIB 2.6 Unicode code points (`0x00000..0x2FFFF`, 3 planes). -/
@[expose] public def smtCharBound : Nat := 0x30000

/-- SMT-LIB 2.6 character code point (`Fin 0x30000`, including surrogates `0xD800..0xDFFF`). -/
public abbrev SmtChar : Type := Fin 0x30000

/-- SMT-LIB 2.6 string value (`Value (.seq .char)` = `List SmtChar`). -/
public abbrev SmtString : Type := List SmtChar

/-- SMT-LIB 2.6 regular language value (predicate on `SmtString`). -/
public abbrev SmtRegLan : Type := SmtString → Prop

namespace SmtChar

/-- Code point `0` (`U+0000`). -/
@[expose] public def zero : SmtChar := ⟨0, by decide⟩

/-- True iff `c` lies in the UTF-16 surrogate block `0xD800..0xDFFF`
(valid in SMT-LIB 2.6 `Char`, excluded from Lean's `Char`). -/
@[expose] public def isSurrogate (c : SmtChar) : Bool :=
  decide (0xD800 ≤ c.val ∧ c.val ≤ 0xDFFF)

/-- Partial constructor from a natural number code point (`< 0x30000`). -/
@[expose] public def ofNat? (n : Nat) : Option SmtChar :=
  if h : n < 0x30000 then some ⟨n, h⟩ else none

/-- Partial constructor from an integer code point (`0 ≤ n < 0x30000`, for `str.from_code`). -/
@[expose] public def ofInt? (n : Int) : Option SmtChar :=
  if 0 ≤ n then ofNat? n.toNat else none

/-- Total embedding from a Lean `Char` whose scalar value lies in planes `0..2` (`< 0x30000`). -/
@[expose] public def ofChar (c : Char) (h : c.toNat < 0x30000) : SmtChar :=
  ⟨c.toNat, h⟩

/-- Partial embedding from an arbitrary Lean `Char` into `SmtChar`. -/
@[expose] public def ofChar? (c : Char) : Option SmtChar :=
  if h : c.toNat < 0x30000 then some ⟨c.toNat, h⟩ else none

/-- Partial inverse mapping a non-surrogate `SmtChar` back to Lean's `Char`. -/
@[expose] public def toChar? (c : SmtChar) : Option Char :=
  if h : Nat.isValidChar c.val then some (Char.ofNatAux c.val h) else none

/-- Partial embedding from a list of Lean `Char`s whose characters all lie in planes `0..2`. -/
@[expose] public def ofCharList? : List Char → Option SmtString
  | [] => some []
  | c :: cs =>
    match ofChar? c with
    | none => none
    | some sc =>
      match ofCharList? cs with
      | none => none
      | some rest => some (sc :: rest)

/-- Partial embedding from a Lean `String` whose characters all lie in planes `0..2`. -/
@[expose] public def ofString? (s : String) : Option SmtString :=
  ofCharList? s.toList

public theorem ofNat?_eq_some_iff {n : Nat} {c : SmtChar} :
    ofNat? n = some c ↔ c.val = n := by
  unfold ofNat?
  split
  · rename_i h
    constructor
    · intro heq
      cases heq
      rfl
    · intro hval
      exact congrArg some (Fin.ext hval.symm)
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hval; exfalso; exact h (hval ▸ c.isLt)

public theorem ofChar_inj {c₁ c₂ : Char} {h₁ : c₁.toNat < 0x30000} {h₂ : c₂.toNat < 0x30000}
    (h : ofChar c₁ h₁ = ofChar c₂ h₂) : c₁ = c₂ := by
  have hval : c₁.toNat = c₂.toNat := congrArg (fun x : SmtChar => x.val) h
  exact Char.ext (UInt32.toNat_inj.mp hval)

public theorem ofChar?_eq_some_iff {c : Char} {s : SmtChar} :
    ofChar? c = some s ↔ ∃ h : c.toNat < 0x30000, s = ofChar c h := by
  unfold ofChar?
  split
  · rename_i h
    constructor
    · intro heq; cases heq; exact ⟨h, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  · rename_i h
    constructor
    · intro heq; cases heq
    · rintro ⟨hc, _⟩; exact (h hc).elim

private theorem char_valid_toNat (c : Char) : Nat.isValidChar c.toNat :=
  c.valid

public theorem toChar?_ofChar (c : Char) (h : c.toNat < 0x30000) :
    toChar? (ofChar c h) = some c := by
  unfold toChar? ofChar
  have hv : Nat.isValidChar c.toNat := char_valid_toNat c
  simp only [hv, dite_true]
  apply congrArg some
  apply Char.ext
  apply UInt32.toNat_inj.mp
  change (Char.ofNatAux c.toNat hv).toNat = c.toNat
  rfl

public theorem ofChar?_toChar? {s : SmtChar} {c : Char} (h : toChar? s = some c) :
    ofChar? c = some s := by
  unfold toChar? at h
  split at h
  · rename_i hv
    cases h
    have htoNat : (Char.ofNatAux s.val hv).toNat = s.val := rfl
    unfold ofChar?
    have hlt : (Char.ofNatAux s.val hv).toNat < 0x30000 := by
      rw [htoNat]; exact s.isLt
    simp only [hlt, dite_true]
    exact congrArg some (Fin.ext htoNat)
  · cases h

public theorem ofChar_not_surrogate (c : Char) (h : c.toNat < 0x30000) :
    (ofChar c h).isSurrogate = false := by
  unfold isSurrogate ofChar
  have hv : c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 := char_valid_toNat c
  simp only [decide_eq_false_iff_not, not_and]
  omega

public theorem toChar?_none_of_surrogate {c : SmtChar} (hs : c.isSurrogate = true) :
    toChar? c = none := by
  unfold isSurrogate at hs
  simp only [decide_eq_true_eq] at hs
  unfold toChar?
  have hnv : ¬ Nat.isValidChar c.val := by
    unfold Nat.isValidChar
    omega
  simp [hnv]

/-- Witness that UTF-16 surrogates (e.g. `U+D800`) are valid `SmtChar` values. -/
public theorem surrogate_witness : ∃ c : SmtChar, c.isSurrogate = true :=
  ⟨⟨0xD800, by decide⟩, by decide⟩

end SmtChar

/-! ## Sort-Indexed Value Domain -/

/-- Sort-indexed semantic domain `Value R U D : SmtSort → Type`.
Parameterised by:
- `R : Type` — carrier of `SmtSort.real` (equipped with `[RealField R]` in models),
- `U : Nat → Type` — carriers of uninterpreted sorts (`SmtSort.usort id`),
- `D : Nat → Type` — carriers of abstract datatype sorts (`SmtSort.dt id`).

`SmtSort.bool` denotes `Prop` directly, so every sort's equality is Lean `=`. -/
public abbrev Value (R : Type) (U : Nat → Type) (D : Nat → Type) : SmtSort → Type
  | .bool      => Prop
  | .int       => Int
  | .real      => R
  | .bv w      => BitVec w
  | .array i e => Value R U D i → Value R U D e
  | .usort id  => U id
  | .seq e     => List (Value R U D e)
  | .char      => SmtChar
  | .regLan    => SmtRegLan
  | .dt id     => D id

/-- Curried semantic type of a first-order function symbol with domain `dom` and codomain `cod`. -/
public abbrev FunVal (R : Type) (U D : Nat → Type) : List SmtSort → SmtSort → Type
  | [],      cod => Value R U D cod
  | a :: as, cod => Value R U D a → FunVal R U D as cod

/-- Heterogeneous argument tuple matching a function domain `dom : List SmtSort`. -/
public inductive ArgsVal (R : Type) (U D : Nat → Type) : List SmtSort → Type where
  | nil : ArgsVal R U D []
  | cons {σ : SmtSort} {σs : List SmtSort} :
      Value R U D σ → ArgsVal R U D σs → ArgsVal R U D (σ :: σs)

namespace FunVal

/-- Apply a curried function value `FunVal` to a matching argument tuple `ArgsVal`. -/
@[expose] public def apply {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    FunVal R U D dom cod → ArgsVal R U D dom → Value R U D cod
  | [],     _, v, .nil       => v
  | _ :: _, _, f, .cons x xs => apply (f x) xs

/-- Convert an uncurried function over `ArgsVal` into a curried `FunVal`. -/
@[expose] public def curry {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    (ArgsVal R U D dom → Value R U D cod) → FunVal R U D dom cod
  | [],     _, f => f .nil
  | _ :: _, _, f => fun x => curry (fun xs => f (.cons x xs))

/-- Convert a curried `FunVal` into an uncurried function over `ArgsVal`. -/
@[expose] public def uncurry {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    (f : FunVal R U D dom cod) (args : ArgsVal R U D dom) : Value R U D cod :=
  apply f args

/-- Constant curried function returning `v` regardless of arguments. -/
@[expose] public def const {R : Type} {U D : Nat → Type} :
    (dom : List SmtSort) → {cod : SmtSort} → Value R U D cod → FunVal R U D dom cod
  | [],     _, v => v
  | _ :: t, _, v => fun _ => const t v

public theorem apply_curry {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    (f : ArgsVal R U D dom → Value R U D cod) → (args : ArgsVal R U D dom) →
    apply (curry f) args = f args
  | [],     _, _, .nil       => rfl
  | _ :: _, _, f, .cons x xs => apply_curry (fun ys => f (.cons x ys)) xs

public theorem curry_uncurry {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} → (f : FunVal R U D dom cod) →
    curry (uncurry f) = f
  | [],     _, _ => rfl
  | _ :: _, _, f => funext fun x => curry_uncurry (f x)

public theorem apply_const {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} → (v : Value R U D cod) → (args : ArgsVal R U D dom) →
    apply (const dom v) args = v
  | [],     _, _, .nil       => rfl
  | _ :: _, _, v, .cons _ xs => apply_const v xs

public theorem apply_congr {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    {f g : FunVal R U D dom cod} {a b : ArgsVal R U D dom}
    (hf : f = g) (ha : a = b) : apply f a = apply g b := by
  subst hf; subst ha; rfl

public theorem ext {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} → {f g : FunVal R U D dom cod} →
    (∀ args : ArgsVal R U D dom, apply f args = apply g args) → f = g
  | [],     _, _, _, h => h .nil
  | _ :: _, _, _, _, h => funext fun x => ext fun xs => h (.cons x xs)

end FunVal

/-! ## Nonemptiness, Computable Defaults, and Two-Valuedness of `Bool` -/

namespace Value

/-- Every SMT-LIB 2.6 sort denotes a nonempty type whenever `R`, `U`, and `D` are nonempty
(computable / choice-free witness). -/
public theorem nonempty (R : Type) [RealField R] (U D : Nat → Type)
    (hU : ∀ id, Nonempty (U id)) (hD : ∀ id, Nonempty (D id)) :
    ∀ σ : SmtSort, Nonempty (Value R U D σ)
  | .bool      => ⟨True⟩
  | .int       => ⟨0⟩
  | .real      => ⟨(0 : R)⟩
  | .bv w      => ⟨BitVec.zero w⟩
  | .array _ e =>
      (nonempty R U D hU hD e).elim fun v => ⟨fun _ => v⟩
  | .usort id  => hU id
  | .seq _     => ⟨[]⟩
  | .char      => ⟨SmtChar.zero⟩
  | .regLan    => ⟨fun _ => False⟩
  | .dt id     => hD id

/-- Computable default value at every sort given inhabitants for `U` and `D`. -/
@[expose] public def defaultOf (R : Type) [RealField R] (U D : Nat → Type)
    (uDef : ∀ id, U id) (dDef : ∀ id, D id) (σ : SmtSort) : Value R U D σ :=
  -- Wrap the `SmtSort` match in `ULift.{0}` (zero-cost trivial struct) so LCNF gives the
  -- `cases` and `defaultOf._redArg` return type `lcAny`/`tobj` instead of `◾` (`lcErased`).
  let r : ULift.{0} (Value R U D σ) :=
    match σ with
    | .bool      => ⟨False⟩
    | .int       => ⟨0⟩
    | .real      => ⟨(0 : R)⟩
    | .bv w      => ⟨BitVec.zero w⟩
    | .array _ e => ⟨fun _ => defaultOf R U D uDef dDef e⟩
    | .usort id  => ⟨uDef id⟩
    | .seq _     => ⟨[]⟩
    | .char      => ⟨SmtChar.zero⟩
    | .regLan    => ⟨fun _ => False⟩
    | .dt id     => ⟨dDef id⟩
  r.down

/-- Classical two-valuedness of `Value R U D .bool = Prop` (`propext` + `Classical.em`). -/
public theorem bool_eq_true_or_false (p : Prop) : p = True ∨ p = False := by
  cases Classical.em p with
  | inl hp  => exact Or.inl (propext ⟨fun _ => trivial, fun _ => hp⟩)
  | inr hnp => exact Or.inr (propext ⟨hnp, False.elim⟩)

/-- Equality at `SmtSort.bool` coincides with logical biconditional (`propext`). -/
public theorem bool_eq_iff (p q : Prop) : (p = q) ↔ (p ↔ q) :=
  ⟨fun h => h ▸ Iff.rfl, propext⟩

public theorem bool_ne_true_iff (p : Prop) : p ≠ True ↔ p = False := by
  cases bool_eq_true_or_false p with
  | inl h => subst h; simp
  | inr h => subst h; simp

public theorem bool_ne_false_iff (p : Prop) : p ≠ False ↔ p = True := by
  cases bool_eq_true_or_false p with
  | inl h => subst h; simp
  | inr h => subst h; simp

/-- Cardinality of `SmtSort.bool` is `2`: among any three propositions, two are equal. -/
public theorem bool_card_two (p q r : Prop) : p = q ∨ p = r ∨ q = r := by
  rcases bool_eq_true_or_false p with hp | hp <;>
  rcases bool_eq_true_or_false q with hq | hq <;>
  rcases bool_eq_true_or_false r with hr | hr <;>
  simp [hp, hq, hr]

end Value

end LeanQbe.T.Examples.Cpc.SmtLib2
