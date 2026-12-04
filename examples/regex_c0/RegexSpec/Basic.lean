module

/-!
# `RegexSpec.Basic`: extended regular expressions over Unicode code points

The trusted part of the regex tactic is this file's semantics: `RE.lang`, a language over
`List Char` defined by structure, with no reference to derivatives or automata.

* `RE` has the empty language, `ε`, code-point ranges, concatenation, union, intersection,
  complement and Kleene star (the extended regexes of Z3's `seq` theory).
* `RE.nullable` decides `r.lang []` (`nullable_iff`).
* `RE.deriv n r` is the Brzozowski derivative by the code point `n`; for a character `c`,
  `(r.deriv c.toNat).lang w ↔ r.lang (c :: w)` (`lang_deriv`).
* `RE.matchesCodes` iterates derivatives along a string and decides membership
  (`matchesCodes_iff`).
-/

set_option autoImplicit false

namespace RegexSpec

@[expose] public section

/-- Extended regular expressions; `range lo hi` matches one character `c` with
`lo ≤ c.toNat ≤ hi`. -/
inductive RE where
  | empty
  | eps
  | range (lo hi : Nat)
  | cat (a b : RE)
  | alt (a b : RE)
  | inter (a b : RE)
  | compl (a : RE)
  | star (a : RE)
  deriving DecidableEq, Repr, Inhabited

/-- Languages over Unicode characters. -/
abbrev Lang := List Char → Prop

/-- Kleene star of a language. -/
inductive Star (L : Lang) : Lang
  | nil : Star L []
  | cons {u v : List Char} : L u → Star L v → Star L (u ++ v)

/-- The language of a regular expression. -/
def RE.lang : RE → Lang
  | .empty, _ => False
  | .eps, w => w = []
  | .range lo hi, w => ∃ c : Char, w = [c] ∧ lo ≤ c.toNat ∧ c.toNat ≤ hi
  | .cat a b, w => ∃ u v, w = u ++ v ∧ a.lang u ∧ b.lang v
  | .alt a b, w => a.lang w ∨ b.lang w
  | .inter a b, w => a.lang w ∧ b.lang w
  | .compl a, w => ¬ a.lang w
  | .star a, w => Star a.lang w

/-- Does the language contain the empty word? -/
def RE.nullable : RE → Bool
  | .empty => false
  | .eps => true
  | .range _ _ => false
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .inter a b => a.nullable && b.nullable
  | .compl a => !a.nullable
  | .star _ => true

/-- Brzozowski derivative by the code point `n` (no simplification). -/
def RE.deriv (n : Nat) : RE → RE
  | .empty => .empty
  | .eps => .empty
  | .range lo hi => if lo ≤ n ∧ n ≤ hi then .eps else .empty
  | .cat a b => if a.nullable then .alt (.cat (a.deriv n) b) (b.deriv n) else .cat (a.deriv n) b
  | .alt a b => .alt (a.deriv n) (b.deriv n)
  | .inter a b => .inter (a.deriv n) (b.deriv n)
  | .compl a => .compl (a.deriv n)
  | .star a => .cat (a.deriv n) (.star a)

/-- Membership of a string of code points, by iterated derivatives. -/
def RE.matchesCodes (r : RE) : List Nat → Bool
  | [] => r.nullable
  | n :: ns => (r.deriv n).matchesCodes ns

/-- Language equivalence. -/
def RE.Equiv (a b : RE) : Prop := ∀ w, a.lang w ↔ b.lang w

end

/-! ## Nullability -/

public theorem nullable_iff (r : RE) : r.nullable = true ↔ r.lang [] := by
  induction r with
  | empty => simp [RE.nullable, RE.lang]
  | eps => simp [RE.nullable, RE.lang]
  | range lo hi => simp [RE.nullable, RE.lang]
  | cat a b iha ihb =>
    simp only [RE.nullable, Bool.and_eq_true, iha, ihb, RE.lang]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨[], [], rfl, ha, hb⟩
    · rintro ⟨u, v, h, ha, hb⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      exact ⟨ha, hb⟩
  | alt a b iha ihb => simp [RE.nullable, RE.lang, iha, ihb]
  | inter a b iha ihb => simp [RE.nullable, RE.lang, iha, ihb]
  | compl a iha => simp [RE.nullable, RE.lang, ← iha]
  | star a => simpa [RE.nullable, RE.lang] using Star.nil

public theorem not_lang_nil_of_nullable_false {r : RE} (h : r.nullable = false) : ¬ r.lang [] :=
  fun hl => by rw [(nullable_iff r).mpr hl] at h; cases h

/-! ## Derivatives -/

private theorem star_cons_iff (L : Lang) (c : Char) (w : List Char) :
    Star L (c :: w) ↔ ∃ u v, w = u ++ v ∧ L (c :: u) ∧ Star L v := by
  constructor
  · intro h
    generalize hx : c :: w = x at h
    induction h generalizing w with
    | nil => cases hx
    | @cons u v hu hv ih =>
      cases u with
      | nil => exact ih w (by simpa using hx)
      | cons d u =>
        simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨u, v, rfl, hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact Star.cons (u := c :: u) hu hv

private theorem cat_cons_iff (A B : Lang) (c : Char) (w : List Char) :
    (∃ u v, c :: w = u ++ v ∧ A u ∧ B v) ↔
      (A [] ∧ B (c :: w)) ∨ ∃ u v, w = u ++ v ∧ A (c :: u) ∧ B v := by
  constructor
  · rintro ⟨u, v, h, ha, hb⟩
    cases u with
    | nil => exact Or.inl ⟨ha, by simpa using h ▸ hb⟩
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨u, v, rfl, ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨u, v, rfl, ha, hb⟩)
    · exact ⟨[], c :: w, rfl, ha, hb⟩
    · exact ⟨c :: u, v, rfl, ha, hb⟩

/-- **Derivative correctness.** -/
public theorem lang_deriv (r : RE) (c : Char) (w : List Char) :
    (r.deriv c.toNat).lang w ↔ r.lang (c :: w) := by
  induction r generalizing w with
  | empty => simp [RE.deriv, RE.lang]
  | eps => simp [RE.deriv, RE.lang]
  | range lo hi =>
    simp only [RE.deriv]
    split
    · rename_i h
      simp only [RE.lang, List.cons.injEq]
      constructor
      · rintro rfl; exact ⟨c, ⟨rfl, rfl⟩, h⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, _⟩; rfl
    · rename_i h
      simp only [RE.lang, false_iff, not_exists, not_and, List.cons.injEq]
      rintro d ⟨rfl, rfl⟩ h1 h2
      exact h ⟨h1, h2⟩
  | cat a b iha ihb =>
    have key := cat_cons_iff a.lang b.lang c w
    simp only [RE.deriv]
    split
    · rename_i hn
      simp only [RE.lang, iha, ihb]
      rw [key]
      have := (nullable_iff a).mp hn
      constructor
      · rintro (⟨u, v, rfl, ha, hb⟩ | hb)
        · exact Or.inr ⟨u, v, rfl, ha, hb⟩
        · exact Or.inl ⟨this, hb⟩
      · rintro (⟨_, hb⟩ | ⟨u, v, rfl, ha, hb⟩)
        · exact Or.inr hb
        · exact Or.inl ⟨u, v, rfl, ha, hb⟩
    · rename_i hn
      simp only [RE.lang, iha]
      rw [key]
      have hn' : ¬ a.lang [] := fun h => hn ((nullable_iff a).mpr h)
      constructor
      · rintro ⟨u, v, rfl, ha, hb⟩; exact Or.inr ⟨u, v, rfl, ha, hb⟩
      · rintro (⟨ha, _⟩ | ⟨u, v, rfl, ha, hb⟩)
        · exact absurd ha hn'
        · exact ⟨u, v, rfl, ha, hb⟩
  | alt a b iha ihb => simp [RE.deriv, RE.lang, iha, ihb]
  | inter a b iha ihb => simp [RE.deriv, RE.lang, iha, ihb]
  | compl a iha => simp [RE.deriv, RE.lang, iha]
  | star a iha =>
    simp only [RE.deriv, RE.lang, iha]
    rw [star_cons_iff]

/-- **Membership by derivatives.** -/
public theorem matchesCodes_iff (r : RE) (w : List Char) :
    r.matchesCodes (w.map Char.toNat) = true ↔ r.lang w := by
  induction w generalizing r with
  | nil => exact nullable_iff r
  | cons c w ih =>
    simp only [List.map_cons, RE.matchesCodes]
    rw [ih, lang_deriv]

/-! ## Equivalence -/

public theorem RE.Equiv.refl (a : RE) : a.Equiv a := fun _ => Iff.rfl

public theorem RE.Equiv.symm {a b : RE} (h : a.Equiv b) : b.Equiv a := fun w => (h w).symm

public theorem RE.Equiv.trans {a b c : RE} (h1 : a.Equiv b) (h2 : b.Equiv c) : a.Equiv c :=
  fun w => (h1 w).trans (h2 w)

end RegexSpec
