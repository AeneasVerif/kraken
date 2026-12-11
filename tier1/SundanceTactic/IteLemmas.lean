/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.BitVec.Lemmas

/-!
# Lemmas for reifying `if-then-else` in `by sundance` (`SundanceTactic/IteLemmas.lean`)

The reifier (`SundanceTactic.Reify`) proves the node semantics of `ite`, `dite`, `cond`, `max` and
`min` from `ite_eq_left`/`ite_eq_right`, `dite_eq_left`/`dite_eq_right` and the lemmas below,
which take the term apart into a condition and two branches.
-/

set_option autoImplicit false

universe u

namespace SundanceTactic

public theorem cond_pos_of {α : Sort u} {b : Bool} {x y : α} (h : b = true) : cond b x y = x := by
  subst h; rfl

public theorem cond_neg_of {α : Sort u} {b : Bool} {x y : α} (h : ¬ b = true) :
    cond b x y = y := by
  cases b
  · rfl
  · exact absurd rfl h

public theorem cond_decide_pos {α : Sort u} {p : Prop} {inst : Decidable p} {x y : α} (h : p) :
    cond (@decide p inst) x y = x := by
  rw [decide_eq_true h]; rfl

public theorem cond_decide_neg {α : Sort u} {p : Prop} {inst : Decidable p} {x y : α} (h : ¬ p) :
    cond (@decide p inst) x y = y := by
  rw [decide_eq_false h]; rfl

public theorem int_le_ge_of_eq {x y : Int} (h : x = y) : x ≤ y ∧ y ≤ x := by
  subst h; exact ⟨Int.le_refl x, Int.le_refl x⟩

public theorem int_max_pos {a b : Int} (h : a ≤ b) : max a b = b := Int.max_eq_right h

public theorem int_max_neg {a b : Int} (h : ¬ a ≤ b) : max a b = a :=
  Int.max_eq_left (Int.le_of_lt (Int.lt_of_not_ge h))

public theorem int_min_pos {a b : Int} (h : a ≤ b) : min a b = a := Int.min_eq_left h

public theorem int_min_neg {a b : Int} (h : ¬ a ≤ b) : min a b = b :=
  Int.min_eq_right (Int.le_of_lt (Int.lt_of_not_ge h))

public theorem bv_max_pos {w : Nat} {a b : BitVec w} (h : a ≤ b) : max a b = b := by
  rw [BitVec.max_def, ite_eq_left h]

public theorem bv_max_neg {w : Nat} {a b : BitVec w} (h : ¬ a ≤ b) : max a b = a := by
  rw [BitVec.max_def, ite_eq_right h]

public theorem bv_min_pos {w : Nat} {a b : BitVec w} (h : a ≤ b) : min a b = a := by
  rw [BitVec.min_def, ite_eq_left h]

public theorem bv_min_neg {w : Nat} {a b : BitVec w} (h : ¬ a ≤ b) : min a b = b := by
  rw [BitVec.min_def, ite_eq_right h]

end SundanceTactic
