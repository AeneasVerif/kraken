/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactNormalFloat
public import Kraken.Float.ExactFloat.Lemmas

/-!
# ExactNormalFloat.Lemmas: Equational Lemmas & Bounds for `ExactNormalFloat`

Theorem-only reasoning library for the DAZ/FTZ-immune `ExactNormalFloat` model,
including inclusion preservation into all-finite `ExactFloat`.
-/

public section

namespace ExactNormalFloat

open Float.Model Format

variable {f : Format} {q : Rat} {a b c r : ExactNormalFloat f}

@[ext] theorem ext (h : a.val = b.val) : a = b := by
  cases a; cases b; grind

theorem ofRat?_eq_some_iff : ofRat? f q = some r ↔ r.val = q := by
  cases r; grind [ofRat?]

theorem ofRat?_eq_none_iff : ofRat? f q = none ↔ ¬ Representable f q := by
  simp [ofRat?]

theorem exists_ofRat?_eq_some_iff :
    (∃ r, ofRat? f q = some r) ↔ Representable f q := by
  simp [ofRat?]; grind

theorem add_eq_some_iff : a.add b = some r ↔ r.val = a.val + b.val := ofRat?_eq_some_iff
theorem sub_eq_some_iff : a.sub b = some r ↔ r.val = a.val - b.val := ofRat?_eq_some_iff
theorem mul_eq_some_iff : a.mul b = some r ↔ r.val = a.val * b.val := ofRat?_eq_some_iff

theorem div_eq_some_iff : a.div b = some r ↔ b.val ≠ 0 ∧ r.val = a.val / b.val := by
  cases r; grind [div, ofRat?]

theorem fma_eq_some_iff : a.fma b c = some r ↔ r.val = a.val * b.val + c.val := ofRat?_eq_some_iff

theorem sqrt_eq_some_iff : a.sqrt = some r ↔ 0 ≤ r.val ∧ r.val * r.val = a.val := by
  rw [← ExactFloat.exactRatSqrt?_eq_some_iff]; cases r; grind [sqrt, ofRat?]

section
variable {signed : Bool} {w} {a : ExactNormalFloat f} {r : BitVec w}

theorem toInt?_eq_some_iff : a.toInt? signed w = some r ↔
    ∃ t : Int, (t : Rat) = a.val ∧ InRange signed w t ∧ r = BitVec.ofInt w t :=
  ExactFloat.toInt?_eq_some_iff

theorem toIntTrunc?_eq_some_iff : a.toIntTrunc? signed w = some r ↔
    InRange signed w (ratTrunc a.val) ∧ r = BitVec.ofInt w (ratTrunc a.val) :=
  ExactFloat.toIntTrunc?_eq_some_iff
end

section
variable (a : ExactNormalFloat f)

theorem val_neg : a.neg.val = -a.val := rfl

theorem val_abs : a.abs.val = a.val.abs := by grind [abs, neg, Rat.abs]

theorem zero_or_minNormal_le_abs : a.val = 0 ∨ minNormal f ≤ a.val.abs := a.exact.2

theorem abs_le_maxFinite : a.val.abs ≤ maxFinite f := a.toExactFloat.abs_le_maxFinite

theorem toExactFloat_val : a.toExactFloat.val = a.val := rfl
end

/-- `1` is always normal-representable in every IEEE `Format`. -/
theorem one_representable (f : Format) : Representable f 1 := by
  refine ⟨ExactFloat.one_representable f, .inr ?_⟩
  rw [ExactFloat.minNormal, show 1 - (f.exponentBias : Int) = -(f.exponentBias - 1 : Nat)
    by grind [exponentBias, f.he, Nat.pow_succ, Nat.two_pow_pos (f.exponentBits - 2)],
    show (1 : Rat).abs = 1 by decide, Rat.zpow_neg, Rat.zpow_natCast, Rat.le_iff]
  simp; grind [Int.sign_trichotomy, Nat.two_pow_pos]

@[expose] def one (f : Format) : ExactNormalFloat f := ⟨1, one_representable f⟩

private theorem toExact : ofRat? f q = some r → ExactFloat.ofRat? f q = some r.toExactFloat :=
  ExactFloat.ofRat?_eq_some_iff.2 ∘ ofRat?_eq_some_iff.1

theorem toExactFloat_add (h : a.add b = some r) :
    a.toExactFloat.add b.toExactFloat = some r.toExactFloat := toExact h

theorem toExactFloat_sub (h : a.sub b = some r) :
    a.toExactFloat.sub b.toExactFloat = some r.toExactFloat := toExact h

theorem toExactFloat_mul (h : a.mul b = some r) :
    a.toExactFloat.mul b.toExactFloat = some r.toExactFloat := toExact h

theorem toExactFloat_div (h : a.div b = some r) :
    a.toExactFloat.div b.toExactFloat = some r.toExactFloat :=
  ExactFloat.div_eq_some_iff.2 (div_eq_some_iff.1 h)

theorem toExactFloat_fma (h : a.fma b c = some r) :
    a.toExactFloat.fma b.toExactFloat c.toExactFloat = some r.toExactFloat := toExact h

theorem toExactFloat_sqrt (h : a.sqrt = some r) :
    a.toExactFloat.sqrt = some r.toExactFloat :=
  ExactFloat.sqrt_eq_some_iff.2 (sqrt_eq_some_iff.1 h)

section
variable {src dst : Format} {a : ExactNormalFloat src} {r : ExactNormalFloat dst}

theorem convert_eq_some_iff : a.convert dst = some r ↔ r.val = a.val := ofRat?_eq_some_iff

theorem toExactFloat_convert (h : a.convert dst = some r) :
    a.toExactFloat.convert dst = some r.toExactFloat := toExact h
end

end ExactNormalFloat

end
