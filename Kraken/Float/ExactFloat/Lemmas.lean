/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactFloat

/-!
# ExactFloat.Lemmas: Equational Characterizations & Bounds for `ExactFloat`

Theorem-only reasoning library for the zero-dependency all-finite `ExactFloat` model.
-/

public section

namespace ExactFloat

open Float.Model Format

variable {f : Format} {q : Rat} {a b c r : ExactFloat f}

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

theorem convert_eq_some_iff {src dst : Format} {a : ExactFloat src} {r : ExactFloat dst} :
    a.convert dst = some r ↔ r.val = a.val := ofRat?_eq_some_iff

theorem sqrt_eq_some_iff : a.sqrt = some r ↔ 0 ≤ r.val ∧ r.val * r.val = a.val := by
  rw [← exactRatSqrt?_eq_some_iff]; cases r; grind [sqrt, ofRat?]

section
variable {signed : Bool} {w} {a : ExactFloat f} {r : BitVec w}

theorem toInt?_eq_some_iff : a.toInt? signed w = some r ↔
    ∃ t : Int, (t : Rat) = a.val ∧ InRange signed w t ∧ r = BitVec.ofInt w t := by
  grind [toInt?, Rat.floor_intCast]

theorem toIntTrunc?_eq_some_iff : a.toIntTrunc? signed w = some r ↔
    InRange signed w (ratTrunc a.val) ∧ r = BitVec.ofInt w (ratTrunc a.val) := by
  grind [toIntTrunc?]
end

private theorem zpow_le {a b : Nat} {x y : Int} (h : a ≤ b) (he : x ≤ y) :
    (a : Rat) * 2 ^ x ≤ (b : Rat) * 2 ^ y := by
  rw [show y = (y - x).toNat + x by omega, Rat.zpow_add (by decide), ← Rat.mul_assoc,
    Rat.zpow_natCast]
  exact Rat.mul_le_mul_of_nonneg_right
    (mod_cast Nat.le_trans h (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    (Rat.zpow_nonneg (by decide))

private theorem abs_zpow {m e : Int} :
    ((m : Rat) * 2 ^ e).abs = (m.natAbs : Rat) * 2 ^ e := by
  cases m <;> (try rw [Int.negSucc_eq, Rat.intCast_neg, Rat.neg_mul, Rat.abs_neg]) <;>
    exact Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.zpow_nonneg (by decide)))

section
variable (a : ExactFloat f)

theorem val_neg : a.neg.val = -a.val := rfl

theorem val_abs : a.abs.val = a.val.abs := by grind [abs, neg, Rat.abs]

theorem zero_or_minSubnormal_le_abs : a.val = 0 ∨ minSubnormal f ≤ a.val.abs := by
  have ⟨m, _, _, he, _, hq⟩ := a.exact
  by_cases m = 0
  · simp_all
  · right; simpa [hq, abs_zpow, minSubnormal] using zpow_le (a := 1) (by omega) he

theorem abs_le_maxFinite : a.val.abs ≤ maxFinite f :=
  let ⟨m, _, h, _, he, hq⟩ := a.exact
  hq.symm ▸ abs_zpow.symm ▸ zpow_le (by omega) he
end

/-- `1` is always representable in every IEEE `Format` (since `f.he : 2 ≤ f.exponentBits`). -/
theorem one_representable (f : Format) : Representable f 1 := by
  let k := f.mantissaBitsWithoutImplicit
  refine ⟨2 ^ k, -k, ?_, ?_, ?_,
    by simp [← Rat.zpow_natCast, ← Rat.zpow_add, Int.add_right_neg]⟩ <;>
    grind [minQExp, maxQExp, minExponent, exponentBias, mantissaBits, f.he, Nat.pow_succ,
      Nat.two_pow_pos, Nat.two_pow_pos (f.exponentBits - 2), Int.natAbs_pow]

@[expose] def one (f : Format) : ExactFloat f := ⟨1, one_representable f⟩

end ExactFloat

end
