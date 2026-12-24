/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ArchFloatCore
public import Kraken.Float.X64ParamFloat
public import Kraken.Float.AArch64ParamFloat
public import Kraken.Float.RV64GCParamFloat
public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.NondetExactBridge

/-!
# IntervalArith: Hardware-Accelerated Outward-Rounded Interval Arithmetic (`RDN` / `RUP`)

Outward-rounded interval arithmetic over `ArchFloatCore`, `X64ParamFloat`, `AArch64ParamFloat`,
and `RV64GCParamFloat`, plus an `RNEPortaFloat` separation counterexample on `F32`.
-/

@[expose] public section

namespace IntervalArith

open Float.Model (Format)
open ArchFloatCore NondetExactBridge
open NondetFloatCore (Bits F32 Val Ideal WP Representable maxFinite minNormal)

/-! ## Section 1: Interval Carrier & Containment -/

/-- A floating-point interval `[lo, hi]` in IEEE format `f`. -/
structure Interval (f : Format) where
  lo : Bits f
  hi : Bits f
  deriving DecidableEq, Inhabited, Repr

/-- Lower-bound relation `v ≤ x` (`-∞ ≤ x`; `NaN`/`+∞` are never `≤ x`). -/
def valLeRat (v : Val) (x : Rat) : Prop :=
  match v with | .nan => False | .inf s => s = true | .fin _ q => q ≤ x

/-- Upper-bound relation `x ≤ v` (`x ≤ +∞`; `NaN`/`-∞` are never `≥ x`). -/
def ratLeVal (x : Rat) (v : Val) : Prop :=
  match v with | .nan => False | .inf s => s = false | .fin _ q => x ≤ q

/-- Rational containment `x ∈ I`: neither endpoint is `NaN`, and `I.lo ≤ x ≤ I.hi`. -/
def InInterval {f : Format} (I : Interval f) (x : Rat) : Prop :=
  valLeRat I.lo.val x ∧ ratLeVal x I.hi.val

/-- Both endpoints of `I` are finite floating-point numbers. -/
def FiniteInterval {f : Format} (I : Interval f) : Prop :=
  (∃ l : Rat, I.lo.toRat? = some l) ∧ (∃ u : Rat, I.hi.toRat? = some u)

/-- Exact square-root enclosure for `√x` (`x ≥ 0`) purely in `Rat`. -/
def SqrtInInterval {f : Format} (I : Interval f) (x : Rat) : Prop :=
  (∃ s l, I.lo.val = .fin s l ∧ 0 ≤ l ∧ l * l ≤ x) ∧
  (I.hi.val = .inf false ∨ ∃ s u, I.hi.val = .fin s u ∧ 0 ≤ u ∧ x ≤ u * u)

private theorem rat_le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have := Rat.mul_le_mul_of_nonneg_left (show b ≤ a by grind) hb
    have := Rat.mul_lt_mul_of_pos_right (show b < a by grind) (show 0 < a by grind)
    grind

theorem sqrtInInterval_imp_inInterval {f : Format} {I : Interval f} {x y : Rat}
    (hI : SqrtInInterval I x) (hy : 0 ≤ y) (hsq : y * y = x) : InInterval I y := by
  rcases hI with ⟨⟨_, _, hlo, _, hlsq⟩, hinf | ⟨_, _, hhi, hu0, husq⟩⟩
  · exact ⟨by simp only [valLeRat, hlo]; exact rat_le_of_sq_le hy (hsq.symm ▸ hlsq),
      by simp [ratLeVal, hinf]⟩
  · exact ⟨by simp only [valLeRat, hlo]; exact rat_le_of_sq_le hy (hsq.symm ▸ hlsq),
      by simp only [ratLeVal, hhi]; exact rat_le_of_sq_le hu0 (hsq ▸ husq)⟩

private theorem isNaN_false_of_ne_nan {f : Format} {a : Bits f} (h : a.val ≠ .nan) :
    a.isNaN = false := by
  rw [Bool.eq_false_iff, ne_eq, bits_isNaN_iff_val_eq_nan]; exact h

private theorem valLeRat_ne_nan {v : Val} {x : Rat} (h : valLeRat v x) : v ≠ .nan :=
  fun hnan => by simp [valLeRat, hnan] at h

private theorem ratLeVal_ne_nan {v : Val} {x : Rat} (h : ratLeVal x v) : v ≠ .nan :=
  fun hnan => by simp [ratLeVal, hnan] at h

theorem valLeRat_not_nan {f : Format} {a : Bits f} {x : Rat} (h : valLeRat a.val x) :
    a.isNaN = false := isNaN_false_of_ne_nan (valLeRat_ne_nan h)

theorem ratLeVal_not_nan {f : Format} {a : Bits f} {x : Rat} (h : ratLeVal x a.val) :
    a.isNaN = false := isNaN_false_of_ne_nan (ratLeVal_ne_nan h)

theorem inInterval_not_nan {f : Format} {I : Interval f} {x : Rat} (h : InInterval I x) :
    I.lo.isNaN = false ∧ I.hi.isNaN = false :=
  ⟨valLeRat_not_nan h.1, ratLeVal_not_nan h.2⟩

theorem valLeRat_mono {v : Val} {x y : Rat} (h : valLeRat v x) (hxy : x ≤ y) : valLeRat v y := by
  cases v <;> simp [valLeRat] at h ⊢ <;> grind

theorem ratLeVal_mono {v : Val} {x y : Rat} (h : ratLeVal y v) (hxy : x ≤ y) : ratLeVal x v := by
  cases v <;> simp [ratLeVal] at h ⊢ <;> grind

private theorem bits_neg_val {f : Format} (a : Bits f) :
    a.neg.val = match a.val with
      | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q) := by
  have ⟨hs, he, hm⟩ := bits_neg_fields a
  unfold Bits.val; rw [hs, he, hm]; split
  · split <;> rfl
  · cases a.sign <;> simp

private theorem valLeRat_neg {f : Format} {a : Bits f} {x : Rat}
    (h : ratLeVal x a.val) : valLeRat a.neg.val (-x) := by
  rw [bits_neg_val]; cases hv : a.val <;> simp [ratLeVal, valLeRat, hv] at h ⊢ <;> grind

private theorem ratLeVal_neg {f : Format} {a : Bits f} {x : Rat}
    (h : valLeRat a.val x) : ratLeVal (-x) a.neg.val := by
  rw [bits_neg_val]; cases hv : a.val <;> simp [valLeRat, ratLeVal, hv] at h ⊢ <;> grind

/-! ## Section 2: Core Directed-Rounding Lemmas (`ArchFloatCore`) -/

/-- Rounding toward `-∞` (`RDN`) never returns `NaN` and gives `val(r) ≤ q`. -/
theorem roundsMode_rdn_le {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : RoundsMode f .rdn q zs r) : r.isNaN = false ∧ valLeRat r.val q := by
  have hmf := one_lt_maxFinite f; unfold RoundsMode at h
  cases hv : r.val with
  | nan => simp [hv] at h
  | inf s =>
      simp only [hv, SignExact, OverflowsToInf] at h
      exact ⟨isNaN_false_of_ne_nan (by simp [hv]),
        by simp [valLeRat, show s = true by simpa [show q < 0 by grind] using h.1]⟩
  | fin _ _ =>
      simp only [hv] at h
      exact ⟨isNaN_false_of_ne_nan (by simp [hv]), by simp [valLeRat, h.2.2.1]⟩

/-- Rounding toward `+∞` (`RUP`) never returns `NaN` and gives `q ≤ val(r)`. -/
theorem roundsMode_rup_ge {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : RoundsMode f .rup q zs r) : r.isNaN = false ∧ ratLeVal q r.val := by
  have hmf := one_lt_maxFinite f; unfold RoundsMode at h
  cases hv : r.val with
  | nan => simp [hv] at h
  | inf s =>
      simp only [hv, SignExact, OverflowsToInf] at h
      exact ⟨isNaN_false_of_ne_nan (by simp [hv]),
        by simp [ratLeVal, show s = false by
          simpa [show 0 < q by grind, show ¬ q < 0 by grind] using h.1]⟩
  | fin _ _ =>
      simp only [hv] at h
      exact ⟨isNaN_false_of_ne_nan (by simp [hv]), by simp [ratLeVal, h.2.2.1]⟩

/-- Square root rounded toward `-∞` (`RDN`) satisfies `0 ≤ r` and `r² ≤ x`. -/
theorem sqrtRoundsMode_rdn_le {f : Format} {x : Rat} {r : Bits f}
    (h : SqrtRoundsMode f .rdn x r) :
    ∃ rv : Rat, r.val = .fin false rv ∧ 0 ≤ rv ∧ rv * rv ≤ x := by
  unfold SqrtRoundsMode at h
  cases hv : r.val with | fin s _ => cases s <;> simp_all | _ => simp [hv] at h

/-- Square root rounded toward `+∞` (`RUP`) satisfies `0 ≤ r` and `x ≤ r²`. -/
theorem sqrtRoundsMode_rup_ge {f : Format} {x : Rat} {r : Bits f}
    (h : SqrtRoundsMode f .rup x r) :
    ∃ rv : Rat, r.val = .fin false rv ∧ 0 ≤ rv ∧ x ≤ rv * rv := by
  unfold SqrtRoundsMode at h
  cases hv : r.val with | fin s _ => cases s <;> simp_all | _ => simp [hv] at h

/-! ## Section 3: Directed `realizeMode`, Bilinear Corners, & Extended `min`/`max` -/

private theorem realizeMode_mono {f : Format} {rm : Mode} {fl tb : Bool} {defNaN : Bits f}
    {id : Ideal} {P Q : Bits f → Prop}
    (hw : realizeMode f rm fl tb defNaN id P) (hpq : ∀ r, P r → Q r) :
    realizeMode f rm fl tb defNaN id Q := by
  cases id with
  | nan | inf _ => exact hpq _ hw
  | fin _ _ | sqrt _ => exact fun r hr => hpq r (hw r hr)

private theorem rwf_false {f : Format} {rm : Mode} {tb : Bool} {q : Rat} {zs : Option Bool}
    {r : Bits f} : RoundsWithFlush f rm false tb q zs r ↔ RoundsMode f rm q zs r := by
  simp [RoundsWithFlush]

private theorem srwf_false {f : Format} {rm : Mode} {tb : Bool} {x : Rat} {r : Bits f} :
    SqrtRoundsWithFlush f rm false tb x r ↔ SqrtRoundsMode f rm x r := by
  simp [SqrtRoundsWithFlush]

private theorem realizeMode_rdn_add_le {f : Format} {tb : Bool} {defNaN a b : Bits f} {x y : Rat}
    (ha : valLeRat a.val x) (hb : valLeRat b.val y) :
    realizeMode f .rdn false tb defNaN (a.val.add b.val) (fun r => valLeRat r.val (x + y)) := by
  cases hva : a.val <;> cases hvb : b.val <;>
    simp only [valLeRat, Val.add, realizeMode, bits_val_inf, hva, hvb] at ha hb ⊢
  · subst ha hb; simp [bits_val_inf]
  · subst ha; rfl
  · subst hb; rfl
  · exact fun _ hr => valLeRat_mono (roundsMode_rdn_le (rwf_false.mp hr)).2 (by grind)

private theorem realizeMode_rup_add_ge {f : Format} {tb : Bool} {defNaN a b : Bits f} {x y : Rat}
    (ha : ratLeVal x a.val) (hb : ratLeVal y b.val) :
    realizeMode f .rup false tb defNaN (a.val.add b.val) (fun r => ratLeVal (x + y) r.val) := by
  cases hva : a.val <;> cases hvb : b.val <;>
    simp only [ratLeVal, Val.add, realizeMode, bits_val_inf, hva, hvb] at ha hb ⊢
  · subst ha hb; simp [bits_val_inf]
  · subst ha; rfl
  · subst hb; rfl
  · exact fun _ hr => ratLeVal_mono (roundsMode_rup_ge (rwf_false.mp hr)).2 (by grind)

private theorem realizeMode_rdn_mul_le {f : Format} {tb : Bool} {defNaN a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) :
    realizeMode f .rdn false tb defNaN (a.val.mul b.val) (fun r => valLeRat r.val (qa * qb)) := by
  rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]
  exact fun _ hr => (roundsMode_rdn_le (rwf_false.mp hr)).2

private theorem realizeMode_rup_mul_ge {f : Format} {tb : Bool} {defNaN a b : Bits f} {qa qb : Rat}
    (ha : a.toRat? = some qa) (hb : b.toRat? = some qb) :
    realizeMode f .rup false tb defNaN (a.val.mul b.val) (fun r => ratLeVal (qa * qb) r.val) := by
  rw [bits_toRat?_eq_some_iff.mp ha, bits_toRat?_eq_some_iff.mp hb]
  exact fun _ hr => (roundsMode_rup_ge (rwf_false.mp hr)).2

private theorem roundsMode_zero_eq_zero {f : Format} {rm : Mode} {zs : Option Bool} {r : Bits f}
    (hrm : rm = .rdn ∨ rm = .rup) (hr : RoundsMode f rm 0 zs r) : ∃ s, r.val = .fin s 0 := by
  have hmf := one_lt_maxFinite f
  rcases hrm with rfl | rfl <;> unfold RoundsMode at hr <;> cases hv : r.val with
  | nan => simp [hv] at hr
  | inf _ => simp only [hv, OverflowsToInf] at hr; grind
  | fin s rv =>
      simp only [hv] at hr
      have := hr.2.2.2 0 ⟨Bits.zero f false, bits_toRat?_zero f false⟩ Rat.le_refl
      exact ⟨s, by simp [show rv = 0 by grind]⟩

private theorem sign_false_of_val_pos {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (hv : a.val = .fin s q) (hq : 0 < q) : s = false := by
  rw [← bits_val_sign_eq hv]; exact bits_sign_of_toRat?_pos (by simp [Bits.toRat?, hv]) hq

private theorem realizeMode_rdn_sqrt_le {f : Format} {tb : Bool} {defNaN a : Bits f} {x : Rat}
    (h0 : ratLeVal 0 a.val) (ha : valLeRat a.val x) :
    realizeMode f .rdn false tb defNaN a.val.sqrt
      (fun r => ∃ s l, r.val = .fin s l ∧ 0 ≤ l ∧ l * l ≤ x) := by
  cases hva : a.val with
  | nan => simp [valLeRat, hva] at ha
  | inf _ => simp [valLeRat, ratLeVal, hva] at ha h0; grind
  | fin sa qa =>
      simp only [ratLeVal, valLeRat, hva] at h0 ha
      by_cases hq0 : qa = 0
      · subst hq0; simp only [Val.sqrt, ↓reduceIte, realizeMode]
        intro _ hr; obtain ⟨s, hs⟩ := roundsMode_zero_eq_zero (Or.inl rfl) (rwf_false.mp hr)
        exact ⟨s, 0, hs, Rat.le_refl, by simpa using ha⟩
      · have hsa := sign_false_of_val_pos hva (by grind); subst hsa
        simp only [Val.sqrt, hq0, ↓reduceIte, Bool.false_eq_true, realizeMode]
        intro _ hr; obtain ⟨rv, hrv, hrv0, hrvsq⟩ := sqrtRoundsMode_rdn_le (srwf_false.mp hr)
        exact ⟨false, rv, hrv, hrv0, Rat.le_trans hrvsq ha⟩

private theorem realizeMode_rup_sqrt_ge {f : Format} {tb : Bool} {defNaN a : Bits f} {x : Rat}
    (hx0 : 0 ≤ x) (ha : ratLeVal x a.val) :
    realizeMode f .rup false tb defNaN a.val.sqrt
      (fun r => r.val = .inf false ∨ ∃ s u, r.val = .fin s u ∧ 0 ≤ u ∧ x ≤ u * u) := by
  cases hva : a.val with
  | nan => simp [ratLeVal, hva] at ha
  | inf _ => simp only [ratLeVal, hva] at ha; subst ha; simp [Val.sqrt, realizeMode, bits_val_inf]
  | fin sa qa =>
      simp only [ratLeVal, hva] at ha
      by_cases hq0 : qa = 0
      · subst hq0; simp only [Val.sqrt, ↓reduceIte, realizeMode]
        intro _ hr; obtain ⟨s, hs⟩ := roundsMode_zero_eq_zero (Or.inr rfl) (rwf_false.mp hr)
        exact Or.inr ⟨s, 0, hs, Rat.le_refl, by grind⟩
      · have hsa := sign_false_of_val_pos hva (by grind); subst hsa
        simp only [Val.sqrt, hq0, ↓reduceIte, Bool.false_eq_true, realizeMode]
        intro _ hr; obtain ⟨rv, hrv, hrv0, hrvsq⟩ := sqrtRoundsMode_rup_ge (srwf_false.mp hr)
        exact Or.inr ⟨false, rv, hrv, hrv0, Rat.le_trans ha hrvsq⟩

private theorem mul_le_of_bounds {a b c d x y : Rat}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    a * c ≤ x * y ∨ a * d ≤ x * y ∨ b * c ≤ x * y ∨ b * d ≤ x * y := by
  by_cases hy : 0 ≤ y
  · have := Rat.mul_le_mul_of_nonneg_right hx1 hy
    by_cases ha : 0 ≤ a
    · have := Rat.mul_le_mul_of_nonneg_left hy1 ha; exact Or.inl (by grind)
    · have := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ -a by grind)
      exact Or.inr (Or.inl (by grind))
  · have := Rat.mul_le_mul_of_nonneg_right hx2 (show 0 ≤ -y by grind)
    by_cases hb : 0 ≤ b
    · have := Rat.mul_le_mul_of_nonneg_left hy1 hb; exact Or.inr (Or.inr (Or.inl (by grind)))
    · have := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ -b by grind)
      exact Or.inr (Or.inr (Or.inr (by grind)))

/-- Extended-value minimum on `Bits f` (returns `a` if `a < b`, else `b`). -/
def valMin {f : Format} (a b : Bits f) : Bits f :=
  if a.val.cmp b.val == some .lt then a else b

/-- Extended-value maximum on `Bits f` (returns `a` if `a > b`, else `b`). -/
def valMax {f : Format} (a b : Bits f) : Bits f :=
  if a.val.cmp b.val == some .gt then a else b

private theorem valMin_le {f : Format} {a b : Bits f} {x : Rat}
    (ha : a.val ≠ .nan) (hb : b.val ≠ .nan) (h : valLeRat a.val x ∨ valLeRat b.val x) :
    valLeRat (valMin a b).val x := by
  unfold valMin; cases hva : a.val <;> cases hvb : b.val
  all_goals try exact absurd hva ha
  all_goals try exact absurd hvb hb
  all_goals simp only [Val.cmp, valLeRat, hva, hvb] at h ⊢; split <;> grind

private theorem valMax_ge {f : Format} {a b : Bits f} {x : Rat}
    (ha : a.val ≠ .nan) (hb : b.val ≠ .nan) (h : ratLeVal x a.val ∨ ratLeVal x b.val) :
    ratLeVal x (valMax a b).val := by
  unfold valMax; cases hva : a.val <;> cases hvb : b.val
  all_goals try exact absurd hva ha
  all_goals try exact absurd hvb hb
  all_goals simp only [Val.cmp, ratLeVal, hva, hvb] at h ⊢; split <;> grind

private theorem valMin_ne_nan {f : Format} {a b : Bits f} (ha : a.val ≠ .nan) (hb : b.val ≠ .nan) :
    (valMin a b).val ≠ .nan := by unfold valMin; split <;> assumption

private theorem valMax_ne_nan {f : Format} {a b : Bits f} (ha : a.val ≠ .nan) (hb : b.val ≠ .nan) :
    (valMax a b).val ≠ .nan := by unfold valMax; split <;> assumption

/-! ## Section 4: Outward-Rounded Interval Operations (`ArchFloatCore`) -/

/-- Outward-rounded interval addition (`lo` in `RDN`, `hi` in `RUP`) over `ArchFloatCore`. -/
def ivAdd {f : Format} (tb : Bool := false) (defNaN : Bits f := Bits.defaultNaN f false)
    (I J : Interval f) : WP (Interval f) := fun Q =>
  realizeMode f .rdn false tb defNaN (I.lo.val.add J.lo.val) fun lo =>
  realizeMode f .rup false tb defNaN (I.hi.val.add J.hi.val) fun hi => Q ⟨lo, hi⟩

/-- Outward-rounded interval subtraction (`lo = I.lo -_RDN J.hi`, `hi = I.hi -_RUP J.lo`). -/
def ivSub {f : Format} (tb : Bool := false) (defNaN : Bits f := Bits.defaultNaN f false)
    (I J : Interval f) : WP (Interval f) := fun Q =>
  realizeMode f .rdn false tb defNaN (I.lo.val.add J.hi.neg.val) fun lo =>
  realizeMode f .rup false tb defNaN (I.hi.val.add J.lo.neg.val) fun hi => Q ⟨lo, hi⟩

/-- Outward-rounded 4-corner interval multiplication (`min` of 4 `RDN` products, `max` of 4 `RUP`
products) over `ArchFloatCore`. -/
def ivMul {f : Format} (tb : Bool := false) (defNaN : Bits f := Bits.defaultNaN f false)
    (I J : Interval f) : WP (Interval f) := fun Q =>
  let rL := realizeMode f .rdn false tb defNaN
  let rU := realizeMode f .rup false tb defNaN
  rL (I.lo.val.mul J.lo.val) fun l1 => rL (I.lo.val.mul J.hi.val) fun l2 =>
  rL (I.hi.val.mul J.lo.val) fun l3 => rL (I.hi.val.mul J.hi.val) fun l4 =>
  rU (I.lo.val.mul J.lo.val) fun u1 => rU (I.lo.val.mul J.hi.val) fun u2 =>
  rU (I.hi.val.mul J.lo.val) fun u3 => rU (I.hi.val.mul J.hi.val) fun u4 =>
    Q ⟨valMin (valMin l1 l2) (valMin l3 l4), valMax (valMax u1 u2) (valMax u3 u4)⟩

/-- Outward-rounded interval square root (`lo = √_RDN I.lo`, `hi = √_RUP I.hi`). -/
def ivSqrt {f : Format} (tb : Bool := false) (defNaN : Bits f := Bits.defaultNaN f false)
    (I : Interval f) : WP (Interval f) := fun Q =>
  realizeMode f .rdn false tb defNaN I.lo.val.sqrt fun lo =>
  realizeMode f .rup false tb defNaN I.hi.val.sqrt fun hi => Q ⟨lo, hi⟩

/-- Extended values equal up to zero sign (same order predicates and NaN status). -/
private def valEq (u v : Val) : Prop :=
  u = v ∨ ∃ s t q, u = .fin s q ∧ v = .fin t q

private theorem valEq_ne_nan {u v : Val} (h : valEq u v) (hv : v ≠ .nan) : u ≠ .nan := by
  rcases h with rfl | ⟨_, _, _, rfl, _⟩ <;> simp [hv]

private theorem valEq_valLeRat {u v : Val} {x : Rat} (h : valEq u v) :
    valLeRat v x → valLeRat u x := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ <;> simp [valLeRat]

private theorem valEq_ratLeVal {u v : Val} {x : Rat} (h : valEq u v) :
    ratLeVal x v → ratLeVal x u := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ <;> simp [ratLeVal]

private theorem ivMul_core {f : Format} {I J : Interval f} {x y : Rat}
    {mulL mulU minOp maxOp : Bits f → Bits f → WP (Bits f)}
    (hIfin : FiniteInterval I) (hJfin : FiniteInterval J)
    (hI : InInterval I x) (hJ : InInterval J y)
    (hMulL : ∀ a b qa qb Q, a.toRat? = some qa → b.toRat? = some qb →
      (∀ r, valLeRat r.val (qa * qb) → Q r) → mulL a b Q)
    (hMulU : ∀ a b qa qb Q, a.toRat? = some qa → b.toRat? = some qb →
      (∀ r, ratLeVal (qa * qb) r.val → Q r) → mulU a b Q)
    (hMin : ∀ a b Q, a.val ≠ .nan → b.val ≠ .nan →
      (∀ r, valEq r.val (valMin a b).val → Q r) → minOp a b Q)
    (hMax : ∀ a b Q, a.val ≠ .nan → b.val ≠ .nan →
      (∀ r, valEq r.val (valMax a b).val → Q r) → maxOp a b Q) :
    mulL I.lo J.lo fun l1 => mulL I.lo J.hi fun l2 =>
    mulL I.hi J.lo fun l3 => mulL I.hi J.hi fun l4 =>
    minOp l1 l2 fun m12 => minOp l3 l4 fun m34 => minOp m12 m34 fun lo =>
    mulU I.lo J.lo fun u1 => mulU I.lo J.hi fun u2 =>
    mulU I.hi J.lo fun u3 => mulU I.hi J.hi fun u4 =>
    maxOp u1 u2 fun n12 => maxOp u3 u4 fun n34 => maxOp n12 n34 fun hi =>
      InInterval ⟨lo, hi⟩ (x * y) := by
  rcases hIfin with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rcases hJfin with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  have hax : a ≤ x := by simpa [valLeRat, bits_toRat?_eq_some_iff.mp ha] using hI.1
  have hxb : x ≤ b := by simpa [ratLeVal, bits_toRat?_eq_some_iff.mp hb] using hI.2
  have hcy : c ≤ y := by simpa [valLeRat, bits_toRat?_eq_some_iff.mp hc] using hJ.1
  have hyd : y ≤ d := by simpa [ratLeVal, bits_toRat?_eq_some_iff.mp hd] using hJ.2
  refine hMulL _ _ _ _ _ ha hc fun l1 hl1 => hMulL _ _ _ _ _ ha hd fun l2 hl2 =>
    hMulL _ _ _ _ _ hb hc fun l3 hl3 => hMulL _ _ _ _ _ hb hd fun l4 hl4 => ?_
  have hn1 := valLeRat_ne_nan hl1; have hn2 := valLeRat_ne_nan hl2
  have hn3 := valLeRat_ne_nan hl3; have hn4 := valLeRat_ne_nan hl4
  refine hMin _ _ _ hn1 hn2 fun m12 hm12 => hMin _ _ _ hn3 hn4 fun m34 hm34 => ?_
  have hM12 := valEq_ne_nan hm12 (valMin_ne_nan hn1 hn2)
  have hM34 := valEq_ne_nan hm34 (valMin_ne_nan hn3 hn4)
  refine hMin _ _ _ hM12 hM34 fun lo hlo =>
    hMulU _ _ _ _ _ ha hc fun u1 hu1 => hMulU _ _ _ _ _ ha hd fun u2 hu2 =>
    hMulU _ _ _ _ _ hb hc fun u3 hu3 => hMulU _ _ _ _ _ hb hd fun u4 hu4 => ?_
  have hm1 := ratLeVal_ne_nan hu1; have hm2 := ratLeVal_ne_nan hu2
  have hm3 := ratLeVal_ne_nan hu3; have hm4 := ratLeVal_ne_nan hu4
  refine hMax _ _ _ hm1 hm2 fun n12 hn12 => hMax _ _ _ hm3 hm4 fun n34 hn34 => ?_
  have hN12 := valEq_ne_nan hn12 (valMax_ne_nan hm1 hm2)
  have hN34 := valEq_ne_nan hn34 (valMax_ne_nan hm3 hm4)
  refine hMax _ _ _ hN12 hN34 fun hi hhi =>
    ⟨valEq_valLeRat hlo (valMin_le hM12 hM34 ?_), valEq_ratLeVal hhi (valMax_ge hN12 hN34 ?_)⟩
  · rcases mul_le_of_bounds hax hxb hcy hyd with h | h | h | h
    · exact Or.inl (valEq_valLeRat hm12 (valMin_le hn1 hn2 (Or.inl (valLeRat_mono hl1 h))))
    · exact Or.inl (valEq_valLeRat hm12 (valMin_le hn1 hn2 (Or.inr (valLeRat_mono hl2 h))))
    · exact Or.inr (valEq_valLeRat hm34 (valMin_le hn3 hn4 (Or.inl (valLeRat_mono hl3 h))))
    · exact Or.inr (valEq_valLeRat hm34 (valMin_le hn3 hn4 (Or.inr (valLeRat_mono hl4 h))))
  · rcases mul_le_of_bounds (show -b ≤ -x by grind) (show -x ≤ -a by grind) hcy hyd with
      h | h | h | h
    · exact Or.inr (valEq_ratLeVal hn34 (valMax_ge hm3 hm4 (Or.inl (ratLeVal_mono hu3 (by grind)))))
    · exact Or.inr (valEq_ratLeVal hn34 (valMax_ge hm3 hm4 (Or.inr (ratLeVal_mono hu4 (by grind)))))
    · exact Or.inl (valEq_ratLeVal hn12 (valMax_ge hm1 hm2 (Or.inl (ratLeVal_mono hu1 (by grind)))))
    · exact Or.inl (valEq_ratLeVal hn12 (valMax_ge hm1 hm2 (Or.inr (ratLeVal_mono hu2 (by grind)))))

/-- Fundamental theorem of outward-rounded interval addition (`ArchFloatCore`). -/
theorem ivAdd_sound {f : Format} (tb : Bool) (defNaN : Bits f)
    {I J : Interval f} {x y : Rat} (hI : InInterval I x) (hJ : InInterval J y) :
    ivAdd tb defNaN I J (fun K => InInterval K (x + y)) :=
  realizeMode_mono (realizeMode_rdn_add_le hI.1 hJ.1) fun _ hlo =>
    realizeMode_mono (realizeMode_rup_add_ge hI.2 hJ.2) fun _ hhi => ⟨hlo, hhi⟩

/-- Fundamental theorem of outward-rounded interval subtraction (`ArchFloatCore`). -/
theorem ivSub_sound {f : Format} (tb : Bool) (defNaN : Bits f)
    {I J : Interval f} {x y : Rat} (hI : InInterval I x) (hJ : InInterval J y) :
    ivSub tb defNaN I J (fun K => InInterval K (x - y)) := by
  rw [Rat.sub_eq_add_neg]
  exact realizeMode_mono (realizeMode_rdn_add_le hI.1 (valLeRat_neg hJ.2)) fun _ hlo =>
    realizeMode_mono (realizeMode_rup_add_ge hI.2 (ratLeVal_neg hJ.1)) fun _ hhi => ⟨hlo, hhi⟩

/-- Fundamental theorem of outward-rounded 4-corner interval multiplication (`ArchFloatCore`). -/
theorem ivMul_sound {f : Format} (tb : Bool) (defNaN : Bits f)
    {I J : Interval f} {x y : Rat}
    (hIfin : FiniteInterval I) (hJfin : FiniteInterval J)
    (hI : InInterval I x) (hJ : InInterval J y) :
    ivMul tb defNaN I J (fun K => InInterval K (x * y)) :=
  ivMul_core
    (minOp := fun a b Q => Q (valMin a b)) (maxOp := fun a b Q => Q (valMax a b))
    hIfin hJfin hI hJ
    (fun _ _ _ _ _ ha hb hk => realizeMode_mono (realizeMode_rdn_mul_le ha hb) hk)
    (fun _ _ _ _ _ ha hb hk => realizeMode_mono (realizeMode_rup_mul_ge ha hb) hk)
    (fun _ _ _ _ _ hk => hk _ (Or.inl rfl)) (fun _ _ _ _ _ hk => hk _ (Or.inl rfl))

/-- Fundamental theorem of outward-rounded interval square root (`ArchFloatCore`). -/
theorem ivSqrt_sound {f : Format} (tb : Bool) (defNaN : Bits f)
    {I : Interval f} {x : Rat} (hnonneg : ratLeVal 0 I.lo.val) (hI : InInterval I x) :
    ivSqrt tb defNaN I (fun K => SqrtInInterval K x) := by
  have hx0 : 0 ≤ x := by
    have hlo := hI.1
    cases hv : I.lo.val <;> simp [ratLeVal, valLeRat, hv] at hnonneg hlo <;> grind
  exact realizeMode_mono (realizeMode_rdn_sqrt_le hnonneg hI.1) fun _ hlo =>
    realizeMode_mono (realizeMode_rup_sqrt_ge hx0 hI.2) fun _ hhi => ⟨hlo, hhi⟩

/-- Corollary: `ivSqrt` encloses any nonnegative rational square root `y` with `y² = x`. -/
theorem ivSqrt_sound_rat {f : Format} (tb : Bool) (defNaN : Bits f)
    {I : Interval f} {x y : Rat}
    (hnonneg : ratLeVal 0 I.lo.val) (hI : InInterval I x) (hy : 0 ≤ y) (hsq : y * y = x) :
    ivSqrt tb defNaN I (fun K => InInterval K y) :=
  realizeMode_mono (ivSqrt_sound tb defNaN hnonneg hI) fun _ hlo =>
    realizeMode_mono hlo fun _ hhi => sqrtInInterval_imp_inInterval hhi hy hsq

/-! ## Section 5: Concrete Hardware ISA Instantiations (`X64`, `AArch64`, `RV64GC`) -/

/-! ### 5.1 x86-64 SSE/AVX (`X64ParamFloat`) -/

section X64
open X64ParamFloat

/-- x86-64 `MXCSR` config for `RDN` with gradual underflow (`DAZ = FTZ = 0`). -/
def x64CfgRDN : Cfg := { rm := .rdn, daz := false, ftz := false }

/-- x86-64 `MXCSR` config for `RUP` with gradual underflow (`DAZ = FTZ = 0`). -/
def x64CfgRUP : Cfg := { rm := .rup, daz := false, ftz := false }

def x64IvAdd {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  add x64CfgRDN I.lo J.lo fun lo => add x64CfgRUP I.hi J.hi fun hi => Q ⟨lo, hi⟩

def x64IvSub {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  sub x64CfgRDN I.lo J.hi fun lo => sub x64CfgRUP I.hi J.lo fun hi => Q ⟨lo, hi⟩

def x64IvMul {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  let cL := x64CfgRDN; let cU := x64CfgRUP
  mul cL I.lo J.lo fun l1 => mul cL I.lo J.hi fun l2 =>
  mul cL I.hi J.lo fun l3 => mul cL I.hi J.hi fun l4 =>
  min cL l1 l2 fun m12 => min cL l3 l4 fun m34 => min cL m12 m34 fun lo =>
  mul cU I.lo J.lo fun u1 => mul cU I.lo J.hi fun u2 =>
  mul cU I.hi J.lo fun u3 => mul cU I.hi J.hi fun u4 =>
  max cU u1 u2 fun n12 => max cU u3 u4 fun n34 => max cU n12 n34 fun hi => Q ⟨lo, hi⟩

def x64IvSqrt {f : Format} (I : Interval f) : WP (Interval f) := fun Q =>
  sqrt x64CfgRDN I.lo fun lo => sqrt x64CfgRUP I.hi fun hi => Q ⟨lo, hi⟩

private theorem x64_withNaN2 {f : Format} {a b : Bits f} {k : WP (Bits f)} {Q : Bits f → Prop}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hk : k Q) : withNaN [a, b] k Q := by
  simp [withNaN, propagateNaN, List.find?, ha, hb, hk]

private theorem x64_withNaN1 {f : Format} {a : Bits f} {k : WP (Bits f)} {Q : Bits f → Prop}
    (ha : a.isNaN = false) (hk : k Q) : withNaN [a] k Q := by
  simp [withNaN, propagateNaN, List.find?, ha, hk]

theorem x64IvAdd_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    x64IvAdd I J (fun K => InInterval K (x + y)) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI; have ⟨hJlo, hJhi⟩ := inInterval_not_nan hJ
  unfold x64IvAdd add realize; simp only [x64CfgRDN, x64CfgRUP, bits_flush_false]
  exact x64_withNaN2 hIlo hJlo <|
    realizeMode_mono (ivAdd_sound false (defaultNaN f) hI hJ) fun _ => x64_withNaN2 hIhi hJhi

theorem x64IvSub_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    x64IvSub I J (fun K => InInterval K (x - y)) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI; have ⟨hJlo, hJhi⟩ := inInterval_not_nan hJ
  unfold x64IvSub sub realize; simp only [x64CfgRDN, x64CfgRUP, bits_flush_false]
  exact x64_withNaN2 hIlo hJhi <|
    realizeMode_mono (ivSub_sound false (defaultNaN f) hI hJ) fun _ => x64_withNaN2 hIhi hJlo

theorem x64IvMul_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hIfin : FiniteInterval I) (hJfin : FiniteInterval J)
    (hI : InInterval I x) (hJ : InInterval J y) :
    x64IvMul I J (fun K => InInterval K (x * y)) := by
  unfold x64IvMul; dsimp only
  exact ivMul_core hIfin hJfin hI hJ
    (fun _ _ _ _ _ ha hb hk => by
      unfold mul realize; simp only [x64CfgRDN, bits_flush_false]
      exact x64_withNaN2 (bits_isNaN_false_of_toRat? ha) (bits_isNaN_false_of_toRat? hb)
        (realizeMode_mono (realizeMode_rdn_mul_le ha hb) hk))
    (fun _ _ _ _ _ ha hb hk => by
      unfold mul realize; simp only [x64CfgRUP, bits_flush_false]
      exact x64_withNaN2 (bits_isNaN_false_of_toRat? ha) (bits_isNaN_false_of_toRat? hb)
        (realizeMode_mono (realizeMode_rup_mul_ge ha hb) hk))
    (fun _ _ _ _ _ hk => by
      unfold X64ParamFloat.min minMax; simp only [x64CfgRDN, bits_flush_false]
      exact hk _ (Or.inl rfl))
    (fun _ _ _ _ _ hk => by
      unfold X64ParamFloat.max minMax; simp only [x64CfgRUP, bits_flush_false]
      exact hk _ (Or.inl rfl))

theorem x64IvSqrt_sound {f : Format} {I : Interval f} {x : Rat}
    (hnonneg : ratLeVal 0 I.lo.val) (hI : InInterval I x) :
    x64IvSqrt I (fun K => SqrtInInterval K x) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI
  unfold x64IvSqrt sqrt realize; simp only [x64CfgRDN, x64CfgRUP, bits_flush_false]
  exact x64_withNaN1 hIlo <|
    realizeMode_mono (ivSqrt_sound false (defaultNaN f) hnonneg hI) fun _ => x64_withNaN1 hIhi

end X64

/-! ### 5.2 AArch64 Scalar FP (`AArch64ParamFloat`) -/

section AArch64
open AArch64ParamFloat

/-- AArch64 `FPCR` config for `RDN` with gradual underflow (`FZ = FZ16 = 0`). -/
def aarch64CfgRDN (dn : Bool := false) : Cfg :=
  { rm := .rdn, fz := false, fz16 := false, dn := dn }

/-- AArch64 `FPCR` config for `RUP` with gradual underflow (`FZ = FZ16 = 0`). -/
def aarch64CfgRUP (dn : Bool := false) : Cfg :=
  { rm := .rup, fz := false, fz16 := false, dn := dn }

def aarch64IvAdd {f : Format} (dn : Bool := false) (I J : Interval f) : WP (Interval f) := fun Q =>
  fadd (aarch64CfgRDN dn) I.lo J.lo fun lo => fadd (aarch64CfgRUP dn) I.hi J.hi fun hi => Q ⟨lo, hi⟩

def aarch64IvSub {f : Format} (dn : Bool := false) (I J : Interval f) : WP (Interval f) := fun Q =>
  fsub (aarch64CfgRDN dn) I.lo J.hi fun lo => fsub (aarch64CfgRUP dn) I.hi J.lo fun hi => Q ⟨lo, hi⟩

def aarch64IvMul {f : Format} (dn : Bool := false) (I J : Interval f) : WP (Interval f) := fun Q =>
  let cL := aarch64CfgRDN dn; let cU := aarch64CfgRUP dn
  fmul cL I.lo J.lo fun l1 => fmul cL I.lo J.hi fun l2 =>
  fmul cL I.hi J.lo fun l3 => fmul cL I.hi J.hi fun l4 =>
  fmin cL l1 l2 fun m12 => fmin cL l3 l4 fun m34 => fmin cL m12 m34 fun lo =>
  fmul cU I.lo J.lo fun u1 => fmul cU I.lo J.hi fun u2 =>
  fmul cU I.hi J.lo fun u3 => fmul cU I.hi J.hi fun u4 =>
  fmax cU u1 u2 fun n12 => fmax cU u3 u4 fun n34 => fmax cU n12 n34 fun hi => Q ⟨lo, hi⟩

def aarch64IvSqrt {f : Format} (dn : Bool := false) (I : Interval f) : WP (Interval f) := fun Q =>
  fsqrt (aarch64CfgRDN dn) I.lo fun lo => fsqrt (aarch64CfgRUP dn) I.hi fun hi => Q ⟨lo, hi⟩

private theorem aarch64_flushes_false (rm : Mode) (dn : Bool) (f : Format) :
    flushes { rm := rm, fz := false, fz16 := false, dn := dn } f = false := by
  simp [flushes]

private theorem aarch64_withNaN2 {f : Format} {cfg : Cfg}
    {a b : Bits f} {k : WP (Bits f)} {Q : Bits f → Prop}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hk : k Q) : withNaN cfg [a, b] k Q := by
  simp [withNaN, selectNaN, List.find?, Bits.isSNaN, ha, hb, hk]

private theorem aarch64_withNaN1 {f : Format} {cfg : Cfg}
    {a : Bits f} {k : WP (Bits f)} {Q : Bits f → Prop}
    (ha : a.isNaN = false) (hk : k Q) : withNaN cfg [a] k Q := by
  simp [withNaN, selectNaN, List.find?, Bits.isSNaN, ha, hk]

private theorem aarch64_minMax_spec {f : Format} {rm : Mode} {dn max : Bool}
    {a b : Bits f} {Q : Bits f → Prop} (ha : a.val ≠ .nan) (hb : b.val ≠ .nan)
    (hQ : ∀ r : Bits f, valEq r.val (if max then valMax a b else valMin a b).val → Q r) :
    minMax { rm := rm, fz := false, fz16 := false, dn := dn } max a b Q := by
  unfold minMax; simp only [aarch64_flushes_false, bits_flush_false]
  apply aarch64_withNaN2 (isNaN_false_of_ne_nan ha) (isNaN_false_of_ne_nan hb)
  rw [show (if (a.val.cmp b.val == some (if max then Ordering.gt else Ordering.lt)) = true
    then a else b) = (if max then valMax a b else valMin a b) by cases max <;> rfl]
  have hmn : (if max then valMax a b else valMin a b).val ≠ .nan := by
    cases max; exact valMin_ne_nan ha hb; exact valMax_ne_nan ha hb
  cases hv : (if max then valMax a b else valMin a b).val with
  | nan => exact absurd hv hmn
  | inf _ => exact hQ _ (Or.inl rfl)
  | fin s q =>
      by_cases hq : (q == 0) = true
      · simp only [hq, ↓reduceIte]
        exact hQ _ (Or.inr ⟨_, s, 0, bits_val_zero _ _, eq_of_beq hq ▸ hv⟩)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact hQ _ (Or.inl rfl)

theorem aarch64IvAdd_sound {f : Format} (dn : Bool) {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    aarch64IvAdd dn I J (fun K => InInterval K (x + y)) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI; have ⟨hJlo, hJhi⟩ := inInterval_not_nan hJ
  unfold aarch64IvAdd fadd realize
  simp only [aarch64CfgRDN, aarch64CfgRUP, aarch64_flushes_false, bits_flush_false]
  exact aarch64_withNaN2 hIlo hJlo <|
    realizeMode_mono (ivAdd_sound true (defaultNaN f) hI hJ) fun _ => aarch64_withNaN2 hIhi hJhi

theorem aarch64IvSub_sound {f : Format} (dn : Bool) {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    aarch64IvSub dn I J (fun K => InInterval K (x - y)) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI; have ⟨hJlo, hJhi⟩ := inInterval_not_nan hJ
  unfold aarch64IvSub fsub realize
  simp only [aarch64CfgRDN, aarch64CfgRUP, aarch64_flushes_false, bits_flush_false]
  exact aarch64_withNaN2 hIlo hJhi <|
    realizeMode_mono (ivSub_sound true (defaultNaN f) hI hJ) fun _ => aarch64_withNaN2 hIhi hJlo

theorem aarch64IvMul_sound {f : Format} (dn : Bool) {I J : Interval f} {x y : Rat}
    (hIfin : FiniteInterval I) (hJfin : FiniteInterval J)
    (hI : InInterval I x) (hJ : InInterval J y) :
    aarch64IvMul dn I J (fun K => InInterval K (x * y)) := by
  unfold aarch64IvMul; dsimp only
  exact ivMul_core hIfin hJfin hI hJ
    (fun _ _ _ _ _ ha hb hk => by
      unfold fmul realize; simp only [aarch64CfgRDN, aarch64_flushes_false, bits_flush_false]
      exact aarch64_withNaN2 (bits_isNaN_false_of_toRat? ha) (bits_isNaN_false_of_toRat? hb)
        (realizeMode_mono (realizeMode_rdn_mul_le ha hb) hk))
    (fun _ _ _ _ _ ha hb hk => by
      unfold fmul realize; simp only [aarch64CfgRUP, aarch64_flushes_false, bits_flush_false]
      exact aarch64_withNaN2 (bits_isNaN_false_of_toRat? ha) (bits_isNaN_false_of_toRat? hb)
        (realizeMode_mono (realizeMode_rup_mul_ge ha hb) hk))
    (fun _ _ _ ha hb hk => aarch64_minMax_spec (max := false) ha hb hk)
    (fun _ _ _ ha hb hk => aarch64_minMax_spec (max := true) ha hb hk)

theorem aarch64IvSqrt_sound {f : Format} (dn : Bool) {I : Interval f} {x : Rat}
    (hnonneg : ratLeVal 0 I.lo.val) (hI : InInterval I x) :
    aarch64IvSqrt dn I (fun K => SqrtInInterval K x) := by
  have ⟨hIlo, hIhi⟩ := inInterval_not_nan hI
  unfold aarch64IvSqrt fsqrt realize
  simp only [aarch64CfgRDN, aarch64CfgRUP, aarch64_flushes_false, bits_flush_false]
  exact aarch64_withNaN1 hIlo <|
    realizeMode_mono (ivSqrt_sound true (defaultNaN f) hnonneg hI) fun _ => aarch64_withNaN1 hIhi

end AArch64

/-! ### 5.3 RISC-V RV64GC (`RV64GCParamFloat`) -/

section RV64
open RV64GCParamFloat

/-- RISC-V `fcsr.frm` config for `RDN`. -/
def rv64CfgRDN : Cfg := { rm := .rdn }

/-- RISC-V `fcsr.frm` config for `RUP`. -/
def rv64CfgRUP : Cfg := { rm := .rup }

def rv64IvAdd {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  fadd rv64CfgRDN I.lo J.lo fun lo => fadd rv64CfgRUP I.hi J.hi fun hi => Q ⟨lo, hi⟩

def rv64IvSub {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  fsub rv64CfgRDN I.lo J.hi fun lo => fsub rv64CfgRUP I.hi J.lo fun hi => Q ⟨lo, hi⟩

def rv64IvMul {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  fmul rv64CfgRDN I.lo J.lo fun l1 => fmul rv64CfgRDN I.lo J.hi fun l2 =>
  fmul rv64CfgRDN I.hi J.lo fun l3 => fmul rv64CfgRDN I.hi J.hi fun l4 =>
  fmin l1 l2 fun m12 => fmin l3 l4 fun m34 => fmin m12 m34 fun lo =>
  fmul rv64CfgRUP I.lo J.lo fun u1 => fmul rv64CfgRUP I.lo J.hi fun u2 =>
  fmul rv64CfgRUP I.hi J.lo fun u3 => fmul rv64CfgRUP I.hi J.hi fun u4 =>
  fmax u1 u2 fun n12 => fmax u3 u4 fun n34 => fmax n12 n34 fun hi => Q ⟨lo, hi⟩

def rv64IvSqrt {f : Format} (I : Interval f) : WP (Interval f) := fun Q =>
  fsqrt rv64CfgRDN I.lo fun lo => fsqrt rv64CfgRUP I.hi fun hi => Q ⟨lo, hi⟩

private theorem valEq_of_cmp_eq {u v : Val} (h : u.cmp v = some .eq) : valEq u v := by
  cases u with
  | nan => cases h
  | inf s => cases v with
    | nan => cases h
    | inf t => left; simp only [Val.cmp] at h; congr 1; grind
    | fin _ _ => simp only [Val.cmp] at h; grind
  | fin s q => cases v with
    | nan => cases h
    | inf _ => simp only [Val.cmp] at h; grind
    | fin t r => right; simp only [Val.cmp] at h; exact ⟨s, t, q, rfl, by congr 1; grind⟩

private theorem rv64_minMax_spec {f : Format} {max : Bool} {a b : Bits f} {Q : Bits f → Prop}
    (ha : a.val ≠ .nan) (hb : b.val ≠ .nan)
    (hQ : ∀ r : Bits f, valEq r.val (if max then valMax a b else valMin a b).val → Q r) :
    minMax max a b Q := by
  unfold minMax
  simp only [isNaN_false_of_ne_nan ha, isNaN_false_of_ne_nan hb,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  cases hcmp : a.val.cmp b.val with
  | none => cases hva : a.val <;> cases hvb : b.val <;> simp [Val.cmp, hva, hvb] at ha hb hcmp
  | some ord =>
      cases ord with
      | lt | gt => cases max <;> exact hQ _ (by simp [valMin, valMax, hcmp, valEq])
      | eq =>
          rw [show (if max then valMax a b else valMin a b) = b by
            cases max <;> simp [valMin, valMax, hcmp]] at hQ
          have heq := valEq_of_cmp_eq hcmp
          cases hva : a.val with
          | nan => exact absurd hva ha
          | inf _ => exact hQ a (hva ▸ heq)
          | fin _ q =>
              by_cases hq : (q == 0) = true
              · simp only [hq, ↓reduceIte]
                have hq0 := eq_of_beq hq
                apply hQ _
                rcases heq with h | ⟨_, _, _, h1, h2⟩
                · exact Or.inr ⟨_, _, 0, bits_val_zero _ _, by rw [← h, hva, hq0]⟩
                · rw [hva] at h1; cases h1; exact Or.inr ⟨_, _, 0, bits_val_zero _ _, hq0 ▸ h2⟩
              · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact hQ a (hva ▸ heq)

theorem rv64IvAdd_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    rv64IvAdd I J (fun K => InInterval K (x + y)) :=
  ivAdd_sound true (canonicalQNaN f) hI hJ

theorem rv64IvSub_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hI : InInterval I x) (hJ : InInterval J y) :
    rv64IvSub I J (fun K => InInterval K (x - y)) :=
  ivSub_sound true (canonicalQNaN f) hI hJ

theorem rv64IvMul_sound {f : Format} {I J : Interval f} {x y : Rat}
    (hIfin : FiniteInterval I) (hJfin : FiniteInterval J)
    (hI : InInterval I x) (hJ : InInterval J y) :
    rv64IvMul I J (fun K => InInterval K (x * y)) :=
  ivMul_core hIfin hJfin hI hJ
    (fun _ _ _ _ _ ha hb hk => realizeMode_mono (realizeMode_rdn_mul_le ha hb) hk)
    (fun _ _ _ _ _ ha hb hk => realizeMode_mono (realizeMode_rup_mul_ge ha hb) hk)
    (fun _ _ _ ha hb hk => rv64_minMax_spec (max := false) ha hb hk)
    (fun _ _ _ ha hb hk => rv64_minMax_spec (max := true) ha hb hk)

theorem rv64IvSqrt_sound {f : Format} {I : Interval f} {x : Rat}
    (hnonneg : ratLeVal 0 I.lo.val) (hI : InInterval I x) :
    rv64IvSqrt I (fun K => SqrtInInterval K x) :=
  ivSqrt_sound true (canonicalQNaN f) hnonneg hI

end RV64

/-! ## Section 6: Necessity of Directed Rounding (`RNEPortaFloat` Counterexample) -/

/-- Exact `F32` bit pattern for `1.0` (`0x3f800000`). -/
def f32One : F32 := ⟨0x3f800000#32⟩

/-- Exact `F32` bit pattern for `2^-25` (`0x33000000`). -/
def f32TwoPowNeg25 : F32 := ⟨0x33000000#32⟩

/-- Naive interval addition using round-to-nearest-even (`RNEPortaFloat.add`) for both endpoints. -/
def rneIvAdd {f : Format} (I J : Interval f) : WP (Interval f) := fun Q =>
  RNEPortaFloat.add I.lo J.lo fun lo => RNEPortaFloat.add I.hi J.hi fun hi => Q ⟨lo, hi⟩

private theorem f32_pow2_val (a : F32) (e : Nat) (k : Int)
    (hf : a.sign = false ∧ a.exp = BitVec.ofNat 8 e ∧ a.mant = 0#_)
    (he1 : (BitVec.ofNat 8 e == -1#_) = false) (he0 : (BitVec.ofNat 8 e == 0#_) = false)
    (hk : ((23 : Nat) : Int) + ((BitVec.ofNat 8 e).toNat - 127 - 23) = k) :
    a.val = .fin false ((2 : Rat) ^ k) := by
  rcases hf with ⟨hs, he, hm⟩
  unfold Bits.val
  simp only [he, he1, he0, hs, hm, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and]
  have hmul := rat_pow2_mul 23 ((BitVec.ofNat 8 e).toNat - 127 - 23)
  rw [hk] at hmul
  simpa [Format.binary32, Format.exponentBias] using hmul

theorem f32One_val : f32One.val = .fin false 1 := by
  simpa using f32_pow2_val f32One 127 0 (by decide) (by decide) (by decide) (by decide)

theorem f32TwoPowNeg25_val : f32TwoPowNeg25.val = .fin false ((2 : Rat) ^ (-25 : Int)) :=
  f32_pow2_val f32TwoPowNeg25 102 (-25) (by decide) (by decide) (by decide) (by decide)

private theorem f32_representable_gt_one_ge {y : Rat}
    (hrep : Representable Format.binary32 y) (hy : 1 < y) :
    1 + (2 : Rat) ^ (-23 : Int) ≤ y := by
  obtain ⟨a, ha⟩ := hrep
  have hsign := bits_sign_of_toRat?_pos ha (by grind)
  have hva := bits_toRat?_eq_some_iff.mp ha
  rw [hsign] at hva; unfold Bits.val at hva
  split at hva
  · split at hva <;> cases hva
  · simp only [hsign, Bool.false_eq_true, ↓reduceIte, Val.fin.injEq, true_and] at hva
    split at hva
    · have := Rat.mul_lt_mul_of_pos_right
        (Rat.natCast_lt_natCast.mpr a.mant.isLt) (rat_zpow_pos Format.binary32.minExponent)
      have hpow := rat_pow2_mul Format.binary32.mantissaBitsWithoutImplicit
        Format.binary32.minExponent
      rw [show (Format.binary32.mantissaBitsWithoutImplicit : Int) +
        Format.binary32.minExponent = NondetFloatCore.emin Format.binary32 by
        rw [minExponent_eq]; omega] at hpow
      have hmn := minNormal_le_one Format.binary32
      unfold minNormal at hmn; rw [← hpow] at hmn; grind
    · rw [show (Format.binary32.exponentBias : Int) = 127 by decide] at hva
      have h23 : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = 1 := by
        simpa using rat_pow2_mul 23 (-23)
      rcases (by omega : a.exp.toNat < 127 ∨ a.exp.toNat = 127 ∨ 128 ≤ a.exp.toNat) with
        hlt | heq | hge
      · have := Rat.mul_lt_mul_of_pos_right
          (Rat.natCast_lt_natCast.mpr (show 2 ^ 23 + a.mant.toNat < 2 ^ 24 by
            have := a.mant.isLt; change a.mant.toNat < 2 ^ 23 at this; omega))
          (rat_zpow_pos ((a.exp.toNat : Int) - 127 - 23))
        have := Rat.mul_le_mul_of_nonneg_left
          (rat_zpow_mono (show (a.exp.toNat : Int) - 127 - 23 ≤ -24 by omega))
          (Rat.natCast_nonneg (a := 2 ^ 24))
        have : ((2 ^ 24 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) = 1 := by
          simpa using rat_pow2_mul 24 (-24)
        grind
      · rw [heq] at hva
        rcases Nat.eq_zero_or_pos a.mant.toNat with hm0 | hmpos
        · rw [hm0] at hva; simpa [h23] using hva |> fun h => by grind
        · have := Rat.mul_le_mul_of_nonneg_right
            (Rat.natCast_le_natCast.mpr (show 2 ^ 23 + 1 ≤ 2 ^ 23 + a.mant.toNat by omega))
            (Rat.le_of_lt (rat_zpow_pos (-23 : Int)))
          have : ((2 ^ 23 + 1 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) =
              1 + (2 : Rat) ^ (-23 : Int) := by rw [Rat.natCast_add, Rat.add_mul, h23]; simp
          have : ((2 ^ 23 + a.mant.toNat : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) = y := by
            simpa using hva
          grind
      · have := Rat.mul_le_mul_of_nonneg_right
          (Rat.natCast_le_natCast.mpr (Nat.le_add_right (2 ^ 23) a.mant.toNat))
          (Rat.le_of_lt (rat_zpow_pos ((a.exp.toNat : Int) - 127 - 23)))
        have := Rat.mul_le_mul_of_nonneg_left
          (rat_zpow_mono (show (-22 : Int) ≤ (a.exp.toNat : Int) - 127 - 23 by omega))
          (Rat.natCast_nonneg (a := 2 ^ 23))
        have : ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-22 : Int) = 2 := by
          simpa using rat_pow2_mul 23 (-22)
        have : (2 : Rat) ^ (-23 : Int) < 1 := by
          simpa using rat_zpow_strictMono (e1 := -23) (e2 := 0) (by omega)
        grind

/-- Under `RNEPortaFloat`, `1.0 + 2^-25` rounds to `1.0` in `F32`. -/
theorem rne_f32_one_add_twoPowNeg25_rounds_to_one :
    RNEPortaFloat.Rounds Format.binary32 (1 + (2 : Rat) ^ (-25 : Int)) (some false) f32One := by
  have hpos25 : (0 : Rat) < (2 : Rat) ^ (-25 : Int) := rat_zpow_pos (-25)
  have hlt1 : (2 : Rat) ^ (-25 : Int) < 1 := by
    simpa using rat_zpow_strictMono (e1 := -25) (e2 := 0) (by omega)
  unfold RNEPortaFloat.Rounds; rw [f32One_val]
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · unfold RNEPortaFloat.signRNE
    simp [show ¬ (1 + (2 : Rat) ^ (-25 : Int) < 0) by grind,
      show 0 < 1 + (2 : Rat) ^ (-25 : Int) by grind]
  · unfold RNEPortaFloat.Overflows RNEPortaFloat.halfMaxUlp maxFinite
    have := rat_zpow_pos (NondetFloatCore.emax Format.binary32 -
      (Format.binary32.mantissaBitsWithoutImplicit : Int) - 1)
    have hpow1 : (1 : Rat) ≤ (2 : Rat) ^ (NondetFloatCore.emax Format.binary32 -
        (Format.binary32.mantissaBitsWithoutImplicit : Int)) := by
      simpa using rat_zpow_mono (e1 := 0) (by decide : (0 : Int) ≤
        NondetFloatCore.emax Format.binary32 - (Format.binary32.mantissaBitsWithoutImplicit : Int))
    have : (2 : Rat) ≤ ((2 ^ Format.binary32.mantissaBits - 1 : Nat) : Rat) := by decide
    have := Rat.mul_le_mul_of_nonneg_left hpow1
      (Rat.natCast_nonneg (a := 2 ^ Format.binary32.mantissaBits - 1))
    grind [Rat.abs]
  · by_cases hgt : 1 < y
    · have := f32_representable_gt_one_ge hy hgt
      have : ((2 ^ 2 : Nat) : Rat) * (2 : Rat) ^ (-25 : Int) = (2 : Rat) ^ (-23 : Int) := by
        simpa using rat_pow2_mul 2 (-25)
      exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
    · exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩

/-- Concrete separation counterexample: under `RNEPortaFloat`, naive RNE interval addition violates
outward enclosure on `F32` point intervals `[1.0, 1.0]` and `[2^-25, 2^-25]`. -/
theorem rneIvAdd_violates_enclosure :
    let I : Interval Format.binary32 := ⟨f32One, f32One⟩
    let J : Interval Format.binary32 := ⟨f32TwoPowNeg25, f32TwoPowNeg25⟩
    InInterval I 1 ∧
    InInterval J ((2 : Rat) ^ (-25 : Int)) ∧
    ¬ rneIvAdd I J (fun K => InInterval K (1 + (2 : Rat) ^ (-25 : Int))) := by
  refine ⟨by simp [InInterval, valLeRat, ratLeVal, f32One_val],
    by simp [InInterval, valLeRat, ratLeVal, f32TwoPowNeg25_val], fun h => ?_⟩
  unfold rneIvAdd RNEPortaFloat.add RNEPortaFloat.realize at h
  rw [f32One_val, f32TwoPowNeg25_val] at h; simp only [Val.add, ↓reduceIte] at h
  have hhi : 1 + (2 : Rat) ^ (-25 : Int) ≤ 1 := by
    simpa [InInterval, ratLeVal, f32One_val] using
      (h f32One rne_f32_one_add_twoPowNeg25_rounds_to_one
        f32One rne_f32_one_add_twoPowNeg25_rounds_to_one).2
  have := rat_zpow_pos (-25); grind

end IntervalArith

end
