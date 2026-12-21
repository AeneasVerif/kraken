/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice

/-!
# Markstein's FMA-Based Correctly-Rounded Division & Square-Root Theorems

Formal verification of Peter Markstein's FMA-based correctly-rounded `div` and `sqrt` theorems
under `RNEPortaFloat` (round-to-nearest-even with gradual underflow), together with a concrete
`binary32` counterexample showing that Markstein's final FMA step fails under directed rounding
(`ArchFloatCore.Mode.rup`).
-/

@[expose] public section

namespace MarksteinDivSqrt

open NondetFloatCore (Format Bits F32 Val Ideal WP Representable maxFinite)
open RNEPortaFloat (Rounds SqrtRounds Overflows signRNE halfMaxUlp fma div sqrt realize)
open RNEPortaFloatLattice (rounds_iff_eval)
open ArchFloatCore (RoundsMode SignExact OverflowsToInf)
open SpecEval (magBits magVal maxFinMag infMag magBits_val magBits_toRat? magBits_of_fin
  magVal_zero magVal_nonneg magVal_mono roundsModeEval)

/-! ## Section 1: Midpoint-Separation Predicates & Quantitative Bounds -/

/-- Two rationals `q₁, q₂` lie on the same side of (or equally on) every representable midpoint. -/
def SameMidpointSide (f : Format) (q₁ q₂ : Rat) : Prop :=
  ∀ x y : Rat, Representable f x → Representable f y → x < y →
    (q₁ < (x + y) / 2 ↔ q₂ < (x + y) / 2) ∧ (q₁ = (x + y) / 2 ↔ q₂ = (x + y) / 2)

/-- `√a` (via `4 * a` vs `(x + y)²`) and `q` lie on the same side of every nonnegative
representable midpoint `(x + y) / 2`. -/
def SameSqrtMidpointSide (f : Format) (a q : Rat) : Prop :=
  ∀ x y : Rat, Representable f x → Representable f y → 0 ≤ x → x < y →
    (4 * a < (x + y) * (x + y) ↔ q < (x + y) / 2) ∧
    (4 * a = (x + y) * (x + y) ↔ q = (x + y) / 2)

private theorem sq_lt_iff {a b : Rat} (ha : 0 < a) (hb : 0 < b) : a < b ↔ a * a < b * b :=
  ⟨fun h => by
    have := Rat.mul_pos (show 0 < b + a by grind) (show 0 < b - a by grind)
    grind,
   fun h => by
    by_cases hle : b ≤ a
    · have := Rat.mul_nonneg (show 0 ≤ a + b by grind) (show 0 ≤ a - b by grind)
      grind
    · grind⟩

private theorem sq_eq_iff {a b : Rat} (ha : 0 < a) (hb : 0 < b) : a = b ↔ a * a = b * b :=
  ⟨fun h => by rw [h], fun h => by
    have := sq_lt_iff ha hb
    have := sq_lt_iff hb ha
    grind⟩

/-- Explicit quantitative bound implying `SameMidpointSide`. -/
theorem sameMidpointSide_of_dist_lt {f : Format} {q₁ q₂ : Rat}
    (h : ∀ x y : Rat, Representable f x → Representable f y → x < y →
      (q₂ - q₁).abs < ((x + y) / 2 - q₁).abs) :
    SameMidpointSide f q₁ q₂ := fun x y hx hy hxy => by
  have := h x y hx hy hxy
  grind [Rat.abs]

/-- Explicit quantitative bound implying `SameSqrtMidpointSide`. -/
theorem sameSqrtMidpointSide_of_sq_dist_lt {f : Format} {a q : Rat} (hq : 0 < q)
    (h : ∀ x y : Rat, Representable f x → Representable f y → 0 ≤ x → x < y →
      (q * q - a).abs < (((x + y) / 2) * ((x + y) / 2) - a).abs) :
    SameSqrtMidpointSide f a q := fun x y hx hy hx0 hxy => by
  have hm : 0 < (x + y) / 2 := by grind
  have := h x y hx hy hx0 hxy
  rw [show (x + y) * (x + y) = 4 * (((x + y) / 2) * ((x + y) / 2)) by grind,
    sq_lt_iff hq hm, sq_eq_iff hq hm]
  grind [Rat.abs]

/-- Exact-square case: `q > 0` and `q² = a` imply `SameSqrtMidpointSide f a q`. -/
theorem sameSqrtMidpointSide_of_sq_eq {f : Format} {a q : Rat} (hq : 0 < q) (hsq : q * q = a) :
    SameSqrtMidpointSide f a q := fun x y _ _ hx0 hxy => by
  have hm : 0 < (x + y) / 2 := by grind
  rw [← hsq, show (x + y) * (x + y) = 4 * (((x + y) / 2) * ((x + y) / 2)) by grind,
    sq_lt_iff hq hm, sq_eq_iff hq hm]
  grind

/-! ## Section 2: RNE Rounding Transfer Lemmas -/

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have : b * (a / b) = a := by rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]
  by_cases h : 0 < a / b
  · exact h
  · have := Rat.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ -(a / b) by grind)
    grind

private theorem rounds_mp_of_sameMidpointSide {f : Format} {q₁ q₂ : Rat} {zs₁ zs₂ : Option Bool}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hov₁ : ¬Overflows f q₁) (hov₂ : ¬Overflows f q₂)
    (hside : SameMidpointSide f q₁ q₂) {res : Bits f} (hr : Rounds f q₁ zs₁ res) :
    Rounds f q₂ zs₂ res := by
  have hs₁ : signRNE q₁ zs₁ = false := by unfold signRNE; grind
  have hs₂ : signRNE q₂ zs₂ = false := by unfold signRNE; grind
  unfold Rounds at hr ⊢
  cases hv : res.val with
  | nan => simp [hv] at hr
  | inf _ => simp [hv, hov₁] at hr
  | fin s rv =>
    have hrep : Representable f rv := ⟨res, by simp [Bits.toRat?, hv]⟩
    simp only [hv, hs₁, hs₂, hov₁, hov₂, not_false_eq_true, true_and] at hr ⊢
    refine ⟨hr.1, fun y hy => ?_⟩
    obtain ⟨hle, heq⟩ := hr.2 y hy
    by_cases hlt : rv < y
    · have := hside rv y hrep hy hlt
      exact ⟨by grind [Rat.abs], fun _ hne => heq (by grind [Rat.abs]) hne⟩
    · by_cases hgt : y < rv
      · have := hside y rv hy hrep hgt
        exact ⟨by grind [Rat.abs], fun _ hne => heq (by grind [Rat.abs]) hne⟩
      · exact ⟨by grind [Rat.abs], fun _ hne => absurd (by grind) hne⟩

/-- Two positive non-overflowing rationals in the same midpoint region have identical `Rounds`. -/
theorem rounds_iff_of_sameMidpointSide {f : Format} {q₁ q₂ : Rat} {zs₁ zs₂ : Option Bool}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hov₁ : ¬Overflows f q₁) (hov₂ : ¬Overflows f q₂)
    (hside : SameMidpointSide f q₁ q₂) (res : Bits f) :
    Rounds f q₁ zs₁ res ↔ Rounds f q₂ zs₂ res :=
  ⟨rounds_mp_of_sameMidpointSide hq₁ hq₂ hov₁ hov₂ hside,
   rounds_mp_of_sameMidpointSide hq₂ hq₁ hov₂ hov₁ fun x y hx hy hxy =>
     let ⟨h1, h2⟩ := hside x y hx hy hxy
     ⟨h1.symm, h2.symm⟩⟩

/-- If `q > 0` does not overflow and shares midpoint sides with `√a`, `Rounds` and `SqrtRounds`
coincide. -/
theorem rounds_iff_sqrtRounds_of_sameSqrtMidpointSide {f : Format} {a q : Rat} {zs : Option Bool}
    (hq : 0 < q) (hov : ¬Overflows f q)
    (hside : SameSqrtMidpointSide f a q) (res : Bits f) :
    Rounds f q zs res ↔ SqrtRounds f a res := by
  have hs : signRNE q zs = false := by unfold signRNE; grind
  unfold Rounds SqrtRounds
  cases hv : res.val with
  | nan => exact Iff.rfl
  | inf _ => simp [hov]
  | fin s rv =>
    have hrep : Representable f rv := ⟨res, by simp [Bits.toRat?, hv]⟩
    cases s with
    | true => simp [hs]
    | false =>
      have hrv0 : 0 ≤ rv := by
        obtain ⟨k, _, _, hrv⟩ := magBits_of_fin hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hrv
        rw [hrv]
        exact magVal_nonneg f k
      simp only [hs, hov, not_false_eq_true, true_and]
      constructor
      · intro h
        refine ⟨hrv0, fun y hy hy0 => ?_⟩
        obtain ⟨hle, heq⟩ := h y hy
        refine ⟨fun hgt => ?_, fun hlt => ?_, fun hne hm => ?_⟩
        · have := hside y rv hy hrep hy0 hgt
          grind [Rat.abs]
        · have := hside rv y hrep hy hrv0 hlt
          grind [Rat.abs]
        · by_cases hlt : rv < y
          · have := hside rv y hrep hy hrv0 hlt
            exact heq (by grind [Rat.abs]) (by grind)
          · have := hside y rv hy hrep hy0 (by grind)
            exact heq (by grind [Rat.abs]) (by grind)
      · intro ⟨_, h⟩ y hy
        by_cases hy0 : 0 ≤ y
        · obtain ⟨h1, h2, h3⟩ := h y hy hy0
          by_cases hlt : rv < y
          · have := hside rv y hrep hy hrv0 hlt
            have := h2 hlt
            exact ⟨by grind [Rat.abs], fun _ _ => h3 (by grind) (by grind [Rat.abs])⟩
          · by_cases hgt : y < rv
            · have := hside y rv hy hrep hy0 hgt
              have := h1 hgt
              exact ⟨by grind [Rat.abs], fun _ _ => h3 (by grind) (by grind [Rat.abs])⟩
            · exact ⟨by grind [Rat.abs], fun _ hne => absurd (by grind) hne⟩
        · have hrep0 : Representable f 0 :=
            ⟨magBits f false 0, by rw [magBits_toRat? false (Nat.zero_le _), magVal_zero]; rfl⟩
          have hqge : rv / 2 ≤ q := by
            by_cases hrvp : 0 < rv
            · have := (h 0 hrep0 Rat.le_refl).1 hrvp
              have := hside 0 rv hrep0 hrep Rat.le_refl hrvp
              grind
            · grind
          exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩

/-! ## Section 3: Markstein's Theorem for Division -/

/-- Exact rational error identity for Markstein's division FMA step. -/
theorem markstein_div_err_eq {av bv q₀v y₀v : Rat} (hb : bv ≠ 0) :
    ((av - bv * q₀v) * y₀v + q₀v) - av / bv = (av / bv - q₀v) * (bv * y₀v - 1) := by
  have : bv * (av / bv) = av := by rw [Rat.mul_comm, Rat.div_mul_cancel hb]
  grind

/-- Markstein's Theorem for Division (midpoint-separation form). -/
theorem markstein_div_exact {f : Format} {a b q₀ r y₀ : Bits f}
    {av bv q₀v rv y₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av) (hb : b.val = .fin false bv)
    (hq₀ : q₀.val = .fin false q₀v) (hr : r.val = .fin sr rv) (hy₀ : y₀.val = .fin false y₀v)
    (ha0 : 0 < av) (hb0 : 0 < bv) (hqfma0 : 0 < rv * y₀v + q₀v)
    (hovDiv : ¬Overflows f (av / bv)) (hovFma : ¬Overflows f (rv * y₀v + q₀v))
    (hside : SameMidpointSide f (av / bv) (rv * y₀v + q₀v)) (Q : Bits f → Prop) :
    fma r y₀ q₀ Q ↔ div a b Q := by
  simp only [fma, div, hr, hy₀, hq₀, ha, hb, Val.mul, Val.add, Val.div, Val.exact,
    show bv ≠ 0 by grind, ↓reduceIte, realize]
  have hiff := rounds_iff_of_sameMidpointSide (zs₁ := some (false ^^ false))
    (zs₂ := if (sr ^^ false) = false then some (sr ^^ false) else none)
    (rat_div_pos ha0 hb0) hqfma0 hovDiv hovFma hside
  exact ⟨fun h res hr' => h res ((hiff res).mp hr'), fun h res hr' => h res ((hiff res).mpr hr')⟩

/-- Markstein's Theorem for Division (quantitative error-bound form). -/
theorem markstein_div_of_error_bound {f : Format} {a b q₀ r y₀ : Bits f}
    {av bv q₀v rv y₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av) (hb : b.val = .fin false bv)
    (hq₀ : q₀.val = .fin false q₀v) (hr : r.val = .fin sr rv) (hy₀ : y₀.val = .fin false y₀v)
    (ha0 : 0 < av) (hb0 : 0 < bv) (hres : rv = av - bv * q₀v) (hqfma0 : 0 < rv * y₀v + q₀v)
    (hovDiv : ¬Overflows f (av / bv)) (hovFma : ¬Overflows f (rv * y₀v + q₀v))
    (hbound : ∀ x y : Rat, Representable f x → Representable f y → x < y →
      ((av / bv - q₀v) * (bv * y₀v - 1)).abs < ((x + y) / 2 - av / bv).abs)
    (Q : Bits f → Prop) :
    fma r y₀ q₀ Q ↔ div a b Q :=
  markstein_div_exact ha hb hq₀ hr hy₀ ha0 hb0 hqfma0 hovDiv hovFma
    (sameMidpointSide_of_dist_lt fun x y hx hy hxy => by
      rw [hres, markstein_div_err_eq (by grind)]
      exact hbound x y hx hy hxy) Q

/-- Markstein's Theorem for Division (exact-quotient `r = 0` case). -/
theorem markstein_div_zero_residual {f : Format} {a b q₀ r y₀ : Bits f}
    {av bv q₀v y₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av) (hb : b.val = .fin false bv)
    (hq₀ : q₀.val = .fin false q₀v) (hr : r.val = .fin sr 0) (hy₀ : y₀.val = .fin false y₀v)
    (ha0 : 0 < av) (hb0 : 0 < bv) (hres : (0 : Rat) = av - bv * q₀v)
    (hovDiv : ¬Overflows f (av / bv)) (Q : Bits f → Prop) :
    fma r y₀ q₀ Q ↔ div a b Q := by
  have hqeq : (0 : Rat) * y₀v + q₀v = av / bv := by
    rw [Rat.zero_mul, Rat.zero_add, show av = bv * q₀v by grind, Rat.mul_comm,
      Rat.mul_div_cancel (by grind)]
  refine markstein_div_exact ha hb hq₀ hr hy₀ ha0 hb0
    (hqeq ▸ rat_div_pos ha0 hb0) hovDiv (hqeq ▸ hovDiv) ?_ Q
  rw [hqeq]
  exact fun _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩

/-! ## Section 4: Markstein's Theorem for Square Root -/

/-- Exact rational squared-error identity for Markstein's square-root FMA step. -/
theorem markstein_sqrt_sq_err_eq (av s₀v h₀v : Rat) :
    let rv := av - s₀v * s₀v
    let q := rv * h₀v + s₀v
    q * q - av = rv * (2 * s₀v * h₀v - 1 + rv * h₀v * h₀v) := by
  dsimp only
  grind

/-- Markstein's Theorem for Square Root (midpoint-separation form). -/
theorem markstein_sqrt_exact {f : Format} {a s₀ r h₀ : Bits f}
    {av s₀v rv h₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av)
    (hs₀ : s₀.val = .fin false s₀v) (hr : r.val = .fin sr rv) (hh₀ : h₀.val = .fin false h₀v)
    (ha0 : 0 < av) (hqfma0 : 0 < rv * h₀v + s₀v) (hovFma : ¬Overflows f (rv * h₀v + s₀v))
    (hside : SameSqrtMidpointSide f av (rv * h₀v + s₀v)) (Q : Bits f → Prop) :
    fma r h₀ s₀ Q ↔ sqrt a Q := by
  simp only [fma, sqrt, hr, hh₀, hs₀, ha, Val.mul, Val.add, Val.sqrt, show av ≠ 0 by grind,
    ↓reduceIte, Bool.false_eq_true, realize]
  have hiff := rounds_iff_sqrtRounds_of_sameSqrtMidpointSide
    (zs := if (sr ^^ false) = false then some (sr ^^ false) else none) hqfma0 hovFma hside
  exact ⟨fun h res hr' => h res ((hiff res).mpr hr'), fun h res hr' => h res ((hiff res).mp hr')⟩

/-- Markstein's Theorem for Square Root (quantitative error-bound form). -/
theorem markstein_sqrt_of_error_bound {f : Format} {a s₀ r h₀ : Bits f}
    {av s₀v rv h₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av)
    (hs₀ : s₀.val = .fin false s₀v) (hr : r.val = .fin sr rv) (hh₀ : h₀.val = .fin false h₀v)
    (ha0 : 0 < av) (hres : rv = av - s₀v * s₀v)
    (hqfma0 : 0 < rv * h₀v + s₀v) (hovFma : ¬Overflows f (rv * h₀v + s₀v))
    (hbound : ∀ x y : Rat, Representable f x → Representable f y → 0 ≤ x → x < y →
      (rv * (2 * s₀v * h₀v - 1 + rv * h₀v * h₀v)).abs <
        (((x + y) / 2) * ((x + y) / 2) - av).abs)
    (Q : Bits f → Prop) :
    fma r h₀ s₀ Q ↔ sqrt a Q :=
  markstein_sqrt_exact ha hs₀ hr hh₀ ha0 hqfma0 hovFma
    (sameSqrtMidpointSide_of_sq_dist_lt hqfma0 fun x y hx hy hx0 hxy => by
      have herr := markstein_sqrt_sq_err_eq av s₀v h₀v
      dsimp only at herr
      rw [hres, herr, ← hres]
      exact hbound x y hx hy hx0 hxy) Q

/-- Markstein's Theorem for Square Root (exact-square `r = 0` case). -/
theorem markstein_sqrt_zero_residual {f : Format} {a s₀ r h₀ : Bits f}
    {av s₀v h₀v : Rat} {sr : Bool}
    (ha : a.val = .fin false av)
    (hs₀ : s₀.val = .fin false s₀v) (hr : r.val = .fin sr 0) (hh₀ : h₀.val = .fin false h₀v)
    (ha0 : 0 < av) (hs₀0 : 0 < s₀v) (hres : (0 : Rat) = av - s₀v * s₀v)
    (hovFma : ¬Overflows f s₀v) (Q : Bits f → Prop) :
    fma r h₀ s₀ Q ↔ sqrt a Q := by
  have hqeq : (0 : Rat) * h₀v + s₀v = s₀v := by grind
  exact markstein_sqrt_exact ha hs₀ hr hh₀ ha0 (by rw [hqeq]; exact hs₀0)
    (by rw [hqeq]; exact hovFma)
    (by rw [hqeq]; exact sameSqrtMidpointSide_of_sq_eq hs₀0 (by grind)) Q

/-! ## Section 5: Necessity of RNE — Concrete `F32` Counterexample under `.rup` -/

private theorem rep_gap_of_mag {f : Format} {k : Nat} {y : Rat} (hy : Representable f y) :
    y ≤ magVal f k ∨ magVal f (k + 1) ≤ y := by
  obtain ⟨b, hb⟩ := hy
  unfold Bits.toRat? at hb
  cases hv : b.val with
  | nan | inf _ => simp [hv] at hb
  | fin s q =>
    simp only [hv, Option.some.injEq] at hb
    obtain ⟨j, _, _, hq⟩ := magBits_of_fin hv
    cases s with
    | true =>
      simp only [↓reduceIte] at hq
      have := magVal_nonneg f j
      have := magVal_nonneg f k
      left
      grind
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hq
      rw [← hb, hq]
      exact if hjk : j ≤ k then .inl (magVal_mono hjk)
        else .inr (magVal_mono (by omega : k + 1 ≤ j))

def f32ThreeMag : Nat := 128 * 2 ^ 23 + 2 ^ 22
def f32OneMag : Nat := 127 * 2 ^ 23
def f32PredOneMag : Nat := 127 * 2 ^ 23 - 1
def f32SuccOneMag : Nat := 127 * 2 ^ 23 + 1
def f32ResidualMag : Nat := 104 * 2 ^ 23 + 2 ^ 22
def f32RecipThreeMag : Nat := 125 * 2 ^ 23 + 2796203

def f32Three : F32 := magBits .binary32 false f32ThreeMag
def f32One : F32 := magBits .binary32 false f32OneMag
def f32PredOne : F32 := magBits .binary32 false f32PredOneMag
def f32SuccOne : F32 := magBits .binary32 false f32SuccOneMag
def f32Residual : F32 := magBits .binary32 false f32ResidualMag
def f32RecipThree : F32 := magBits .binary32 false f32RecipThreeMag

/-- Exact value of `r · y₀ + q₀ = 1 + 2⁻⁴⁹`. -/
def f32FmaExact : Rat := (3 / 16777216) * (11184811 / 33554432) + (16777215 / 16777216)

private theorem f32FmaExact_eq : f32FmaExact = 1 + 1 / 562949953421312 := by
  unfold f32FmaExact
  grind

private theorem f32_mag_val (k m n : Nat) (v : Rat)
    (hk : k ≤ 255 * 2 ^ 23 - 1 := by decide) (hlo : 2 ^ 23 ≤ k := by decide)
    (hm : 8388608 + k % 8388608 = m := by decide)
    (he : (k : Int) / 8388608 - 127 - 23 = -(n : Int) := by decide)
    (hv : (m : Rat) / ((2 ^ n : Nat) : Rat) = v := by grind) :
    magVal .binary32 k = v ∧ (magBits .binary32 false k).val = .fin false v := by
  have hmv : magVal .binary32 k = v := by
    unfold magVal
    simp [Float.Model.Format.exponentBias, show k / 2 ^ 23 ≠ 0 by omega]
    rw [show (8388608 : Rat) + ((k % 8388608 : Nat) : Rat) = (m : Rat) by
        rw [← hm, Rat.natCast_add]; rfl,
      he, Rat.zpow_neg, Rat.zpow_natCast]
    simpa [Rat.div_def] using hv
  have hmax : k ≤ maxFinMag .binary32 := by simpa [maxFinMag, infMag]
  exact ⟨hmv, by rw [magBits_val false hmax, hmv]; rfl⟩

private theorem f32_two_lt_maxFinite : (2 : Rat) < maxFinite .binary32 := by
  unfold maxFinite NondetFloatCore.emax
  rw [show (2 ^ Float.Model.Format.binary32.mantissaBits - 1 : Nat) = 16777215 by decide,
    show (Float.Model.Format.binary32.exponentBias : Int) -
      (Float.Model.Format.binary32.mantissaBitsWithoutImplicit : Int) = (104 : Nat) by decide,
    Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (104 : Nat) := by
    rw [show (2 : Rat) ^ (104 : Nat) = ((2 ^ 104 : Nat) : Rat) by rw [Rat.natCast_pow]; rfl]
    exact Rat.natCast_le_natCast.mpr (by decide)
  have := Rat.mul_nonneg (show (0 : Rat) ≤ 16777215 by grind)
    (show (0 : Rat) ≤ (2 : Rat) ^ (104 : Nat) - 1 by grind)
  grind

private theorem f32_not_overflow {q : Rat} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    ¬Overflows .binary32 q := by
  have := f32_two_lt_maxFinite
  have : (0 : Rat) ≤ halfMaxUlp .binary32 := Rat.zpow_nonneg (by grind)
  unfold Overflows
  grind [Rat.abs]

/-- `f32RecipThree` is the exact RNE `F32` reciprocal of `3`. -/
theorem f32_recipThree_is_rne : Rounds .binary32 (1 / 3) (some false) f32RecipThree := by
  have hhi := f32_mag_val f32RecipThreeMag 11184811 25 (11184811 / 33554432)
  have hlo := (f32_mag_val (f32RecipThreeMag - 1) 11184810 25 (11184810 / 33554432)).1
  unfold Rounds
  rw [show f32RecipThree.val = _ from hhi.2]
  refine ⟨by unfold signRNE; grind, f32_not_overflow (by grind) (by grind), fun y hy => ?_⟩
  rcases rep_gap_of_mag (k := f32RecipThreeMag - 1) hy with h1 | h2
  · rw [hlo] at h1
    exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩
  · rw [show f32RecipThreeMag - 1 + 1 = f32RecipThreeMag by decide, hhi.1] at h2
    exact ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩

/-- Under RNE, Markstein's FMA step `fma r y₀ q₀` agrees with `div 3 3` (both yield `1.0f`). -/
theorem f32_markstein_rne_agrees (Q : F32 → Prop) :
    fma f32Residual f32RecipThree f32PredOne Q ↔ div f32Three f32Three Q := by
  have h3 := (f32_mag_val f32ThreeMag 12582912 22 3).2
  have h1 := f32_mag_val f32OneMag 8388608 23 1
  have hpred := (f32_mag_val f32PredOneMag 16777215 24 (16777215 / 16777216)).2
  have hsucc := (f32_mag_val f32SuccOneMag 8388609 23 (8388609 / 8388608)).1
  have hres := (f32_mag_val f32ResidualMag 12582912 46 (3 / 16777216)).2
  have hrec := (f32_mag_val f32RecipThreeMag 11184811 25 (11184811 / 33554432)).2
  have hf := f32FmaExact_eq
  have hrf : Rounds .binary32 f32FmaExact (some false) f32One := by
    unfold Rounds
    rw [show f32One.val = _ from h1.2]
    refine ⟨by unfold signRNE; rw [hf]; grind,
      f32_not_overflow (by rw [hf]; grind) (by rw [hf]; grind), fun y hy => ?_⟩
    rcases rep_gap_of_mag (k := f32OneMag) hy with hlo | hhi
    · rw [h1.1] at hlo
      exact ⟨by rw [hf]; grind [Rat.abs], fun he _ => by rw [hf] at he; grind [Rat.abs]⟩
    · rw [show f32OneMag + 1 = f32SuccOneMag from rfl, hsucc] at hhi
      exact ⟨by rw [hf]; grind [Rat.abs], fun he _ => by rw [hf] at he; grind [Rat.abs]⟩
  have hrd : Rounds .binary32 (3 / 3) (some false) f32One := by
    unfold Rounds
    rw [show f32One.val = _ from h1.2]
    exact ⟨by unfold signRNE; grind, f32_not_overflow (by grind) (by grind),
      fun _ _ => ⟨by grind [Rat.abs], fun _ _ => by grind [Rat.abs]⟩⟩
  have heq : roundsModeEval .binary32 .rne f32FmaExact (some false) =
      roundsModeEval .binary32 .rne (3 / 3) (some false) := by
    rw [← (rounds_iff_eval _ _ _ _).mp hrf, ← (rounds_iff_eval _ _ _ _).mp hrd]
  simp only [fma, div, show f32Residual.val = _ from hres, show f32RecipThree.val = _ from hrec,
    show f32PredOne.val = _ from hpred, show f32Three.val = _ from h3, Val.mul, Val.add, Val.div,
    Val.exact, show (3 : Rat) ≠ 0 by grind, ↓reduceIte, Bool.xor_self, realize, rounds_iff_eval]
  rw [show (3 / 16777216 : Rat) * (11184811 / 33554432) + 16777215 / 16777216 = f32FmaExact
    from rfl]
  exact ⟨fun h r hr => h r (hr.trans heq.symm), fun h r hr => h r (hr.trans heq)⟩

/-- Under directed rounding toward `+∞` (`.rup`), `div 3 3` rounds to `1.0f`, whereas
Markstein's FMA `r · y₀ + q₀ = 1 + 2⁻⁴⁹` crosses `1.0` and rounds up to `1 + 2⁻²³ ≠ 1.0f`. -/
theorem f32_markstein_rup_disagrees :
    RoundsMode .binary32 .rup (3 / 3) (some false) f32One ∧
    RoundsMode .binary32 .rup f32FmaExact (some false) f32SuccOne ∧
    ¬RoundsMode .binary32 .rup f32FmaExact (some false) f32One ∧
    f32One ≠ f32SuccOne := by
  have h1 := f32_mag_val f32OneMag 8388608 23 1
  have hsucc := f32_mag_val f32SuccOneMag 8388609 23 (8388609 / 8388608)
  have hf := f32FmaExact_eq
  have hmf := f32_two_lt_maxFinite
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RoundsMode
    rw [show f32One.val = _ from h1.2]
    exact ⟨by unfold SignExact; grind, by dsimp only [OverflowsToInf]; grind, by grind,
      fun _ _ hy => by grind⟩
  · unfold RoundsMode
    rw [show f32SuccOne.val = _ from hsucc.2]
    refine ⟨by unfold SignExact; rw [hf]; grind,
      by dsimp only [OverflowsToInf]; rw [hf]; grind, by rw [hf]; grind, fun y hy hyge => ?_⟩
    rcases rep_gap_of_mag (k := f32OneMag) hy with hlo | hhi
    · rw [h1.1] at hlo
      rw [hf] at hyge
      grind
    · rw [show f32OneMag + 1 = f32SuccOneMag from rfl, hsucc.1] at hhi
      exact hhi
  · intro h
    unfold RoundsMode at h
    rw [show f32One.val = _ from h1.2] at h
    have := h.2.2.1
    rw [hf] at this
    grind
  · intro h
    have hv := congrArg Bits.val h
    rw [show f32One.val = _ from h1.2, show f32SuccOne.val = _ from hsucc.2] at hv
    have := (Val.fin.inj hv).2
    grind

end MarksteinDivSqrt

end
