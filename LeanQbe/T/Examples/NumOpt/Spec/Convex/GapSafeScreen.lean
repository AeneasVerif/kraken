/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Convex.GapSafeScreen`: Universal `[ArchimedeanField R]` Dual Sphere & Screening

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, universe-polymorphic over any
`[ArchimedeanField R]`) theory for certified Gap-Safe zero-support and box-saturation screening:
1. **`UnifiedProb.dual_gap_sphere_R`**: lifts `UnifiedProb.dual_gap_sphere` across ALL 3 block
   kinds (`BWEN`, `ELITIST_L12`, `GROUP_SGL`) and arbitrary `Option Rat` box bounds to **every**
   `[ArchimedeanField R]` (`ℝ`, constructive `CReal`, or `ℚ`):
   `‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (2 * gap)`!
2. **Exact 1D Gap-Safe Screening Rules over `[ArchimedeanField R]`**:
   For any coordinate `j` in a `BWEN` (or zero-weight) block and any global minimizer `(β*, s*)`:
   - `screen_zero_of_corrR_bounds`: `β* j = 0`
   - `screen_lo_of_corrR_bounds`: `β* j = ofRat lj`
   - `screen_hi_of_corrR_bounds`: `β* j = ofRat hj`
3. **Universe-0 Certificate Predicate `ScreenFlagCert`** (`1#8` = ZERO, `2#8` = LO, `3#8` = HI)
   with **`UnifiedProb.screenFlagCert_archimedean`** lifting `bwen_cert_screen` /
   `bwen_verified_solve_arena` output bytes `screen[0..p)` directly to every `[ArchimedeanField R]`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 1. Pure-Kernel Ordered-Field Micro-Kit for `[ArchimedeanField R]` -/

private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem ar_not_le {R : Type u} [ArchimedeanField R] {a b : R} (h : a < b) : ¬(b ≤ a) :=
  (lt_iff_le_not_le.mp h).2
private theorem ar_lt_of_not_le {R : Type u} [ArchimedeanField R] {a b : R}
    (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem ar_le_of_not_lt {R : Type u} [ArchimedeanField R] {a b : R}
    (h : ¬(b < a)) : a ≤ b :=
  Classical.byContradiction fun hna => h (ar_lt_of_not_le hna)
private theorem ar_lt_of_le_of_lt {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h2 (le_trans h h1)
private theorem ar_lt_of_lt_of_le {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h1 (le_trans h2 h)
private theorem ar_lt_trans {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a < b) (h2 : b < c) : a < c :=
  ar_lt_of_lt_of_le h1 (le_of_lt h2)
private theorem ar_ne_of_gt {R : Type u} [ArchimedeanField R] {a b : R} (h : b < a) : a ≠ b :=
  fun heq => ar_not_le h (heq ▸ le_refl b)
private theorem ar_ne_of_lt {R : Type u} [ArchimedeanField R] {a b : R} (h : a < b) : a ≠ b :=
  fun heq => ar_not_le h (heq ▸ le_refl a)
private theorem ar_add_le_add {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem ar_add_lt_add_right {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : a + c < b + c :=
  ar_lt_of_not_le fun hle => ar_not_le h (le_of_add_le_add_right hle)
private theorem ar_add_lt_add_left {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact ar_add_lt_add_right h c
private theorem ar_add_lt_add {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  ar_lt_trans (ar_add_lt_add_right h1 c) (ar_add_lt_add_left h2 b)
private theorem ar_add_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := ar_add_le_add ha hb; rwa [zero_add] at h
private theorem ar_add_pos_of_nonneg_of_pos {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := ar_lt_of_le_of_lt (add_le_add_right ha (0 : R)) (ar_add_lt_add_left hb a)
  rwa [zero_add] at h
private theorem ar_add_pos_of_pos_of_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [add_comm]; exact ar_add_pos_of_nonneg_of_pos hb ha
private theorem ar_le_add_r {R : Type u} [ArchimedeanField R] {a b : R} (hb : 0 ≤ b) :
    a ≤ a + b := by
  have h := add_le_add_left hb a; rwa [add_zero] at h
private theorem ar_lt_add_r {R : Type u} [ArchimedeanField R] {a b : R} (hb : 0 < b) :
    a < a + b := by
  have h := ar_add_lt_add_left hb a; rwa [add_zero] at h
private theorem ar_sub_self {R : Type u} [ArchimedeanField R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]
private theorem ar_neg_zero {R : Type u} [ArchimedeanField R] : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])
private theorem ar_sub_zero {R : Type u} [ArchimedeanField R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, ar_neg_zero, add_zero]
private theorem ar_zero_sub {R : Type u} [ArchimedeanField R] (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]
private theorem ar_neg_neg {R : Type u} [ArchimedeanField R] (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem ar_neg_add {R : Type u} [ArchimedeanField R] (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, zero_add])
private theorem ar_neg_sub {R : Type u} [ArchimedeanField R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem ar_sub_add_cancel {R : Type u} [ArchimedeanField R] (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem ar_add_sub_cancel {R : Type u} [ArchimedeanField R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
private theorem ar_mul_sub {R : Type u} [ArchimedeanField R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem ar_sub_mul {R : Type u} [ArchimedeanField R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [mul_comm, ar_mul_sub, mul_comm c a, mul_comm c b]
private theorem ar_neg_le_neg {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1
private theorem ar_neg_nonneg {R : Type u} [ArchimedeanField R] {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := ar_neg_le_neg h; rwa [ar_neg_zero] at h1
private theorem ar_neg_pos {R : Type u} [ArchimedeanField R] {a : R} (h : a < 0) : 0 < -a :=
  ar_lt_of_not_le fun hle => ar_not_le h (by
    have h1 := ar_neg_le_neg hle; rwa [ar_neg_neg, ar_neg_zero] at h1)
private theorem ar_sub_nonneg {R : Type u} [ArchimedeanField R] {a b : R} (h : b ≤ a) :
    0 ≤ a - b := by
  have h1 := add_le_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_sub_pos {R : Type u} [ArchimedeanField R] {a b : R} (h : b < a) :
    0 < a - b := by
  have h1 := ar_add_lt_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_sub_nonpos {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    a - b ≤ 0 := by
  have h1 := add_le_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_le_of_sub_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b; rwa [zero_add, ar_sub_add_cancel] at h1
private theorem ar_sub_le_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [ar_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-b); rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
     ar_add_sub_cancel] at h1⟩
private theorem ar_le_sub_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by have h1 := add_le_add_right h c; rwa [ar_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-c); rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
     ar_add_sub_cancel] at h1⟩
private theorem ar_sub_lt_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a - b < c ↔ a < c + b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, ar_sub_le_iff, ar_le_sub_iff]
private theorem ar_lt_sub_iff {R : Type u} [ArchimedeanField R] {a b c : R} :
    a < b - c ↔ a + c < b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, ar_le_sub_iff, ar_sub_le_iff]
private theorem ar_sub_le_sub {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ar_add_le_add h1 (ar_neg_le_neg h2)
private theorem ar_ofRat_two_mul {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, right_distrib, one_mul]
private theorem ar_half_mul_two {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat (by
    rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)])
private theorem ar_two_mul_half {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
  rw [mul_comm]; exact ar_half_mul_two
private theorem ar_rho_half_mul_two {R : Type u} [ArchimedeanField R] (r : Rat) :
    ofRat (R := R) (r / 2) * ofRat 2 = ofRat r := by
  rw [← ofRat_mul]; exact congrArg ofRat (by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one])
private theorem ar_sq_neg {R : Type u} [ArchimedeanField R] (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, ar_neg_neg]
private theorem ar_sq_add {R : Type u} [ArchimedeanField R] (a b : R) :
    sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  unfold sqR
  rw [right_distrib, left_distrib, left_distrib, mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← ar_ofRat_two_mul (a * b), mul_assoc]
private theorem ar_sq_sub {R : Type u} [ArchimedeanField R] (a b : R) :
    sqR (a - b) = sqR a - ofRat 2 * a * b + sqR b := by
  rw [sub_eq_add_neg, ar_sq_add, ar_sq_neg, mul_neg, ← sub_eq_add_neg]
private theorem ar_sq_sub_sq {R : Type u} [ArchimedeanField R] (a b : R) :
    sqR a - sqR b = (a - b) * (a + b) := by
  unfold sqR
  rw [ar_sub_mul, left_distrib, left_distrib, mul_comm b a, sub_eq_add_neg, sub_eq_add_neg,
    ar_neg_add,
    show a * a + a * b + (-(a * b) + -(b * b)) = a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    add_neg_cancel, add_zero]
private theorem ar_half_rho_sq_sub {R : Type u} [ArchimedeanField R] (r : Rat) (x ε : R) :
    ofRat (r / 2) * sqR (x - ε) - ofRat (r / 2) * sqR x =
      -ε * (ofRat r * x) + ofRat (r / 2) * sqR ε := by
  rw [← ar_mul_sub, ar_sq_sub,
    show sqR x - ofRat 2 * x * ε + sqR ε - sqR x = -(ofRat 2 * x * ε) + sqR ε by
      rw [sub_eq_add_neg, sub_eq_add_neg,
        show sqR x + -(ofRat 2 * x * ε) + sqR ε + -sqR x =
          (sqR x + -sqR x) + -(ofRat 2 * x * ε) + sqR ε by ac_rfl,
        add_neg_cancel, zero_add],
    left_distrib, mul_neg,
    show ofRat (r / 2) * (ofRat 2 * x * ε) = ε * ((ofRat (r / 2) * ofRat 2) * x) by ac_rfl,
    ar_rho_half_mul_two, neg_mul]
private theorem ar_half_rho_sq_add {R : Type u} [ArchimedeanField R] (r : Rat) (x ε : R) :
    ofRat (r / 2) * sqR (x + ε) - ofRat (r / 2) * sqR x =
      ε * (ofRat r * x) + ofRat (r / 2) * sqR ε := by
  have h := ar_half_rho_sq_sub (R := R) r x (-ε)
  rw [sub_eq_add_neg x (-ε), ar_neg_neg, ar_sq_neg] at h; exact h
private theorem ar_posPart_nonneg {R : Type u} [ArchimedeanField R] {x : R} (hx : 0 ≤ x) :
    posPartR x = x := by unfold posPartR; simp [hx]
private theorem ar_posPart_nonpos {R : Type u} [ArchimedeanField R] {x : R} (hx : x ≤ 0) :
    posPartR x = 0 := by
  unfold posPartR; by_cases h : 0 ≤ x
  · simp [le_antisymm hx h]
  · simp [h]
private theorem ar_negPart_nonneg {R : Type u} [ArchimedeanField R] {x : R} (hx : 0 ≤ x) :
    negPartR x = 0 := by
  unfold negPartR; by_cases h : x ≤ 0
  · simp [le_antisymm h hx, ar_neg_zero]
  · simp [h]
private theorem ar_negPart_nonpos {R : Type u} [ArchimedeanField R] {x : R} (hx : x ≤ 0) :
    negPartR x = -x := by unfold negPartR; simp [hx]

/-! ## 2. Correlation over `[ArchimedeanField R]` & Universal Dual Sphere Lift -/

namespace UnifiedProb

/-- Residual correlation `⟨X[:, j], resR β⟩` over any `[ArchimedeanField R]`. -/
@[expose] public noncomputable def corrR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (β : Fin P.p → R) (j : Fin P.p) : R :=
  finSumR fun i : Fin P.n => ofRat (P.X i j) * P.resR β i

/-- Coordinate column squared Euclidean norm `‖X[:, j]‖₂²` over `R`. -/
@[expose] public noncomputable def colSqR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) : R :=
  finSumR fun i : Fin P.n => sqR (ofRat (R := R) (P.X i j))

end UnifiedProb

private theorem setCoordR_resR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (β : Fin P.p → R) (j : Fin P.p) (z : R) (i : Fin P.n) :
    P.resR (fun k => if k = j then z else β k) i =
      P.resR β i - (z - β j) * ofRat (P.X i j) := by
  unfold UnifiedProb.resR UnifiedProb.matVecR
  have hd : finSumR (fun k => ofRat (P.X i k) * (if k = j then z else β k)) -
      finSumR (fun k => ofRat (P.X i k) * β k) = ofRat (P.X i j) * z - ofRat (P.X i j) * β j := by
    rw [← finSumR_sub]
    have hc : finSumR (fun k => ofRat (P.X i k) * (if k = j then z else β k) -
          ofRat (P.X i k) * β k) =
        finSumR (fun k => if k = j then ofRat (P.X i j) * z - ofRat (P.X i j) * β j else 0) :=
      finSumR_congr fun k => by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, ar_sub_self]
    rw [hc, finSumR_ite_eq]
  have h1 : finSumR (fun k => ofRat (P.X i k) * (if k = j then z else β k)) =
      finSumR (fun k => ofRat (P.X i k) * β k) + (z - β j) * ofRat (P.X i j) := by
    rw [← ar_sub_add_cancel (finSumR fun k => ofRat (P.X i k) * (if k = j then z else β k))
      (finSumR fun k => ofRat (P.X i k) * β k), hd, ar_sub_mul, mul_comm z, mul_comm (β j),
      add_comm]
  rw [h1, sub_eq_add_neg, ar_neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]

private theorem resR_sphere_continuous {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (θ : RVec P.n) (β : Fin P.p → R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧ ∀ γ : Fin P.p → R,
      (∀ j : Fin P.p, absR (γ j - β j) < δ) →
      absR (ofRat (1 / 2) * normSqR (fun i => P.resR γ i - ofRat (θ i)) -
        ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i))) < ε := by
  let Lrow : Fin P.n → R := fun i => finSumR (fun j : Fin P.p => absR (ofRat (R := R) (P.X i j)))
  let A : Fin P.n → R := fun i => absR (P.resR β i - ofRat (θ i))
  let C : R := finSumR fun i : Fin P.n => (ofRat 2 * A i + Lrow i) * Lrow i
  have hLrow_nn : ∀ i, 0 ≤ Lrow i := fun i => finSumR_nonneg fun j => absR_nonneg _
  have hC_nn : 0 ≤ C := finSumR_nonneg fun i =>
    mul_nonneg (ar_add_nonneg (mul_nonneg (le_of_lt (ofRat_two_pos (R := R)))
      (absR_nonneg (P.resR β i - ofRat (θ i)))) (hLrow_nn i)) (hLrow_nn i)
  have hden_pos : 0 < C + ofRat 1 := ar_add_pos_of_nonneg_of_pos hC_nn zero_lt_one
  let δ : R := minR (ofRat 1) (ε / (C + ofRat 1))
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hden_pos)
  refine ⟨δ, hδ_pos, fun γ hγ => ?_⟩
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  have hdiff_i : ∀ i : Fin P.n, absR ((P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i))) ≤
      Lrow i * δ := fun i => by
    have hsub : (P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i)) =
        -(finSumR fun j => ofRat (P.X i j) * (γ j - β j)) := by
      unfold UnifiedProb.resR UnifiedProb.matVecR
      have hc : finSumR (fun j => ofRat (P.X i j) * (γ j - β j)) =
          finSumR (fun j => ofRat (P.X i j) * γ j) - finSumR (fun j => ofRat (P.X i j) * β j) := by
        rw [← finSumR_sub]; exact finSumR_congr fun j => ar_mul_sub _ _ _
      rw [hc, ar_neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, ar_neg_add, ar_neg_add, ar_neg_neg, ar_neg_neg]
      rw [show ofRat (P.y i) + -finSumR (fun j => ofRat (P.X i j) * γ j) + -ofRat (θ i) +
            (-(ofRat (P.y i)) + finSumR (fun j => ofRat (P.X i j) * β j) + ofRat (θ i)) =
          (ofRat (P.y i) + -(ofRat (P.y i))) + (ofRat (θ i) + -ofRat (θ i)) +
          (finSumR (fun j => ofRat (P.X i j) * β j) +
            -finSumR (fun j => ofRat (P.X i j) * γ j)) by ac_rfl,
        add_neg_cancel, add_neg_cancel, zero_add, zero_add, ← sub_eq_add_neg]
    rw [hsub, absR_neg]
    refine le_trans (finSumR_absR_le _) ?_
    have hs : finSumR (fun j => absR (ofRat (P.X i j) * (γ j - β j))) ≤
        finSumR (fun j => absR (ofRat (R := R) (P.X i j)) * δ) :=
      finSumR_le fun j => by
        rw [absR_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt (hγ j)) (absR_nonneg _)
    have hr : finSumR (fun j => absR (ofRat (R := R) (P.X i j)) * δ) = Lrow i * δ := by
      dsimp only [Lrow]; rw [mul_comm (Lrow i) δ, ← finSumR_mul_left]
      exact finSumR_congr fun j => mul_comm _ _
    rwa [hr] at hs
  have hsq_i : ∀ i : Fin P.n,
      absR (sqR (P.resR γ i - ofRat (θ i)) - sqR (P.resR β i - ofRat (θ i))) ≤
        ((ofRat 2 * A i + Lrow i) * Lrow i) * δ := fun i => by
    have h1 := sqR_sub_absR_le (P.resR β i - ofRat (θ i)) (P.resR γ i - ofRat (θ i))
    have hdi := hdiff_i i
    have hdi1 : absR ((P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i))) ≤ Lrow i := by
      have hm := mul_le_mul_of_nonneg_left hδ1 (hLrow_nn i); rw [mul_one] at hm
      exact le_trans hdi hm
    have hfac_nn : 0 ≤ ofRat 2 * A i + Lrow i :=
      ar_add_nonneg (mul_nonneg (le_of_lt (ofRat_two_pos (R := R)))
        (absR_nonneg (P.resR β i - ofRat (θ i)))) (hLrow_nn i)
    have hle := le_trans h1 (le_trans (mul_le_mul_of_nonneg_right
      (add_le_add_left hdi1 (ofRat 2 * A i)) (absR_nonneg _))
      (mul_le_mul_of_nonneg_left hdi hfac_nn))
    rwa [← mul_assoc] at hle
  have htot : absR (normSqR (fun i => P.resR γ i - ofRat (θ i)) -
      normSqR (fun i => P.resR β i - ofRat (θ i))) ≤ C * δ := by
    unfold normSqR; rw [← finSumR_sub]
    refine le_trans (finSumR_absR_le _) ?_
    have hs := finSumR_le hsq_i
    have hr : finSumR (fun i => ((ofRat 2 * A i + Lrow i) * Lrow i) * δ) = C * δ := by
      dsimp only [C]; rw [mul_comm C δ, ← finSumR_mul_left]
      exact finSumR_congr fun i => mul_comm _ _
    rwa [hr] at hs
  have hhalf_le : absR (ofRat (1 / 2) * normSqR (fun i => P.resR γ i - ofRat (θ i)) -
      ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i))) ≤ ofRat (1 / 2) * (C * δ) := by
    rw [← ar_mul_sub, absR_mul, absR_of_nonneg (le_of_lt ofRat_half_pos)]
    exact mul_le_mul_of_nonneg_left htot (le_of_lt ofRat_half_pos)
  have hCd : C * δ < ε := by
    have hle := mul_le_mul_of_nonneg_left (minR_le_right (ofRat 1) (ε / (C + ofRat 1))) hC_nn
    have hlt : C * (ε / (C + ofRat 1)) < (C + ofRat 1) * (ε / (C + ofRat 1)) :=
      mul_lt_mul_of_pos_right (ar_lt_add_r zero_lt_one) (div_pos hε hden_pos)
    rw [mul_comm (C + ofRat 1), div_mul_cancel (ar_ne_of_gt hden_pos)] at hlt
    exact ar_lt_of_le_of_lt hle hlt
  have hhalf1 : ofRat (R := R) (1 / 2) ≤ ofRat 1 :=
    ofRat_le ((rat_div_le_iff (by decide : (0 : Rat) < 2)).mpr (by rw [Rat.one_mul]; decide))
  have hCd_nn : 0 ≤ C * δ := mul_nonneg hC_nn (le_of_lt hδ_pos)
  have hm := mul_le_mul_of_nonneg_right hhalf1 hCd_nn; rw [one_mul] at hm
  exact ar_lt_of_le_of_lt (le_trans hhalf_le hm) hCd

private theorem exists_rat_approx_feas {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {β' : Fin P.p → R} {s' : Fin P.effNg → R}
    (hβ' : P.BoxFeasR β') (hs' : P.NormBoundsR β' s') {δ : R} (hδ : 0 < δ) :
    ∃ (q : RVec P.p) (t : Fin P.effNg → Rat),
      P.BoxFeas q ∧ P.NormBounds q t ∧
      (∀ j : Fin P.p, absR (ofRat (R := R) (q j) - β' j) < δ) ∧
      (∀ g : Fin P.effNg, absR (ofRat (R := R) (t g) - s' g) < δ) := by
  have ht_ex : ∀ g : Fin P.effNg,
      ∃ tg : Rat, 0 ≤ tg ∧ absR (ofRat (R := R) tg - s' g) < δ ∧
        (s' g = 0 → tg = 0) ∧ (0 < s' g → s' g < ofRat (R := R) tg) := fun g => by
    have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · refine ⟨0, Rat.le_refl, ?_, fun _ => rfl, fun hpos => absurd hz (ar_ne_of_gt hpos)⟩
      rw [hz, ofRat_zero, ar_sub_self, absR_zero]; exact hδ
    · rcases exists_rat_between (R := R) (ar_lt_add_r hδ (a := s' g)) with ⟨tg, h1, h2⟩
      refine ⟨tg, Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (by
          rw [ofRat_zero]; exact ar_lt_of_le_of_lt hs0 h1)), ?_,
        fun h0 => absurd h0 hz, fun _ => h1⟩
      rw [absR_lt_iff]
      have hneg_lt : -δ < (0 : R) := by
        have h0 := ar_add_lt_add_right hδ (-δ); rwa [zero_add, add_neg_cancel] at h0
      exact ⟨ar_lt_trans hneg_lt (ar_sub_pos h1), ar_sub_lt_iff.mpr (by rwa [add_comm])⟩
  let t : Fin P.effNg → Rat := fun g => Classical.choose (ht_ex g)
  have ht := fun g => Classical.choose_spec (ht_ex g)
  have hblk_ex : ∀ j : Fin P.p, ∃ g : Fin P.effNg, P.g0 g ≤ j.val ∧ j.val < P.g1 g ∧
      ∀ g' : Fin P.effNg, (P.g0 g' ≤ j.val ∧ j.val < P.g1 g') → g' = g := fun j =>
    partition_unique_blockR P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
  let blk : Fin P.p → Fin P.effNg := fun j => Classical.choose (hblk_ex j)
  have hblk := fun j => Classical.choose_spec (hblk_ex j)
  have hp_pos : (0 : R) < ofRat (P.p : Rat) := ofRat_pos (Rat.natCast_pos.mpr P.hp.1)
  have hq_ex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧
        absR (ofRat (R := R) qj - β' j) < δ ∧ (s' (blk j) = 0 → qj = 0) ∧
        (0 < s' (blk j) →
          sqR (ofRat (R := R) qj) - sqR (β' j) ≤
            (sqR (ofRat (R := R) (t (blk j))) - sqR (s' (blk j))) / ofRat (P.p : Rat)) := by
    intro j; let g := blk j; have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · have hle0 : sqR (β' j) ≤ 0 := by
        have h1 := rangeSumR_le_of_nonneg_single (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
          (f := fun k => sqR (β' k)) (fun k _ _ => sq_nonneg (β' k)) (hblk j).1 (hblk j).2.1
        have h2 := (hs' g).2
        rw [hz, show sqR (0 : R) = 0 from mul_zero 0] at h2
        exact le_trans h1 h2
      have hβ0 : β' j = 0 := sqR_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg (β' j)))
      have hlo0 : loSat (P.lo j) 0 := by
        have h := (hβ' j).1; rw [hβ0] at h
        cases hlo : P.lo j with
        | none => trivial
        | some l => rw [hlo] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      have hhi0 : hiSat (P.hi j) 0 := by
        have h := (hβ' j).2; rw [hβ0] at h
        cases hhi : P.hi j with
        | none => trivial
        | some h' => rw [hhi] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      refine ⟨0, hlo0, hhi0, ?_, fun _ => rfl, fun hpos => absurd hz (ar_ne_of_gt hpos)⟩
      rw [hβ0, ofRat_zero, ar_sub_self, absR_zero]; exact hδ
    · have hpos : 0 < s' g :=
        ar_lt_of_not_le fun hle => hz (le_antisymm hle hs0)
      have ht_gt : s' g < ofRat (R := R) (t g) := (ht g).2.2.2 hpos
      have hΔ_pos : 0 < sqR (ofRat (R := R) (t g)) - sqR (s' g) := by
        rw [ar_sq_sub_sq]
        exact mul_pos (ar_sub_pos ht_gt)
          (ar_add_pos_of_pos_of_nonneg (ar_lt_trans hpos ht_gt) hs0)
      let fac : R := ofRat 2 * absR (β' j) + ofRat 1
      have hfac_pos : 0 < fac :=
        ar_add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (β' j))) zero_lt_one
      let margin : R := (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat)
      let δj : R := minR δ (minR (ofRat 1) (margin / fac))
      have hδj_pos : 0 < δj :=
        lt_minR hδ (lt_minR zero_lt_one (div_pos (div_pos hΔ_pos hp_pos) hfac_pos))
      rcases exists_rat_approx_in_box_opt (P.lo j) (P.hi j) (β' j) (hβ' j).1 (hβ' j).2 hδj_pos
        with ⟨qj, hloq, hhiq, hdist⟩
      have hdist_1 : absR (ofRat (R := R) qj - β' j) ≤ ofRat 1 :=
        le_trans (le_of_lt hdist)
          (le_trans (minR_le_right δ _) (minR_le_left (ofRat (R := R) 1) _))
      have hdist_m : absR (ofRat (R := R) qj - β' j) ≤ margin / fac :=
        le_trans (le_of_lt hdist)
          (le_trans (minR_le_right δ _) (minR_le_right (ofRat (R := R) 1) _))
      have hdist_δ : absR (ofRat (R := R) qj - β' j) < δ :=
        ar_lt_of_lt_of_le hdist (minR_le_left δ _)
      refine ⟨qj, hloq, hhiq, hdist_δ, fun h0 => absurd h0 hz, fun _ => ?_⟩
      have hle2 : absR (sqR (ofRat (R := R) qj) - sqR (β' j)) ≤ fac * (margin / fac) :=
        le_trans (sqR_sub_absR_le (β' j) (ofRat qj))
          (le_trans (mul_le_mul_of_nonneg_right
              (add_le_add_left hdist_1 (ofRat 2 * absR (β' j))) (absR_nonneg _))
            (mul_le_mul_of_nonneg_left hdist_m (le_of_lt hfac_pos)))
      rw [mul_comm, div_mul_cancel (ar_ne_of_gt hfac_pos)] at hle2
      exact le_trans (le_absR (sqR (ofRat (R := R) qj) - sqR (β' j))) hle2
  let q : RVec P.p := fun j => Classical.choose (hq_ex j)
  have hq := fun j => Classical.choose_spec (hq_ex j)
  have hq_norm : P.NormBounds q t := by
    intro g; refine ⟨(ht g).1, ?_⟩
    rw [← ofRat_le_iff (R := R), ofRat_rangeSum, ofRat_sq,
      rangeSumR_congr (fun j _ _ => ofRat_sq (q j))]
    by_cases hz : s' g = 0
    · have h0 : rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) = 0 := by
        unfold rangeSumR
        rw [finSumR_congr (g := fun _ => (0 : R)) (fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]
            have hgb : g = blk j := (hblk j).2.2 g hr
            have hqj0 : q j = 0 := (hq j).2.2.2.1 (hgb ▸ hz)
            rw [hqj0, ofRat_zero]; exact mul_zero 0
          · simp [hr]), finSumR_zero]
      rw [h0]; exact sq_nonneg _
    · have hpos : 0 < s' g := ar_lt_of_not_le fun hle => hz (le_antisymm hle (hs' g).1)
      have hΔ_nn : 0 ≤ (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat) := by
        have ht_gt := (ht g).2.2.2 hpos
        refine div_nonneg ?_ hp_pos
        rw [ar_sq_sub_sq]
        exact le_of_lt (mul_pos (ar_sub_pos ht_gt)
          (ar_add_pos_of_pos_of_nonneg (ar_lt_trans hpos ht_gt) (hs' g).1))
      have hdiff_le :
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) -
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (β' j)) ≤
          sqR (ofRat (R := R) (t g)) - sqR (s' g) := by
        rw [← rangeSumR_sub]; unfold rangeSumR
        have hs := finSumR_le (f := fun j : Fin P.p =>
            if P.g0 g ≤ j.val ∧ j.val < P.g1 g then sqR (ofRat (R := R) (q j)) - sqR (β' j) else 0)
          (g := fun _ => (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat))
          (fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr, and_self, ↓reduceIte]
              have hgb : g = blk j := (hblk j).2.2 g hr
              exact hgb ▸ (hq j).2.2.2.2 (hgb ▸ hpos)
            · simp [hr, hΔ_nn])
        rw [finSumR_const, mul_comm, div_mul_cancel (ar_ne_of_gt hp_pos)] at hs; exact hs
      have hsum := ar_add_le_add hdiff_le (hs' g).2
      rwa [ar_sub_add_cancel, ar_sub_add_cancel] at hsum
  exact ⟨q, t, fun j => ⟨(hq j).1, (hq j).2.1⟩, hq_norm,
    fun j => (hq j).2.2.1, fun g => (ht g).2.1⟩

/-- **Universal `[ArchimedeanField R]` Dual Sphere for ALL `UnifiedProb` (`BWEN` + `ELITIST_L12` +
`GROUP_SGL`, arbitrary box bounds, `<= std3`):**
For ANY rational `(β, s)` and dual `(θ, C)` with certified gap `≤ gap`, EVERY global minimizer
`(β*, s*)` over **any** `[ArchimedeanField R]` lies inside the residual sphere
`‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (2 * gap)`! -/
public theorem UnifiedProb.dual_gap_sphere_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {β : RVec P.p} {s : Fin P.effNg → Rat} {θ : RVec P.n} {C : Fin P.effNg → Rat} {gap : Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g))
    (hgap : P.unifiedObj β s - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤ gap)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz) :
    normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (2 * gap) := by
  let Dθ : Rat := dot P.y θ - (1 / 2) * normSq θ - finSum C
  have hlower : ofRat (R := R) Dθ ≤
      P.objR βstar sStar - ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) := by
    apply le_of_forall_pos_lt; intro ε hε
    have hε2 : 0 < ε / ofRat 2 := div_pos hε ofRat_two_pos
    rcases P.objR_continuous βstar sStar hε2 with ⟨δ1, hδ1, hcont1⟩
    rcases resR_sphere_continuous P θ βstar hε2 with ⟨δ2, hδ2, hcont2⟩
    let δ : R := minR δ1 δ2
    have hδ : 0 < δ := lt_minR hδ1 hδ2
    rcases exists_rat_approx_feas P hstar hsStar hδ with ⟨q, t, hq, ht, hqd, htd⟩
    have h1 := hcont1 (fun j => ofRat (q j)) (fun g => ofRat (t g))
      (fun j => ar_lt_of_lt_of_le (hqd j) (minR_le_left δ1 δ2))
      (fun g => ar_lt_of_lt_of_le (htd g) (minR_le_left δ1 δ2))
    have h2 := hcont2 (fun j => ofRat (q j))
      (fun j => ar_lt_of_lt_of_le (hqd j) (minR_le_right δ1 δ2))
    have hsphQ := P.dual_gap_sphere hq ht hC
    have hrat_le : Dθ ≤ P.unifiedObj q t - (1 / 2) * normSq (vecSub (P.res q) θ) := by
      dsimp only [Dθ]
      have hadd := Rat.add_le_add_left (c := dot P.y θ - (1 / 2) * normSq θ - finSum C) |>.mpr hsphQ
      rw [Rat.sub_eq_add_neg (P.unifiedObj q t),
        Rat.add_comm (P.unifiedObj q t), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm] at hadd
      have hsub := Rat.add_le_add_left (c := -((1 / 2) * normSq (vecSub (P.res q) θ))) |>.mpr hadd
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add,
        Rat.add_comm (-_), ← Rat.sub_eq_add_neg] at hsub
      exact hsub
    have hR_le : ofRat (R := R) Dθ ≤
        P.objR (fun j => ofRat (q j)) (fun g => ofRat (t g)) -
        ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) := by
      have hof := ofRat_le (R := R) hrat_le
      rw [ofRat_sub (P.unifiedObj q t), ofRat_mul,
        ofRat_normSq (R := R) (vecSub (P.res q) θ)] at hof
      rw [← P.objR_ofRat (R := R) q t] at hof
      have hresEq : normSqR (fun i => ofRat (R := R) (vecSub (P.res q) θ i)) =
          normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) := by
        unfold normSqR; exact finSumR_congr fun i => by
          dsimp only; unfold vecSub; rw [ofRat_sub, ← P.resR_ofRat]
      rwa [hresEq] at hof
    have h1a := ar_sub_lt_iff.mp (absR_lt_iff.mp h1).2
    rw [add_comm (ε / ofRat 2)] at h1a
    have h2a := (absR_lt_iff.mp h2).1
    have h2b : ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) <
        ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
        ε / ofRat 2 := by
      have hm := ar_add_lt_add_left h2a
        (ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) + ε / ofRat 2)
      rw [show ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) + ε / ofRat 2 +
            -(ε / ofRat 2) =
          ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) by
            rw [add_assoc, add_neg_cancel, add_zero],
        sub_eq_add_neg,
        show ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) + ε / ofRat 2 +
            (ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
              -(ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)))) =
          ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
            ε / ofRat 2 by
            rw [show ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) +
                  ε / ofRat 2 + (ofRat (1 / 2) *
                    normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
                  -(ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)))) =
                (ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) +
                  -(ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)))) +
                (ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
                  ε / ofRat 2) by ac_rfl,
              add_neg_cancel, zero_add]] at hm
      exact hm
    have hhalf2 : ε / ofRat 2 + ε / ofRat 2 = ε := by
      rw [← ar_ofRat_two_mul, mul_comm, div_mul_cancel (ar_ne_of_gt ofRat_two_pos)]
    have hcomb : ofRat (R := R) Dθ +
        ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) <
        P.objR βstar sStar + ε := by
      have hA := ar_lt_of_le_of_lt (ar_le_sub_iff.mp hR_le) h1a
      have hB := ar_add_lt_add_right hA
        (ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)))
      have hC := ar_add_lt_add_left h2b (P.objR βstar sStar + ε / ofRat 2)
      have hD := ar_lt_trans hB hC
      have hcancel : ∀ {x y z : R}, x + z < y + z → x < y := fun {x y z} h =>
        ar_lt_of_not_le fun hle => ar_not_le h (add_le_add_right hle z)
      apply hcancel (z := ofRat (1 / 2) *
        normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)))
      rw [show ofRat (R := R) Dθ +
            ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) +
            ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) =
          ofRat (R := R) Dθ +
            ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
            ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) by ac_rfl,
        ← hhalf2,
        show P.objR βstar sStar + (ε / ofRat 2 + ε / ofRat 2) +
            ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) =
          P.objR βstar sStar + ε / ofRat 2 +
            (ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) +
              ε / ofRat 2) by ac_rfl]
      exact hD
    rw [show P.objR βstar sStar -
          ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) + ε =
        P.objR βstar sStar + ε -
          ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) by
        rw [sub_eq_add_neg, sub_eq_add_neg]; ac_rfl]
    exact ar_lt_sub_iff.mpr hcomb
  have hopt : P.objR βstar sStar ≤ ofRat (P.unifiedObj β s) := by
    rw [← P.objR_ofRat]
    exact hmin (fun j => ofRat (β j)) (fun g => ofRat (s g))
      ((P.boxFeasR_ofRat_iff β).mpr hβ) ((P.normBoundsR_ofRat_iff β s).mpr hs)
  have hgapR : ofRat (R := R) (P.unifiedObj β s) - ofRat Dθ ≤ ofRat gap := by
    rw [← ofRat_sub]; exact ofRat_le hgap
  have hhalf_le : ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤
      ofRat gap := by
    have h1 := ar_le_sub_iff.mp hlower
    have h2 := le_trans h1 hopt
    have h3 : ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤
        ofRat (R := R) (P.unifiedObj β s) - ofRat Dθ := by
      rw [ar_le_sub_iff, add_comm]; exact h2
    exact le_trans h3 hgapR
  have hmul := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt (ofRat_two_pos (R := R)))
  rw [← mul_assoc, ar_two_mul_half, one_mul, ← ofRat_mul] at hmul
  exact hmul

/-- Dual-sphere correlation bracket over ANY `[ArchimedeanField R]`. -/
public theorem UnifiedProb.corrR_bracket_of_sphere {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {θ : RVec P.n} (j : Fin P.p)
    {tmpLo tmpHi cn rad delta vlo vhi : Rat}
    (hcn0 : 0 ≤ cn) (hcnSq : finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn)
    (hrad0 : 0 ≤ rad)
    (hsph : normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (ratSq rad))
    (hdotLo : tmpLo ≤ P.xtVec θ j) (hdotHi : P.xtVec θ j ≤ tmpHi)
    (hdel : cn * rad ≤ delta)
    (hvlo : vlo ≤ tmpLo - delta) (hvhi : tmpHi + delta ≤ vhi) :
    ofRat vlo ≤ P.corrR βstar j ∧ P.corrR βstar j ≤ ofRat vhi := by
  have hcs := cauchy_schwarz_sqR (R := R)
    (fun i : Fin P.n => ofRat (P.X i j)) (fun i : Fin P.n => P.resR βstar i - ofRat (θ i))
  have hdiff_eq : finSumR (fun i : Fin P.n =>
      ofRat (P.X i j) * (P.resR βstar i - ofRat (θ i))) =
      P.corrR βstar j - ofRat (P.xtVec θ j) := by
    unfold UnifiedProb.corrR UnifiedProb.xtVec UnifiedProb.col dot
    rw [ofRat_finSum, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [ofRat_mul, ar_mul_sub]
  unfold dotR at hcs
  rw [hdiff_eq] at hcs
  have hcolSqR : normSqR (fun i : Fin P.n => ofRat (R := R) (P.X i j)) ≤ sqR (ofRat cn) := by
    rw [← ofRat_sq]; unfold normSqR
    have heq : finSumR (fun i : Fin P.n => sqR (ofRat (R := R) (P.X i j))) =
        ofRat (R := R) (finSum (fun i : Fin P.n => ratSq (P.X i j))) := by
      rw [ofRat_finSum]; exact finSumR_congr fun i => (ofRat_sq (P.X i j)).symm
    rw [heq]; exact ofRat_le hcnSq
  have hsq_le : sqR (absR (P.corrR βstar j - ofRat (P.xtVec θ j))) ≤
      sqR (ofRat (cn * rad)) := by
    rw [absR_sq, ofRat_mul]
    have h1 := mul_le_mul_of_nonneg_right hcolSqR
      (normSqR_nonneg (R := R) (fun i => P.resR βstar i - ofRat (θ i)))
    have h2 := mul_le_mul_of_nonneg_left (by rwa [ofRat_sq] at hsph) (sq_nonneg (ofRat cn))
    have h3 : sqR (ofRat (R := R) cn) * sqR (ofRat rad) = sqR (ofRat cn * ofRat rad) := by
      unfold sqR; ac_rfl
    exact le_trans hcs (le_trans h1 (h3 ▸ h2))
  have habs : absR (P.corrR βstar j - ofRat (P.xtVec θ j)) ≤ ofRat (cn * rad) :=
    le_of_sqR_le (ofRat_nonneg (Rat.mul_nonneg hcn0 hrad0)) hsq_le
  have hle1 := le_trans (le_absR (P.corrR βstar j - ofRat (P.xtVec θ j))) habs
  have hle2 := le_trans (neg_le_absR (P.corrR βstar j - ofRat (P.xtVec θ j))) habs
  have hdl := ofRat_le (R := R) hdotLo
  have hdh := ofRat_le (R := R) hdotHi
  have hde := ofRat_le (R := R) hdel
  have hvl := ofRat_le (R := R) hvlo; rw [ofRat_sub] at hvl
  have hvh := ofRat_le (R := R) hvhi; rw [ofRat_add] at hvh
  refine ⟨?_, ?_⟩
  · rw [ar_neg_sub] at hle2
    have hlow : ofRat (R := R) (P.xtVec θ j) - ofRat delta ≤ P.corrR βstar j := by
      rw [ar_sub_le_iff, add_comm]
      exact ar_sub_le_iff.mp (le_trans hle2 hde)
    exact le_trans hvl (le_trans (ar_sub_le_sub hdl (le_refl _)) hlow)
  · have hhi : P.corrR βstar j ≤ ofRat (R := R) (P.xtVec θ j) + ofRat delta := by
      rw [add_comm]; exact ar_sub_le_iff.mp (le_trans hle1 hde)
    exact le_trans hhi (le_trans (ar_add_le_add hdh (le_refl _)) hvh)

/-! ## 3. Exact 1D Gap-Safe Screening Rules over `[ArchimedeanField R]` -/

private theorem min_coord_excess_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {z : R} (hlo : loSatR (P.lo j) z) (hhi : hiSatR (P.hi j) z) :
    0 ≤ ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) -
        P.corrR βstar j * (z - βstar j) +
        (P.penCoordR j z - P.penCoordR j (βstar j)) := by
  let β' : Fin P.p → R := fun k => if k = j then z else βstar k
  let s' : Fin P.effNg → R := fun g =>
    if P.g0 g ≤ j.val ∧ j.val < P.g1 g then sStar g + absR (z - βstar j) else sStar g
  have hβ'_feas : P.BoxFeasR β' := fun k => by
    dsimp only [β']; by_cases hkj : k = j
    · subst hkj; simp [hlo, hhi]
    · simp [hkj, hstar k]
  have hs'_norm : P.NormBoundsR β' s' := fun g => by
    dsimp only [s']; by_cases hmem : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hmem, and_self, ↓reduceIte]
      refine ⟨ar_add_nonneg (hsStar g).1 (absR_nonneg (z - βstar j)), ?_⟩
      have hdiff : rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (β' k)) -
          rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (βstar k)) = sqR z - sqR (βstar j) := by
        rw [← rangeSumR_sub]; unfold rangeSumR
        rw [finSumR_congr (g := fun k => if k = j then sqR z - sqR (βstar j) else 0) (fun k => by
          by_cases hkj : k = j
          · subst hkj; simp [β', hmem]
          · dsimp only [β']; simp [hkj, ar_sub_self]), finSumR_ite_eq]
      have hsq_b : sqR (βstar j) ≤ sqR (sStar g) :=
        le_trans (rangeSumR_le_of_nonneg_single (fun k _ _ => sq_nonneg (βstar k)) hmem.1 hmem.2)
          (hsStar g).2
      have habs_b : absR (βstar j) ≤ sStar g := by
        rw [← absR_sq] at hsq_b; exact le_of_sqR_le (hsStar g).1 hsq_b
      have hsq_z : sqR z - sqR (βstar j) ≤
          ofRat 2 * sStar g * absR (z - βstar j) + sqR (absR (z - βstar j)) := by
        have h1 := sqR_sub_absR_le (βstar j) z
        have hle := le_absR (sqR z - sqR (βstar j))
        have hm := mul_le_mul_of_nonneg_right
          (add_le_add_right
            (mul_le_mul_of_nonneg_left habs_b (le_of_lt (ofRat_two_pos (R := R))))
            (absR (z - βstar j)))
          (absR_nonneg (z - βstar j))
        have htrans := le_trans (le_trans hle h1) hm
        rwa [right_distrib] at htrans
      have hsq_s' : sqR (sStar g + absR (z - βstar j)) =
          sqR (sStar g) + ofRat 2 * sStar g * absR (z - βstar j) + sqR (absR (z - βstar j)) :=
        ar_sq_add (sStar g) (absR (z - βstar j))
      have hsum := ar_add_le_add (hsStar g).2 (hdiff ▸ hsq_z)
      rw [add_comm (rangeSumR _ _ _), ar_sub_add_cancel, ← add_assoc, ← hsq_s'] at hsum
      exact hsum
    · simp only [hmem, ↓reduceIte]
      have heq : rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (β' k)) =
          rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (βstar k)) :=
        rangeSumR_congr fun k h0 h1 => by
          have hne : k ≠ j := fun h => hmem (h ▸ ⟨h0, h1⟩)
          simp [β', hne]
      rw [heq]; exact hsStar g
  have hopt := hmin β' s' hβ'_feas hs'_norm
  have hfit : ofRat (1 / 2) * normSqR (P.resR β') - ofRat (1 / 2) * normSqR (P.resR βstar) =
      ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) - P.corrR βstar j * (z - βstar j) := by
    have hns : normSqR (P.resR β') - normSqR (P.resR βstar) =
        P.colSqR j * sqR (z - βstar j) - ofRat 2 * P.corrR βstar j * (z - βstar j) := by
      unfold normSqR UnifiedProb.colSqR UnifiedProb.corrR
      rw [← finSumR_sub, mul_comm _ (sqR (z - βstar j)), ← finSumR_mul_left,
        show ofRat 2 * finSumR (fun i => ofRat (P.X i j) * P.resR βstar i) * (z - βstar j) =
          finSumR (fun i => ofRat 2 * (z - βstar j) * (ofRat (P.X i j) * P.resR βstar i)) by
          rw [mul_assoc, mul_comm (finSumR _), ← mul_assoc, ← finSumR_mul_left],
        ← finSumR_sub]
      exact finSumR_congr fun i => by
        rw [setCoordR_resR P βstar j z i, ar_sq_sub]
        let d := z - βstar j
        change sqR (P.resR βstar i) - ofRat 2 * P.resR βstar i * (d * ofRat (P.X i j)) +
            sqR (d * ofRat (P.X i j)) - sqR (P.resR βstar i) =
          sqR d * sqR (ofRat (R := R) (P.X i j)) -
            ofRat 2 * d * (ofRat (P.X i j) * P.resR βstar i)
        unfold sqR
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          show P.resR βstar i * P.resR βstar i +
                -(ofRat 2 * P.resR βstar i * (d * ofRat (P.X i j))) +
                d * ofRat (P.X i j) * (d * ofRat (P.X i j)) +
                -(P.resR βstar i * P.resR βstar i) =
              (P.resR βstar i * P.resR βstar i + -(P.resR βstar i * P.resR βstar i)) +
              d * d * (ofRat (P.X i j) * ofRat (P.X i j)) +
              -(ofRat 2 * d * (ofRat (P.X i j) * P.resR βstar i)) by ac_rfl,
          add_neg_cancel, zero_add]
    have h1 : ofRat (1 / 2) * (normSqR (P.resR β') - normSqR (P.resR βstar)) =
        ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) - P.corrR βstar j * (z - βstar j) := by
      rw [hns, ar_mul_sub, ← mul_assoc,
        show ofRat (1 / 2) * (ofRat 2 * P.corrR βstar j * (z - βstar j)) =
          (ofRat (1 / 2) * ofRat 2) * (P.corrR βstar j * (z - βstar j)) by ac_rfl,
        ar_half_mul_two, one_mul]
    rw [← ar_mul_sub, h1]
  have hpen : finSumR (fun g => P.blockPenR g β' (s' g)) -
      finSumR (fun g => P.blockPenR g βstar (sStar g)) =
      P.penCoordR j z - P.penCoordR j (βstar j) := by
    rw [← finSumR_sub]
    obtain ⟨g0, hg0, hg1, huniq⟩ := partition_unique_blockR P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
    have hcongr : finSumR (fun g => P.blockPenR g β' (s' g) - P.blockPenR g βstar (sStar g)) =
        finSumR (fun g => if g = g0 then P.penCoordR j z - P.penCoordR j (βstar j) else 0) := by
      refine finSumR_congr fun g => ?_
      by_cases hgg : g = g0
      · subst hgg; simp only [↓reduceIte]
        have hbase_diff : rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (β' k)) -
            rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (βstar k)) =
            P.penCoordR j z - P.penCoordR j (βstar j) := by
          rw [← rangeSumR_sub]; unfold rangeSumR
          rw [finSumR_congr (g := fun k => if k = j then
              P.penCoordR j z - P.penCoordR j (βstar j) else 0) (fun k => by
            by_cases hkj : k = j
            · subst hkj; dsimp only [β', UnifiedProb.g0, UnifiedProb.g1]
              simp only [hg0, hg1, and_self, ↓reduceIte]
            · dsimp only [β']; simp only [hkj, ↓reduceIte]
              split
              · exact ar_sub_self _
              · rfl), finSumR_ite_eq]
        unfold UnifiedProb.blockPenR
        rcases hbwen g hg0 hg1 with hk | hw
        · rw [hk]; exact hbase_diff
        · have hw0 : ofRat (R := R) (P.gWeight g) = 0 := by rw [hw, ofRat_zero]
          have hw20 : ofRat (R := R) (P.gWeight g / 2) = 0 := by
            rw [hw, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul], ofRat_zero]
          cases P.gKind g <;> simp only [hw0, hw20, zero_mul, add_zero] <;> exact hbase_diff
      · simp only [hgg, ↓reduceIte]
        have hnot : ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) := fun hm => hgg (huniq g hm)
        have hβeq : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g → β' k = βstar k := by
          intro k h0 h1; have hne : k ≠ j := fun h => hnot (h ▸ ⟨h0, h1⟩); simp [β', hne]
        have hseq : s' g = sStar g := by simp [s', hnot]
        unfold UnifiedProb.blockPenR
        have hbase : rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (β' k)) =
            rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (βstar k)) :=
          rangeSumR_congr fun k h0 h1 => by rw [hβeq k h0 h1]
        have habs : rangeSumR (P.g0 g) (P.g1 g) (fun k => absR (β' k)) =
            rangeSumR (P.g0 g) (P.g1 g) (fun k => absR (βstar k)) :=
          rangeSumR_congr fun k h0 h1 => by rw [hβeq k h0 h1]
        cases P.gKind g <;> simp only [hbase, habs, hseq, ar_sub_self]
    rw [hcongr, finSumR_ite_eq]
  unfold UnifiedProb.objR at hopt
  have hdiff := ar_sub_nonneg hopt
  rw [show ofRat (1 / 2) * normSqR (P.resR β') + finSumR (fun g => P.blockPenR g β' (s' g)) -
        (ofRat (1 / 2) * normSqR (P.resR βstar) +
          finSumR (fun g => P.blockPenR g βstar (sStar g))) =
      (ofRat (1 / 2) * normSqR (P.resR β') - ofRat (1 / 2) * normSqR (P.resR βstar)) +
        (finSumR (fun g => P.blockPenR g β' (s' g)) -
          finSumR (fun g => P.blockPenR g βstar (sStar g))) by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ar_neg_add]; ac_rfl,
    hfit, hpen] at hdiff
  exact hdiff

private theorem quad_nonneg_implies_lin_nonneg {R : Type u} [ArchimedeanField R]
    {A B Δ : R} (hA : 0 ≤ A) (hΔ : 0 < Δ)
    (h : ∀ ε : R, 0 < ε → ε ≤ Δ → 0 ≤ A * sqR ε + B * ε) : 0 ≤ B := by
  by_cases hB : 0 ≤ B
  · exact hB
  · exfalso
    have hBneg : 0 < -B := ar_neg_pos (ar_lt_of_not_le hB)
    have hden : 0 < A + ofRat 1 := ar_add_pos_of_nonneg_of_pos hA zero_lt_one
    let ε : R := minR Δ ((-B) / (ofRat 2 * (A + ofRat 1)))
    have hε_pos : 0 < ε := lt_minR hΔ (div_pos hBneg (mul_pos ofRat_two_pos hden))
    have hε_le : ε ≤ Δ := minR_le_left _ _
    have hε_bd : ε ≤ (-B) / (ofRat 2 * (A + ofRat 1)) := minR_le_right _ _
    have hq := h ε hε_pos hε_le
    have hAε : A * ε ≤ (-B) / ofRat 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hε_bd hA
      have hm2 := mul_le_mul_of_nonneg_right (ar_le_add_r (a := A) (le_of_lt zero_lt_one))
        (div_nonneg (le_of_lt hBneg) (mul_pos ofRat_two_pos hden))
      have hcancel : (A + ofRat 1) * ((-B) / (ofRat 2 * (A + ofRat 1))) = (-B) / ofRat 2 := by
        have h2ne : ofRat (R := R) 2 ≠ 0 := ar_ne_of_gt ofRat_two_pos
        apply mul_right_cancel h2ne
        rw [div_mul_cancel h2ne,
          show (A + ofRat 1) * ((-B) / (ofRat 2 * (A + ofRat 1))) * ofRat 2 =
            ((-B) / (ofRat 2 * (A + ofRat 1))) * (ofRat 2 * (A + ofRat 1)) by ac_rfl,
          div_mul_cancel (ar_ne_of_gt (mul_pos ofRat_two_pos hden))]
      exact le_trans hm1 (hcancel ▸ hm2)
    have hlt : A * ε + B < 0 := by
      have hhalf : (-B) / ofRat 2 < -B := by
        rw [div_lt_iff ofRat_two_pos, mul_comm, ar_ofRat_two_mul]; exact ar_lt_add_r hBneg
      have h1 := ar_lt_of_le_of_lt hAε hhalf
      have h2 := ar_add_lt_add_right h1 B
      rwa [neg_add_cancel] at h2
    have hprod : (A * ε + B) * ε < 0 := by
      have := mul_lt_mul_of_pos_right hlt hε_pos; rwa [zero_mul] at this
    rw [right_distrib, mul_assoc] at hprod
    exact ar_not_le hprod hq

private theorem ar_add_sub_add {R : Type u} [ArchimedeanField R] (a b c d : R) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ar_neg_add]; ac_rfl
private theorem penCoordR_right_slope {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hx : 0 < x) (_hε0 : 0 < ε) (hεx : ε ≤ x) :
    P.penCoordR j (x - ε) - P.penCoordR j x =
      -ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have hxe : 0 ≤ x - ε := ar_sub_nonneg hεx
  unfold UnifiedProb.penCoordR
  rw [ar_posPart_nonneg hx0, ar_negPart_nonneg hx0, ar_posPart_nonneg hxe, ar_negPart_nonneg hxe,
    mul_zero, add_zero, add_zero, ar_add_sub_add, ← ar_mul_sub, ar_half_rho_sq_sub,
    show x - ε - x = -ε by
      rw [sub_eq_add_neg, sub_eq_add_neg, show x + -ε + -x = (x + -x) + -ε by ac_rfl,
        add_neg_cancel, zero_add],
    mul_comm (ofRat (P.lamPos j)) (-ε), ← add_assoc, ← left_distrib]

private theorem penCoordR_left_slope {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hx : x < 0) (_hε0 : 0 < ε) (hεx : ε ≤ -x) :
    P.penCoordR j (x + ε) - P.penCoordR j x =
      -ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε := by
  have hxe : x + ε ≤ 0 := by
    have h1 := add_le_add_left hεx x; rwa [add_neg_cancel] at h1
  have hxle : x ≤ 0 := le_of_lt hx
  unfold UnifiedProb.penCoordR
  rw [ar_posPart_nonpos hxle, ar_negPart_nonpos hxle, ar_posPart_nonpos hxe, ar_negPart_nonpos hxe,
    mul_zero, zero_add, zero_add, ar_add_sub_add, ← ar_mul_sub, ar_half_rho_sq_add,
    show -(x + ε) - -x = -ε by
      rw [ar_neg_add, sub_eq_add_neg, ar_neg_neg,
        show -x + -ε + x = (-x + x) + -ε by ac_rfl, neg_add_cancel, zero_add],
    mul_comm (ofRat (P.lamNeg j)) (-ε), ← add_assoc, ar_mul_sub, neg_mul, neg_mul,
    sub_eq_add_neg, ar_neg_neg]

private theorem penCoordR_step_down_pos_or_neg {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hε0 : 0 < ε) :
    (0 < x → ε ≤ x →
      P.penCoordR j (x - ε) - P.penCoordR j x =
        -ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) ∧
    (x ≤ 0 →
      P.penCoordR j (x - ε) - P.penCoordR j x =
        ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) := by
  refine ⟨fun hx hεx => penCoordR_right_slope P j hx hε0 hεx, fun hx => ?_⟩
  have hxe : x - ε ≤ 0 :=
    le_of_lt (ar_sub_lt_iff.mpr (by rw [zero_add]; exact ar_lt_of_le_of_lt hx hε0))
  unfold UnifiedProb.penCoordR
  rw [ar_posPart_nonpos hx, ar_negPart_nonpos hx, ar_posPart_nonpos hxe, ar_negPart_nonpos hxe,
    mul_zero, zero_add, zero_add, ar_add_sub_add, ← ar_mul_sub, ar_half_rho_sq_sub,
    show -(x - ε) - -x = ε by
      rw [ar_neg_sub, sub_eq_add_neg, sub_eq_add_neg, ar_neg_neg,
        show ε + -x + x = ε + (-x + x) by ac_rfl, neg_add_cancel, add_zero],
    mul_comm (ofRat (P.lamNeg j)) ε, ← add_assoc, ar_mul_sub, neg_mul, sub_eq_add_neg]

private theorem penCoordR_step_up_pos_or_neg {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hε0 : 0 < ε) :
    (0 ≤ x →
      P.penCoordR j (x + ε) - P.penCoordR j x =
        ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) ∧
    (x < 0 → ε ≤ -x →
      P.penCoordR j (x + ε) - P.penCoordR j x =
        -ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) := by
  refine ⟨fun hx => ?_, fun hx hεx => penCoordR_left_slope P j hx hε0 hεx⟩
  have hxe : 0 ≤ x + ε := le_of_lt (ar_add_pos_of_nonneg_of_pos hx hε0)
  unfold UnifiedProb.penCoordR
  rw [ar_posPart_nonneg hx, ar_negPart_nonneg hx, ar_posPart_nonneg hxe, ar_negPart_nonneg hxe,
    mul_zero, add_zero, add_zero, ar_add_sub_add, ← ar_mul_sub, ar_half_rho_sq_add,
    show x + ε - x = ε by
      rw [sub_eq_add_neg, show x + ε + -x = (x + -x) + ε by ac_rfl, add_neg_cancel, zero_add],
    mul_comm (ofRat (P.lamPos j)) ε, ← add_assoc, ← left_distrib]

private theorem curv_R_nonneg {R : Type u} [ArchimedeanField R] (P : UnifiedProb) (j : Fin P.p) :
    (0 : R) ≤ ofRat (1 / 2) * P.colSqR j + ofRat (P.rho j / 2) :=
  ar_add_nonneg
    (mul_nonneg (le_of_lt (ofRat_half_pos (R := R))) (finSumR_nonneg fun _ => sq_nonneg _))
    (ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)))

private theorem excess_sub_rearr {R : Type u} [ArchimedeanField R]
    (C P_r c S x ε : R) (h : 0 ≤ C * sqR (x - ε - x) - c * (x - ε - x) + (-ε * S + P_r * sqR ε)) :
    0 ≤ (C + P_r) * sqR ε + (c - S) * ε := by
  have hx : x - ε - x = -ε := by
    rw [sub_eq_add_neg, sub_eq_add_neg, show x + -ε + -x = (x + -x) + -ε by ac_rfl,
      add_neg_cancel, zero_add]
  rw [hx, ar_sq_neg, mul_neg, sub_eq_add_neg, ar_neg_neg, neg_mul] at h
  rw [right_distrib, ar_sub_mul, sub_eq_add_neg,
    show C * sqR ε + P_r * sqR ε + (c * ε + -(S * ε)) =
      C * sqR ε + c * ε + (-(ε * S) + P_r * sqR ε) by
      rw [mul_comm S ε]; ac_rfl]
  exact h

private theorem excess_sub_plus_rearr {R : Type u} [ArchimedeanField R]
    (C P_r c S x ε : R) (h : 0 ≤ C * sqR (x - ε - x) - c * (x - ε - x) + (ε * S + P_r * sqR ε)) :
    0 ≤ (C + P_r) * sqR ε + (c + S) * ε := by
  have hx : x - ε - x = -ε := by
    rw [sub_eq_add_neg, sub_eq_add_neg, show x + -ε + -x = (x + -x) + -ε by ac_rfl,
      add_neg_cancel, zero_add]
  rw [hx, ar_sq_neg, mul_neg, sub_eq_add_neg, ar_neg_neg] at h
  rw [right_distrib, right_distrib,
    show C * sqR ε + P_r * sqR ε + (c * ε + S * ε) =
      C * sqR ε + c * ε + (ε * S + P_r * sqR ε) by
      rw [mul_comm S ε]; ac_rfl]
  exact h

private theorem excess_add_rearr {R : Type u} [ArchimedeanField R]
    (C P_r c S x ε : R) (h : 0 ≤ C * sqR (x + ε - x) - c * (x + ε - x) + (-ε * S + P_r * sqR ε)) :
    0 ≤ (C + P_r) * sqR ε + (-c - S) * ε := by
  have hx : x + ε - x = ε := by
    rw [sub_eq_add_neg, show x + ε + -x = (x + -x) + ε by ac_rfl, add_neg_cancel, zero_add]
  rw [hx, sub_eq_add_neg, neg_mul] at h
  rw [right_distrib, ar_sub_mul, neg_mul, sub_eq_add_neg,
    show C * sqR ε + P_r * sqR ε + (-(c * ε) + -(S * ε)) =
      C * sqR ε + -(c * ε) + (-(ε * S) + P_r * sqR ε) by
      rw [mul_comm S ε]; ac_rfl]
  exact h

private theorem excess_add_plus_rearr {R : Type u} [ArchimedeanField R]
    (C P_r c S x ε : R) (h : 0 ≤ C * sqR (x + ε - x) - c * (x + ε - x) + (ε * S + P_r * sqR ε)) :
    0 ≤ (C + P_r) * sqR ε + (-c + S) * ε := by
  have hx : x + ε - x = ε := by
    rw [sub_eq_add_neg, show x + ε + -x = (x + -x) + ε by ac_rfl, add_neg_cancel, zero_add]
  rw [hx, sub_eq_add_neg] at h
  rw [right_distrib, right_distrib, neg_mul,
    show C * sqR ε + P_r * sqR ε + (-(c * ε) + S * ε) =
      C * sqR ε + -(c * ε) + (ε * S + P_r * sqR ε) by
      rw [mul_comm S ε]; ac_rfl]
  exact h

/-- **Rule 1 (Gap-Safe Zero Screening over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_zero_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {vlo vhi : Rat}
    (hlo0 : loSat (P.lo j) 0) (hhi0 : hiSat (P.hi j) 0)
    (hcLo : ofRat vlo ≤ P.corrR βstar j) (hcHi : P.corrR βstar j ≤ ofRat vhi)
    (hpos : vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0)
    (hneg : -P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l) :
    βstar j = 0 := by
  have hcurv_nn := curv_R_nonneg (R := R) P j
  by_cases hgt : 0 < βstar j
  · exfalso
    have hvp : vhi < P.lamPos j := by
      rcases hpos with h | ⟨h, hEq, hle⟩
      · exact h
      · have hhiS := (hstar j).2; rw [hEq] at hhiS; unfold hiSatR at hhiS
        have h0 := ofRat_le (R := R) hle; rw [ofRat_zero] at h0
        exact absurd (le_trans hhiS h0) (ar_not_le hgt)
    have hslope : 0 ≤ P.corrR βstar j - (ofRat (P.lamPos j) + ofRat (P.rho j) * βstar j) := by
      apply quad_nonneg_implies_lin_nonneg hcurv_nn hgt
      intro ε hε0 hεle
      have hlo_z : loSatR (P.lo j) (βstar j - ε) := by
        cases hlo : P.lo j with
        | none => trivial
        | some l =>
          rw [hlo] at hlo0; unfold loSat at hlo0; unfold loSatR
          have h0 := ofRat_le (R := R) hlo0; rw [ofRat_zero] at h0
          exact le_trans h0 (ar_sub_nonneg hεle)
      have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
        have hhiS := (hstar j).2; cases hhi : P.hi j with
        | none => trivial
        | some h' =>
          rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢
          exact le_trans (ar_sub_le_iff.mpr (ar_le_add_r (le_of_lt hε0))) hhiS
      have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
      rw [penCoordR_right_slope P j hgt hε0 hεle] at hex
      exact excess_sub_rearr _ _ _ _ _ _ hex
    have hrho_nn : 0 ≤ ofRat (P.rho j) * βstar j :=
      mul_nonneg (ofRat_nonneg (P.hrho j)) (le_of_lt hgt)
    have hvlt := ofRat_lt (R := R) hvp
    have hle1 := ar_le_of_sub_nonneg hslope
    have hle2 := le_trans (ar_le_add_r hrho_nn) (le_trans hle1 hcHi)
    exact ar_not_le hvlt hle2
  · by_cases hlt : βstar j < 0
    · exfalso
      have hvn : -P.lamNeg j < vlo := by
        rcases hneg with h | ⟨l, hEq, hge⟩
        · exact h
        · have hloS := (hstar j).1; rw [hEq] at hloS; unfold loSatR at hloS
          have h0 := ofRat_le (R := R) hge; rw [ofRat_zero] at h0
          exact absurd (le_trans h0 hloS) (ar_not_le hlt)
      have hslope : 0 ≤ -P.corrR βstar j - (ofRat (P.lamNeg j) - ofRat (P.rho j) * βstar j) := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (ar_neg_pos hlt)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l =>
            rw [hlo] at hloS; unfold loSatR at hloS ⊢
            exact le_trans hloS (ar_le_add_r (le_of_lt hε0))
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by
          cases hhi : P.hi j with
          | none => trivial
          | some h' =>
            rw [hhi] at hhi0; unfold hiSat at hhi0; unfold hiSatR
            have h0 := ofRat_le (R := R) hhi0; rw [ofRat_zero] at h0
            have hle0 : βstar j + ε ≤ 0 := by
              have h1 := add_le_add_left hεle (βstar j); rwa [add_neg_cancel] at h1
            exact le_trans hle0 h0
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [penCoordR_left_slope P j hlt hε0 hεle] at hex
        exact excess_add_rearr _ _ _ _ _ _ hex
      have hrho_nn : 0 ≤ -(ofRat (P.rho j) * βstar j) := by
        rw [← mul_neg]; exact mul_nonneg (ofRat_nonneg (P.hrho j)) (le_of_lt (ar_neg_pos hlt))
      have hvgt := ofRat_lt (R := R) hvn; rw [ofRat_neg] at hvgt
      have hle1 := ar_le_of_sub_nonneg hslope
      rw [sub_eq_add_neg] at hle1
      have hle2 := le_trans (ar_le_add_r hrho_nn) (le_trans hle1 (ar_neg_le_neg hcLo))
      have hle3 := ar_neg_le_neg hle2; rw [ar_neg_neg] at hle3
      exact ar_not_le hvgt hle3
    · exact le_antisymm (ar_le_of_not_lt hgt) (ar_le_of_not_lt hlt)

/-- **Rule 2 (Gap-Safe Lower-Box Saturation over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_lo_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {lj vhi : Rat} (hloEq : P.lo j = some lj)
    (hcHi : P.corrR βstar j ≤ ofRat vhi)
    (hlt : vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj) :
    βstar j = ofRat lj := by
  have hloS := (hstar j).1; rw [hloEq] at hloS; unfold loSatR at hloS
  have hcurv_nn := curv_R_nonneg (R := R) P j
  by_cases hgt : ofRat lj < βstar j
  · exfalso
    have hrho_le : ofRat (P.rho j) * ofRat lj ≤ ofRat (P.rho j) * βstar j :=
      mul_le_mul_of_nonneg_left (le_of_lt hgt) (ofRat_nonneg (P.hrho j))
    by_cases hpos : 0 < βstar j
    · let Δ : R := minR (βstar j - ofRat lj) (βstar j)
      have hΔ : 0 < Δ := lt_minR (ar_sub_pos hgt) hpos
      have hslope : 0 ≤ P.corrR βstar j - (ofRat (P.lamPos j) + ofRat (P.rho j) * βstar j) := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn hΔ
        intro ε hε0 hεle
        have hε_lj : ε ≤ βstar j - ofRat lj := le_trans hεle (minR_le_left _ _)
        have hε_x : ε ≤ βstar j := le_trans hεle (minR_le_right _ _)
        have hlo_z : loSatR (P.lo j) (βstar j - ε) := by
          rw [hloEq]; dsimp only [loSatR]
          rw [ar_le_sub_iff, add_comm]; exact ar_le_sub_iff.mp hε_lj
        have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
          have hhiS := (hstar j).2; cases hhi : P.hi j with
          | none => trivial
          | some h' =>
            rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢
            exact le_trans (ar_sub_le_iff.mpr (ar_le_add_r (le_of_lt hε0))) hhiS
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_down_pos_or_neg P j hε0).1 hpos hε_x] at hex
        exact excess_sub_rearr _ _ _ _ _ _ hex
      have hltR := ofRat_lt (R := R) hlt; rw [ofRat_add, ofRat_mul] at hltR
      have hlp_nn := ofRat_nonneg (R := R) (P.hlamPos j)
      have hln_nn := ofRat_nonneg (R := R) (P.hlamNeg j)
      have hle1 := le_trans (ar_le_of_sub_nonneg hslope) hcHi
      split at hltR
      · exact ar_not_le hltR (le_trans (add_le_add_left hrho_le _) hle1)
      · rw [ofRat_neg] at hltR
        have hlam_le : -ofRat (R := R) (P.lamNeg j) ≤ ofRat (P.lamPos j) :=
          le_trans (ar_neg_le_neg hln_nn |> fun h => by rwa [ar_neg_zero] at h) hlp_nn
        exact ar_not_le hltR (le_trans (ar_add_le_add hlam_le hrho_le) hle1)
    · have hle0 : βstar j ≤ 0 := ar_le_of_not_lt hpos
      have hlj_neg : ¬(0 ≤ lj) := fun h0 =>
        ar_not_le (ar_lt_of_le_of_lt (ofRat_nonneg (R := R) h0) hgt) hle0
      simp only [hlj_neg, ↓reduceIte] at hlt
      have hslope : 0 ≤ P.corrR βstar j + (ofRat (P.lamNeg j) - ofRat (P.rho j) * βstar j) := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (ar_sub_pos hgt)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j - ε) := by
          rw [hloEq]; dsimp only [loSatR]
          rw [ar_le_sub_iff, add_comm]; exact ar_le_sub_iff.mp hεle
        have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
          have hhiS := (hstar j).2; cases hhi : P.hi j with
          | none => trivial
          | some h' =>
            rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢
            exact le_trans (ar_sub_le_iff.mpr (ar_le_add_r (le_of_lt hε0))) hhiS
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_down_pos_or_neg P j hε0).2 hle0] at hex
        exact excess_sub_plus_rearr _ _ _ _ _ _ hex
      have hltR := ofRat_lt (R := R) hlt; rw [ofRat_add, ofRat_neg, ofRat_mul] at hltR
      have hle1 : -ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j ≤ P.corrR βstar j := by
        have h1 := add_le_add_right hslope (-ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j)
        rw [zero_add, sub_eq_add_neg,
          show P.corrR βstar j + (ofRat (P.lamNeg j) + -(ofRat (P.rho j) * βstar j)) +
                (-ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j) =
              P.corrR βstar j + (ofRat (P.lamNeg j) + -ofRat (P.lamNeg j)) +
                (ofRat (P.rho j) * βstar j + -(ofRat (P.rho j) * βstar j)) by ac_rfl,
          add_neg_cancel, add_neg_cancel, add_zero, add_zero] at h1
        exact h1
      exact ar_not_le hltR (le_trans (add_le_add_left hrho_le _) (le_trans hle1 hcHi))
  · exact le_antisymm (ar_le_of_not_lt hgt) hloS

/-- **Rule 3 (Gap-Safe Upper-Box Saturation over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_hi_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {hj vlo : Rat} (hhiEq : P.hi j = some hj)
    (hcLo : ofRat vlo ≤ P.corrR βstar j)
    (hgt : (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo) :
    βstar j = ofRat hj := by
  have hhiS := (hstar j).2; rw [hhiEq] at hhiS; unfold hiSatR at hhiS
  have hcurv_nn := curv_R_nonneg (R := R) P j
  by_cases hlt : βstar j < ofRat hj
  · exfalso
    have hrho_le : ofRat (P.rho j) * βstar j ≤ ofRat (P.rho j) * ofRat hj :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (ofRat_nonneg (P.hrho j))
    by_cases hneg : βstar j < 0
    · let Δ : R := minR (ofRat hj - βstar j) (-βstar j)
      have hΔ : 0 < Δ := lt_minR (ar_sub_pos hlt) (ar_neg_pos hneg)
      have hslope : 0 ≤ -P.corrR βstar j - (ofRat (P.lamNeg j) - ofRat (P.rho j) * βstar j) := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn hΔ
        intro ε hε0 hεle
        have hε_hj : ε ≤ ofRat hj - βstar j := le_trans hεle (minR_le_left _ _)
        have hε_x : ε ≤ -βstar j := le_trans hεle (minR_le_right _ _)
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l =>
            rw [hlo] at hloS; unfold loSatR at hloS ⊢
            exact le_trans hloS (ar_le_add_r (le_of_lt hε0))
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by
          rw [hhiEq]; dsimp only [hiSatR]; rw [add_comm]; exact ar_le_sub_iff.mp hε_hj
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_up_pos_or_neg P j hε0).2 hneg hε_x] at hex
        exact excess_add_rearr _ _ _ _ _ _ hex
      have hgtR := ofRat_lt (R := R) hgt; rw [ofRat_add, ofRat_mul] at hgtR
      have hlp_nn := ofRat_nonneg (R := R) (P.hlamPos j)
      have hln_nn := ofRat_nonneg (R := R) (P.hlamNeg j)
      have hle1 : P.corrR βstar j ≤ -ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j := by
        have h1 := ar_neg_le_neg (ar_le_of_sub_nonneg hslope)
        rwa [ar_neg_neg, ar_neg_sub, sub_eq_add_neg, add_comm] at h1
      split at hgtR
      · rw [ofRat_neg] at hgtR
        exact ar_not_le hgtR (le_trans hcLo (le_trans hle1 (add_le_add_left hrho_le _)))
      · have hlam_le : -ofRat (R := R) (P.lamNeg j) ≤ ofRat (P.lamPos j) :=
          le_trans (ar_neg_le_neg hln_nn |> fun h => by rwa [ar_neg_zero] at h) hlp_nn
        exact ar_not_le hgtR (le_trans hcLo (le_trans hle1 (ar_add_le_add hlam_le hrho_le)))
    · have hge0 : 0 ≤ βstar j := ar_le_of_not_lt hneg
      have hhj_pos : ¬(hj ≤ 0) := fun h0 => by
        have h0R := ofRat_le (R := R) h0; rw [ofRat_zero] at h0R
        exact ar_not_le (ar_lt_of_le_of_lt hge0 hlt) h0R
      simp only [hhj_pos, ↓reduceIte] at hgt
      have hslope : 0 ≤ -P.corrR βstar j + (ofRat (P.lamPos j) + ofRat (P.rho j) * βstar j) := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (ar_sub_pos hlt)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l =>
            rw [hlo] at hloS; unfold loSatR at hloS ⊢
            exact le_trans hloS (ar_le_add_r (le_of_lt hε0))
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by
          rw [hhiEq]; dsimp only [hiSatR]; rw [add_comm]; exact ar_le_sub_iff.mp hεle
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_up_pos_or_neg P j hε0).1 hge0] at hex
        exact excess_add_plus_rearr _ _ _ _ _ _ hex
      have hgtR := ofRat_lt (R := R) hgt; rw [ofRat_add, ofRat_mul] at hgtR
      have hle1 : P.corrR βstar j ≤ ofRat (P.lamPos j) + ofRat (P.rho j) * βstar j := by
        have h1 := add_le_add_left hslope (P.corrR βstar j)
        rwa [add_zero, ← add_assoc, add_neg_cancel, zero_add] at h1
      exact ar_not_le hgtR (le_trans hcLo (le_trans hle1 (add_le_add_left hrho_le _)))
  · exact le_antisymm hhiS (ar_le_of_not_lt hlt)

/-! ## 4. Universe-0 `ScreenFlagCert` & Direct `[ArchimedeanField R]` Soundness -/

/-- Universe-0 Gap-Safe screening certificate for a `screen[0..p)` byte array relative to dual
vector `θ` and dual-sphere radius `rad ≥ 0` (`1#8` = ZERO, `2#8` = LO, `3#8` = HI). -/
@[expose] public def ScreenFlagCert (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (scrBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p,
    (scrBs.getD j.val 0#8 = 1#8 →
      (P.lo j = some 0 ∧ P.hi j = some 0) ∨
      (loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧
        ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
          0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
          tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
          cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
          (vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0) ∧
          (-P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l))) ∧
    (scrBs.getD j.val 0#8 = 2#8 →
      ∃ lj : Rat, P.lo j = some lj ∧
        (P.hi j = some lj ∨
          ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
            cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
            vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj)) ∧
    (scrBs.getD j.val 0#8 = 3#8 →
      ∃ hj : Rat, P.hi j = some hj ∧
        (P.lo j = some hj ∨
          ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
            cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
            (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo))

public theorem UnifiedProb.screenFlagCert_replicate_zero (P : UnifiedProb)
    (θ : RVec P.n) (rad : Rat) :
    ScreenFlagCert P θ rad (List.replicate P.p 0#8) := by
  intro j
  have h0 : (List.replicate P.p 0#8).getD j.val 0#8 = 0#8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [j.isLt]
  refine ⟨fun h => absurd (h0.symm.trans h) (by decide),
    fun h => absurd (h0.symm.trans h) (by decide),
    fun h => absurd (h0.symm.trans h) (by decide)⟩

/-- **Master `[ArchimedeanField R]` Gap-Safe `screen[p]` Soundness (`<= std3`):**
For ANY `[ArchimedeanField R]`, ANY Tier-1 `UnifiedProb` `P` (`∀ g, gKind = .bwen ∨ gWeight = 0`),
ANY `ScreenFlagCert P θ rad scrBs`, and ANY global minimizer `(β*, s*)` over `R^p` inside the
dual sphere `‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (ratSq rad)`:
- `scrBs[j] = 1#8` (`BWEN_SCREEN_ZERO`) → **`β* j = 0`**
- `scrBs[j] = 2#8` (`BWEN_SCREEN_LO`) → **`∃ l, P.lo j = some l ∧ β* j = ofRat l`**
- `scrBs[j] = 3#8` (`BWEN_SCREEN_HI`) → **`∃ h, P.hi j = some h ∧ β* j = ofRat h`**! -/
public theorem UnifiedProb.screenFlagCert_archimedean {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {θ : RVec P.n} {rad : Rat} {scrBs : List (BitVec 8)}
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hrad0 : 0 ≤ rad) (hcert : ScreenFlagCert P θ rad scrBs)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (hsph : normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (ratSq rad)) :
    ∀ j : Fin P.p,
      (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
      (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
      (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) := by
  intro j
  have hbj : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0 := fun g _ _ => hbwen g
  refine ⟨fun hz => ?_, fun hl => ?_, fun hh => ?_⟩
  · rcases (hcert j).1 hz with ⟨hlo0, hhi0⟩ |
        ⟨hlo0, hhi0, tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh,
          hpos, hneg⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hlo0] at h1; rw [hhi0] at h2
      dsimp only [loSatR] at h1; dsimp only [hiSatR] at h2
      rw [ofRat_zero] at h1 h2; exact le_antisymm h2 h1
    · obtain ⟨hcLo, hcHi⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_zero_of_corrR_bounds hstar hsStar hmin j hbj hlo0 hhi0 hcLo hcHi hpos hneg
  · obtain ⟨lj, hloEq, hcase⟩ := (hcert j).2.1 hl
    refine ⟨lj, hloEq, ?_⟩
    rcases hcase with hhiEq |
        ⟨tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, hlt⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hloEq] at h1; rw [hhiEq] at h2; unfold loSatR at h1; unfold hiSatR at h2
      exact le_antisymm h2 h1
    · obtain ⟨_, hcHi⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_lo_of_corrR_bounds hstar hsStar hmin j hbj hloEq hcHi hlt
  · obtain ⟨hj, hhiEq, hcase⟩ := (hcert j).2.2 hh
    refine ⟨hj, hhiEq, ?_⟩
    rcases hcase with hloEq |
        ⟨tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, hgt⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hloEq] at h1; rw [hhiEq] at h2; unfold loSatR at h1; unfold hiSatR at h2
      exact le_antisymm h2 h1
    · obtain ⟨hcLo, _⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_hi_of_corrR_bounds hstar hsStar hmin j hbj hhiEq hcLo hgt

/-- Rational (`R = Rat`) specialization of `UnifiedProb.screenFlagCert_archimedean`. -/
public theorem UnifiedProb.screenFlagCert_rat
    (P : UnifiedProb) {θ : RVec P.n} {rad : Rat} {scrBs : List (BitVec 8)}
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hrad0 : 0 ≤ rad) (hcert : ScreenFlagCert P θ rad scrBs)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hmin : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat),
      P.BoxFeas z → P.NormBounds z sz → P.unifiedObj βstar sStar ≤ P.unifiedObj z sz)
    (hsph : normSq (vecSub (P.res βstar) θ) ≤ ratSq rad) :
    ∀ j : Fin P.p,
      (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
      (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
      (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) := by
  have hR := P.screenFlagCert_archimedean (R := Rat) hbwen hrad0 hcert
    ((P.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    ((P.normBoundsR_ofRat_iff (R := Rat) βstar sStar).mpr hsStar)
    (fun z sz hz hsz => by
      have h1 := hmin z sz ((P.boxFeasR_ofRat_iff (R := Rat) z).mp hz)
        ((P.normBoundsR_ofRat_iff (R := Rat) z sz).mp hsz)
      have h2 := P.objR_ofRat (R := Rat) βstar sStar
      have h3 := P.objR_ofRat (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar ≤ P.objR (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar = P.unifiedObj βstar sStar at h2
      change P.objR (R := Rat) z sz = P.unifiedObj z sz at h3
      rw [h2, h3]; exact h1)
    (by
      have hof : ofRat (R := Rat) (normSq (vecSub (P.res βstar) θ)) ≤
          ofRat (R := Rat) (ratSq rad) := ofRat_le hsph
      rw [ofRat_normSq] at hof
      have heq : normSqR (R := Rat) (fun i => ofRat (vecSub (P.res βstar) θ i)) =
          normSqR (R := Rat) (fun i => P.resR βstar i - ofRat (θ i)) := by
        unfold normSqR; exact finSumR_congr fun i => by
          have hr := P.resR_ofRat (R := Rat) βstar i
          change sqR (R := Rat) (P.res βstar i - θ i) = sqR (R := Rat) (P.resR βstar i - θ i)
          change P.resR (R := Rat) βstar i = P.res βstar i at hr
          rw [hr]
      rwa [heq] at hof)
  intro j
  obtain ⟨h1, h2, h3⟩ := hR j
  exact ⟨h1, h2, h3⟩

end LeanQbe.T.Examples.NumOpt.Spec
