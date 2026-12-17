/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0TopMPool
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0ObbtSoundness`: Pure Tier-0 Nonnegative Dual-Sphere & Thresholded-Witness `OBBT`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and EVERY `[ArchimedeanField R]`)
formal soundness proofs for Approved `#4` Nonnegative Optimality-Based Bound Tightening (`OBBT`,
`L0C1` `tag 15`):

1. **Nonnegative Sphere-to-Coordinate Witness Inequality (`ℚ` & `[ArchimedeanField R]`):**
   For `X ≥ 0`, `β ≥ 0`, any nonnegative witness `u ≥ 0` with `0 < d_lo ≤ ⟨u, X_j⟩`, `‖u‖₂² ≤ c_u²`,
   center `y_hat` (`y` for primal sphere or `y - θ` for dual gap sphere), `⟨u, y_hat⟩ ≤ b_hi`, and
   `‖X β - y_hat‖₂² ≤ r²` (`c_u ≥ 0, r ≥ 0`):
   `β_j ≤ (b_hi + c_u * r) / d_lo`.
2. **Primal-Sphere, Dual-Gap-Sphere, & Thresholded Witness
   `u_i(τ) = max(0, X_{ij} - τ max(0, y_hat_i))`:**
   Specializes to `u = X_j` and thresholded `u(τ)` for BOTH `L0BwenProb` (over `ℚ` and
   `[ArchimedeanField R]`) and `UnifiedProb` (`l0_nonneg_dual_sphere_obbt_R`, standard &
   `COMP_DISTINCT`, connecting directly to Stage-2 `Proofs/L0/L0CardChecker/StepObbt.lean`).
3. **Strict Box-Conjugate Tightening Witness (`l0_obbt_strict_conj_tightening`):**
   Proves that shrinking `[0, hi_j]` to `[0, hi'_j]` (`hi'_j < hi_j`) strictly tightens the Pure-BSS
   (`ρ_j = 0`) perspective coordinate conjugate whenever `λ⁺_j < v`.
4. **Top-`M` Rashomon Pool Preservation (`L0TopMPoolInv` & `L0TopMMinEffectPoolInv`):**
   Given valid `P_ref ≥ pool.pHi (M - 1)` at root, tightening `hi` to `hi'` preserves BOTH
   `L0TopMPoolInv` and `L0TopMMinEffectPoolInv`, and any subsequent pool/stack certificate on the
   tightened problem transfers back unconditionally to the original problem `P`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Pure-Kernel `Rat` & `[ArchimedeanField R]` Algebraic Micro-Kits -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem r_le_of_lt {a b : Rat} (h : a < b) : a ≤ b :=
  (Rat.le_total (a := a) (b := b)).resolve_right (Rat.not_le.mpr h)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.add_le_add_right (c := b).mpr hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)

private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (r_sub_nonpos hle)

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sq_neg (a : Rat) : (-a) * (-a) = a * a := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem r_sub_sq_symm (a b : Rat) : (a - b) * (a - b) = (b - a) * (b - a) := by
  rw [← r_neg_sub b a, r_sq_neg]

private theorem r_sub_sub_sq (x y t : Rat) :
    (x - (y - t)) * (x - (y - t)) = (y - x - t) * (y - x - t) := by
  have h : x - (y - t) = -(y - x - t) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [h, r_sq_neg]

private theorem r_two_mul (a : Rat) : (2 : Rat) * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem rat_half_two_ob : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]

private theorem rat_two_half_ob : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.mul_comm]; exact rat_half_two_ob

private theorem r_sq_sub_expand (a b : Rat) :
    (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) =
      a * a + ((-(a * b) + -(a * b)) + b * b) by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.neg_mul]

private theorem r_dual_sq_id_ob (A Y M T : Rat) :
    (1 / 2) * A - (Y - (1 / 2) * T) =
    (1 / 2) * (A - 2 * (Y - M) + T) - M := by
  rw [Rat.mul_add, r_mul_sub, ← Rat.mul_assoc, rat_half_two_ob, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show (1 / 2) * A + (-Y + M) + (1 / 2) * T + -M =
      (1 / 2) * A + (-Y + (1 / 2) * T) + (M + -M) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]

private theorem rat_max_ge_left_ob (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Rat.le_refl

private theorem rat_max_ge_right_ob (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Rat.le_refl
  · rename_i h; exact r_le_of_lt (Rat.not_le.mp h)

private theorem finSum_ge_term_ob {p : Nat} (f : Fin p → Rat) (hnn : ∀ k, 0 ≤ f k) (j : Fin p) :
    f j ≤ finSum f := by
  have h1 : finSum (fun k => if k = j then f j else 0) = f j := finSum_ite_eq j (f j)
  rw [← h1]
  refine finSum_le fun k => ?_
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, hnn k]

private theorem cauchy_schwarz_sq_rat_ob {m : Nat} (u v : RVec m) :
    ratSq (dot u v) ≤ normSq u * normSq v :=
  cauchy_schwarz_sqR (R := Rat) u v

private theorem ar_add_le_add {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

private theorem ar_add_nonneg {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := ar_add_le_add ha hb; rwa [zero_add] at h

private theorem ar_le_add_r {R : Type u} [ArchimedeanField R] {a b : R} (hb : 0 ≤ b) :
    a ≤ a + b := by
  have h := add_le_add_left hb a; rwa [add_zero] at h

private theorem ar_neg_zero {R : Type u} [ArchimedeanField R] : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])

private theorem ar_sub_self {R : Type u} [ArchimedeanField R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private theorem ar_sub_zero {R : Type u} [ArchimedeanField R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, ar_neg_zero, add_zero]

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

private theorem ar_sub_nonneg {R : Type u} [ArchimedeanField R] {a b : R} (h : b ≤ a) :
    0 ≤ a - b := by
  have h1 := add_le_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

private theorem ar_sub_le_sub {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact ar_add_le_add h1 (ar_neg_le_neg h2)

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

private theorem arch_lt_of_le_lt_ob {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

private theorem arch_lt_of_lt_le_ob {R : Type u} [ArchimedeanField R] {a b c : R}
    (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

private theorem arch_add_lt_add_left_ob {R : Type u} [ArchimedeanField R] {a b : R}
    (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨by rw [add_comm c a, add_comm c b]; exact add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  rw [add_comm c b, add_comm c a] at hle
  exact le_of_add_le_add_right hle

private theorem ar_add_pos_of_nonneg_of_pos {R : Type u} [ArchimedeanField R] {a b : R}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := arch_lt_of_le_lt_ob (add_le_add_right ha (0 : R)) (arch_add_lt_add_left_ob hb a)
  rwa [zero_add] at h

private theorem ofRat_two_mul_ob {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, right_distrib, one_mul]

private theorem ofRat_two_half_ob {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat rat_two_half_ob

private theorem ofRat_half_two_ob {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat rat_half_two_ob

private theorem posPartR_nonneg_ob {R : Type u} [ArchimedeanField R] (x : R) :
    (0 : R) ≤ posPartR x := by
  unfold posPartR; split
  · assumption
  · exact le_refl 0

private theorem ar_negPart_nonneg {R : Type u} [ArchimedeanField R] {x : R} (hx : 0 ≤ x) :
    negPartR x = 0 := by
  unfold negPartR; by_cases h : x ≤ 0
  · simp [le_antisymm h hx, ar_neg_zero]
  · simp [h]

private theorem ar_sq_neg {R : Type u} [ArchimedeanField R] (a : R) : (-a) * (-a) = a * a := by
  rw [neg_mul, mul_neg, ar_neg_neg]

private theorem ar_sub_sq_symm {R : Type u} [ArchimedeanField R] (a b : R) :
    (a - b) * (a - b) = (b - a) * (b - a) := by
  rw [← ar_neg_sub b a, ar_sq_neg]

private theorem ar_sub_sub_sq {R : Type u} [ArchimedeanField R] (x y t : R) :
    (x - (y - t)) * (x - (y - t)) = (y - x - t) * (y - x - t) := by
  have h : x - (y - t) = -(y - x - t) := by
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
  rw [h, ar_sq_neg]

private theorem ar_sq_sub_expand {R : Type u} [ArchimedeanField R] (a b : R) :
    (a - b) * (a - b) = a * a + ((-ofRat 2) * (a * b) + b * b) := by
  rw [ar_sub_mul, ar_mul_sub, ar_mul_sub, mul_comm b a]
  simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) =
      a * a + ((-(a * b) + -(a * b)) + b * b) by ac_rfl,
    ← ar_neg_add, ← ofRat_two_mul_ob (a * b), ← neg_mul]

private theorem ar_dual_sq_id_ob {R : Type u} [ArchimedeanField R] (A Y M T : R) :
    ofRat (1 / 2) * A - (Y - ofRat (1 / 2) * T) =
    ofRat (1 / 2) * (A - ofRat 2 * (Y - M) + T) - M := by
  rw [left_distrib, ar_mul_sub, ← mul_assoc, ofRat_half_two_ob, one_mul]
  simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
  rw [show ofRat (1 / 2) * A + (-Y + M) + ofRat (1 / 2) * T + -M =
      ofRat (1 / 2) * A + (-Y + ofRat (1 / 2) * T) + (M + -M) by ac_rfl,
    add_neg_cancel, add_zero]

private theorem ar_card_decomp_ob {R : Type u} [ArchimedeanField R]
    {a d s b p c k u : R} (h : a - d = s - b) :
    (a + p) - (d - k - c) = s + (k - u) + (p + c + u - b) := by
  have h1 : (a + p) - (d - k - c) = (a - d) + (p + c + k) := by
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
  rw [h1, h]
  simp only [sub_eq_add_neg]
  rw [show s + (k + -u) + (p + c + u + -b) =
      (s + -b) + (p + c + k) + (u + -u) by ac_rfl,
    add_neg_cancel, add_zero]

private theorem ar_sub_three {R : Type u} [ArchimedeanField R] (a1 a2 a3 b1 b2 b3 : R) :
    (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) := by
  simp only [sub_eq_add_neg, ar_neg_add]; ac_rfl

/-! ## 1. Core Nonnegative Witness & Sphere Upper Bound (`ℚ` & `[ArchimedeanField R]`) -/

/-- Thresholded nonnegative witness `u_i(τ) = max(0, X_j[i] - τ * max(0, y_hat[i]))` over `ℚ`. -/
@[expose] public def thresholdedWitness {m : Nat} (xj yHat : RVec m) (τ : Rat) : RVec m :=
  fun i => max 0 (xj i - τ * max 0 (yHat i))

/-- Thresholded nonnegative witness `u_i(τ) = max(0, X_j[i] - τ * max(0, y_hat[i]))` over `R`. -/
@[expose] public noncomputable def thresholdedWitnessR {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yHat : Fin m → R) (τ : R) : Fin m → R :=
  fun i => maxR 0 (xj i - τ * maxR 0 (yHat i))

public section

theorem thresholdedWitness_nonneg {m : Nat} (xj yHat : RVec m) (τ : Rat) (i : Fin m) :
    0 ≤ thresholdedWitness xj yHat τ i :=
  rat_max_ge_left_ob 0 _

theorem thresholdedWitnessR_nonneg {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yHat : Fin m → R) (τ : R) (i : Fin m) :
    0 ≤ thresholdedWitnessR xj yHat τ i :=
  le_maxR_left 0 _

/-- **Nonnegative Matrix-Vector Witness Lower Bound (`ℚ`):**
If `X ≥ 0`, `β ≥ 0`, and `u ≥ 0`, then `⟨u, X_j⟩ · β_j ≤ ⟨u, X β⟩` for every coordinate `j`. -/
public theorem nonneg_witness_dot_matVec_ge {m p : Nat}
    (X : Fin m → Fin p → Rat) (β : RVec p) (u : RVec m)
    (hX : ∀ i j, 0 ≤ X i j) (hβ : ∀ j, 0 ≤ β j) (hu : ∀ i, 0 ≤ u i) (j : Fin p) :
    dot u (fun i => X i j) * β j ≤ dot u (fun i => finSum fun k => X i k * β k) := by
  have hadj : dot u (fun i => finSum fun k => X i k * β k) =
      finSum (fun k => dot u (fun i => X i k) * β k) := by
    unfold dot
    have h1 : finSum (fun i => u i * finSum (fun k => X i k * β k)) =
        finSum (fun i => finSum (fun k => u i * X i k * β k)) := by
      refine finSum_congr fun i => ?_
      rw [← finSum_mul_left]
      exact finSum_congr fun k => (Rat.mul_assoc _ _ _).symm
    rw [h1, finSum_swap]
    refine finSum_congr fun k => ?_
    have h2 : finSum (fun i => u i * X i k * β k) =
        β k * finSum (fun i => u i * X i k) := by
      rw [← finSum_mul_left]; exact finSum_congr fun i => Rat.mul_comm _ _
    rw [h2]; exact Rat.mul_comm _ _
  rw [hadj]
  refine finSum_ge_term_ob (fun k => dot u (fun i => X i k) * β k) (fun k => ?_) j
  exact Rat.mul_nonneg (finSum_nonneg fun i => Rat.mul_nonneg (hu i) (hX i k)) (hβ k)

/-- **Nonnegative Matrix-Vector Witness Lower Bound (`[ArchimedeanField R]`):** -/
public theorem nonneg_witness_dot_matVec_ge_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (X : Fin m → Fin p → R) (β : Fin p → R) (u : Fin m → R)
    (hX : ∀ i j, 0 ≤ X i j) (hβ : ∀ j, 0 ≤ β j) (hu : ∀ i, 0 ≤ u i) (j : Fin p) :
    dotR u (fun i => X i j) * β j ≤ dotR u (fun i => finSumR fun k => X i k * β k) := by
  have hadj : dotR u (fun i => finSumR fun k => X i k * β k) =
      finSumR (fun k => dotR u (fun i => X i k) * β k) := by
    unfold dotR
    have h1 : finSumR (fun i => u i * finSumR (fun k => X i k * β k)) =
        finSumR (fun i => finSumR (fun k => u i * X i k * β k)) := by
      refine finSumR_congr fun i => ?_
      rw [← finSumR_mul_left]
      exact finSumR_congr fun k => (mul_assoc _ _ _).symm
    rw [h1, finSumR_swap]
    refine finSumR_congr fun k => ?_
    have h2 : finSumR (fun i => u i * X i k * β k) =
        β k * finSumR (fun i => u i * X i k) := by
      rw [← finSumR_mul_left]; exact finSumR_congr fun i => mul_comm _ _
    rw [h2]; exact mul_comm _ _
  rw [hadj]
  refine finSumR_le_of_nonneg_single (f := fun k => dotR u (fun i => X i k) * β k) (fun k => ?_) j
  exact mul_nonneg (finSumR_nonneg fun i => mul_nonneg (hu i) (hX i k)) (hβ k)

/-- **Core Nonnegative Sphere-to-Coordinate Witness Bound (`ℚ`, `<= std3`):**
For `X ≥ 0`, `β ≥ 0`, `u ≥ 0`, center `yHat`, radius bound `r ≥ 0` with `‖X β - yHat‖₂² ≤ r²`,
witness norm bound `c_u ≥ 0` with `‖u‖₂² ≤ c_u²`, `0 < d_lo ≤ ⟨u, X_j⟩`, and `⟨u, yHat⟩ ≤ b_hi`:
`β_j ≤ (b_hi + c_u * r) / d_lo`. -/
public theorem nonneg_sphere_witness_bound {m p : Nat}
    (X : Fin m → Fin p → Rat) (β : RVec p) (u yHat : RVec m)
    {r cu dLo bHi : Rat} (j : Fin p)
    (hX : ∀ i k, 0 ≤ X i k) (hβ : ∀ k, 0 ≤ β k) (hu : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hsph : normSq (vecSub (fun i => finSum fun k => X i k * β k) yHat) ≤ ratSq r)
    (hnormU : normSq u ≤ ratSq cu)
    (hdLo : dLo ≤ dot u (fun i => X i j))
    (hbHi : dot u yHat ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  let xβ : RVec m := fun i => finSum fun k => X i k * β k
  have hcs := cauchy_schwarz_sq_rat_ob u (vecSub xβ yHat)
  have h1 : normSq u * normSq (vecSub xβ yHat) ≤ ratSq cu * normSq (vecSub xβ yHat) :=
    Rat.mul_le_mul_of_nonneg_right hnormU (normSq_nonneg _)
  have h2 : ratSq cu * normSq (vecSub xβ yHat) ≤ ratSq cu * ratSq r :=
    Rat.mul_le_mul_of_nonneg_left hsph (by unfold ratSq; exact Rat.mul_nonneg hcu hcu)
  have hsq : sqR (R := Rat) (dot u (vecSub xβ yHat)) ≤ sqR (R := Rat) (cu * r) := by
    have hle := Rat.le_trans hcs (Rat.le_trans h1 h2)
    unfold ratSq at hle; unfold sqR
    rwa [show cu * cu * (r * r) = cu * r * (cu * r) by ac_rfl] at hle
  have hdot_le : dot u (vecSub xβ yHat) ≤ cu * r :=
    le_of_sqR_le (R := Rat) (Rat.mul_nonneg hcu hr) hsq
  have hlin : dot u (vecSub xβ yHat) = dot u xβ - dot u yHat := by
    unfold dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => r_mul_sub _ _ _
  have huxβ : dot u xβ ≤ bHi + cu * r := by
    rw [hlin] at hdot_le
    have h3 := Rat.sub_right_le_iff_le_add.mp hdot_le
    rw [Rat.add_comm] at h3
    exact Rat.le_trans h3 (Rat.add_le_add_right.mpr hbHi)
  have hge := nonneg_witness_dot_matVec_ge X β u hX hβ hu j
  have hmul : dLo * β j ≤ bHi + cu * r :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hdLo (hβ j)) (Rat.le_trans hge huxβ)
  have hdiv : β j * dLo ≤ bHi + cu * r := by rwa [Rat.mul_comm] at hmul
  exact (le_div_iff (R := Rat) hdPos).mpr hdiv

/-- **Core Nonnegative Sphere-to-Coordinate Witness Bound (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem nonneg_sphere_witness_bound_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (X : Fin m → Fin p → R) (β : Fin p → R) (u yHat : Fin m → R)
    {r cu dLo bHi : R} (j : Fin p)
    (hX : ∀ i k, 0 ≤ X i k) (hβ : ∀ k, 0 ≤ β k) (hu : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hsph : normSqR (fun i => (finSumR fun k => X i k * β k) - yHat i) ≤ sqR r)
    (hnormU : normSqR u ≤ sqR cu)
    (hdLo : dLo ≤ dotR u (fun i => X i j))
    (hbHi : dotR u yHat ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  let xβ : Fin m → R := fun i => finSumR fun k => X i k * β k
  have hcs := cauchy_schwarz_sqR u (fun i => xβ i - yHat i)
  have h1 : normSqR u * normSqR (fun i => xβ i - yHat i) ≤
      sqR cu * normSqR (fun i => xβ i - yHat i) :=
    mul_le_mul_of_nonneg_right hnormU (normSqR_nonneg _)
  have h2 : sqR cu * normSqR (fun i => xβ i - yHat i) ≤ sqR cu * sqR r :=
    mul_le_mul_of_nonneg_left hsph (sq_nonneg cu)
  have hsq : sqR (dotR u (fun i => xβ i - yHat i)) ≤ sqR (cu * r) := by
    have hle := le_trans hcs (le_trans h1 h2)
    have hmul_sq : sqR cu * sqR r = sqR (cu * r) := by unfold sqR; ac_rfl
    rwa [hmul_sq] at hle
  have hdot_le : dotR u (fun i => xβ i - yHat i) ≤ cu * r :=
    le_of_sqR_le (mul_nonneg hcu hr) hsq
  have hlin : dotR u (fun i => xβ i - yHat i) = dotR u xβ - dotR u yHat := by
    unfold dotR; rw [← finSumR_sub]; exact finSumR_congr fun i => ar_mul_sub _ _ _
  have huxβ : dotR u xβ ≤ bHi + cu * r := by
    rw [hlin] at hdot_le
    have h3 := ar_sub_le_iff.mp hdot_le
    rw [add_comm] at h3
    exact le_trans h3 (add_le_add_right hbHi _)
  have hge := nonneg_witness_dot_matVec_ge_R X β u hX hβ hu j
  have hmul : β j * dLo ≤ bHi + cu * r := by
    have hm := le_trans (mul_le_mul_of_nonneg_right hdLo (hβ j)) (le_trans hge huxβ)
    rwa [mul_comm] at hm
  exact (le_div_iff hdPos).mpr hmul

/-! ## 2. Primal-Sphere & Dual-Gap-Sphere `OBBT` on `L0BwenProb` (`ℚ` & `[ArchimedeanField R]`) -/

private theorem bwen_penCoordR_fenchel_ineq_ob {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : BwenProblem m p) (j : Fin p) (v : Rat) {z : R}
    (hz : ofRat (P.lo j) ≤ z ∧ z ≤ ofRat (P.hi j)) :
    ofRat v * z ≤ P.penCoordR j z + ofRat (P.conjCoord j v) := by
  apply le_of_forall_pos_lt; intro ε hε
  let L : R := absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
    ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1) + ofRat 1
  have hρ2 : (0 : R) ≤ ofRat (P.rho j / 2) :=
    ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide))
  have h2z : (0 : R) ≤ ofRat 2 * absR z + ofRat 1 :=
    ar_add_nonneg (mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg z))
      (le_of_lt zero_lt_one)
  have hL_pos : 0 < L :=
    ar_add_pos_of_nonneg_of_pos
      (ar_add_nonneg
        (ar_add_nonneg (ar_add_nonneg (absR_nonneg _) (absR_nonneg _)) (absR_nonneg _))
        (mul_nonneg hρ2 h2z))
      zero_lt_one
  let δ : R := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  rcases exists_rat_approx_in_box (P.lo j) (P.hi j) z hz.1 hz.2 hδ_pos with
    ⟨q, hql, hqh, hqd⟩
  have hqd_le : absR (ofRat (R := R) q - z) ≤ δ := le_of_lt hqd
  have hfq := ofRat_le (R := R) (P.penCoord_fenchel_ineq j v ⟨hql, hqh⟩)
  rw [ofRat_mul, ofRat_add, ← P.penCoordR_ofRat] at hfq
  have hv_diff : ofRat v * z - ofRat v * ofRat q ≤ absR (ofRat v) * δ := by
    have h1 : ofRat v * z - ofRat v * ofRat q = -(ofRat v * (ofRat q - z)) := by
      rw [ar_mul_sub, ar_neg_sub]
    have h2 : absR (ofRat v * z - ofRat v * ofRat q) =
        absR (ofRat v) * absR (ofRat q - z) := by
      rw [h1, absR_neg, absR_mul]
    have h3 := le_absR (ofRat v * z - ofRat v * ofRat q)
    rw [h2] at h3
    exact le_trans h3 (mul_le_mul_of_nonneg_left hqd_le (absR_nonneg _))
  have hp_diff : P.penCoordR j (ofRat q) - P.penCoordR j z ≤
      (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
    unfold BwenProblem.penCoordR
    have hpos_lip : absR (posPartR (ofRat (R := R) q) - posPartR z) ≤ δ :=
      le_trans (posPartR_sub_absR_le z (ofRat q)) hqd_le
    have hneg_lip : absR (negPartR (ofRat (R := R) q) - negPartR z) ≤ δ :=
      le_trans (negPartR_sub_absR_le z (ofRat q)) hqd_le
    have hsq_lip : absR (sqR (ofRat (R := R) q) - sqR z) ≤ (ofRat 2 * absR z + ofRat 1) * δ := by
      have h1 := sqR_sub_absR_le z (ofRat (R := R) q)
      have h2 : ofRat 2 * absR z + absR (ofRat (R := R) q - z) ≤ ofRat 2 * absR z + ofRat 1 :=
        add_le_add_left (le_trans hqd_le hδ1) _
      have h3 : (ofRat 2 * absR z + absR (ofRat (R := R) q - z)) * absR (ofRat (R := R) q - z) ≤
          (ofRat 2 * absR z + ofRat 1) * δ :=
        le_trans (mul_le_mul_of_nonneg_right h2 (absR_nonneg _))
          (mul_le_mul_of_nonneg_left hqd_le h2z)
      exact le_trans h1 h3
    have ht1 : ofRat (P.lamPos j) * (posPartR (ofRat q) - posPartR z) ≤
        absR (ofRat (P.lamPos j)) * δ := by
      have h1 := le_absR (ofRat (P.lamPos j) * (posPartR (ofRat q) - posPartR z))
      rw [absR_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpos_lip (absR_nonneg _))
    have ht2 : ofRat (P.lamNeg j) * (negPartR (ofRat q) - negPartR z) ≤
        absR (ofRat (P.lamNeg j)) * δ := by
      have h1 := le_absR (ofRat (P.lamNeg j) * (negPartR (ofRat q) - negPartR z))
      rw [absR_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hneg_lip (absR_nonneg _))
    have ht3 : ofRat (P.rho j / 2) * (sqR (ofRat q) - sqR z) ≤
        ofRat (P.rho j / 2) * ((ofRat 2 * absR z + ofRat 1) * δ) :=
      le_trans (mul_le_mul_of_nonneg_left (le_absR _) hρ2)
        (mul_le_mul_of_nonneg_left hsq_lip hρ2)
    rw [ar_sub_three, ← ar_mul_sub, ← ar_mul_sub, ← ar_mul_sub,
      right_distrib, right_distrib, mul_assoc]
    exact ar_add_le_add (ar_add_le_add ht1 ht2) ht3
  have hLδ_lt : (absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
      ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ < ε := by
    have hδ_le : δ ≤ ε / L := minR_le_right _ _
    have hLδ_le : L * δ ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hL_pos)
      have hLne : L ≠ 0 := fun h => by
        rw [h] at hL_pos; exact (lt_iff_le_not_le.mp hL_pos).2 (le_refl 0)
      have hmul : L * (ε / L) = ε := by rw [mul_comm, div_mul_cancel hLne]
      rwa [hmul] at h1
    have hstep : (absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ + δ = L * δ := by
      dsimp only [L]; rw [right_distrib _ (ofRat 1) δ, one_mul]
    have hlt : (absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ < L * δ := by
      have := arch_add_lt_add_left_ob hδ_pos
        ((absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ)
      rw [add_zero, hstep] at this; exact this
    exact arch_lt_of_lt_le_ob hlt hLδ_le
  have htot : ofRat v * z ≤ P.penCoordR j z + ofRat (P.conjCoord j v) +
      (absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
        ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
    have hv1 : ofRat v * z ≤ absR (ofRat v) * δ + ofRat v * ofRat q := ar_sub_le_iff.mp hv_diff
    have hp1 : P.penCoordR j (ofRat q) ≤
        (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ + P.penCoordR j z :=
      ar_sub_le_iff.mp hp_diff
    have h1 : ofRat v * ofRat q ≤
        (absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ +
          P.penCoordR j z + ofRat (P.conjCoord j v) :=
      le_trans hfq (add_le_add_right hp1 _)
    have h2 := le_trans hv1 (add_le_add_left h1 _)
    have heq : absR (ofRat v) * δ +
        ((absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
          ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ +
          P.penCoordR j z + ofRat (P.conjCoord j v)) =
        P.penCoordR j z + ofRat (P.conjCoord j v) +
          (absR (ofRat v) + absR (ofRat (P.lamPos j)) + absR (ofRat (P.lamNeg j)) +
            ofRat (P.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
      simp only [right_distrib]; ac_rfl
    rwa [heq] at h2
  have hlt2 := arch_add_lt_add_left_ob hLδ_lt (P.penCoordR j z + ofRat (P.conjCoord j v))
  exact arch_lt_of_le_lt_ob htot hlt2

/-- Primal sphere on `L0BwenProb` (`ℚ`, nonnegative `β ≥ 0` & `λ⁺ ≥ 0`):
    `‖X β - y‖₂² ≤ 2 · P(β)`. -/
public theorem l0_primal_sphere {m p : Nat} (P : L0BwenProb m p) {β : RVec p}
    (hlamP : ∀ j, 0 ≤ P.lamPos j) (hβnn : ∀ j, 0 ≤ β j) :
    normSq (vecSub (P.matVec β) P.y) ≤ 2 * P.primalL0Obj β := by
  have hsym : normSq (vecSub (P.matVec β) P.y) = normSq (P.res β) := by
    unfold normSq BwenProblem.res vecSub ratSq
    exact finSum_congr fun i => r_sub_sq_symm _ _
  rw [hsym]
  have hpen : 0 ≤ finSum (fun j => P.primalL0Coord j (β j)) := by
    refine finSum_nonneg fun j => ?_
    unfold L0BwenProb.primalL0Coord
    have h1 : 0 ≤ if β j = 0 then (0 : Rat) else P.lam0 j := by
      split
      · exact Rat.le_refl
      · exact P.hlam0 j
    have h2 : 0 ≤ P.penCoord j (β j) := by
      unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
      have h0 := hβnn j
      have hp1 : (if 0 ≤ β j then β j else 0) = β j := by simp [h0]
      have hp2 : (if β j ≤ 0 then -β j else 0) = 0 := by
        split
        · rename_i h; rw [Rat.le_antisymm h h0]; rfl
        · rfl
      have hsq : 0 ≤ β j * β j := Rat.mul_nonneg h0 h0
      have hm1 := Rat.mul_nonneg (hlamP j) h0
      have hm3 := Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) hsq
      rw [hp1, hp2, Rat.mul_zero, Rat.add_zero]
      exact Rat.add_nonneg hm1 hm3
    exact Rat.add_nonneg h1 h2
  unfold L0BwenProb.primalL0Obj
  rw [Rat.mul_add, ← Rat.mul_assoc, rat_two_half_ob, Rat.one_mul]
  exact r_le_add_r (Rat.mul_nonneg (by decide) hpen)

/-- Primal sphere on `L0BwenProb` (`[ArchimedeanField R]`, `β ≥ 0`, `λ⁺ ≥ 0`):
`‖X β - y‖₂² ≤ 2 · P.objR(β)`. -/
public theorem l0_primal_sphere_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) {β : Fin p → R}
    (hlamP : ∀ j, 0 ≤ P.lamPos j) (hβnn : ∀ j, (0 : R) ≤ β j) :
    normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i)) ≤ ofRat 2 * P.objR β := by
  have hsym : normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i)) =
      normSqR (P.toBwenProblem.resR β) := by
    unfold normSqR BwenProblem.resR sqR
    exact finSumR_congr fun i => ar_sub_sq_symm _ _
  rw [hsym]
  have hpen : (0 : R) ≤ finSumR (fun j => P.primalL0CoordR j (β j)) := by
    refine finSumR_nonneg fun j => ?_
    unfold L0BwenProb.primalL0CoordR BwenProblem.penCoordR
    have h1 : (0 : R) ≤ open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j) := by
      classical split
      · exact le_refl 0
      · exact ofRat_nonneg (P.hlam0 j)
    have hneg0 : negPartR (β j) = 0 := ar_negPart_nonneg (hβnn j)
    have hm1 := mul_nonneg (ofRat_nonneg (hlamP j)) (posPartR_nonneg_ob (β j))
    have hm3 := mul_nonneg
      (ofRat_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))) (sq_nonneg (β j))
    rw [hneg0, mul_zero, add_zero]
    exact ar_add_nonneg h1 (ar_add_nonneg hm1 hm3)
  unfold L0BwenProb.objR
  have h2pen : (0 : R) ≤ ofRat 2 * finSumR (fun j => P.primalL0CoordR j (β j)) :=
    mul_nonneg (le_of_lt ofRat_two_pos) hpen
  rw [left_distrib, ← mul_assoc, ofRat_two_half_ob, one_mul]
  exact ar_le_add_r h2pen

/-- **Cardinality `1`-Strong-Concavity Dual Sphere (`[ArchimedeanField R]`, `<= std3`):**
For ANY `[ArchimedeanField R]`, box-feasible `β : Fin p → R` consistent with `ν` and
`supportSizeR β ≤ K`, and any `(θ, μ ≥ 0)`:
`‖X β - (y - θ)‖₂² ≤ 2 · (P.objR β - D_card(ν, K, θ, μ))`. -/
public theorem l0_card_dual_sphere_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    (hβ : P.toBwenProblem.BoxFeasR β)
    (hcons : ∀ j : Fin p, (ν j = .fixed0 → β j = 0) ∧ (ν j = .fixed1 → β j ≠ 0))
    (hcard : supportSizeR β ≤ K)
    (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i - θ i)) ≤
      ofRat 2 * (P.objR β - ofRat (P.cardNodeDualObj ν K θ μ)) := by
  have hsym : normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i - θ i)) =
      normSqR (fun i => P.toBwenProblem.resR β i - ofRat (θ i)) := by
    unfold normSqR BwenProblem.resR sqR
    exact finSumR_congr fun i => by dsimp only; rw [ofRat_sub]; exact ar_sub_sub_sq _ _ _
  rw [hsym]
  have hdot_adj : dotR (P.toBwenProblem.matVecR β) (fun i => ofRat (θ i)) =
      finSumR (fun j => β j * ofRat (P.xtVec θ j)) := by
    unfold dotR BwenProblem.matVecR
    have h1 : finSumR (fun i => finSumR (fun j => ofRat (P.X i j) * β j) * ofRat (θ i)) =
        finSumR (fun i => finSumR (fun j => ofRat (P.X i j) * ofRat (θ i) * β j)) := by
      refine finSumR_congr fun i => ?_
      rw [mul_comm _ (ofRat (θ i)), ← finSumR_mul_left]
      exact finSumR_congr fun j => by ac_rfl
    rw [h1, finSumR_swap]
    refine finSumR_congr fun j => ?_
    unfold BwenProblem.xtVec BwenProblem.col dot
    rw [ofRat_finSum, ← finSumR_mul_left]
    exact finSumR_congr fun i => by rw [ofRat_mul]; ac_rfl
  have hsq_id : ofRat (1 / 2) * normSqR (P.toBwenProblem.resR β) -
      ofRat (dot P.y θ - (1 / 2) * normSq θ) =
      ofRat (1 / 2) * normSqR (fun i => P.toBwenProblem.resR β i - ofRat (θ i)) -
        finSumR (fun j => β j * ofRat (P.xtVec θ j)) := by
    rw [← hdot_adj, ofRat_sub, ofRat_mul, ofRat_normSq]
    have hdot_y : ofRat (R := R) (dot P.y θ) =
        dotR (fun i => ofRat (P.y i)) (fun i => ofRat (θ i)) := by
      unfold dot dotR; rw [ofRat_finSum]
      exact finSumR_congr fun i => by rw [ofRat_mul]
    rw [hdot_y]
    have hns : normSqR (fun i => P.toBwenProblem.resR β i - ofRat (θ i)) =
        normSqR (P.toBwenProblem.resR β) -
          ofRat 2 * dotR (P.toBwenProblem.resR β) (fun i => ofRat (θ i)) +
          normSqR (fun i => ofRat (θ i)) := by
      unfold normSqR dotR sqR
      have h1 : finSumR (fun i => (P.toBwenProblem.resR β i - ofRat (θ i)) *
            (P.toBwenProblem.resR β i - ofRat (θ i))) =
          finSumR (fun i => P.toBwenProblem.resR β i * P.toBwenProblem.resR β i +
            ((-ofRat 2) * (P.toBwenProblem.resR β i * ofRat (θ i)) +
              ofRat (θ i) * ofRat (θ i))) :=
        finSumR_congr fun i => ar_sq_sub_expand _ _
      rw [h1, finSumR_add, finSumR_add, finSumR_mul_left, sub_eq_add_neg, neg_mul]
      dsimp only; rw [← add_assoc]
    have hres_dot : dotR (P.toBwenProblem.resR β) (fun i => ofRat (θ i)) =
        dotR (fun i => ofRat (P.y i)) (fun i => ofRat (θ i)) -
          dotR (P.toBwenProblem.matVecR β) (fun i => ofRat (θ i)) := by
      unfold dotR BwenProblem.resR; rw [← finSumR_sub]
      exact finSumR_congr fun i => ar_sub_mul _ _ _
    rw [hns, hres_dot]
    exact ar_dual_sq_id_ob _ _ _ _
  let uAct : Nat := open Classical in finCount (fun j => (ν j == .undec) && !(β j == 0))
  have hcnt : supportSizeR β = nodeFixed1Count ν + uAct := by
    classical
    have hdisj : ∀ j : Fin p,
        ((ν j == .fixed1) = true → ((ν j == .undec) && !(β j == 0)) = false) := by
      intro j hf1; cases hs : ν j <;> simp_all
    have hsum := finCount_add_disjoint (fun j => ν j == .fixed1)
      (fun j => (ν j == .undec) && !(β j == 0)) hdisj
    unfold supportSizeR nodeFixed1Count
    dsimp only [uAct]
    rw [← hsum]
    refine finCount_congr fun j => ?_
    cases hs : ν j
    · by_cases h0 : β j = 0 <;> simp [h0]
    · have hz := (hcons j).1 hs; simp [hz]
    · have hnz := (hcons j).2 hs; simp [hnz]
  have hle_nat : uAct ≤ K - nodeFixed1Count ν :=
    Nat.le_sub_of_add_le (by rw [Nat.add_comm, ← hcnt]; exact hcard)
  have hmu_term : (0 : R) ≤
      ofRat ((K - nodeFixed1Count ν : Nat) : Rat) * ofRat μ - ofRat (uAct : Rat) * ofRat μ := by
    have hle : ofRat (R := R) (uAct : Rat) ≤ ofRat ((K - nodeFixed1Count ν : Nat) : Rat) :=
      ofRat_le (Rat.natCast_le_natCast.mpr hle_nat)
    exact ar_sub_nonneg (mul_le_mul_of_nonneg_right hle (ofRat_nonneg hμ))
  have hmu_sum : ofRat (R := R) (uAct : Rat) * ofRat μ =
      finSumR (fun j => open Classical in
        if ν j = .undec ∧ β j ≠ 0 then ofRat μ else 0) := by
    classical
    have hmul_r := finSum_ite_bool_const (fun j : Fin p => (ν j == .undec) && !(β j == 0)) μ
    rw [← ofRat_mul, ← hmul_r, ofRat_finSum]
    refine finSumR_congr fun j => ?_
    cases hs : ν j <;> by_cases h0 : β j = 0 <;> simp [h0, ofRat_zero]
  have hpen0 : ∀ j : Fin p, P.toBwenProblem.penCoordR (R := R) j 0 = 0 := fun j => by
    have h0 := P.toBwenProblem.penCoordR_ofRat (R := R) j 0
    rw [ofRat_zero, P.penCoord_zero j, ofRat_zero] at h0
    exact h0
  have hslack : (0 : R) ≤ finSumR (fun j =>
      P.primalL0CoordR j (β j) + ofRat (P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ) +
      (open Classical in if ν j = .undec ∧ β j ≠ 0 then ofRat μ else 0) -
      β j * ofRat (P.xtVec θ j)) := by
    refine finSumR_nonneg fun j => ?_
    classical
    unfold L0BwenProb.primalL0CoordR L0BwenProb.cardNodeConjCoord
    cases hs : ν j with
    | fixed0 =>
      have hz := (hcons j).1 hs
      simp only [hz, ↓reduceIte, reduceCtorEq, false_and, hpen0 j, ofRat_zero]
      rw [add_zero, add_zero, add_zero, zero_mul, ar_sub_self]
      exact le_refl 0
    | fixed1 =>
      have hnz := (hcons j).2 hs
      have hf := bwen_penCoordR_fenchel_ineq_ob P.toBwenProblem j (P.xtVec θ j) (hβ j)
      simp only [hnz, ↓reduceIte, reduceCtorEq, false_and]
      rw [ofRat_sub, add_zero, mul_comm (β j)]
      have heq : ofRat (P.lam0 j) + P.toBwenProblem.penCoordR j (β j) +
          (ofRat (P.conjCoord j (P.xtVec θ j)) - ofRat (P.lam0 j)) =
          P.toBwenProblem.penCoordR j (β j) + ofRat (P.conjCoord j (P.xtVec θ j)) := by
        rw [sub_eq_add_neg,
          show ofRat (P.lam0 j) + P.toBwenProblem.penCoordR j (β j) +
              (ofRat (P.conjCoord j (P.xtVec θ j)) + -ofRat (P.lam0 j)) =
            P.toBwenProblem.penCoordR j (β j) + ofRat (P.conjCoord j (P.xtVec θ j)) +
              (ofRat (P.lam0 j) + -ofRat (P.lam0 j)) by ac_rfl,
          add_neg_cancel, add_zero]
      rw [heq]; exact ar_sub_nonneg hf
    | undec =>
      by_cases h0 : β j = 0
      · have hge : (0 : R) ≤ ofRat (max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)) :=
          ofRat_nonneg (rat_max_ge_left_ob 0 _)
        simp only [h0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hpen0 j]
        rwa [add_zero, add_zero, zero_add, zero_mul, ar_sub_zero]
      · have hf := bwen_penCoordR_fenchel_ineq_ob P.toBwenProblem j (P.xtVec θ j) (hβ j)
        have hge : ofRat (R := R) (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) ≤
            ofRat (max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)) :=
          ofRat_le (rat_max_ge_right_ob 0 _)
        rw [ofRat_sub, ofRat_sub] at hge
        simp only [h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [mul_comm (β j)]
        have heq : P.toBwenProblem.penCoordR j (β j) + ofRat (P.conjCoord j (P.xtVec θ j)) =
            ofRat (P.lam0 j) + P.toBwenProblem.penCoordR j (β j) +
              (ofRat (P.conjCoord j (P.xtVec θ j)) - ofRat (P.lam0 j) - ofRat μ) + ofRat μ := by
          simp only [sub_eq_add_neg]
          rw [show ofRat (P.lam0 j) + P.toBwenProblem.penCoordR j (β j) +
                (ofRat (P.conjCoord j (P.xtVec θ j)) + -ofRat (P.lam0 j) + -ofRat μ) + ofRat μ =
              P.toBwenProblem.penCoordR j (β j) + ofRat (P.conjCoord j (P.xtVec θ j)) +
                (ofRat (P.lam0 j) + -ofRat (P.lam0 j)) + (-ofRat μ + ofRat μ) by ac_rfl,
            add_neg_cancel, neg_add_cancel, add_zero, add_zero]
        have hle := le_trans hf (by
          rw [heq]; exact add_le_add_right (add_le_add_left hge _) _)
        exact ar_sub_nonneg hle
  have hdecomp : P.objR β - ofRat (P.cardNodeDualObj ν K θ μ) =
      ofRat (1 / 2) * normSqR (fun i => P.toBwenProblem.resR β i - ofRat (θ i)) +
      (ofRat ((K - nodeFixed1Count ν : Nat) : Rat) * ofRat μ - ofRat (uAct : Rat) * ofRat μ) +
      finSumR (fun j =>
        P.primalL0CoordR j (β j) + ofRat (P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ) +
        (open Classical in if ν j = .undec ∧ β j ≠ 0 then ofRat μ else 0) -
        β j * ofRat (P.xtVec θ j)) := by
    unfold L0BwenProb.objR L0BwenProb.cardNodeDualObj
    rw [ofRat_sub, ofRat_sub, ofRat_mul, ofRat_finSum, hmu_sum]
    rw [finSumR_sub, finSumR_add, finSumR_add]
    exact ar_card_decomp_ob hsq_id
  have hhalf_le : ofRat (1 / 2) * normSqR (fun i => P.toBwenProblem.resR β i - ofRat (θ i)) ≤
      P.objR β - ofRat (P.cardNodeDualObj ν K θ μ) := by
    rw [hdecomp, add_assoc]
    exact ar_le_add_r (ar_add_nonneg hmu_term hslack)
  have hmul2 := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt (ofRat_two_pos (R := R)))
  rw [← mul_assoc, ofRat_two_half_ob, one_mul] at hmul2
  exact hmul2

/-- **Nonnegative Primal-Sphere Witness `OBBT` Soundness (`ℚ`, `<= std3`):** -/
public theorem l0_obbt_primal_witness_bound {m p : Nat} (P : L0BwenProb m p)
    {β : RVec p} {u : RVec m} {pRef r cu dLo bHi : Rat} (j : Fin p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hLo : ∀ k, 0 ≤ P.lo k) (hlamP : ∀ k, 0 ≤ P.lamPos k)
    (hβ : P.BoxFeas β) (hObj : P.primalL0Obj β ≤ pRef)
    (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hrSq : 2 * pRef ≤ ratSq r) (hnormU : normSq u ≤ ratSq cu)
    (hdLo : dLo ≤ dot u (P.col j)) (hbHi : dot u P.y ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  have hβnn : ∀ k, 0 ≤ β k := fun k => Rat.le_trans (hLo k) (hβ k).1
  have hsph : normSq (vecSub (P.matVec β) P.y) ≤ ratSq r :=
    Rat.le_trans (l0_primal_sphere P hlamP hβnn)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hObj (by decide)) hrSq)
  exact nonneg_sphere_witness_bound P.X β u P.y j hX hβnn hu hr hcu hdPos hsph hnormU hdLo hbHi

/-- **Nonnegative Primal-Sphere Witness `OBBT` Soundness (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem l0_obbt_primal_witness_bound_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) {β : Fin p → R} {u : Fin m → R} {pRef r cu dLo bHi : R} (j : Fin p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hLo : ∀ k, 0 ≤ P.lo k) (hlamP : ∀ k, 0 ≤ P.lamPos k)
    (hβ : P.toBwenProblem.BoxFeasR β) (hObj : P.objR β ≤ pRef)
    (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hrSq : ofRat 2 * pRef ≤ sqR r) (hnormU : normSqR u ≤ sqR cu)
    (hdLo : dLo ≤ dotR u (fun i => ofRat (P.X i j)))
    (hbHi : dotR u (fun i => ofRat (P.y i)) ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  have hX' : ∀ i k, (0 : R) ≤ ofRat (P.X i k) := fun i k => ofRat_nonneg (hX i k)
  have hβnn : ∀ k, (0 : R) ≤ β k := fun k => le_trans (ofRat_nonneg (hLo k)) (hβ k).1
  have hsph : normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i)) ≤ sqR r :=
    le_trans (l0_primal_sphere_R P hlamP hβnn)
      (le_trans (mul_le_mul_of_nonneg_left hObj (le_of_lt ofRat_two_pos)) hrSq)
  exact nonneg_sphere_witness_bound_R (fun i k => ofRat (P.X i k)) β u (fun i => ofRat (P.y i))
    j hX' hβnn hu hr hcu hdPos hsph hnormU hdLo hbHi

/-- **Nonnegative Dual-Gap-Sphere Witness `OBBT` Soundness (`ℚ`, `<= std3`):** -/
public theorem l0_obbt_dual_witness_bound {m p : Nat} (P : L0BwenProb m p)
    {ν : Fin p → NodeState} {K : Nat} {β : RVec p} {θ u : RVec m}
    {μ pRef dDual Δ r cu dLo bHi : Rat} (j : Fin p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hLo : ∀ k, 0 ≤ P.lo k)
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (hObj : P.primalL0Obj β ≤ pRef)
    (hDual : dDual ≤ P.cardNodeDualObj ν K θ μ) (hΔ : pRef - dDual ≤ Δ)
    (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hrSq : 2 * Δ ≤ ratSq r) (hnormU : normSq u ≤ ratSq cu)
    (hdLo : dLo ≤ dot u (P.col j)) (hbHi : dot u (vecSub P.y θ) ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  have hβnn : ∀ k, 0 ≤ β k := fun k => Rat.le_trans (hLo k) (hβ k).1
  have hds := P.l0_card_dual_sphere hβ hcons hcard θ hμ
  have hsym : normSq (vecSub (P.matVec β) (vecSub P.y θ)) = normSq (vecSub (P.res β) θ) := by
    unfold normSq BwenProblem.res vecSub ratSq
    exact finSum_congr fun i => r_sub_sub_sq _ _ _
  have hsph : normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq r := by
    rw [hsym]
    unfold L0BwenProb.cardNodeDualGap at hds
    exact Rat.le_trans hds
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans (r_sub_le hObj hDual) hΔ) (by decide)) hrSq)
  exact nonneg_sphere_witness_bound P.X β u (vecSub P.y θ) j hX hβnn hu hr hcu hdPos
    hsph hnormU hdLo hbHi

/-- **Nonnegative Dual-Gap-Sphere Witness `OBBT` Soundness (`[ArchimedeanField R]`, `<= std3`):** -/
public theorem l0_obbt_dual_witness_bound_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R} {θ : RVec m}
    {u : Fin m → R} {μ : Rat} {pRef dDual Δ r cu dLo bHi : R} (j : Fin p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hLo : ∀ k, 0 ≤ P.lo k)
    (hβ : P.toBwenProblem.BoxFeasR β)
    (hcons : ∀ k : Fin p, (ν k = .fixed0 → β k = 0) ∧ (ν k = .fixed1 → β k ≠ 0))
    (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hObj : P.objR β ≤ pRef)
    (hDual : dDual ≤ ofRat (P.cardNodeDualObj ν K θ μ)) (hΔ : pRef - dDual ≤ Δ)
    (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hrSq : ofRat 2 * Δ ≤ sqR r) (hnormU : normSqR u ≤ sqR cu)
    (hdLo : dLo ≤ dotR u (fun i => ofRat (P.X i j)))
    (hbHi : dotR u (fun i => ofRat (P.y i - θ i)) ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo := by
  have hX' : ∀ i k, (0 : R) ≤ ofRat (P.X i k) := fun i k => ofRat_nonneg (hX i k)
  have hβnn : ∀ k, (0 : R) ≤ β k := fun k => le_trans (ofRat_nonneg (hLo k)) (hβ k).1
  have hds := l0_card_dual_sphere_R P hβ hcons hcard θ hμ
  have hgap : P.objR β - ofRat (P.cardNodeDualObj ν K θ μ) ≤ Δ :=
    le_trans (ar_sub_le_sub hObj hDual) hΔ
  have hsph : normSqR (fun i => P.toBwenProblem.matVecR β i - ofRat (P.y i - θ i)) ≤ sqR r :=
    le_trans hds (le_trans (mul_le_mul_of_nonneg_left hgap (le_of_lt ofRat_two_pos)) hrSq)
  exact nonneg_sphere_witness_bound_R (fun i k => ofRat (P.X i k)) β u
    (fun i => ofRat (P.y i - θ i)) j hX' hβnn hu hr hcu hdPos hsph hnormU hdLo hbHi

/-- **Thresholded Witness `u(τ)` Dual-Sphere `OBBT` Soundness (`[ArchimedeanField R]`, `<= std3`):**
-/
public theorem l0_obbt_dual_thresholded_bound_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R} {θ : RVec m}
    {μ : Rat} {τ pRef dDual Δ r cu dLo bHi : R} (j : Fin p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hLo : ∀ k, 0 ≤ P.lo k)
    (hβ : P.toBwenProblem.BoxFeasR β)
    (hcons : ∀ k : Fin p, (ν k = .fixed0 → β k = 0) ∧ (ν k = .fixed1 → β k ≠ 0))
    (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hObj : P.objR β ≤ pRef)
    (hDual : dDual ≤ ofRat (P.cardNodeDualObj ν K θ μ)) (hΔ : pRef - dDual ≤ Δ)
    (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hrSq : ofRat 2 * Δ ≤ sqR r)
    (hnormU : normSqR (thresholdedWitnessR (fun i => ofRat (P.X i j))
      (fun i => ofRat (P.y i - θ i)) τ) ≤ sqR cu)
    (hdLo : dLo ≤ dotR (thresholdedWitnessR (fun i => ofRat (P.X i j))
      (fun i => ofRat (P.y i - θ i)) τ) (fun i => ofRat (P.X i j)))
    (hbHi : dotR (thresholdedWitnessR (fun i => ofRat (P.X i j))
      (fun i => ofRat (P.y i - θ i)) τ) (fun i => ofRat (P.y i - θ i)) ≤ bHi) :
    β j ≤ (bHi + cu * r) / dLo :=
  l0_obbt_dual_witness_bound_R P j hX hLo hβ hcons hcard hμ hObj hDual hΔ
    (thresholdedWitnessR_nonneg _ _ τ) hr hcu hdPos hrSq hnormU hdLo hbHi

private theorem bwen_conjCoord_pure_nonneg_ob {m p : Nat} (B : BwenProblem m p) (j : Fin p)
    (hρ0 : B.rho j = 0) (hlo0 : B.lo j = 0) (hhiGe : 0 ≤ B.hi j) {v : Rat}
    (hv : B.lamPos j < v) : B.conjCoord j v = (v - B.lamPos j) * B.hi j := by
  unfold BwenProblem.conjCoord BwenProblem.penCoord ratPosPart ratNegPart ratSq
  dsimp only
  have hnotPos : ¬((0 : Rat) < 0) := by decide
  have hdiv0 : (0 : Rat) / 2 = 0 := by rw [Rat.div_def, Rat.zero_mul]
  have hneg_hi : (if B.hi j ≤ 0 then -B.hi j else 0) = 0 := by
    split
    · rename_i h; rw [Rat.le_antisymm h hhiGe]; rfl
    · rfl
  have hpos : 0 ≤ (v - B.lamPos j) * B.hi j := Rat.mul_nonneg (r_le_of_lt (r_sub_pos hv)) hhiGe
  simp only [hρ0, hnotPos, hlo0, hhiGe, hneg_hi, hdiv0, Rat.le_refl, Rat.neg_zero,
    Rat.mul_zero, Rat.zero_mul, Rat.add_zero, r_sub_zero, ← r_sub_mul, hpos, and_self, ↓reduceIte]
  split
  · rename_i hle; exact (Rat.le_antisymm hle hpos).symm
  · rfl

/-- **Strict Box-Conjugate Tightening on Pure-BSS (`ρ_j = 0`) Coordinates (`<= std3`):** -/
public theorem l0_obbt_strict_conj_tightening {m p : Nat} (P : L0BwenProb m p)
    (hi' : RVec p) (hnn : ∀ k, 0 ≤ hi' k)
    (j : Fin p) (hρ0 : P.rho j = 0) (hlo0 : P.lo j = 0)
    (hlt : hi' j < P.hi j) {v : Rat} (hv : P.lamPos j < v) :
    let P' : BwenProblem m p :=
      { X := P.X, y := P.y, lamPos := P.lamPos, lamNeg := P.lamNeg, rho := P.rho,
        lo := P.lo, hi := hi', hlam := P.hlam, hrho := P.hrho,
        hbox := fun k => Rat.le_trans (P.hzero k).1 (hnn k), hcurv := P.hcurv }
    P'.conjCoord j v < P.conjCoord j v := by
  intro P'
  have h1 : P'.conjCoord j v = (v - P.lamPos j) * hi' j :=
    bwen_conjCoord_pure_nonneg_ob P' j hρ0 hlo0 (hnn j) hv
  have h2 : P.conjCoord j v = (v - P.lamPos j) * P.hi j :=
    bwen_conjCoord_pure_nonneg_ob P.toBwenProblem j hρ0 hlo0 (P.hzero j).2 hv
  rw [h1, h2]
  have hd : 0 < (v - P.lamPos j) * (P.hi j - hi' j) :=
    Rat.mul_pos (r_sub_pos hv) (r_sub_pos hlt)
  rw [r_mul_sub] at hd
  exact r_lt_of_sub_pos hd

/-! ## 3. `UnifiedProb` Root Primal/Dual-Sphere `OBBT` Bridge (`ℚ` & `[ArchimedeanField R]`) -/

/-- Exact `UnifiedProb` `ℓ₀` objective over `ℚ` (identical to `L0CardSpecs.unifiedL0Obj`). -/
@[expose] public def unifiedL0ObjSpec (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p) : Rat :=
  (1 / 2) * normSq (P.res β) +
    finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j)

/-- Exact `UnifiedProb` `ℓ₀` objective over ANY `[ArchimedeanField R]` (no finite-box/`hcurv`!). -/
@[expose] public noncomputable def unifiedL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) +
    finSumR (fun j : Fin P.p =>
      P.penCoordR j (β j) + open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j))

private theorem unified_penCoord_nonneg (P : UnifiedProb) (j : Fin P.p) (z : Rat) :
    0 ≤ P.penCoord j z := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  have hlp := P.hlamPos j; have hln := P.hlamNeg j; have hρ := P.hrho j
  have hsq : 0 ≤ z * z := by
    by_cases h0 : 0 ≤ z
    · exact Rat.mul_nonneg h0 h0
    · have hn : 0 ≤ -z := r_neg_nonneg (r_le_of_lt (Rat.not_le.mp h0))
      have h := Rat.mul_nonneg hn hn; rwa [r_sq_neg] at h
  have hp1 : 0 ≤ if 0 ≤ z then z else 0 := by
    split
    · assumption
    · exact Rat.le_refl
  have hp2 : 0 ≤ if z ≤ 0 then -z else 0 := by
    split
    · rename_i h; exact r_neg_nonneg h
    · exact Rat.le_refl
  have hm1 := Rat.mul_nonneg hlp hp1
  have hm2 := Rat.mul_nonneg hln hp2
  have hm3 := Rat.mul_nonneg (rat_div_nonneg hρ (by decide : (0 : Rat) < 2)) hsq
  exact Rat.add_nonneg (Rat.add_nonneg hm1 hm2) hm3

private theorem unified_dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i => finSum (fun j => P.X i j * β j) * θ i) =
      finSum (fun i => finSum (fun j => P.X i j * β j * θ i)) := by
    refine finSum_congr fun i => ?_
    rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
    exact finSum_congr fun j => by ac_rfl
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr fun i => by ac_rfl

/-- **Core Nonnegative Dual-Sphere `OBBT` on `UnifiedProb` (`[ArchimedeanField R]`, `<= std3`):**
For `X ≥ 0`, `β ≥ 0` with `unifiedL0ObjR P lam0 β ≤ P_cut` and valid dual sphere
`D_lo + ½‖P.resR β - θ‖₂² ≤ unifiedL0ObjR P lam0 β`, `u = X_j` gives
`β_j ≤ (xty_hi - dot_lo + cn * Rad) / cn2_lo` (setting `θ = 0, D_lo = 0, dot_lo = 0` yields
`mode = 1` primal-sphere OBBT as a 1-line corollary!). -/
public theorem l0_nonneg_dual_sphere_obbt_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : Fin P.p → R) (θ : RVec P.n)
    (j : Fin P.p) {P_cut D_lo Δ Rad cn cn2_lo xty_hi dot_lo : Rat}
    (hXnn : ∀ i k, 0 ≤ P.X i k) (hβnn : ∀ k, (0 : R) ≤ β k)
    (hObj : unifiedL0ObjR P lam0 β ≤ ofRat P_cut)
    (hSphere : ofRat D_lo + ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤
      unifiedL0ObjR P lam0 β)
    (hΔ : P_cut - D_lo ≤ Δ) (hRad0 : 0 ≤ Rad) (hRadSq : 2 * Δ ≤ ratSq Rad)
    (hcn0 : 0 ≤ cn) (hcnSq : normSq (P.col j) ≤ ratSq cn)
    (hcn2Pos : 0 < cn2_lo) (hcn2Lo : cn2_lo ≤ normSq (P.col j))
    (hxty : dot (P.col j) P.y ≤ xty_hi) (hdot : dot_lo ≤ dot (P.col j) θ) :
    β j ≤ ofRat ((xty_hi - dot_lo + cn * Rad) / cn2_lo) := by
  have hX' : ∀ i k, (0 : R) ≤ ofRat (P.X i k) := fun i k => ofRat_nonneg (hXnn i k)
  have hu : ∀ i, (0 : R) ≤ ofRat (P.X i j) := fun i => hX' i j
  have hhalf_le : ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤ ofRat Δ := by
    have h1 : ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) ≤
        ofRat P_cut - ofRat D_lo :=
      ar_le_sub_iff.mpr (by rw [add_comm]; exact le_trans hSphere hObj)
    rw [← ofRat_sub] at h1
    exact le_trans h1 (ofRat_le hΔ)
  have hsph_res : normSqR (fun i => P.resR β i - ofRat (θ i)) ≤ sqR (ofRat Rad) := by
    have hm := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt (ofRat_two_pos (R := R)))
    rw [← mul_assoc, ofRat_two_half_ob, one_mul, ← ofRat_mul] at hm
    exact le_trans hm (by rw [← ofRat_sq]; exact ofRat_le hRadSq)
  have hsym : normSqR (fun i => (finSumR fun k => ofRat (P.X i k) * β k) -
      ofRat (P.y i - θ i)) = normSqR (fun i => P.resR β i - ofRat (θ i)) := by
    unfold normSqR UnifiedProb.resR UnifiedProb.matVecR sqR
    exact finSumR_congr fun i => by dsimp only; rw [ofRat_sub]; exact ar_sub_sub_sq _ _ _
  have hnormU : normSqR (fun i => ofRat (R := R) (P.X i j)) ≤ sqR (ofRat cn) := by
    rw [← ofRat_sq, ← ofRat_normSq]
    exact ofRat_le hcnSq
  have hdLo : ofRat (R := R) cn2_lo ≤
      dotR (fun i => ofRat (P.X i j)) (fun i => ofRat (P.X i j)) := by
    have heq : dotR (fun i => ofRat (R := R) (P.X i j)) (fun i => ofRat (P.X i j)) =
        ofRat (normSq (P.col j)) := by
      unfold dotR normSq UnifiedProb.col ratSq
      rw [ofRat_finSum]; exact finSumR_congr fun i => by dsimp only; rw [ofRat_mul]
    rw [heq]; exact ofRat_le hcn2Lo
  have hbHi : dotR (fun i => ofRat (R := R) (P.X i j)) (fun i => ofRat (P.y i - θ i)) ≤
      ofRat (xty_hi - dot_lo) := by
    have heq : dotR (fun i => ofRat (R := R) (P.X i j)) (fun i => ofRat (P.y i - θ i)) =
        ofRat (dot (P.col j) P.y - dot (P.col j) θ) := by
      unfold dotR dot UnifiedProb.col
      rw [ofRat_sub, ofRat_finSum, ofRat_finSum, ← finSumR_sub]
      exact finSumR_congr fun i => by
        dsimp only; rw [ofRat_sub, ofRat_mul, ofRat_mul]; exact ar_mul_sub _ _ _
    rw [heq]; exact ofRat_le (r_sub_le hxty hdot)
  have hres := nonneg_sphere_witness_bound_R (fun i k => ofRat (P.X i k)) β
    (fun i => ofRat (P.X i j)) (fun i => ofRat (P.y i - θ i)) j
    hX' hβnn hu (ofRat_nonneg hRad0) (ofRat_nonneg hcn0) (ofRat_pos hcn2Pos)
    (by rw [hsym]; exact hsph_res) hnormU hdLo hbHi
  have hrhs : (ofRat (R := R) (xty_hi - dot_lo) + ofRat cn * ofRat Rad) / ofRat cn2_lo =
      ofRat ((xty_hi - dot_lo + cn * Rad) / cn2_lo) := by
    rw [← ofRat_mul, ← ofRat_add, ← ofRat_div _ _ (Rat.ne_of_gt hcn2Pos)]
  rwa [hrhs] at hres

/-- **Unified Primal Sphere (`UnifiedProb`, `<= std3`):** `‖X β - y‖₂² ≤ 2 · unifiedL0ObjSpec`. -/
public theorem unified_l0_primal_sphere (P : UnifiedProb) (lam0 : RVec P.p)
    (hlam0 : ∀ j, 0 ≤ lam0 j) (β : RVec P.p) :
    normSq (vecSub (P.matVec β) P.y) ≤ 2 * unifiedL0ObjSpec P lam0 β := by
  have hsym : normSq (vecSub (P.matVec β) P.y) = normSq (P.res β) := by
    unfold normSq UnifiedProb.res vecSub ratSq
    exact finSum_congr fun i => r_sub_sq_symm _ _
  rw [hsym]
  have hpen : 0 ≤ finSum (fun j => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) := by
    refine finSum_nonneg fun j => ?_
    have h1 := unified_penCoord_nonneg P j (β j)
    have h2 : 0 ≤ if β j = 0 then (0 : Rat) else lam0 j := by
      split
      · exact Rat.le_refl
      · exact hlam0 j
    exact Rat.add_nonneg h1 h2
  unfold unifiedL0ObjSpec
  rw [Rat.mul_add, ← Rat.mul_assoc, rat_two_half_ob, Rat.one_mul]
  exact r_le_add_r (Rat.mul_nonneg (by decide) hpen)

/-- **Unified Root Dual-Gap Sphere (`UnifiedProb`, `<= std3`):** -/
public theorem unified_l0_dual_sphere (P : UnifiedProb) (lam0 : RVec P.p) (θ : RVec P.n)
    {fitVal dLo : Rat} (C : Fin P.p → Rat) {β : RVec P.p}
    (hβ : P.BoxFeas β)
    (hfit : fitVal ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hC : ∀ j : Fin P.p, ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + C j)
    (hdLo : dLo ≤ fitVal - finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0)) :
    normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ 2 * (unifiedL0ObjSpec P lam0 β - dLo) := by
  have hsym : normSq (vecSub (P.matVec β) (vecSub P.y θ)) = normSq (vecSub (P.res β) θ) := by
    unfold normSq UnifiedProb.res vecSub ratSq
    exact finSum_congr fun i => r_sub_sub_sq _ _ _
  rw [hsym]
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot UnifiedProb.res vecSub
      rw [← finSum_sub]; exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => r_sq_sub_expand _ _
      rw [h1, finSum_add, finSum_add, finSum_mul_left, Rat.sub_eq_add_neg, Rat.neg_mul]; ac_rfl
    rw [hns, hdot]
    exact r_dual_sq_id_ob _ _ _ _
  rw [unified_dot_matVec] at hsq
  have hcoord : finSum (fun j : Fin P.p => β j * P.xtVec θ j) ≤
      finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) +
      finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0) := by
    rw [← finSum_add]
    refine finSum_le fun j => ?_
    by_cases h0 : β j = 0
    · have hp0 : P.penCoord j 0 = 0 := by
        unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
      simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, hp0, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    · have hf := hC j (β j) (hβ j).1 (hβ j).2
      simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [Rat.mul_comm]
      have heq : P.penCoord j (β j) + lam0 j + (C j - lam0 j) = P.penCoord j (β j) + C j := by
        rw [Rat.sub_eq_add_neg,
          show P.penCoord j (β j) + lam0 j + (C j + -lam0 j) =
            P.penCoord j (β j) + C j + (lam0 j + -lam0 j) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rwa [heq]
  unfold unifiedL0ObjSpec
  have hhalf : (1 / 2) * normSq (vecSub (P.res β) θ) ≤
      (1 / 2) * normSq (P.res β) +
        finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) - dLo := by
    have h1 : (1 / 2) * normSq (vecSub (P.res β) θ) =
        (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) +
          finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
      rw [hsq, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have h2 := r_add_le (r_sub_le (Rat.le_refl (a := (1 / 2) * normSq (P.res β))) hfit) hcoord
    rw [← h1] at h2
    have h3 : (1 / 2) * normSq (P.res β) - fitVal +
        (finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) +
          finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0)) =
        (1 / 2) * normSq (P.res β) +
          finSum (fun j : Fin P.p => P.penCoord j (β j) + if β j = 0 then 0 else lam0 j) -
          (fitVal - finSum (fun j : Fin P.p => if β j ≠ 0 then C j - lam0 j else 0)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [h3] at h2
    exact Rat.le_trans h2 (r_sub_le Rat.le_refl hdLo)
  have hm := Rat.mul_le_mul_of_nonneg_left hhalf (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, rat_two_half_ob, Rat.one_mul] at hm

/-- **Unified Nonnegative Witness `OBBT` Bound (`UnifiedProb`, `<= std3`):** -/
public theorem unified_l0_obbt_witness_bound (P : UnifiedProb) {β : RVec P.p} {u yHat : RVec P.n}
    {r cu dLo bHi hiNew : Rat} (j : Fin P.p)
    (hX : ∀ i k, 0 ≤ P.X i k) (hβnn : ∀ k, 0 ≤ β k) (hu : ∀ i, 0 ≤ u i)
    (hr : 0 ≤ r) (hcu : 0 ≤ cu) (hdPos : 0 < dLo)
    (hsph : normSq (vecSub (P.matVec β) yHat) ≤ ratSq r)
    (hnormU : normSq u ≤ ratSq cu)
    (hdLo : dLo ≤ dot u (P.col j))
    (hbHi : dot u yHat ≤ bHi)
    (hhiNew : (bHi + cu * r) / dLo ≤ hiNew) :
    β j ≤ hiNew :=
  Rat.le_trans
    (nonneg_sphere_witness_bound P.X β u yHat j hX hβnn hu hr hcu hdPos hsph hnormU hdLo hbHi)
    hhiNew

/-! ## 4. Tightened Problem Construction & `L0TopMPoolInv` / `L0TopMMinEffectPoolInv` -/

/-- Construct the OBBT-tightened `L0BwenProb` replacing `P.hi` with `hi'` (`0 ≤ hi'`). -/
@[expose] public def obbtTightenProb {m p : Nat} (P : L0BwenProb m p)
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j) : L0BwenProb m p where
  X := P.X
  y := P.y
  lamPos := P.lamPos
  lamNeg := P.lamNeg
  rho := P.rho
  lo := P.lo
  hi := hi'
  hlam := P.hlam
  hrho := P.hrho
  hbox := fun j => Rat.le_trans (P.hzero j).1 (hnn j)
  hcurv := P.hcurv
  lam0 := P.lam0
  hlam0 := P.hlam0
  hzero := fun j => ⟨(P.hzero j).1, hnn j⟩

theorem obbtTightenProb_obj_eq {m p : Nat} (P : L0BwenProb m p)
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j) (β : RVec p) :
    (obbtTightenProb P hi' hnn).primalL0Obj β = P.primalL0Obj β := rfl

theorem obbtTightenProb_boxFeas_imp {m p : Nat} (P : L0BwenProb m p)
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j) (hle : ∀ j, hi' j ≤ P.hi j)
    {β : RVec p} (hβ : (obbtTightenProb P hi' hnn).BoxFeas β) :
    P.BoxFeas β := fun j => ⟨(hβ j).1, Rat.le_trans (hβ j).2 (hle j)⟩

/-- **`L0TopMPoolInv` Preservation Under Root `OBBT` Tightening (`<= std3`):** -/
public theorem l0_topm_obbt_tighten_sound {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool : TopMPool p} {tol pRef : Rat}
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j)
    (hinv : L0TopMPoolInv P mode M pool tol [fun _ => .undec])
    (hfull : pool.len = M) (hMpos : 0 < M) (hRef : pool.pHi (M - 1) ≤ pRef)
    (hobbt : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef →
      ∀ j : Fin p, β j ≤ hi' j) :
    L0TopMPoolInv (obbtTightenProb P hi' hnn) mode M pool tol [fun _ => .undec] := by
  refine ⟨⟨hinv.1.1, fun a ha => ?_, hinv.1.2.2.1, hinv.1.2.2.2⟩,
    fun β _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩
  have ⟨hBox, hCard, hObj⟩ := hinv.1.2.1 a ha
  have hLeLast : pool.pHi a ≤ pool.pHi (M - 1) :=
    hinv.1.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ ha))
      (hfull.symm ▸ Nat.sub_lt hMpos Nat.zero_lt_one)
  have hObjRef : P.primalL0Obj (pool.beta a) ≤ pRef :=
    Rat.le_trans hObj (Rat.le_trans hLeLast hRef)
  have hBox' : (obbtTightenProb P hi' hnn).BoxFeas (pool.beta a) :=
    fun j => ⟨(hBox j).1, hobbt (pool.beta a) hBox hCard hObjRef j⟩
  exact ⟨hBox', hCard, hObj⟩

/-- **`L0TopMPoolInv` Transfer-Back From OBBT-Tightened `P'` to Original `P` (`<= std3`):** -/
public theorem l0_topm_obbt_transfer_back {m p : Nat} {P : L0BwenProb m p} {mode : CardMode}
    {M : Nat} {pool' : TopMPool p} {tol pRef : Rat} {stack' : List (Fin p → NodeState)}
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j) (hle : ∀ j, hi' j ≤ P.hi j)
    (htol : 0 ≤ tol) (hfull' : pool'.len = M) (hMpos : 0 < M)
    (hRef' : pool'.pHi (M - 1) ≤ pRef)
    (hobbt : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef →
      ∀ j : Fin p, β j ≤ hi' j)
    (hinv' : L0TopMPoolInv (obbtTightenProb P hi' hnn) mode M pool' tol stack') :
    L0TopMPoolInv P mode M pool' tol stack' := by
  refine ⟨⟨hinv'.1.1, fun a ha => ?_, hinv'.1.2.2.1, hinv'.1.2.2.2⟩, fun β hβ hCard => ?_⟩
  · have ⟨hB, hC, hO⟩ := hinv'.1.2.1 a ha
    exact ⟨obbtTightenProb_boxFeas_imp P hi' hnn hle hB, hC, hO⟩
  · by_cases hleRef : P.primalL0Obj β ≤ pRef
    · have hβ' : (obbtTightenProb P hi' hnn).BoxFeas β :=
        fun j => ⟨(hβ j).1, hobbt β hβ hCard hleRef j⟩
      exact hinv'.2 β hβ' hCard
    · exact Or.inr (Or.inr ⟨hfull', hMpos,
        Rat.le_trans (r_sub_nonpos (Rat.le_trans hRef' (r_le_of_lt (Rat.not_le.mp hleRef)))) htol⟩)

/-- **`L0TopMMinEffectPoolInv` Preservation Under Root `OBBT` Tightening (`<= std3`):** -/
public theorem l0_topm_min_effect_obbt_tighten_sound {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool : TopMPool p} {tol pRef : Rat}
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j)
    (hinv : L0TopMMinEffectPoolInv P mode δ_min M pool tol [fun _ => .undec])
    (hfull : pool.len = M) (hMpos : 0 < M) (hRef : pool.pHi (M - 1) ≤ pRef)
    (hobbt : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef →
      ∀ j : Fin p, β j ≤ hi' j) :
    L0TopMMinEffectPoolInv (obbtTightenProb P hi' hnn) mode δ_min M pool tol [fun _ => .undec] := by
  have hInvBase : L0TopMPoolInv P mode M pool tol [fun _ => .undec] :=
    ⟨hinv.1.1, fun β _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩
  have hBase := l0_topm_obbt_tighten_sound hi' hnn hInvBase hfull hMpos hRef hobbt
  exact ⟨⟨hBase.1, hinv.1.2⟩,
    fun β _ _ _ => Or.inr (Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩)⟩

/-- **`L0TopMMinEffectPoolInv` Transfer-Back From OBBT-Tightened `P'` to Original `P` (`<= std3`):**
-/
public theorem l0_topm_min_effect_obbt_transfer_back {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {δ_min : Rat} {M : Nat} {pool' : TopMPool p} {tol pRef : Rat}
    {stack' : List (Fin p → NodeState)}
    (hi' : RVec p) (hnn : ∀ j, 0 ≤ hi' j) (hle : ∀ j, hi' j ≤ P.hi j)
    (htol : 0 ≤ tol) (hfull' : pool'.len = M) (hMpos : 0 < M)
    (hRef' : pool'.pHi (M - 1) ≤ pRef)
    (hobbt : ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → P.primalL0Obj β ≤ pRef →
      ∀ j : Fin p, β j ≤ hi' j)
    (hinv' : L0TopMMinEffectPoolInv (obbtTightenProb P hi' hnn) mode δ_min M pool' tol stack') :
    L0TopMMinEffectPoolInv P mode δ_min M pool' tol stack' := by
  refine ⟨⟨⟨hinv'.1.1.1, fun a ha => ?_, hinv'.1.1.2.2.1, hinv'.1.1.2.2.2⟩, hinv'.1.2⟩,
    fun β hβ hCard hme => ?_⟩
  · have ⟨hB, hC, hO⟩ := hinv'.1.1.2.1 a ha
    exact ⟨obbtTightenProb_boxFeas_imp P hi' hnn hle hB, hC, hO⟩
  · by_cases hleRef : P.primalL0Obj β ≤ pRef
    · have hβ' : (obbtTightenProb P hi' hnn).BoxFeas β :=
        fun j => ⟨(hβ j).1, hobbt β hβ hCard hleRef j⟩
      exact hinv'.2 β hβ' hCard hme
    · exact Or.inr (Or.inr ⟨hfull', hMpos,
        Rat.le_trans (r_sub_nonpos (Rat.le_trans hRef' (r_le_of_lt (Rat.not_le.mp hleRef)))) htol⟩)

end

#assert_std3 nonneg_witness_dot_matVec_ge
#assert_std3 nonneg_witness_dot_matVec_ge_R
#assert_std3 nonneg_sphere_witness_bound
#assert_std3 nonneg_sphere_witness_bound_R
#assert_std3 l0_primal_sphere
#assert_std3 l0_primal_sphere_R
#assert_std3 l0_card_dual_sphere_R
#assert_std3 l0_obbt_primal_witness_bound
#assert_std3 l0_obbt_primal_witness_bound_R
#assert_std3 l0_obbt_dual_witness_bound
#assert_std3 l0_obbt_dual_witness_bound_R
#assert_std3 l0_obbt_dual_thresholded_bound_R
#assert_std3 l0_obbt_strict_conj_tightening
#assert_std3 l0_nonneg_dual_sphere_obbt_R
#assert_std3 unified_l0_primal_sphere
#assert_std3 unified_l0_dual_sphere
#assert_std3 unified_l0_obbt_witness_bound
#assert_std3 l0_topm_obbt_tighten_sound
#assert_std3 l0_topm_obbt_transfer_back
#assert_std3 l0_topm_min_effect_obbt_tighten_sound
#assert_std3 l0_topm_min_effect_obbt_transfer_back

end LeanQbe.T.Examples.NumOpt.Spec
