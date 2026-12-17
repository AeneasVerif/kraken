/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.RatKit
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.RateGuard`: Zero-Mathlib `Rat` Reciprocal, Geometric-Floor, & Safeguarded Engines

Proves the three abstract convergence & termination pillars over `Rat` (`<= std3`, zero Mathlib):
1. **Guarded Scalar Progress (`Guard`):** Accepts a proposal iff its lower certificate `d ≥ 0`;
   proves exact monotonicity on both accept/reject branches and quadratic progress above `eps`.
2. **Reciprocal Hitting-Time Engine (`Rate`):** Literal last-iterate convergence under
   `h (k+1) ≤ h k - b * (h k)^2` above `eps` (covering non-strongly-convex LASSO / `BWEN` `ρ = 0`,
   and Devolder–Glineur–Nesterov `(δ, L)` ISTA).
3. **Geometric Contractive-with-Floor Engine (`ContractiveFloor`):** Literal last-iterate bound
   `h C ≤ q^C * H0 + E / (1 - q)` under `h (C+1) ≤ q * h C + E`, with explicit hitting-time bound
   for any `eps > E / (1 - q)` (covering perturbed covering-cycle CCD for `BWEN` with `ρ > 0`!).
4. **Safeguarded Hybrid Reduction Theorem (`SafeguardedHybrid`):** Wraps ANY untrusted fast solver
   proposal (e.g., working-set `AndersonCD` / `SSNAL`) in a monotone objective-upper-bound check
   against a verified monotone base step, proving the hybrid trajectory inherits the base step's
   exact worst-case convergence bound and error floor.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => Rat.not_le.mpr h (heq ▸ Rat.le_refl)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem r_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := Rat.add_le_add_right (c := b).mpr h
  rwa [Rat.zero_add, r_sub_add_cancel] at h1

private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := Rat.add_le_add_right (c := b).mpr hle
    rwa [Rat.zero_add, r_sub_add_cancel] at h1)

private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_sub_le hle (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1)

private theorem r_add_lt_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (by
    have h3 := r_sub_le h h2; rwa [r_add_sub_cancel, r_add_sub_cancel] at h3)

private theorem r_add_lt_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  rw [Rat.add_comm a c, Rat.add_comm b d]; exact r_add_lt_of_lt_of_le h2 h1

private theorem r_sub_lt_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : d < c) : a - c < b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_lt_of_le_of_lt h1 (Rat.not_le.mp fun h =>
    Rat.not_le.mpr h2 (by have h' := Rat.neg_le_neg h; rwa [Rat.neg_neg, Rat.neg_neg] at h'))

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem r_mul_div_cancel_right {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem r_mul_lt_mul_of_pos_left {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  r_lt_of_sub_pos (by rw [← r_mul_sub]; exact rat_mul_pos hc (r_sub_pos h))

private theorem r_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  r_lt_of_sub_pos (by rw [← r_sub_mul]; exact rat_mul_pos (r_sub_pos h) hc)

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have h1 := Rat.add_le_add_right (c := b).mpr h; rwa [r_sub_add_cancel] at h1

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [r_add_sub_cancel] at h1

private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [r_add_sub_cancel] at h1

private theorem r_add_le_of_le_sub {a b c : Rat} (h : a ≤ c - b) : a + b ≤ c := by
  have h1 := Rat.add_le_add_right (c := b).mpr h; rwa [r_sub_add_cancel] at h1

private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h1 := r_sub_le (Rat.le_refl (a := a)) hb
  rwa [Rat.sub_eq_add_neg a 0, Rat.neg_zero, Rat.add_zero] at h1

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]

private theorem r_two_mul (a : Rat) : 2 * a = a + a := by rw [r_two_eq, Rat.add_mul, Rat.one_mul]

private theorem r_half_le_of_two_mul_le {E X Y Z d : Rat}
    (h2E : 2 * E ≤ X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hd : Z - E ≤ d) :
    Y / 2 ≤ d := by
  have h2pos : (0 : Rat) < 2 := by decide
  have h2ne : (2 : Rat) ≠ 0 := r_ne_of_gt h2pos
  have hE : E ≤ Y / 2 :=
    (rat_le_div_iff h2pos).mpr (by rw [Rat.mul_comm]; exact Rat.le_trans h2E hXY)
  have hy : Y / 2 = Y - Y / 2 := by
    have hsum : Y / 2 + Y / 2 = Y := by rw [← r_two_mul, Rat.mul_comm, r_div_mul_cancel h2ne]
    calc Y / 2 = Y / 2 + Y / 2 - Y / 2 := (r_add_sub_cancel _ _).symm
      _ = Y - Y / 2 := by rw [hsum]
  exact Rat.le_trans (hy ▸ r_sub_le hYZ hE) hd

private theorem r_qE_step {q E : Rat} (hq1 : q < 1) :
    q * (E / (1 - q)) + E = E / (1 - q) := by
  have h1ne : 1 - q ≠ 0 := r_ne_of_gt (r_sub_pos hq1)
  have hmul : (q * (E / (1 - q)) + E) * (1 - q) = E := by
    rw [Rat.add_mul, Rat.mul_assoc, r_div_mul_cancel h1ne, r_mul_sub, Rat.mul_one,
      Rat.mul_comm q E, Rat.sub_eq_add_neg,
      show E * q + (E + -(E * q)) = E + (E * q + -(E * q)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  have hdiv := congrArg (· / (1 - q)) hmul
  rwa [r_mul_div_cancel_right h1ne] at hdiv

private theorem r_contractive_alg {q E H0 : Rat} {k : Nat} (hq1 : q < 1) :
    q * (ratPow q k * H0 + E / (1 - q)) + E = ratPow q (k + 1) * H0 + E / (1 - q) := by
  rw [ratPow_succ, Rat.mul_add, ← Rat.mul_assoc, Rat.add_assoc, r_qE_step hq1]

public section

/-! ## 1. Guarded Scalar Progress (`Guard`) -/

/-- Accept `proposal` iff lower certificate `d ≥ 0`, else no-op (`old`). -/
@[expose] def guardNext {α : Type} (d : Rat) (old proposal : α) : α :=
  if 0 ≤ d then proposal else old

theorem guardNext_le_old {h hProp Dhat d : Rat}
    (hEq : hProp = h - Dhat) (hUpper : d ≤ Dhat) :
    guardNext d h hProp ≤ h := by
  unfold guardNext
  split
  · rename_i hd
    rw [hEq]
    exact r_sub_le_self (Rat.le_trans hd hUpper)
  · exact Rat.le_refl

theorem guardNext_accepted_le {h hProp Dhat d : Rat}
    (hEq : hProp = h - Dhat) (hd : 0 ≤ d) (hUpper : d ≤ Dhat) :
    guardNext d h hProp ≤ h - d := by
  unfold guardNext; simp only [hd, ↓reduceIte]; rw [hEq]
  exact r_sub_le Rat.le_refl hUpper

/-- Quadratic progress above target `eps` when `2 * E ≤ s * a * eps^2`. -/
theorem guard_decrease_ge_half_quad {s E h a eps dmax d : Rat}
    (hd : s * dmax - E ≤ d) (hs : 0 < s) (ha : 0 < a)
    (hgap : a * ratSq h ≤ dmax) (heps : 0 < eps)
    (hbudget : 2 * E ≤ s * a * ratSq eps) (habove : eps < h) :
    (s * a / 2) * ratSq h ≤ d := by
  have hsa : 0 < s * a := rat_mul_pos hs ha
  have hsq : ratSq eps < ratSq h := by
    unfold ratSq
    exact r_lt_trans (r_mul_lt_mul_of_pos_right habove heps)
      (r_mul_lt_mul_of_pos_left habove (r_lt_trans heps habove))
  have hsd : s * a * ratSq h ≤ s * dmax := by
    rw [Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt hs)
  have hstrict := Rat.le_of_lt (r_mul_lt_mul_of_pos_left hsq hsa)
  have hres := r_half_le_of_two_mul_le hbudget hstrict hsd hd
  have heq : s * a * ratSq h / 2 = (s * a / 2) * ratSq h := by
    rw [Rat.div_def, Rat.div_def]; ac_rfl
  rwa [heq] at hres

/-- Linear progress above target `eps` when `2 * E ≤ s * aLin * eps`. -/
theorem guard_decrease_ge_half_lin {s E h aLin eps dmax d : Rat}
    (hd : s * dmax - E ≤ d) (hs : 0 < s) (ha : 0 < aLin)
    (hgap : aLin * h ≤ dmax) (_heps : 0 < eps)
    (hbudget : 2 * E ≤ s * aLin * eps) (habove : eps < h) :
    (s * aLin / 2) * h ≤ d := by
  have hsa : 0 < s * aLin := rat_mul_pos hs ha
  have hsd : s * aLin * h ≤ s * dmax := by
    rw [Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt hs)
  have hstrict := Rat.le_of_lt (r_mul_lt_mul_of_pos_left habove hsa)
  have hres := r_half_le_of_two_mul_le hbudget hstrict hsd hd
  have heq : s * aLin * h / 2 = (s * aLin / 2) * h := by
    rw [Rat.div_def, Rat.div_def]; ac_rfl
  rwa [heq] at hres

/-! ## 2. Reciprocal Hitting-Time Engine (`Rate`) -/

theorem one_div_add_le_one_div_of_quad_step {b x y : Rat}
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x - b * ratSq x) :
    1 / x + b ≤ 1 / y := by
  have hbx2 : 0 ≤ b * ratSq x := Rat.mul_nonneg (Rat.le_of_lt hb) (ratSq_nonneg x)
  have hyx : y ≤ x := Rat.le_trans hxy (r_sub_le_self hbx2)
  have hdiv : y / x ≤ 1 - b * x := by
    rw [rat_div_le_iff hx, r_sub_mul, Rat.one_mul, Rat.mul_assoc]
    exact hxy
  rw [rat_le_div_iff hy]
  have hby : b * y ≤ b * x := Rat.mul_le_mul_of_nonneg_left hyx (Rat.le_of_lt hb)
  have h1 : (1 / x + b) * y = y / x + b * y := by
    rw [Rat.add_mul, Rat.div_def, Rat.one_mul, Rat.mul_comm x⁻¹ y, ← Rat.div_def]
  rw [h1]
  have hsum := r_add_le hdiv hby
  rwa [r_sub_add_cancel] at hsum

theorem reciprocal_lower_bound (h : Nat → Rat) {eps b H0 : Rat}
    (heps : 0 < eps) (hb : 0 < b) (hH0 : h 0 ≤ H0)
    (hstep : ∀ k, eps < h k → h (k + 1) ≤ h k - b * ratSq (h k))
    (N : Nat) (habove : ∀ k ≤ N, eps < h k) :
    1 / H0 + b * (N : Rat) ≤ 1 / h N := by
  induction N with
  | zero =>
    have h0pos : 0 < h 0 := r_lt_trans heps (habove 0 (Nat.le_refl 0))
    have hinv := rat_one_div_le_one_div h0pos hH0
    change 1 / H0 + b * (0 : Rat) ≤ 1 / h 0
    rwa [Rat.mul_zero, Rat.add_zero]
  | succ N ih =>
    have hprev := ih (fun k hk => habove k (Nat.le_trans hk (Nat.le_succ N)))
    have hk := habove N (Nat.le_succ N)
    have hk1 := habove (N + 1) (Nat.le_refl _)
    have hone := one_div_add_le_one_div_of_quad_step hb (r_lt_trans heps hk) (r_lt_trans heps hk1)
      (hstep N hk)
    have hcast : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast, Rat.mul_add, Rat.mul_one, ← Rat.add_assoc]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hprev) hone

/-- Literal last-iterate reciprocal hitting-time theorem over `Rat`. -/
theorem reciprocal_last_iterate_le (h : Nat → Rat) {eps b H0 : Rat} {N : Nat}
    (hmono : ∀ k, h (k + 1) ≤ h k)
    (heps : 0 < eps) (hb : 0 < b) (hH0 : h 0 ≤ H0)
    (hstep : ∀ k, eps < h k → h (k + 1) ≤ h k - b * ratSq (h k))
    (hfuel : H0 ≤ eps ∨ (1 / eps - 1 / H0) / b ≤ (N : Rat)) :
    h N ≤ eps := by
  have hanti : ∀ {a c : Nat}, a ≤ c → h c ≤ h a := by
    intro a c hac
    induction hac with
    | refl => exact Rat.le_refl
    | @step m _ ih => exact Rat.le_trans (hmono m) ih
  rcases hfuel with hinit | hN
  · exact Rat.le_trans (hanti (Nat.zero_le N)) (Rat.le_trans hH0 hinit)
  · by_cases hhit : ∃ k ≤ N, h k ≤ eps
    · rcases hhit with ⟨k, hkN, hk⟩
      exact Rat.le_trans (hanti hkN) hk
    · exfalso
      have habove : ∀ k ≤ N, eps < h k := by
        intro k hk
        by_cases hle : h k ≤ eps
        · exact absurd ⟨k, hk, hle⟩ hhit
        · exact Rat.not_le.mp hle
      have hrec := reciprocal_lower_bound h heps hb hH0 hstep N habove
      have hinv := rat_one_div_lt_one_div heps (habove N (Nat.le_refl N))
      have hbN : 1 / eps - 1 / H0 ≤ b * (N : Rat) := by
        have h1 := (rat_div_le_iff hb).mp hN; rwa [Rat.mul_comm] at h1
      have hle : 1 / eps ≤ 1 / H0 + b * (N : Rat) := by
        rw [Rat.add_comm]; exact r_le_add_of_sub_le hbN
      exact Rat.not_le.mpr hinv (Rat.le_trans hle hrec)

private theorem r_quarter_add_three_quarter (y : Rat) :
    (1 / 4 : Rat) * y + (3 / 4 : Rat) * y = y := by
  have h4ne : (4 : Rat) ≠ 0 := by decide
  rw [← Rat.add_mul, Rat.div_def, Rat.div_def, ← Rat.add_mul,
    show (1 : Rat) + 3 = 4 by
      change ((1 : Nat) : Rat) + ((3 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_add],
    Rat.mul_inv_cancel 4 h4ne, Rat.one_mul]

private theorem r_three_quarter_sq (y : Rat) :
    ratSq ((3 / 4 : Rat) * y) = (9 / 16 : Rat) * ratSq y := by
  unfold ratSq
  have h16ne : (16 : Rat) ≠ 0 := by decide
  have h4ne : (4 : Rat) ≠ 0 := by decide
  have h34 : (3 / 4 : Rat) * (3 / 4) = 9 / 16 := by
    have h1 : (3 / 4 : Rat) * (3 / 4) * 16 = 9 := by
      have h16 : (16 : Rat) = 4 * 4 := by
        change ((16 : Nat) : Rat) = ((4 : Nat) : Rat) * ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
      have h9 : (3 : Rat) * 3 = 9 := by
        change ((3 : Nat) : Rat) * ((3 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_mul]
      rw [h16,
        show (3 / 4 : Rat) * (3 / 4) * (4 * 4) = ((3 / 4 : Rat) * 4) * ((3 / 4 : Rat) * 4) by
          ac_rfl,
        r_div_mul_cancel h4ne, h9]
    have h2 := congrArg (· / (16 : Rat)) h1
    rwa [r_mul_div_cancel_right h16ne] at h2
  rw [show (3 / 4 : Rat) * y * ((3 / 4 : Rat) * y) = ((3 / 4 : Rat) * (3 / 4)) * (y * y) by ac_rfl,
    h34]

private theorem r_five16_add_quarter : (5 / 16 : Rat) + (1 / 4 : Rat) = 9 / 16 := by
  have h16ne : (16 : Rat) ≠ 0 := by decide
  have h4ne : (4 : Rat) ≠ 0 := by decide
  have h1 : ((5 / 16 : Rat) + 1 / 4) * 16 = 9 := by
    have h16 : (16 : Rat) = 4 * 4 := by
      change ((16 : Nat) : Rat) = ((4 : Nat) : Rat) * ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
    rw [Rat.add_mul, r_div_mul_cancel h16ne, h16, ← Rat.mul_assoc, r_div_mul_cancel h4ne,
      Rat.one_mul]
    change ((5 : Nat) : Rat) + ((4 : Nat) : Rat) = ((9 : Nat) : Rat); rw [← Rat.natCast_add]
  have h2 := congrArg (· / (16 : Rat)) h1
  rwa [r_mul_div_cancel_right h16ne] at h2

private theorem r_five16_mul_half : (5 / 16 : Rat) * (1 / 2 : Rat) = 5 / 32 := by
  have h32ne : (32 : Rat) ≠ 0 := by decide
  have h16ne : (16 : Rat) ≠ 0 := by decide
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h1 : (5 / 16 : Rat) * (1 / 2) * 32 = 5 := by
    have h32 : (32 : Rat) = 16 * 2 := by
      change ((32 : Nat) : Rat) = ((16 : Nat) : Rat) * ((2 : Nat) : Rat); rw [← Rat.natCast_mul]
    rw [h32,
      show (5 / 16 : Rat) * (1 / 2) * (16 * 2) =
        ((5 / 16 : Rat) * 16) * ((1 / 2 : Rat) * 2) by ac_rfl,
      r_div_mul_cancel h16ne, r_div_mul_cancel h2ne, Rat.mul_one]
  have h2 := congrArg (· / (32 : Rat)) h1
  rwa [r_mul_div_cancel_right h32ne] at h2

private theorem r_sq_lt_sq_of_pos {u v : Rat} (hu : 0 < u) (h : u < v) : ratSq u < ratSq v := by
  unfold ratSq
  exact r_lt_trans (r_mul_lt_mul_of_pos_right h hu)
    (r_mul_lt_mul_of_pos_left h (r_lt_trans hu h))

/-- Single-step trapping & reciprocal progress invariant for the perturbed implicit-quadratic
recurrence `E_w < y → y ≤ x - a * (y - E_w)² + E_fl` (`<= std3`).
Allows direct maintenance inside `wp_loop_inv` without constructing a `Nat → S` ghost trace! -/
public theorem reciprocal_trapping_step {a E_w E_fl tol H0 b x y : Rat} {k : Nat}
    (ha : 0 < a) (htol : 0 < tol)
    (hbH0 : b ≤ 1 / H0) (hba : b ≤ (5 / 32) * a)
    (hEw : 4 * E_w ≤ tol) (hEfl : 4 * E_fl ≤ a * ratSq tol)
    (hstep : E_w < y → y ≤ x - a * ratSq (y - E_w) + E_fl)
    (hinv : x ≤ tol ∨ (tol < x ∧ x ≤ H0 ∧ 1 / H0 + b * (k : Rat) ≤ 1 / x)) :
    y ≤ tol ∨ (tol < y ∧ y ≤ H0 ∧ 1 / H0 + b * ((k + 1 : Nat) : Rat) ≤ 1 / y) := by
  have h4pos : (0 : Rat) < 4 := by decide
  have h516pos : (0 : Rat) < 5 / 16 := rat_div_pos (by decide) (by decide)
  have h516a_nn : 0 ≤ (5 / 16 : Rat) * a := Rat.mul_nonneg (Rat.le_of_lt h516pos) (Rat.le_of_lt ha)
  have hstrict : tol < y → y < x - (5 / 16) * a * ratSq y := by
    intro hy
    have hyPos : 0 < y := r_lt_trans htol hy
    have hEw_lt_q : E_w < (1 / 4 : Rat) * y := by
      have h1 : E_w ≤ tol / 4 := (rat_le_div_iff h4pos).mpr (by rw [Rat.mul_comm]; exact hEw)
      have h2 : tol / 4 < y / 4 := by
        rw [Rat.div_def, Rat.div_def]
        exact r_mul_lt_mul_of_pos_right hy (by
          have h := rat_div_pos (by decide : (0 : Rat) < 1) h4pos
          rwa [Rat.div_def, Rat.one_mul] at h)
      have h3 : y / 4 = (1 / 4 : Rat) * y := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      exact r_lt_of_le_of_lt h1 (h3 ▸ h2)
    have hEw_lt : E_w < y := by
      have hq : (1 / 4 : Rat) * y < y := by
        have h34y : 0 < (3 / 4 : Rat) * y := rat_mul_pos (rat_div_pos (by decide) h4pos) hyPos
        have h := r_add_lt_of_le_of_lt (Rat.le_refl (a := (1 / 4 : Rat) * y)) h34y
        rwa [Rat.add_zero, r_quarter_add_three_quarter] at h
      exact r_lt_trans hEw_lt_q hq
    have hrec := hstep hEw_lt
    have hy34 : (3 / 4 : Rat) * y < y - E_w := by
      have h := r_sub_lt_of_le_of_lt (Rat.le_refl (a := y)) hEw_lt_q
      have hy' : y - (1 / 4 : Rat) * y = (3 / 4 : Rat) * y := by
        calc y - (1 / 4 : Rat) * y
            = (3 / 4 : Rat) * y + (1 / 4 : Rat) * y - (1 / 4 : Rat) * y := by
              rw [Rat.add_comm ((3 / 4 : Rat) * y), r_quarter_add_three_quarter]
          _ = (3 / 4 : Rat) * y := r_add_sub_cancel _ _
      rwa [hy'] at h
    have h34y_pos : 0 < (3 / 4 : Rat) * y := rat_mul_pos (rat_div_pos (by decide) h4pos) hyPos
    have hsq1 : (9 / 16 : Rat) * ratSq y < ratSq (y - E_w) := by
      rw [← r_three_quarter_sq y]; exact r_sq_lt_sq_of_pos h34y_pos hy34
    have hsq2 : ratSq tol < ratSq y := r_sq_lt_sq_of_pos htol hy
    have h1 : a * ((9 / 16 : Rat) * ratSq y) < a * ratSq (y - E_w) :=
      r_mul_lt_mul_of_pos_left hsq1 ha
    have h2 : E_fl < (1 / 4 : Rat) * a * ratSq y := by
      have hE1 : E_fl ≤ a * ratSq tol / 4 :=
        (rat_le_div_iff h4pos).mpr (by rw [Rat.mul_comm]; exact hEfl)
      have hE2 : a * ratSq tol / 4 < a * ratSq y / 4 := by
        rw [Rat.div_def, Rat.div_def]
        exact r_mul_lt_mul_of_pos_right (r_mul_lt_mul_of_pos_left hsq2 ha) (by
          have h := rat_div_pos (by decide : (0 : Rat) < 1) h4pos
          rwa [Rat.div_def, Rat.one_mul] at h)
      have hE3 : a * ratSq y / 4 = (1 / 4 : Rat) * a * ratSq y := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl
      exact r_lt_of_le_of_lt hE1 (hE3 ▸ hE2)
    have hdiff : x - a * ratSq (y - E_w) + E_fl <
        x - a * ((9 / 16 : Rat) * ratSq y) + (1 / 4 : Rat) * a * ratSq y :=
      r_add_lt_of_lt_of_le (r_sub_lt_of_le_of_lt Rat.le_refl h1) (Rat.le_of_lt h2)
    have hcomb : x - a * ((9 / 16 : Rat) * ratSq y) + (1 / 4 : Rat) * a * ratSq y =
        x - (5 / 16 : Rat) * a * ratSq y := by
      have h9 : a * ((9 / 16 : Rat) * ratSq y) =
          (5 / 16 : Rat) * a * ratSq y + (1 / 4 : Rat) * a * ratSq y := by
        rw [← Rat.add_mul, ← Rat.add_mul, r_five16_add_quarter]; ac_rfl
      rw [h9, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_assoc,
        Rat.neg_add_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    exact r_lt_of_le_of_lt hrec (hcomb ▸ hdiff)
  rcases hinv with hxLe | ⟨hxGt, hxH0, hxInv⟩
  · left
    by_cases hy : y ≤ tol
    · exact hy
    · exfalso
      have hyGt : tol < y := Rat.not_le.mp hy
      have hs := hstrict hyGt
      have hnn := Rat.mul_nonneg h516a_nn (ratSq_nonneg y)
      exact Rat.not_le.mpr (r_lt_of_lt_of_le hs (Rat.le_trans (r_sub_le_self hnn) hxLe))
        (Rat.le_of_lt hyGt)
  · by_cases hy : y ≤ tol
    · exact Or.inl hy
    · right
      have hyGt : tol < y := Rat.not_le.mp hy
      have hs := hstrict hyGt
      have hnn := Rat.mul_nonneg h516a_nn (ratSq_nonneg y)
      have hyx : y < x := r_lt_of_lt_of_le hs (r_sub_le_self hnn)
      have hyPos : 0 < y := r_lt_trans htol hyGt
      have hxPos : 0 < x := r_lt_trans hyPos hyx
      have hprog : 1 / x + b ≤ 1 / y := by
        by_cases hhalf : y ≤ x / 2
        · have h2x : 2 / x ≤ 1 / y := by
            rw [rat_le_div_iff hyPos]
            have h2y : 2 * y ≤ x := by
              have h := (rat_le_div_iff (by decide : (0 : Rat) < 2)).mp hhalf
              rwa [Rat.mul_comm] at h
            have h1 := (rat_div_le_iff hxPos).mpr (by rwa [Rat.one_mul])
            have heq : (2 / x) * y = (2 * y) / x := by
              rw [Rat.div_def, Rat.div_def]; ac_rfl
            rwa [heq]
          have hH0inv := rat_one_div_le_one_div hxPos hxH0
          have heq2 : 2 / x = 1 / x + 1 / x := by
            rw [Rat.div_def, r_two_eq, Rat.add_mul, ← Rat.div_def]
          rw [heq2] at h2x
          exact Rat.le_trans (Rat.add_le_add_left.mpr (Rat.le_trans hbH0 hH0inv)) h2x
        · have hxyPos : 0 < x * y := rat_mul_pos hxPos hyPos
          have hsub : (5 / 16 : Rat) * a * ratSq y ≤ x - y :=
            r_le_sub_of_add_le (by
              rw [Rat.add_comm]; exact Rat.le_of_lt (by
                have h := r_add_lt_of_lt_of_le hs (Rat.le_refl (a := (5 / 16 : Rat) * a * ratSq y))
                rwa [r_sub_add_cancel] at h))
          have hdiv := rat_div_le_div_of_nonneg_right hsub hxyPos
          have hxne := r_ne_of_gt hxPos
          have hyne := r_ne_of_gt hyPos
          have hxyne := r_ne_of_gt hxyPos
          have hdiff : (x - y) / (x * y) = 1 / y - 1 / x := by
            have hm : (1 / y - 1 / x) * (x * y) = x - y := by
              rw [r_sub_mul,
                show (1 / y) * (x * y) = x * (1 / y * y) by ac_rfl, r_div_mul_cancel hyne,
                Rat.mul_one,
                show (1 / x) * (x * y) = y * (1 / x * x) by ac_rfl, r_div_mul_cancel hxne,
                Rat.mul_one]
            have hd := congrArg (· / (x * y)) hm.symm
            rwa [r_mul_div_cancel_right hxyne] at hd
          have hlhs : (5 / 16 : Rat) * a * ratSq y / (x * y) = (5 / 16 : Rat) * a * (y / x) := by
            unfold ratSq
            have hm : (5 / 16 : Rat) * a * (y / x) * (x * y) = (5 / 16 : Rat) * a * (y * y) := by
              rw [show (5 / 16 : Rat) * a * (y / x) * (x * y) =
                (5 / 16 : Rat) * a * ((y / x * x) * y) by ac_rfl, r_div_mul_cancel hxne]
            have hd := congrArg (· / (x * y)) hm.symm
            rwa [r_mul_div_cancel_right hxyne] at hd
          have hyOverX : 1 / 2 ≤ y / x := by
            rw [rat_le_div_iff hxPos]
            have h1 : x / 2 ≤ y := Rat.le_of_lt (Rat.not_le.mp hhalf)
            have heq : (1 / 2 : Rat) * x = x / 2 := by
              rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
            rwa [heq]
          have hmul := Rat.mul_le_mul_of_nonneg_left hyOverX h516a_nn
          have h532 : (5 / 16 : Rat) * a * (1 / 2) = (5 / 32 : Rat) * a := by
            rw [show (5 / 16 : Rat) * a * (1 / 2) = ((5 / 16 : Rat) * (1 / 2)) * a by ac_rfl,
              r_five16_mul_half]
          rw [h532] at hmul
          rw [hdiff, hlhs] at hdiv
          have hb_le : b ≤ 1 / y - 1 / x := Rat.le_trans hba (Rat.le_trans hmul hdiv)
          rw [Rat.add_comm]; exact r_add_le_of_le_sub hb_le
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      refine ⟨hyGt, Rat.le_trans (Rat.le_of_lt hyx) hxH0, ?_⟩
      rw [hcast, Rat.mul_add, Rat.mul_one, ← Rat.add_assoc]
      exact Rat.le_trans (Rat.add_le_add_right.mpr hxInv) hprog

/-- Exit deduction from the trapping-reciprocal loop invariant (`<= std3`). -/
public theorem reciprocal_trapping_exit_le {tol H0 b x : Rat} {N : Nat}
    (htol : 0 < tol) (hbPos : 0 < b)
    (hinv : x ≤ tol ∨ (tol < x ∧ x ≤ H0 ∧ 1 / H0 + b * (N : Rat) ≤ 1 / x))
    (hfuel : H0 ≤ tol ∨ (1 / tol - 1 / H0) / b ≤ (N : Rat)) :
    x ≤ tol := by
  rcases hinv with hle | ⟨hgt, hxH0, hrec⟩
  · exact hle
  · exfalso
    rcases hfuel with hinit | hN
    · exact Rat.not_le.mpr hgt (Rat.le_trans hxH0 hinit)
    · have hinvLt := rat_one_div_lt_one_div htol hgt
      have hbN : 1 / tol - 1 / H0 ≤ b * (N : Rat) := by
        have h1 := (rat_div_le_iff hbPos).mp hN; rwa [Rat.mul_comm] at h1
      have hle : 1 / tol ≤ 1 / H0 + b * (N : Rat) := by
        rw [Rat.add_comm]; exact r_le_add_of_sub_le hbN
      exact Rat.not_le.mpr hinvLt (Rat.le_trans hle hrec)

/-- **Perturbed Implicit-Quadratic Trapping & Reciprocal Hitting-Time Theorem (`<= std3`):**
For any sequence `h : Nat → Rat` (not necessarily monotone below `tol`!) satisfying
`E_w < h (k + 1) → h (k + 1) ≤ h k - a * (h (k + 1) - E_w)² + E_fl` with
`4 * E_w ≤ tol` and `4 * E_fl ≤ a * tol²`, proves `h N ≤ tol` whenever `H0 ≤ tol` or
`(1 / tol - 1 / H0) / b ≤ N` for any `0 < b ≤ min (1 / H0) ((5 / 32) * a)`! -/
public theorem reciprocal_trapping_last_iterate_le (h : Nat → Rat)
    {a E_w E_fl tol H0 b : Rat} {N : Nat}
    (ha : 0 < a) (htol : 0 < tol) (hH0 : h 0 ≤ H0)
    (hbPos : 0 < b) (hbH0 : b ≤ 1 / H0) (hba : b ≤ (5 / 32) * a)
    (hEw : 4 * E_w ≤ tol) (hEfl : 4 * E_fl ≤ a * ratSq tol)
    (hstep : ∀ k, E_w < h (k + 1) → h (k + 1) ≤ h k - a * ratSq (h (k + 1) - E_w) + E_fl)
    (hfuel : H0 ≤ tol ∨ (1 / tol - 1 / H0) / b ≤ (N : Rat)) :
    h N ≤ tol := by
  have hinv : ∀ k : Nat, h k ≤ tol ∨ (tol < h k ∧ h k ≤ H0 ∧ 1 / H0 + b * (k : Rat) ≤ 1 / h k) := by
    intro k
    induction k with
    | zero =>
      by_cases h0 : h 0 ≤ tol
      · exact Or.inl h0
      · right
        have h0gt : tol < h 0 := Rat.not_le.mp h0
        have h0inv := rat_one_div_le_one_div (r_lt_trans htol h0gt) hH0
        refine ⟨h0gt, hH0, ?_⟩
        change 1 / H0 + b * (0 : Rat) ≤ 1 / h 0
        rwa [Rat.mul_zero, Rat.add_zero]
    | succ k ih =>
      exact reciprocal_trapping_step ha htol hbH0 hba hEw hEfl (hstep k) ih
  exact reciprocal_trapping_exit_le htol hbPos (hinv N) hfuel

/-! ## 3. Geometric Contractive-with-Floor Engine (`ContractiveFloor`) -/

/-- Exact Bernoulli-type rational upper bound: for `0 < q < 1`, `q^k ≤ 1 / (1 + k * (1-q)/q)`.
Provides a completely computable, logarithm-free hitting time over `Rat`! -/
public theorem ratPow_le_inv_bernoulli {q : Rat} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : Nat, ratPow q k ≤ 1 / (1 + (k : Rat) * ((1 - q) / q)) := by
  have hd : 0 < (1 - q) / q := rat_div_pos (r_sub_pos hq1) hq0
  have hmain : ∀ m : Nat, ratPow q m * (1 + (m : Rat) * ((1 - q) / q)) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      unfold ratPow
      change (1 : Rat) * (1 + (0 : Rat) * ((1 - q) / q)) ≤ 1
      rw [Rat.zero_mul, Rat.add_zero, Rat.one_mul]; exact Rat.le_refl
    | succ m ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]
      have hqne := r_ne_of_gt hq0
      have hqmul : q * ((1 - q) / q) = 1 - q := by
        rw [Rat.mul_comm, r_div_mul_cancel hqne]
      have hstep : ratPow q (m + 1) * (1 + ((m : Rat) + 1) * ((1 - q) / q)) =
          q * (ratPow q m * (1 + (m : Rat) * ((1 - q) / q))) + (1 - q) * ratPow q m := by
        rw [ratPow_succ, Rat.add_mul, Rat.one_mul, ← Rat.add_assoc, Rat.mul_add, Rat.mul_assoc,
          show q * ratPow q m * ((1 - q) / q) = (q * ((1 - q) / q)) * ratPow q m by ac_rfl,
          hqmul]
      rw [hstep]
      have h1 := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt hq0)
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (ratPow_le_one (Rat.le_of_lt hq0) (Rat.le_of_lt hq1) m) (Rat.le_of_lt (r_sub_pos hq1))
      rw [Rat.mul_one] at h1 h2
      have hsum := r_add_le h1 h2
      rwa [Rat.add_comm q (1 - q), r_sub_add_cancel] at hsum
  intro k
  have hden : 0 < 1 + (k : Rat) * ((1 - q) / q) :=
    r_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (by
      have hm := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt hd)
      have h := Rat.add_le_add_left (c := (1 : Rat)).mpr hm
      rwa [Rat.add_zero] at h)
  rw [rat_le_div_iff hden]
  exact hmain k

/-- Exact non-accumulating geometric contraction with constant additive error floor `E`:
if `h (k+1) ≤ q * h k + E` with `0 ≤ q < 1`, then for every `C`,
`h C ≤ q^C * h 0 + E / (1 - q)`. -/
public theorem contractive_floor_le (h : Nat → Rat) {q E : Rat}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E)
    (hstep : ∀ k, h (k + 1) ≤ q * h k + E) :
    ∀ C : Nat, h C ≤ ratPow q C * h 0 + E / (1 - q) := by
  intro C
  have h1q : 0 < 1 - q := r_sub_pos hq1
  have hEdiv : 0 ≤ E / (1 - q) := rat_div_nonneg hE h1q
  induction C with
  | zero =>
    unfold ratPow; rw [Rat.one_mul]
    have h1 := Rat.add_le_add_left (c := h 0).mpr hEdiv
    rwa [Rat.add_zero] at h1
  | succ C ih =>
    have hmul := Rat.mul_le_mul_of_nonneg_left ih hq0
    exact Rat.le_trans (hstep C) (by
      rw [← r_contractive_alg hq1]; exact Rat.add_le_add_right.mpr hmul)

/-- Single inductive step for geometric contraction with constant additive floor `E`:
avoids constructing a `Nat → S` ghost trace inside `wp_loop_inv`! -/
public theorem contractive_floor_step {q E H0 x y : Rat} {k : Nat}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : x ≤ ratPow q k * H0 + E / (1 - q))
    (hstep : y ≤ q * x + E) :
    y ≤ ratPow q (k + 1) * H0 + E / (1 - q) := by
  have hmul := Rat.mul_le_mul_of_nonneg_left hx hq0
  exact Rat.le_trans hstep (by
    rw [← r_contractive_alg hq1]; exact Rat.add_le_add_right.mpr hmul)

/-- Concrete hitting-time theorem for geometric contraction with error floor:
for any `eps > E / (1 - q)`, `h C ≤ eps` whenever `q^C * H0 ≤ eps - E / (1 - q)`. -/
public theorem contractive_floor_hit_le (h : Nat → Rat) {q E H0 eps : Rat} {C : Nat}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E) (hH0 : h 0 ≤ H0)
    (hstep : ∀ k, h (k + 1) ≤ q * h k + E)
    (hC : ratPow q C * H0 ≤ eps - E / (1 - q)) :
    h C ≤ eps := by
  have h1 := contractive_floor_le h hq0 hq1 hE hstep C
  have h2 := Rat.mul_le_mul_of_nonneg_left hH0 (ratPow_nonneg hq0 C)
  exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.mpr h2) (r_add_le_of_le_sub hC))

/-! ## 4. Safeguarded Hybrid Reduction Theorem -/

/-- **Safeguarded Hybrid Reduction (`<= std3`):**
Given an arbitrary untrusted fast solver producing proposal `fast x` and a verified monotone base
step `base x`, define the safeguarded step to accept `fast x` iff `P (fast x) ≤ P (base x)`.
Then the hybrid orbit `x_k` satisfies `P (x_{k+1}) ≤ P (base x_k)` at EVERY step — hence
inherits ANY one-step objective progress law (reciprocal, geometric-with-floor, or DGN) proved
for `base` alone, with ZERO convergence assumptions on `fast`! -/
@[expose] def safeguardedStep {S : Type} (P : S → Rat) (base fast : S → S) (x : S) : S :=
  if P (fast x) ≤ P (base x) then fast x else base x

/-- Interval-certified version: accepts `fast x` only when certified upper bound
`P_hi (fast x) ≤ P_lo (base x)` (zero exact evaluation needed at runtime!). -/
@[expose] def certifiedSafeguardedStep {S : Type} (P_lo P_hi : S → Rat)
    (base fast : S → S) (x : S) : S :=
  if P_hi (fast x) ≤ P_lo (base x) then fast x else base x

public theorem safeguardedStep_le_base {S : Type} (P : S → Rat) (base fast : S → S) (x : S) :
    P (safeguardedStep P base fast x) ≤ P (base x) := by
  unfold safeguardedStep; split
  · assumption
  · exact Rat.le_refl

public theorem certifiedSafeguardedStep_le_base {S : Type} (P P_lo P_hi : S → Rat)
    (hLo : ∀ s, P_lo s ≤ P s) (hHi : ∀ s, P s ≤ P_hi s)
    (base fast : S → S) (x : S) :
    P (certifiedSafeguardedStep P_lo P_hi base fast x) ≤ P (base x) := by
  unfold certifiedSafeguardedStep; split
  · rename_i hle
    exact Rat.le_trans (hHi (fast x)) (Rat.le_trans hle (hLo (base x)))
  · exact Rat.le_refl

/-- Hybrid trajectory inherits any contractive-with-floor bound of `base` verbatim. -/
public theorem certifiedSafeguarded_contractive_floor {S : Type}
    (P P_lo P_hi : S → Rat) (Pstar q E : Rat)
    (hLo : ∀ s, P_lo s ≤ P s) (hHi : ∀ s, P s ≤ P_hi s)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E)
    (base fast : S → S)
    (hBase : ∀ s, P (base s) - Pstar ≤ q * (P s - Pstar) + E)
    (x0 : S) :
    let step := certifiedSafeguardedStep P_lo P_hi base fast
    let orbit : Nat → S := fun k => Nat.rec x0 (fun _ s => step s) k
    ∀ C : Nat, P (orbit C) - Pstar ≤ ratPow q C * (P x0 - Pstar) + E / (1 - q) := by
  intro step orbit C
  refine contractive_floor_le (fun k => P (orbit k) - Pstar) hq0 hq1 hE (fun k => ?_) C
  have hle := certifiedSafeguardedStep_le_base P P_lo P_hi hLo hHi base fast (orbit k)
  have hb := hBase (orbit k)
  change P (step (orbit k)) - Pstar ≤ _
  exact Rat.le_trans (r_sub_le hle Rat.le_refl) hb

/-- **Pattern-2 Pre-Guarded Hybrid Step (Fast-then-Monotone-Guard, `<= std3`):**
Evaluates the untrusted fast proposal `fast x`, gates it via certified interval monotonicity
`P_hi (fast x) ≤ P_lo x` (rolling back to `x` on failure), and then applies the verified
monotone base sweep `base mid`! -/
@[expose] def certifiedPreGuardedStep {S : Type} (P_lo P_hi : S → Rat)
    (base fast : S → S) (x : S) : S :=
  let mid := if P_hi (fast x) ≤ P_lo x then fast x else x
  base mid

/-- One-step contraction for Pattern-2 (`certifiedPreGuardedStep`): inherits `base`'s exact
contraction factor `q` and additive floor `E` with ZERO assumptions on `fast`! -/
public theorem certifiedPreGuardedStep_contraction {S : Type}
    (P P_lo P_hi : S → Rat) (Pstar q E : Rat)
    (hLo : ∀ s, P_lo s ≤ P s) (hHi : ∀ s, P s ≤ P_hi s)
    (hq0 : 0 ≤ q)
    (base fast : S → S)
    (hBase : ∀ s, P (base s) - Pstar ≤ q * (P s - Pstar) + E)
    (x : S) :
    P (certifiedPreGuardedStep P_lo P_hi base fast x) - Pstar ≤
      q * (P x - Pstar) + E := by
  unfold certifiedPreGuardedStep
  dsimp only
  have hmid : P (if P_hi (fast x) ≤ P_lo x then fast x else x) ≤ P x := by
    split
    · rename_i hle
      exact Rat.le_trans (hHi (fast x)) (Rat.le_trans hle (hLo x))
    · exact Rat.le_refl
  have hb := hBase (if P_hi (fast x) ≤ P_lo x then fast x else x)
  have hm := Rat.mul_le_mul_of_nonneg_left (r_sub_le hmid (Rat.le_refl (a := Pstar))) hq0
  exact Rat.le_trans hb (Rat.add_le_add_right.mpr hm)

/-- Multi-cycle contractive-with-floor trajectory bound for Pattern-2
(`certifiedPreGuardedStep`). -/
public theorem certifiedPreGuarded_contractive_floor {S : Type}
    (P P_lo P_hi : S → Rat) (Pstar q E : Rat)
    (hLo : ∀ s, P_lo s ≤ P s) (hHi : ∀ s, P s ≤ P_hi s)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E)
    (base fast : S → S)
    (hBase : ∀ s, P (base s) - Pstar ≤ q * (P s - Pstar) + E)
    (x0 : S) :
    let step := certifiedPreGuardedStep P_lo P_hi base fast
    let orbit : Nat → S := fun k => Nat.rec x0 (fun _ s => step s) k
    ∀ C : Nat, P (orbit C) - Pstar ≤ ratPow q C * (P x0 - Pstar) + E / (1 - q) := by
  intro step orbit C
  exact contractive_floor_le (fun k => P (orbit k) - Pstar) hq0 hq1 hE
    (fun k => certifiedPreGuardedStep_contraction P P_lo P_hi Pstar q E hLo hHi hq0 base fast
      hBase (orbit k)) C

end

end LeanQbe.T.Examples.NumOpt.Spec
