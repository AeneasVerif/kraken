/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.RatKit
import Init.Grind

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
  · grind
  · exact Rat.le_refl

theorem guardNext_accepted_le {h hProp Dhat d : Rat}
    (hEq : hProp = h - Dhat) (hd : 0 ≤ d) (hUpper : d ≤ Dhat) :
    guardNext d h hProp ≤ h - d := by
  unfold guardNext; simp only [hd, ↓reduceIte]; grind

/-- Quadratic progress above target `eps` when `2 * E ≤ s * a * eps^2`. -/
theorem guard_decrease_ge_half_quad {s E h a eps dmax d : Rat}
    (hd : s * dmax - E ≤ d) (hs : 0 < s) (ha : 0 < a)
    (hgap : a * ratSq h ≤ dmax) (heps : 0 < eps)
    (hbudget : 2 * E ≤ s * a * ratSq eps) (habove : eps < h) :
    (s * a / 2) * ratSq h ≤ d := by
  have hsa : 0 < s * a := rat_mul_pos hs ha
  have hsq : ratSq eps < ratSq h := by
    unfold ratSq
    have h1 : eps * eps < h * eps := by
      have hm := rat_mul_pos (by grind : 0 < h - eps) heps; grind
    have h2 : h * eps < h * h := by
      have hm := rat_mul_pos (by grind : 0 < h) (by grind : 0 < h - eps); grind
    grind
  have hsd : s * (a * ratSq h) ≤ s * dmax :=
    Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt hs)
  have hstrict : s * a * ratSq eps < s * a * ratSq h := by
    have hm := rat_mul_pos hsa (by grind : 0 < ratSq h - ratSq eps); grind
  grind

/-- Linear progress above target `eps` when `2 * E ≤ s * aLin * eps`. -/
theorem guard_decrease_ge_half_lin {s E h aLin eps dmax d : Rat}
    (hd : s * dmax - E ≤ d) (hs : 0 < s) (ha : 0 < aLin)
    (hgap : aLin * h ≤ dmax) (_heps : 0 < eps)
    (hbudget : 2 * E ≤ s * aLin * eps) (habove : eps < h) :
    (s * aLin / 2) * h ≤ d := by
  have hsa : 0 < s * aLin := rat_mul_pos hs ha
  have hsd : s * (aLin * h) ≤ s * dmax :=
    Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt hs)
  have hstrict : s * aLin * eps < s * aLin * h := by
    have hm := rat_mul_pos hsa (by grind : 0 < h - eps); grind
  grind

/-! ## 2. Reciprocal Hitting-Time Engine (`Rate`) -/

theorem one_div_add_le_one_div_of_quad_step {b x y : Rat}
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x - b * ratSq x) :
    1 / x + b ≤ 1 / y := by
  have hbx2 : 0 ≤ b * ratSq x := Rat.mul_nonneg (Rat.le_of_lt hb) (ratSq_nonneg x)
  have hyx : y ≤ x := by grind
  have hdiv : y / x ≤ 1 - b * x := by
    rw [rat_div_le_iff hx]; unfold ratSq at hxy; grind
  rw [rat_le_div_iff hy]
  have hby : b * (y - x) ≤ 0 := by
    have hm := Rat.mul_nonneg (Rat.le_of_lt hb) (by grind : 0 ≤ x - y); grind
  have h1 : (1 / x + b) * y = y / x + b * y := by grind
  rw [h1]; grind

theorem reciprocal_lower_bound (h : Nat → Rat) {eps b H0 : Rat}
    (heps : 0 < eps) (hb : 0 < b) (hH0 : h 0 ≤ H0)
    (hstep : ∀ k, eps < h k → h (k + 1) ≤ h k - b * ratSq (h k))
    (N : Nat) (habove : ∀ k ≤ N, eps < h k) :
    1 / H0 + b * (N : Rat) ≤ 1 / h N := by
  induction N with
  | zero =>
    have h0pos : 0 < h 0 := by have := habove 0 (Nat.le_refl 0); grind
    have hinv := rat_one_div_le_one_div h0pos hH0
    change 1 / H0 + b * (0 : Rat) ≤ 1 / h 0; grind
  | succ N ih =>
    have hprev := ih (fun k hk => habove k (Nat.le_trans hk (Nat.le_succ N)))
    have hk := habove N (Nat.le_succ N)
    have hk1 := habove (N + 1) (Nat.le_refl _)
    have hone := one_div_add_le_one_div_of_quad_step hb (by grind) (by grind) (hstep N hk)
    have hcast : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by simp [Rat.natCast_add]
    rw [hcast]; grind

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
        · grind
      have hrec := reciprocal_lower_bound h heps hb hH0 hstep N habove
      have hinv := rat_one_div_lt_one_div heps (habove N (Nat.le_refl N))
      have hbN : 1 / eps - 1 / H0 ≤ b * (N : Rat) := by
        have h1 := (rat_div_le_iff hb).mp hN; grind
      grind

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
  have hstrict : tol < y → y < x - (5 / 16) * a * ratSq y := by
    intro hy
    have hEw_lt : E_w < y := by grind
    have hrec := hstep hEw_lt
    have hy34 : (3 / 4) * y < y - E_w := by grind
    have hsq1 : ratSq ((3 / 4) * y) < ratSq (y - E_w) := by
      unfold ratSq
      have hm := rat_mul_pos (by grind : 0 < (y - E_w) - (3 / 4) * y)
        (by grind : 0 < (y - E_w) + (3 / 4) * y)
      grind
    have hsq1' : (9 / 16) * ratSq y < ratSq (y - E_w) := by
      have heq : ratSq ((3 / 4) * y) = (9 / 16) * ratSq y := by unfold ratSq; grind
      rwa [heq] at hsq1
    have hsq2 : ratSq tol < ratSq y := by
      unfold ratSq
      have hm := rat_mul_pos (by grind : 0 < y - tol) (by grind : 0 < y + tol)
      grind
    have h1 : a * ((9 / 16) * ratSq y) < a * ratSq (y - E_w) := by
      have hm := rat_mul_pos ha (by grind : 0 < ratSq (y - E_w) - (9 / 16) * ratSq y); grind
    have h2 : a * ratSq tol < a * ratSq y := by
      have hm := rat_mul_pos ha (by grind : 0 < ratSq y - ratSq tol); grind
    grind
  rcases hinv with hxLe | ⟨hxGt, hxH0, hxInv⟩
  · left
    by_cases hy : y ≤ tol
    · exact hy
    · exfalso
      have hs := hstrict (by grind)
      have hnn := Rat.mul_nonneg (by grind : 0 ≤ (5 / 16) * a) (ratSq_nonneg y)
      grind
  · by_cases hy : y ≤ tol
    · exact Or.inl hy
    · right
      have hyGt : tol < y := by grind
      have hs := hstrict hyGt
      have hnn := Rat.mul_nonneg (by grind : 0 ≤ (5 / 16) * a) (ratSq_nonneg y)
      have hyx : y < x := by grind
      have hyPos : 0 < y := by grind
      have hxPos : 0 < x := by grind
      have hprog : 1 / x + b ≤ 1 / y := by
        by_cases hhalf : y ≤ x / 2
        · have h2x : 2 / x ≤ 1 / y := by
            rw [rat_le_div_iff hyPos]
            have h1 := (rat_div_le_iff hxPos).mpr (by grind : 2 * y ≤ 1 * x)
            have heq : (2 / x) * y = (2 * y) / x := by grind
            rw [heq]; exact h1
          have hH0inv := rat_one_div_le_one_div hxPos hxH0
          have heq2 : 2 / x = 1 / x + 1 / x := by grind
          grind
        · have hxyPos : 0 < x * y := rat_mul_pos hxPos hyPos
          have hsub : (5 / 16) * a * ratSq y ≤ x - y := by grind
          have hdiv := rat_div_le_div_of_nonneg_right hsub hxyPos
          have hdiff : (x - y) / (x * y) = 1 / y - 1 / x := by
            have hxne : x ≠ 0 := by grind
            have hyne : y ≠ 0 := by grind
            grind
          have hlhs : (5 / 16) * a * ratSq y / (x * y) = (5 / 16) * a * (y / x) := by
            unfold ratSq
            have hxne : x ≠ 0 := by grind
            have hyne : y ≠ 0 := by grind
            grind
          have hyOverX : 1 / 2 ≤ y / x := by
            rw [rat_le_div_iff hxPos]; grind
          have hmul := Rat.mul_le_mul_of_nonneg_left hyOverX (by grind : 0 ≤ (5 / 16) * a)
          rw [hdiff, hlhs] at hdiv
          grind
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      refine ⟨hyGt, by grind, ?_⟩
      rw [hcast]; grind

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
    · grind
    · have hinvLt := rat_one_div_lt_one_div htol hgt
      have hbN : 1 / tol - 1 / H0 ≤ b * (N : Rat) := by
        have h1 := (rat_div_le_iff hbPos).mp hN; grind
      grind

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
        have h0gt : tol < h 0 := by grind
        have h0inv := rat_one_div_le_one_div (by grind : 0 < h 0) hH0
        refine ⟨h0gt, hH0, ?_⟩
        change 1 / H0 + b * (0 : Rat) ≤ 1 / h 0; grind
    | succ k ih =>
      exact reciprocal_trapping_step ha htol hbH0 hba hEw hEfl (hstep k) ih
  exact reciprocal_trapping_exit_le htol hbPos (hinv N) hfuel

/-! ## 3. Geometric Contractive-with-Floor Engine (`ContractiveFloor`) -/

@[expose] public def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => q * ratPow q k

public theorem ratPow_zero (q : Rat) : ratPow q 0 = 1 := rfl
public theorem ratPow_succ (q : Rat) (k : Nat) : ratPow q (k + 1) = q * ratPow q k := rfl

public theorem ratPow_nonneg {q : Rat} (hq : 0 ≤ q) : ∀ k, 0 ≤ ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => Rat.mul_nonneg hq (ratPow_nonneg hq k)

public theorem ratPow_pos {q : Rat} (hq : 0 < q) : ∀ k, 0 < ratPow q k
  | 0 => by unfold ratPow; decide
  | k + 1 => rat_mul_pos hq (ratPow_pos hq k)

public theorem ratPow_le_one {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ∀ k, ratPow q k ≤ 1
  | 0 => by unfold ratPow; decide
  | k + 1 => by
    unfold ratPow
    have ih := ratPow_le_one hq0 hq1 k
    have hnn := ratPow_nonneg hq0 k
    have hm := Rat.mul_le_mul_of_nonneg_left ih hq0
    grind

public theorem ratPow_antitone {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Nat) :
    ratPow q (k + 1) ≤ ratPow q k := by
  rw [ratPow_succ]
  have hnn := ratPow_nonneg hq0 k
  have hm := Rat.mul_le_mul_of_nonneg_right hq1 hnn
  have h1 : 1 * ratPow q k = ratPow q k := by grind
  rwa [h1] at hm

/-- Exact Bernoulli-type rational upper bound: for `0 < q < 1`, `q^k ≤ 1 / (1 + k * (1-q)/q)`.
Provides a completely computable, logarithm-free hitting time over `Rat`! -/
public theorem ratPow_le_inv_bernoulli {q : Rat} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : Nat, ratPow q k ≤ 1 / (1 + (k : Rat) * ((1 - q) / q)) := by
  have hd : 0 < (1 - q) / q := rat_div_pos (by grind) hq0
  have hnatNonneg : ∀ m : Nat, 0 ≤ (m : Rat) := fun m => by
    induction m with
    | zero => decide
    | succ j ihj =>
      have : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by simp [Rat.natCast_add]
      grind
  have hmain : ∀ m : Nat, ratPow q m * (1 + (m : Rat) * ((1 - q) / q)) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      unfold ratPow
      change (1 : Rat) * (1 + (0 : Rat) * ((1 - q) / q)) ≤ 1
      grind
    | succ m ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]
      have hqne : q ≠ 0 := by grind
      have hqmul : q * ((1 - q) / q) = 1 - q := by grind
      have hstep : ratPow q (m + 1) * (1 + ((m : Rat) + 1) * ((1 - q) / q)) =
          q * (ratPow q m * (1 + (m : Rat) * ((1 - q) / q))) + (1 - q) * ratPow q m := by
        rw [ratPow_succ]
        calc q * ratPow q m * (1 + ((m : Rat) + 1) * ((1 - q) / q))
            = q * (ratPow q m * (1 + (m : Rat) * ((1 - q) / q))) +
                (q * ((1 - q) / q)) * ratPow q m := by grind
          _ = _ := by rw [hqmul]
      rw [hstep]
      have h1 := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt hq0)
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (ratPow_le_one (Rat.le_of_lt hq0) (Rat.le_of_lt hq1) m) (by grind : 0 ≤ 1 - q)
      grind
  intro k
  have hden : 0 < 1 + (k : Rat) * ((1 - q) / q) := by
    have hm := Rat.mul_nonneg (hnatNonneg k) (Rat.le_of_lt hd)
    grind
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
  have h1q : 0 < 1 - q := by grind
  have hEdiv : 0 ≤ E / (1 - q) := rat_div_nonneg hE h1q
  induction C with
  | zero =>
    unfold ratPow; grind
  | succ C ih =>
    have hmul := Rat.mul_le_mul_of_nonneg_left ih hq0
    have hst := hstep C
    have halg : q * (ratPow q C * h 0 + E / (1 - q)) + E =
        ratPow q (C + 1) * h 0 + E / (1 - q) := by
      rw [ratPow_succ]
      have hqE : q * (E / (1 - q)) + E = E / (1 - q) := by
        have h1ne : 1 - q ≠ 0 := by grind
        have hmul : (q * (E / (1 - q)) + E) * (1 - q) = E := by
          have : E / (1 - q) * (1 - q) = E := by grind
          calc (q * (E / (1 - q)) + E) * (1 - q)
              = q * (E / (1 - q) * (1 - q)) + E * (1 - q) := by grind
            _ = q * E + E * (1 - q) := by rw [this]
            _ = E := by grind
        have hdiv := congrArg (· / (1 - q)) hmul
        have hl : (q * (E / (1 - q)) + E) * (1 - q) / (1 - q) = q * (E / (1 - q)) + E := by grind
        rwa [hl] at hdiv
      calc q * (ratPow q C * h 0 + E / (1 - q)) + E
          = q * ratPow q C * h 0 + (q * (E / (1 - q)) + E) := by grind
        _ = q * ratPow q C * h 0 + E / (1 - q) := by rw [hqE]
    grind

/-- Single inductive step for geometric contraction with constant additive floor `E`:
avoids constructing a `Nat → S` ghost trace inside `wp_loop_inv`! -/
public theorem contractive_floor_step {q E H0 x y : Rat} {k : Nat}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : x ≤ ratPow q k * H0 + E / (1 - q))
    (hstep : y ≤ q * x + E) :
    y ≤ ratPow q (k + 1) * H0 + E / (1 - q) := by
  have hmul := Rat.mul_le_mul_of_nonneg_left hx hq0
  have halg : q * (ratPow q k * H0 + E / (1 - q)) + E =
      ratPow q (k + 1) * H0 + E / (1 - q) := by
    rw [ratPow_succ]
    have hqE : q * (E / (1 - q)) + E = E / (1 - q) := by
      have h1ne : 1 - q ≠ 0 := by grind
      have hmul' : (q * (E / (1 - q)) + E) * (1 - q) = E := by
        have : E / (1 - q) * (1 - q) = E := by grind
        calc (q * (E / (1 - q)) + E) * (1 - q)
            = q * (E / (1 - q) * (1 - q)) + E * (1 - q) := by grind
          _ = q * E + E * (1 - q) := by rw [this]
          _ = E := by grind
      have hdiv := congrArg (· / (1 - q)) hmul'
      have hl : (q * (E / (1 - q)) + E) * (1 - q) / (1 - q) = q * (E / (1 - q)) + E := by grind
      rwa [hl] at hdiv
    calc q * (ratPow q k * H0 + E / (1 - q)) + E
        = q * ratPow q k * H0 + (q * (E / (1 - q)) + E) := by grind
      _ = q * ratPow q k * H0 + E / (1 - q) := by rw [hqE]
  grind

/-- Concrete hitting-time theorem for geometric contraction with error floor:
for any `eps > E / (1 - q)`, `h C ≤ eps` whenever `q^C * H0 ≤ eps - E / (1 - q)`. -/
public theorem contractive_floor_hit_le (h : Nat → Rat) {q E H0 eps : Rat} {C : Nat}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E) (hH0 : h 0 ≤ H0)
    (hstep : ∀ k, h (k + 1) ≤ q * h k + E)
    (hC : ratPow q C * H0 ≤ eps - E / (1 - q)) :
    h C ≤ eps := by
  have h1 := contractive_floor_le h hq0 hq1 hE hstep C
  have h2 := Rat.mul_le_mul_of_nonneg_left hH0 (ratPow_nonneg hq0 C)
  grind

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
  grind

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
  have hm := Rat.mul_le_mul_of_nonneg_left
    (by grind : P (if P_hi (fast x) ≤ P_lo x then fast x else x) - Pstar ≤ P x - Pstar) hq0
  grind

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
