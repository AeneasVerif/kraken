/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0Completeness
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.CoerciveSublevel
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0RscAndCoercive`: Pure-BSS RSC Leaf Convergence, `K`-FP Floor, & Coercive Lifts
Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) mathematical theory for relaxed `ℓ₀` and
cardinality-capped `ℓ₀` leaf subproblems:
1. **Restricted Strong Convexity (`RestrictedStrongConvex P K μK`) at `ρ = 0` (Pure BSS)**:
   - Support-`K` strong convexity (`l0_rsc_leaf_strongly_convex`) & quadratic growth
     (`l0_rsc_leaf_quadratic_growth`) even when `∀ j, P.rho j = 0`.
   - Geometric `O(log(H0 / ε))` cyclic CD contraction on support `S` (`|S| ≤ K`) with explicit
     `p`-independent rational factor `q_rsc = c_rsc / (1 + c_rsc)` (`l0_rsc_ccd_cycle_contraction`,
     `l0_rsc_ccd_log_iters_hit`) and dual-gap closure (`l0_rsc_leaf_dual_gap_closes`,
     `l0_rsc_leaf_ccd_dual_gap_closes`).
2. **Tightened Support-`K` Floating-Point Floor (`l0LeafFpFloorK`)**:
   - Scales with `n * K` instead of ambient `n * p`, with exact interval-arithmetic leaf closure
     `l0_leaf_gap_closes_K` whenever `tol > l0LeafFpFloorK`.
3. **Coercive Unbounded-Box Leaf Lifts (`[-∞, +∞]`) over `Rat` and Any `[ArchimedeanField R]`**:
   - `rsc_lift_to_archimedean`, `l0_leaf_coercive_l2_in_box` / `l0_leaf_coercive_l2_in_box_R`,
     `l0_leaf_coercive_rsc_in_box` / `l0_leaf_coercive_rsc_in_box_R`, `l0_leaf_coercive_l1_in_box`,
     and direct unbounded optimality lifts `l0_leaf_coercive_{l2,rsc}_unbounded_opt_R`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model ArchimedeanField

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
private theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by
    have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1,
   fun h => by
    have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_div_self {d : Rat} (hd : d ≠ 0) : d / d = 1 := by
  rw [Rat.div_def, Rat.mul_comm, Rat.inv_mul_cancel d hd]
private theorem r_one_add_one : (1 : Rat) + 1 = 2 := by
  change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_add_two : (2 : Rat) + 2 = 4 := by
  change ((2 : Nat) : Rat) + ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul_two : (2 : Rat) * 2 = 4 := by
  change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
private theorem r_three_add_one : (3 : Rat) + 1 = 4 := by
  change ((3 : Nat) : Rat) + ((1 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 :=
  rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)
private theorem r_three_quarter_pos : (0 : Rat) < 3 / 4 :=
  rat_div_pos (by decide : (0 : Rat) < 3) (by decide : (0 : Rat) < 4)
private theorem r_quarter_mul_four : (1 / 4 : Rat) * 4 = 1 :=
  r_div_mul_cancel (by decide : (4 : Rat) ≠ 0) 1
private theorem r_three_quarter_add_quarter : (3 / 4 : Rat) + 1 / 4 = 1 := by
  rw [Rat.div_def (3 : Rat), Rat.div_def (1 : Rat), ← Rat.add_mul, r_three_add_one, ← Rat.div_def,
    r_div_self (by decide : (4 : Rat) ≠ 0)]
private theorem r_eq_of_mul_right {a b d : Rat} (hd : d ≠ 0) (h : a * d = b * d) : a = b := by
  rw [← Rat.mul_div_cancel (a := a) hd, h, Rat.mul_div_cancel hd]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_two_mul_half : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.mul_comm]; exact r_half_mul_two
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_div_half (a : Rat) {b : Rat} (hb : b ≠ 0) : a / (b / 2) = 2 * a / b := by
  have hb2 : b / 2 ≠ 0 := fun h => hb (by
    have h1 := congrArg (· * 2) h; rwa [r_div_two_mul_two, Rat.zero_mul] at h1)
  refine r_eq_of_mul_right hb2 ?_
  rw [r_div_mul_cancel hb2]
  refine r_eq_of_mul_right (by decide : (2 : Rat) ≠ 0) ?_
  rw [Rat.mul_assoc, r_div_two_mul_two, r_div_mul_cancel hb, Rat.mul_comm]
private theorem r_eq_sub_of_add_eq {a b c : Rat} (h : a + c = b) : a = b - c := by
  rw [← h, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_add_comm (a b c : Rat) : a - b + c = a + (c - b) := by
  simp only [Rat.sub_eq_add_neg]; ac_rfl
private theorem r_sub_add_sub (a b c : Rat) : a - b + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_sub_sub_left (y a b : Rat) : (y - b) - (y - a) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show y + -b + (-y + a) = (y + -y) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
private theorem r_convex_sub (t y a b : Rat) :
    y - ((1 - t) * a + t * b) = (1 - t) * (y - a) + t * (y - b) := by
  have hy : (1 - t) * y + t * y = y := by
    rw [← Rat.add_mul, r_sub_add_cancel, Rat.one_mul]
  have h : (1 - t) * y + t * y - ((1 - t) * a + t * b) = (1 - t) * (y - a) + t * (y - b) := by
    rw [r_mul_sub, r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rwa [hy] at h
private theorem r_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem r_sq_sub_comm (a b : Rat) : ratSq (a - b) = ratSq (b - a) := by
  rw [← r_neg_sub a b, r_sq_neg]
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  have h := r_sq_sub a (-b)
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_neg, r_sq_neg, Rat.sub_eq_add_neg, Rat.neg_neg] at h
  exact h
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  unfold ratSq
  rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a * a + a * b + (-(a * b) + -(b * b)) =
      a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sq_convex_comb (t a b : Rat) :
    ratSq ((1 - t) * a + t * b) =
      (1 - t) * ratSq a + t * ratSq b - t * (1 - t) * ratSq (b - a) := by
  let s := 1 - t
  have hs : s + t = 1 := r_sub_add_cancel 1 t
  change ratSq (s * a + t * b) = s * ratSq a + t * ratSq b - t * s * ratSq (b - a)
  refine r_eq_sub_of_add_eq ?_
  rw [r_sq_add, r_sq_sub, Rat.mul_add (t * s), r_mul_sub (t * s)]
  have h1 : ratSq (s * a) = s * s * ratSq a := by unfold ratSq; ac_rfl
  have h2 : ratSq (t * b) = t * t * ratSq b := by unfold ratSq; ac_rfl
  have hc : 2 * (s * a) * (t * b) = t * s * (2 * b * a) := by ac_rfl
  rw [h1, h2, hc, Rat.sub_eq_add_neg]
  have hre : s * s * ratSq a + t * s * (2 * b * a) + t * t * ratSq b +
      (t * s * ratSq b + -(t * s * (2 * b * a)) + t * s * ratSq a) =
      (s * s + t * s) * ratSq a + (t * t + t * s) * ratSq b +
      (t * s * (2 * b * a) + -(t * s * (2 * b * a))) := by
    rw [Rat.add_mul, Rat.add_mul]; ac_rfl
  rw [hre, Rat.add_neg_cancel, Rat.add_zero,
    show s * s + t * s = s by rw [← Rat.add_mul, hs, Rat.one_mul],
    show t * t + t * s = t by rw [← Rat.mul_add, Rat.add_comm t s, hs, Rat.mul_one]]
private theorem r_young_plus {d : Rat} (hd : 0 < d) (r x : Rat) :
    -(1 / (2 * d)) * ratSq r ≤ r * x + (d / 2) * ratSq x := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r + d * x)) h2d
  have halg :
      ratSq (r + d * x) / (2 * d) = (1 / (2 * d)) * ratSq r + r * x + (d / 2) * ratSq x := by
    rw [r_sq_add, Rat.div_def, Rat.add_mul, Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
      ← Rat.div_def]
    have h1 : ratSq r / (2 * d) = (1 / (2 * d)) * ratSq r := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x := by
      have hm : (d / 2) * ratSq x * (2 * d) = ratSq (d * x) := by
        unfold ratSq
        rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl
      rw [← hm, Rat.mul_div_cancel (r_ne_gt h2d)]
    rw [h1, h2, h3]
  rw [halg, Rat.add_assoc] at hdiv
  have h1 := r_ar (c := -((1 / (2 * d)) * ratSq r)) hdiv
  rw [Rat.zero_add, Rat.add_comm ((1 / (2 * d)) * ratSq r), Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero, ← Rat.neg_mul] at h1
  exact h1
private theorem r_one_sub_div_add {d : Rat} (hd : 1 + d ≠ 0) :
    1 - d / (1 + d) = 1 / (1 + d) := by
  have hm : (1 - d / (1 + d)) * (1 + d) = 1 := by
    rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel hd,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  exact (Rat.mul_div_cancel (a := 1 - d / (1 + d)) hd).symm.trans (congrArg (· / (1 + d)) hm)

/-! ## 1. Restricted Strong Convexity (`ρ = 0` Pure BSS) & Leaf Strong Convexity -/
@[expose] public section
def SupportedOn {p : Nat} (S : Fin p → Bool) (v : RVec p) : Prop :=
  ∀ j : Fin p, S j = false → v j = 0
def leafSupportMask {p : Nat} (a : Fin p → NodeState) : Fin p → Bool := fun j => a j == .fixed1
/-- **Restricted Strong Convexity (`RSC(K, μK)`):** `0 < μK` and for every support mask `S`
with `finCount S ≤ K` and every `v` supported on `S`, `μK * ‖v‖₂² ≤ ‖X v‖₂²`. -/
def RestrictedStrongConvex {m p : Nat} (P : L0BwenProb m p) (K : Nat) (μK : Rat) : Prop :=
  0 < μK ∧ ∀ (S : Fin p → Bool), finCount S ≤ K →
    ∀ v : RVec p, SupportedOn S v → μK * normSq v ≤ normSq (P.matVec v)
def rscCycleRatioC (K : Nat) (μK L_max : Rat) : Rat :=
  (4 * (K : Rat) * (K : Rat) * ratSq L_max) / ratSq μK
def rscCycleFactorQ (K : Nat) (μK L_max : Rat) : Rat :=
  let c := rscCycleRatioC K μK L_max; c / (1 + c)
/-- Computable `O(c_rsc * log₂(H0 / eps))` geometric sweep bound for `q_rsc = c / (1 + c)`. -/
def rscLogIterBound (K : Nat) (μK L_max H0 eps : Rat) : Nat :=
  let c := rscCycleRatioC K μK L_max
  if eps ≤ 0 || H0 ≤ eps then 0
  else (max 1 (ratCeilNat c)) * (Nat.log2 (ratCeilNat (H0 / eps)) + 1)
/-- Support-restricted leaf `BwenProblem` zeroing inactive columns so `frobSq = ∑_{j ∈ S} ‖X_j‖₂²`
while agreeing identically with `leafBwenProb P a` on every leaf-feasible `β` and dual `θ`. -/
def leafZeroedBwenProb {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState) :
    BwenProblem m p where
  X := fun i j => if a j = .fixed1 then P.X i j else 0
  y := P.y; lamPos := P.lamPos; lamNeg := P.lamNeg
  rho := fun j => if a j = .fixed1 then P.rho j else 1
  lo := fun j => if a j = .fixed0 then 0 else P.lo j
  hi := fun j => if a j = .fixed0 then 0 else P.hi j
  hlam := P.hlam
  hrho := fun j => by
    by_cases h : a j = .fixed1
    · simp only [h, ↓reduceIte]; exact P.hrho j
    · simp only [h, ↓reduceIte]; decide
  hbox := fun j => by by_cases h : a j = .fixed0 <;> simp [h, P.hbox j]
  hcurv := fun j => by
    by_cases h : a j = .fixed1
    · simp only [h, ↓reduceIte]; exact P.hcurv j
    · simp only [h, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by unfold ratSq; exact Rat.mul_zero 0),
        finSum_zero, Rat.zero_add]
      decide
end
public section
theorem supportedOn_zero {p : Nat} (S : Fin p → Bool) : SupportedOn S (fun _ => (0 : Rat)) :=
  fun _ _ => rfl
theorem supportedOn_vecSub {p : Nat} {S : Fin p → Bool} {u v : RVec p}
    (hu : SupportedOn S u) (hv : SupportedOn S v) : SupportedOn S (vecSub u v) := fun j hj => by
  unfold vecSub; rw [hu j hj, hv j hj, Rat.sub_self]
theorem supportedOn_convex_comb {p : Nat} {S : Fin p → Bool} {u v : RVec p}
    (hu : SupportedOn S u) (hv : SupportedOn S v) (t : Rat) :
    SupportedOn S (fun j => (1 - t) * u j + t * v j) := fun j hj => by
  dsimp only; rw [hu j hj, hv j hj, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
theorem leafBoxFeas_supportedOn {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) :
    SupportedOn (leafSupportMask a) β := fun j hfalse => by
  have h0 : a j = .fixed0 := by
    cases ha : a j with
    | fixed0 => rfl
    | fixed1 => unfold leafSupportMask at hfalse; rw [ha] at hfalse; cases hfalse
    | undec => exact absurd ha (hleaf j)
  have hj := hβ j; dsimp only [leafBwenProb] at hj; simp only [h0, ↓reduceIte] at hj
  exact Rat.le_antisymm hj.2 hj.1
private theorem leaf_conjCoord_fixed0 {n p : Nat} (B : BwenProblem n p)
    {j : Fin p} (hlo : B.lo j = 0) (hhi : B.hi j = 0) (v : Rat) : B.conjCoord j v = 0 := by
  obtain ⟨z, hz, hval⟩ := B.conjCoord_attained j v
  rw [hlo, hhi] at hz; rw [hval, show z = 0 from Rat.le_antisymm hz.2 hz.1]
  unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
  simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero, r_sub_zero]
private theorem leafZeroed_res_eq {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) :
    (leafZeroedBwenProb P a).res β = (leafBwenProb P a).res β := funext fun i => by
  unfold BwenProblem.res vecSub BwenProblem.matVec; congr 1; refine finSum_congr fun j => ?_
  cases ha : a j with
  | undec => exact absurd ha (hleaf j)
  | fixed1 => dsimp only [leafZeroedBwenProb, leafBwenProb]; simp [ha]
  | fixed0 =>
    have hj := hβ j; dsimp only [leafBwenProb] at hj; simp only [ha, ↓reduceIte] at hj
    dsimp only [leafZeroedBwenProb, leafBwenProb]
    simp [ha, show β j = 0 from Rat.le_antisymm hj.2 hj.1]
private theorem leafZeroed_obj_eq {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β) :
    (leafZeroedBwenProb P a).obj β = (leafBwenProb P a).obj β := by
  unfold BwenProblem.obj; rw [leafZeroed_res_eq P a hleaf hβ]; congr 1
  refine finSum_congr fun j => ?_
  cases ha : a j with
  | undec => exact absurd ha (hleaf j)
  | fixed1 => unfold BwenProblem.penCoord; dsimp only [leafZeroedBwenProb, leafBwenProb]; simp [ha]
  | fixed0 =>
    have hj := hβ j; dsimp only [leafBwenProb] at hj; simp only [ha, ↓reduceIte] at hj
    rw [show β j = 0 from Rat.le_antisymm hj.2 hj.1]
    unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; simp
private theorem leafZeroed_dualObj_eq {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (θ : RVec m) :
    (leafZeroedBwenProb P a).dualObj θ = (leafBwenProb P a).dualObj θ := by
  unfold BwenProblem.dualObj; congr 1; refine finSum_congr fun j => ?_
  cases ha : a j with
  | undec => exact absurd ha (hleaf j)
  | fixed0 =>
    rw [leaf_conjCoord_fixed0 (leafZeroedBwenProb P a) (by dsimp [leafZeroedBwenProb]; simp [ha])
          (by dsimp [leafZeroedBwenProb]; simp [ha]),
        leaf_conjCoord_fixed0 (leafBwenProb P a) (by dsimp [leafBwenProb]; simp [ha])
          (by dsimp [leafBwenProb]; simp [ha])]
  | fixed1 =>
    have hxt : (leafZeroedBwenProb P a).xtVec θ j = (leafBwenProb P a).xtVec θ j := by
      unfold BwenProblem.xtVec dot BwenProblem.col
      exact finSum_congr fun _ => by dsimp only [leafZeroedBwenProb, leafBwenProb]; simp [ha]
    rw [hxt]; unfold BwenProblem.conjCoord BwenProblem.penCoord
    dsimp only [leafZeroedBwenProb, leafBwenProb]; simp [ha]
private theorem leafZeroed_frobSq_eq {m p : Nat} (P : L0BwenProb m p) (a : Fin p → NodeState) :
    (leafZeroedBwenProb P a).frobSq =
      finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0) := by
  unfold BwenProblem.frobSq BwenProblem.colSq normSq BwenProblem.col
  refine finSum_congr fun j => ?_
  by_cases h : a j = .fixed1
  · simp only [h, ↓reduceIte]; exact finSum_congr fun _ => by dsimp [leafZeroedBwenProb]; simp [h]
  · simp only [h, ↓reduceIte]
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by
      dsimp [leafZeroedBwenProb]; simp [h, ratSq]), finSum_zero]
/-- Under `RestrictedStrongConvex P K μK`, every column `j` in any `|S| ≤ K` mask satisfies
`μK ≤ P.colSq j` and `μK ≤ P.curv j` (even when `P.rho j = 0`). -/
public theorem rsc_colSq_ge_mu {m p K : Nat} {P : L0BwenProb m p} {μK : Rat}
    (hrsc : RestrictedStrongConvex P K μK) {S : Fin p → Bool} (hS : finCount S ≤ K)
    {j : Fin p} (hj : S j = true) : μK ≤ P.colSq j ∧ μK ≤ P.curv j := by
  let e : RVec p := fun k => if k = j then 1 else 0
  have heS : SupportedOn S e := fun k hk => by
    dsimp only [e]; by_cases hkj : k = j
    · subst hkj; rw [hj] at hk; cases hk
    · simp [hkj]
  have heNorm : normSq e = 1 := by
    unfold normSq; rw [finSum_congr (g := fun k : Fin p => if k = j then (1 : Rat) else 0)
      (fun k => by dsimp only [e]; unfold ratSq; by_cases h : k = j <;> simp [h]), finSum_ite_eq]
  have heMv : P.matVec e = P.col j := funext fun i => by
    unfold BwenProblem.matVec BwenProblem.col
    rw [finSum_congr (g := fun k : Fin p => if k = j then P.X i j else 0)
      (fun k => by dsimp only [e]; by_cases h : k = j <;> simp [h]), finSum_ite_eq]
  have h1 := hrsc.2 S hS e heS; rw [heNorm, heMv, Rat.mul_one] at h1
  have hcol : μK ≤ P.colSq j := h1
  exact ⟨hcol, r_tr hcol (r_le_add_r (P.hrho j))⟩
/-- **Restricted `μK`-Strong Convexity of the Leaf Objective (`ρ = 0` Pure BSS, `<= std3`):** -/
public theorem l0_rsc_leaf_strongly_convex {m p K : Nat} (P : L0BwenProb m p)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    {μK : Rat} (hrsc : RestrictedStrongConvex P K μK) {S : Fin p → Bool} (hS : finCount S ≤ K)
    {β₁ β₂ : RVec p} (h₁ : SupportedOn S β₁) (h₂ : SupportedOn S β₂)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let βt : RVec p := fun j => (1 - t) * β₁ j + t * β₂ j
    SupportedOn S βt ∧ P.obj βt ≤ (1 - t) * P.obj β₁ + t * P.obj β₂ -
      (μK / 2) * t * (1 - t) * normSq (vecSub β₁ β₂) := by
  intro βt; refine ⟨supportedOn_convex_comb h₁ h₂ t, ?_⟩
  have hres_t : ∀ i : Fin m, P.res βt i = (1 - t) * P.res β₁ i + t * P.res β₂ i := fun i => by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    rw [show finSum (fun j => P.X i j * βt j) = (1 - t) * finSum (fun j => P.X i j * β₁ j) +
        t * finSum (fun j => P.X i j * β₂ j) by
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      exact finSum_congr fun _ => by dsimp only [βt]; rw [Rat.mul_add]; ac_rfl]
    exact r_convex_sub t _ _ _
  have hres_diff : ∀ i : Fin m, P.res β₂ i - P.res β₁ i = P.matVec (vecSub β₁ β₂) i := fun i => by
    have hd : finSum (fun j => P.X i j * β₁ j) - finSum (fun j => P.X i j * β₂ j) =
        finSum (fun j => P.X i j * (β₁ j - β₂ j)) := by
      rw [← finSum_sub]; exact finSum_congr fun _ => (r_mul_sub _ _ _).symm
    unfold BwenProblem.res vecSub BwenProblem.matVec; rw [r_sub_sub_sub_left, hd]
  have hfit_eq : normSq (P.res βt) = (1 - t) * normSq (P.res β₁) + t * normSq (P.res β₂) -
      t * (1 - t) * normSq (P.matVec (vecSub β₁ β₂)) := by
    unfold normSq; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add,
      ← finSum_sub]
    exact finSum_congr fun i => by rw [hres_t i, ← hres_diff i]; exact r_sq_convex_comb t _ _
  have hquad := Rat.mul_le_mul_of_nonneg_left
    (hrsc.2 S hS (vecSub β₁ β₂) (supportedOn_vecSub h₁ h₂))
    (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (Rat.mul_nonneg ht0 (r_sub_nn ht1)))
  have hpen : finSum (fun j => P.penCoord j (βt j)) ≤
      (1 - t) * finSum (fun j => P.penCoord j (β₁ j)) +
      t * finSum (fun j => P.penCoord j (β₂ j)) := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    exact finSum_le fun j => bwen_penCoord_convex P.toBwenProblem hlamNN j (β₁ j) (β₂ j) t ht0 ht1
  unfold BwenProblem.obj; rw [hfit_eq, r_mul_sub, Rat.mul_add]
  have hq2 : (μK / 2) * t * (1 - t) * normSq (vecSub β₁ β₂) ≤
      (1 / 2) * (t * (1 - t) * normSq (P.matVec (vecSub β₁ β₂))) := by
    rw [show (μK / 2) * t * (1 - t) * normSq (vecSub β₁ β₂) =
        (1 / 2) * (t * (1 - t)) * (μK * normSq (vecSub β₁ β₂)) by
        rw [Rat.div_def μK, Rat.div_def (1 : Rat), Rat.one_mul]; ac_rfl,
      show (1 / 2) * (t * (1 - t) * normSq (P.matVec (vecSub β₁ β₂))) =
        (1 / 2) * (t * (1 - t)) * normSq (P.matVec (vecSub β₁ β₂)) by ac_rfl]
    exact hquad
  have hstep := r_add_le
    (r_sub_le (Rat.le_refl (a := (1 / 2) * ((1 - t) * normSq (P.res β₁)) +
      (1 / 2) * (t * normSq (P.res β₂)))) hq2) hpen
  rw [show (1 / 2) * ((1 - t) * normSq (P.res β₁)) + (1 / 2) * (t * normSq (P.res β₂)) -
        (μK / 2) * t * (1 - t) * normSq (vecSub β₁ β₂) +
        ((1 - t) * finSum (fun j => P.penCoord j (β₁ j)) +
          t * finSum (fun j => P.penCoord j (β₂ j))) =
      (1 - t) * ((1 / 2) * normSq (P.res β₁) + finSum (fun j => P.penCoord j (β₁ j))) +
        t * ((1 / 2) * normSq (P.res β₂) + finSum (fun j => P.penCoord j (β₂ j))) -
        (μK / 2) * t * (1 - t) * normSq (vecSub β₁ β₂) by
      rw [Rat.mul_add, Rat.mul_add]; simp only [Rat.sub_eq_add_neg]; ac_rfl] at hstep
  exact hstep
/-- **RSC Leaf Quadratic Growth (`ρ = 0`, `<= std3`):** -/
public theorem l0_rsc_leaf_quadratic_growth {m p K : Nat} (P : L0BwenProb m p)
    {μK : Rat} (hrsc : RestrictedStrongConvex P K μK) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K) {β βstar : RVec p}
    (hβ : (leafBwenProb P a).BoxFeas β) (hstar : (leafBwenProb P a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ) :
    (μK / 2) * normSq (vecSub β βstar) ≤
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj βstar := by
  let B_a := leafBwenProb P a; have hstat := B_a.stationary_of_global_min hstar hmin
  have hexp := B_a.obj_sub_expansion β βstar
  have hpen_nn : 0 ≤ finSum (fun j => B_a.penCoord j (β j) - B_a.penCoord j (βstar j)) -
      finSum (fun j => B_a.corr βstar j * (β j - βstar j)) := by
    rw [← finSum_sub]; refine finSum_nonneg fun j => ?_
    have hp := B_a.penCoord_ge_of_coordTarget βstar j (hβ j); dsimp only at hp; rw [hstat j] at hp
    rw [show setCoord βstar j (βstar j) = βstar from
      funext fun k => by unfold setCoord; by_cases hkj : k = j <;> simp [hkj]] at hp
    have hρnn := Rat.mul_nonneg (rat_div_nonneg (B_a.hrho j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j - βstar j))
    exact r_sub_nn (r_tr (r_le_add_r hρnn) hp)
  have hsub_mv : vecSub (B_a.matVec β) (B_a.matVec βstar) = P.matVec (vecSub β βstar) :=
    funext fun _ => by
      unfold vecSub BwenProblem.matVec; rw [← finSum_sub]
      exact finSum_congr fun _ => by dsimp only [B_a, leafBwenProb]; exact (r_mul_sub _ _ _).symm
  have hgrow := hrsc.2 (leafSupportMask a) hcard (vecSub β βstar)
    (supportedOn_vecSub (leafBoxFeas_supportedOn P a hleaf hβ)
      (leafBoxFeas_supportedOn P a hleaf hstar))
  rw [hsub_mv, r_sub_add_comm] at hexp
  rw [show (μK / 2) * normSq (vecSub β βstar) = (1 / 2) * (μK * normSq (vecSub β βstar)) by
    rw [Rat.div_def μK, Rat.div_def (1 : Rat), Rat.one_mul]; ac_rfl]
  exact r_tr (r_ml hgrow r_half_nn) (by rw [hexp]; exact r_le_add_r hpen_nn)

/-! ## 2. Geometric `O(log(1/tol))` Cyclic CD Contraction & Dual-Gap Closure at `ρ = 0` -/
/-- Support-`K` operator norm bound: `‖X d‖₂² ≤ K * L_max * ‖d‖₂²`. -/
public theorem normSq_matVec_le_of_supportedOn {m p K : Nat} (P : L0BwenProb m p)
    {S : Fin p → Bool} (hS : finCount S ≤ K) {L_max : Rat} (hLnn : 0 ≤ L_max)
    (hL : ∀ j : Fin p, S j = true → P.colSq j ≤ L_max) {d : RVec p} (hd : SupportedOn S d) :
    normSq (P.matVec d) ≤ (K : Rat) * L_max * normSq d := by
  have hrow : ∀ i : Fin m, ratSq (P.matVec d i) ≤
      finSum (fun k : Fin p => if S k then ratSq (P.X i k) else 0) * normSq d := fun i => by
    let rowS : RVec p := fun k => if S k then P.X i k else 0
    have heq : P.matVec d i = dot rowS d := by
      unfold BwenProblem.matVec dot; refine finSum_congr fun k => ?_
      dsimp only [rowS]; cases hSk : S k with | true => simp | false => simp [hd k hSk]
    have hns : normSq rowS = finSum (fun k : Fin p => if S k then ratSq (P.X i k) else 0) := by
      unfold normSq; exact finSum_congr fun k => by dsimp only [rowS]; cases S k <;> simp [ratSq]
    rw [heq, ← hns]; exact cauchy_schwarz_sq rowS d
  have hswap : finSum (fun i : Fin m =>
      finSum (fun k : Fin p => if S k then ratSq (P.X i k) else 0) * normSq d) =
      finSum (fun k : Fin p => if S k then P.colSq k else 0) * normSq d := by
    rw [show finSum (fun i : Fin m =>
        finSum (fun k : Fin p => if S k then ratSq (P.X i k) else 0) * normSq d) =
        normSq d * finSum (fun i : Fin m =>
          finSum (fun k : Fin p => if S k then ratSq (P.X i k) else 0)) by
      rw [← finSum_mul_left]; exact finSum_congr fun _ => Rat.mul_comm _ _, finSum_swap]
    rw [finSum_congr (g := fun k : Fin p => if S k then P.colSq k else 0) fun k => by
      cases S k with
      | true => simp [BwenProblem.colSq, normSq, BwenProblem.col]
      | false => simp [finSum_zero]]
    exact Rat.mul_comm _ _
  have hsum : normSq (P.matVec d) ≤
      finSum (fun k : Fin p => if S k then P.colSq k else 0) * normSq d := by
    change finSum (fun i => ratSq (P.matVec d i)) ≤ _; rw [← hswap]; exact finSum_le hrow
  have hcolSum : finSum (fun k : Fin p => if S k then P.colSq k else 0) ≤ (K : Rat) * L_max := by
    have h1 := finSum_le (f := fun k : Fin p => if S k then P.colSq k else 0)
      (g := fun k : Fin p => if S k then L_max else 0) fun k => by
        cases hSk : S k with | true => simp [hL k hSk] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact r_tr h1 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hS) hLnn)
  exact r_tr hsum (Rat.mul_le_mul_of_nonneg_right hcolSum (normSq_nonneg d))
/-- Support-`K` correlation Lipschitz bound: `(corr u j - corr v j)² ≤ K * L_max² * ‖u - v‖₂²`. -/
public theorem rsc_corr_diff_sq_le {m p K : Nat} (P : L0BwenProb m p)
    {S : Fin p → Bool} (hS : finCount S ≤ K) {L_max : Rat} (hLnn : 0 ≤ L_max)
    (hL : ∀ j : Fin p, S j = true → P.colSq j ≤ L_max) {u v : RVec p}
    (hu : SupportedOn S u) (hv : SupportedOn S v) {j : Fin p} (hj : S j = true) :
    ratSq (P.corr u j - P.corr v j) ≤ (K : Rat) * ratSq L_max * normSq (vecSub u v) := by
  have hdiff : P.corr u j - P.corr v j = -dot (P.col j) (P.matVec (vecSub u v)) := by
    unfold BwenProblem.corr dot BwenProblem.col BwenProblem.res vecSub BwenProblem.matVec
    rw [← finSum_sub, finSum_congr (g := fun i => (-1 : Rat) *
        (P.X i j * finSum (fun k => P.X i k * (u k - v k)))) fun i => by
      have hs : finSum (fun k => P.X i k * u k) - finSum (fun k => P.X i k * v k) =
          finSum (fun k => P.X i k * (u k - v k)) := by
        rw [← finSum_sub]; exact finSum_congr fun _ => (r_mul_sub _ _ _).symm
      rw [← r_mul_sub, r_sub_sub_sub_left, ← r_neg_sub, hs, Rat.mul_neg, Rat.neg_mul, Rat.one_mul],
      finSum_mul_left, Rat.neg_mul, Rat.one_mul]
  rw [hdiff, r_sq_neg]
  have hcs := cauchy_schwarz_sq (P.col j) (P.matVec (vecSub u v))
  have hmv := normSq_matVec_le_of_supportedOn P hS hLnn hL (supportedOn_vecSub hu hv)
  have h1 := Rat.mul_le_mul_of_nonneg_right (hL j hj) (normSq_nonneg (P.matVec (vecSub u v)))
  have h2 := Rat.mul_le_mul_of_nonneg_left hmv hLnn
  unfold BwenProblem.colSq at h1; have h3 := Rat.le_trans hcs (Rat.le_trans h1 h2)
  unfold ratSq at h3 ⊢
  rwa [show L_max * ((K : Rat) * L_max * normSq (vecSub u v)) =
    (K : Rat) * (L_max * L_max) * normSq (vecSub u v) by ac_rfl] at h3
/-- **RSC Virtual-Target Suboptimality Bound (`ρ = 0`, `<= std3`):** -/
public theorem l0_rsc_virtual_target_gap_le {m p K : Nat} (P : L0BwenProb m p)
    {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (before : Fin p → RVec p) {βstar : RVec p} (hstar : (leafBwenProb P a).BoxFeas βstar) :
    let B_a := leafBwenProb P a; let S := leafSupportMask a
    let w : RVec p := fun j => B_a.coordTarget (before j) j
    let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
    B_a.obj w - B_a.obj βstar ≤
      (1 / (2 * μK)) * finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j)
        else 0) := by
  intro B_a S w hat; have hμPos : 0 < μK := hrsc.1
  have hwS : SupportedOn S w :=
    leafBoxFeas_supportedOn P a hleaf (fun j => B_a.coordTarget_boxFeas (before j) j)
  have hstarS : SupportedOn S βstar := leafBoxFeas_supportedOn P a hleaf hstar
  have hexp := B_a.obj_sub_expansion βstar w
  have hsub_mv : vecSub (B_a.matVec βstar) (B_a.matVec w) = P.matVec (vecSub βstar w) :=
    funext fun _ => by
      unfold vecSub BwenProblem.matVec; rw [← finSum_sub]
      exact finSum_congr fun _ => by dsimp only [B_a, leafBwenProb]; exact (r_mul_sub _ _ _).symm
  have hrsc_d := hrsc.2 S hcard (vecSub βstar w) (supportedOn_vecSub hstarS hwS)
  have hns_split : (μK / 2) * normSq (vecSub βstar w) =
      finSum (fun j => if S j then (μK / 2) * ratSq (βstar j - w j) else 0) := by
    unfold normSq vecSub; rw [← finSum_mul_left]
    exact finSum_congr fun j => by
      cases hSj : S j with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hstarS j hSj, hwS j hSj, Rat.sub_self]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]
  have hsum_ge : finSum (fun j => B_a.penCoord j (βstar j) - B_a.penCoord j (w j) -
      B_a.corr w j * (βstar j - w j) + (if S j then (μK / 2) * ratSq (βstar j - w j) else 0)) ≥
      -(1 / (2 * μK)) * finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j)
        else 0) := by
    rw [← finSum_mul_left]; refine finSum_le fun j => ?_
    cases hSj : S j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
      rw [hstarS j hSj, hwS j hSj, Rat.sub_self, Rat.sub_self, Rat.mul_zero, r_sub_zero,
        Rat.add_zero]
      exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]; have hpen := B_a.penCoord_ge_of_coordTarget (before j) j (hstar j)
      have hρnn := Rat.mul_nonneg (rat_div_nonneg (B_a.hrho j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (βstar j - w j))
      let r := B_a.corr (hat j) j - B_a.corr w j; let d := βstar j - w j
      have hyoung : -(1 / (2 * μK)) * ratSq r ≤ r * d + (μK / 2) * ratSq d :=
        r_young_plus hμPos r d
      have hpen1 : B_a.corr (hat j) j * d ≤ B_a.penCoord j (βstar j) - B_a.penCoord j (w j) :=
        r_tr (r_le_add_r hρnn) hpen
      have hpen2 : r * d ≤ B_a.penCoord j (βstar j) - B_a.penCoord j (w j) -
          B_a.corr w j * d := by
        dsimp only [r]; rw [r_sub_mul]; exact r_sub_le hpen1 Rat.le_refl
      exact r_tr hyoung (r_ar hpen2)
  have hcomb : finSum (fun j => B_a.penCoord j (βstar j) - B_a.penCoord j (w j)) -
      finSum (fun j => B_a.corr w j * (βstar j - w j)) + (μK / 2) * normSq (vecSub βstar w) =
      finSum (fun j => B_a.penCoord j (βstar j) - B_a.penCoord j (w j) -
        B_a.corr w j * (βstar j - w j) + (if S j then (μK / 2) * ratSq (βstar j - w j) else 0)) :=
    by rw [hns_split, ← finSum_sub, ← finSum_add]
  rw [hsub_mv, r_sub_add_comm] at hexp
  have hq : (μK / 2) * normSq (vecSub βstar w) ≤ (1 / 2) * normSq (P.matVec (vecSub βstar w)) := by
    rw [show (μK / 2) * normSq (vecSub βstar w) = (1 / 2) * (μK * normSq (vecSub βstar w)) by
      rw [Rat.div_def μK, Rat.div_def (1 : Rat), Rat.one_mul]; ac_rfl]
    exact r_ml hrsc_d r_half_nn
  rw [← hcomb, Rat.add_comm] at hsum_ge
  have hge :
      -(1 / (2 * μK)) * finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j)
        else 0) ≤ B_a.obj βstar - B_a.obj w := by
    rw [hexp]; exact r_tr hsum_ge (r_ar hq)
  have hneg := Rat.neg_le_neg hge
  rwa [r_neg_sub, Rat.neg_mul, Rat.neg_neg] at hneg
/-- **Geometric Cyclic CD Contraction at `ρ = 0` under RSC (`<= std3`):** -/
public theorem l0_rsc_ccd_cycle_contraction {m p K : Nat} (P : L0BwenProb m p)
    {μK L_max E_w E_path : Rat} (hrsc : RestrictedStrongConvex P K μK) (hLnn : 0 ≤ L_max)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (hL : ∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ L_max)
    {steps : List (ApproxStep p)} (hnodup : (steps.map ApproxStep.coord).Nodup)
    {β0 βstar : RVec p} (hstar : (leafBwenProb P a).BoxFeas βstar) (before : Fin p → RVec p)
    (hbeforeS : ∀ j : Fin p, leafSupportMask a j = true →
      SupportedOn (leafSupportMask a) (before j))
    (hbefore : ∀ j : Fin p, leafSupportMask a j = true →
      ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧ before j = approxCycle pre β0)
    (hEw : (leafBwenProb P a).obj (approxCycle steps β0) -
      (leafBwenProb P a).obj (fun j => (leafBwenProb P a).coordTarget (before j) j) ≤ E_w)
    (hPath : actualStepSq steps β0 ≤
      (4 / μK) * ((leafBwenProb P a).obj β0 - (leafBwenProb P a).obj (approxCycle steps β0)) +
        E_path) :
    let B_a := leafBwenProb P a; let final := approxCycle steps β0
    let w : RVec p := fun j => B_a.coordTarget (before j) j
    let Δ2 := normSq (vecSub final w); let c := rscCycleRatioC K μK L_max
    let q := rscCycleFactorQ K μK L_max
    let E_cyc := (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) / (1 + c)
    B_a.obj final - B_a.obj βstar ≤ q * (B_a.obj β0 - B_a.obj βstar) + E_cyc := by
  intro B_a final w Δ2 c q E_cyc
  let S := leafSupportMask a; let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
  have hμPos : 0 < μK := hrsc.1; have hneμ : μK ≠ 0 := r_ne_gt hμPos
  have hwS : SupportedOn S w :=
    leafBoxFeas_supportedOn P a hleaf (fun j => B_a.coordTarget_boxFeas (before j) j)
  have hvg := l0_rsc_virtual_target_gap_le P hrsc a hleaf hcard before hstar
  have hcorr_bd : ∀ j : Fin p, S j = true →
      ratSq (B_a.corr (hat j) j - B_a.corr w j) ≤
        (K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0) := fun j hj => by
    rcases hbefore j hj with ⟨pre, suf, st, hsplit, hstj, hbj⟩
    have hhatS : SupportedOn S (hat j) := fun k hk => by
      dsimp only [hat]; unfold setCoord; by_cases hkj : k = j
      · subst hkj; rw [hj] at hk; cases hk
      · simp [hkj, hbeforeS j hj k hk]
    have htri : normSq (vecSub (hat j) w) ≤ 2 * normSq (vecSub final (hat j)) + 2 * Δ2 := by
      dsimp only [Δ2]; unfold normSq vecSub
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]; refine finSum_le fun k => ?_
      have hsq := rat_sq_add_le_two_mul (hat j k - final k) (final k - w k)
      rw [r_sub_add_sub, r_sq_sub_comm (hat j k) (final k)] at hsq
      exact hsq
    have hfh : normSq (vecSub final (hat j)) ≤ ratSq (final j - w j) + actualStepSq steps β0 := by
      have hraw := BwenProblem.normSq_final_sub_hat_le hnodup β0 hsplit (w j)
      dsimp only at hraw; rw [hstj] at hraw
      rwa [show hat j = setCoord (approxCycle pre β0) j (w j) by dsimp only [hat]; rw [hbj]]
    have hsingle : ratSq (final j - w j) ≤ Δ2 :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg (final k - w k)) j
    have hdist : normSq (vecSub (hat j) w) ≤ 4 * Δ2 + 2 * actualStepSq steps β0 := by
      have h1 := r_tr htri (r_ar (r_ml (r_tr hfh (r_ar hsingle)) (by decide : (0 : Rat) ≤ 2)))
      rwa [Rat.mul_add, show 2 * Δ2 + 2 * actualStepSq steps β0 + 2 * Δ2 =
          (2 + 2) * Δ2 + 2 * actualStepSq steps β0 by rw [Rat.add_mul]; ac_rfl,
        r_two_add_two] at h1
    exact Rat.le_trans (rsc_corr_diff_sq_le P hcard hLnn hL hhatS hwS hj)
      (Rat.mul_le_mul_of_nonneg_left hdist
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg L_max)))
  have hsum_bd : finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      (K : Rat) * ((K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0)) := by
    have h1 := finSum_le
      (f := fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0)
      (g := fun j => if S j then
        (K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0) else 0)
      fun j => by cases hSj : S j with | true => simp [hcorr_bd j hSj] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount S ≤ K))
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (ratSq_nonneg L_max))
        (r_an (r_mn (by decide) (normSq_nonneg (vecSub final w)))
          (r_mn (by decide) (actualStepSq_nonneg steps β0)))))
  have hvg2 : B_a.obj w - B_a.obj βstar ≤
      ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (actualStepSq steps β0 + 2 * Δ2) := by
    have h2μPos : 0 < 2 * μK := rat_mul_pos (by decide) hμPos
    have hm := Rat.mul_le_mul_of_nonneg_left hsum_bd
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) h2μPos)
    have hrew : (1 / (2 * μK)) *
        ((K : Rat) * ((K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0))) =
        ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (actualStepSq steps β0 + 2 * Δ2) := by
      refine r_eq_of_mul_right (r_ne_gt h2μPos) ?_
      rw [show (1 / (2 * μK)) *
            ((K : Rat) * ((K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0))) *
            (2 * μK) =
          ((1 / (2 * μK)) * (2 * μK)) *
            ((K : Rat) * (K : Rat) * ratSq L_max * (4 * Δ2 + 2 * actualStepSq steps β0)) by
            ac_rfl,
        r_div_mul_cancel (r_ne_gt h2μPos), Rat.one_mul,
        show ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (actualStepSq steps β0 + 2 * Δ2) *
            (2 * μK) =
          (((K : Rat) * (K : Rat) * ratSq L_max / μK) * μK) *
            (2 * (actualStepSq steps β0 + 2 * Δ2)) by ac_rfl,
        r_div_mul_cancel hneμ]
      congr 1; rw [Rat.mul_add, ← Rat.mul_assoc, r_two_mul_two, Rat.add_comm]
    rw [hrew] at hm; exact r_tr hvg hm
  have hpath_mul := Rat.mul_le_mul_of_nonneg_left
    (show actualStepSq steps β0 + 2 * Δ2 ≤ (4 / μK) * (B_a.obj β0 - B_a.obj final) +
      (E_path + 4 * Δ2) by
      have h24 : 2 * Δ2 ≤ 4 * Δ2 := r_mr (by decide) (normSq_nonneg (vecSub final w))
      have h1 := r_add_le hPath h24; rwa [Rat.add_assoc] at h1)
    (rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K))
      (Rat.natCast_nonneg (a := K))) (ratSq_nonneg L_max)) hμPos)
  have hce : ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (4 / μK) = c := by
    dsimp only [c, rscCycleRatioC]; unfold ratSq
    refine r_eq_of_mul_right (r_ne_gt (rat_mul_pos hμPos hμPos)) ?_
    rw [show ((K : Rat) * (K : Rat) * (L_max * L_max) / μK) * (4 / μK) * (μK * μK) =
        (((K : Rat) * (K : Rat) * (L_max * L_max) / μK) * μK) * ((4 / μK) * μK) by ac_rfl,
      r_div_mul_cancel hneμ, r_div_mul_cancel hneμ,
      r_div_mul_cancel (r_ne_gt (rat_mul_pos hμPos hμPos))]; ac_rfl
  rw [show ((K : Rat) * (K : Rat) * ratSq L_max / μK) *
      ((4 / μK) * (B_a.obj β0 - B_a.obj final) + (E_path + 4 * Δ2)) =
      c * ((B_a.obj β0 - B_a.obj βstar) - (B_a.obj final - B_a.obj βstar)) +
      ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2) by
      rw [Rat.mul_add, ← Rat.mul_assoc, hce,
        show B_a.obj β0 - B_a.obj final =
          (B_a.obj β0 - B_a.obj βstar) - (B_a.obj final - B_a.obj βstar) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show B_a.obj β0 + -B_a.obj βstar + (-B_a.obj final + B_a.obj βstar) =
            (B_a.obj β0 + -B_a.obj final) + (-B_a.obj βstar + B_a.obj βstar) by ac_rfl,
            Rat.neg_add_cancel, Rat.add_zero]]]
    at hpath_mul
  have hc_nn : 0 ≤ c := by
    dsimp only [c, rscCycleRatioC]
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (r_mn (by decide) (Rat.natCast_nonneg (a := K))) (Rat.natCast_nonneg (a := K)))
      (ratSq_nonneg L_max)) (rat_mul_pos hμPos hμPos)
  have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hc_nn)
  have hcomb : (1 + c) * (B_a.obj final - B_a.obj βstar) ≤
      c * (B_a.obj β0 - B_a.obj βstar) +
      (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) := by
    have h1 := r_add_le hEw (r_tr hvg2 hpath_mul)
    rw [r_sub_add_sub, r_mul_sub] at h1
    have h2 := r_ar (c := c * (B_a.obj final - B_a.obj βstar)) h1
    rw [show B_a.obj final - B_a.obj βstar + c * (B_a.obj final - B_a.obj βstar) =
        (1 + c) * (B_a.obj final - B_a.obj βstar) by rw [Rat.add_mul, Rat.one_mul],
      show E_w + (c * (B_a.obj β0 - B_a.obj βstar) - c * (B_a.obj final - B_a.obj βstar) +
          ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) +
          c * (B_a.obj final - B_a.obj βstar) =
        c * (B_a.obj β0 - B_a.obj βstar) +
          (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) by
        simp only [Rat.sub_eq_add_neg]
        rw [show E_w + (c * (B_a.obj β0 + -B_a.obj βstar) + -(c * (B_a.obj final + -B_a.obj βstar))
              + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) +
              c * (B_a.obj final + -B_a.obj βstar) =
            c * (B_a.obj β0 + -B_a.obj βstar) +
              (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2)) +
              (-(c * (B_a.obj final + -B_a.obj βstar)) + c * (B_a.obj final + -B_a.obj βstar)) by
              ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero]] at h2
    exact h2
  have hdiv := rat_div_le_div_of_nonneg_right hcomb h1cPos
  have hne1 : 1 + c ≠ 0 := r_ne_gt h1cPos
  rw [show (1 + c) * (B_a.obj final - B_a.obj βstar) / (1 + c) =
      B_a.obj final - B_a.obj βstar by rw [Rat.mul_comm, Rat.mul_div_cancel hne1],
    show (c * (B_a.obj β0 - B_a.obj βstar) +
      (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / μK) * (E_path + 4 * Δ2))) / (1 + c) =
      q * (B_a.obj β0 - B_a.obj βstar) + E_cyc by
      dsimp only [q, E_cyc, rscCycleFactorQ]; change _ = c / (1 + c) * _ + _
      rw [Rat.div_def, Rat.add_mul, Rat.div_def c, Rat.div_def (E_w + _)]; ac_rfl] at hdiv
  exact hdiv
public theorem rscCycleFactorQ_bounds {K : Nat} {μK L_max : Rat} (hμ : 0 < μK) :
    0 ≤ rscCycleFactorQ K μK L_max ∧ rscCycleFactorQ K μK L_max < 1 := by
  let c := rscCycleRatioC K μK L_max
  have hcNN : 0 ≤ c := by
    dsimp only [c, rscCycleRatioC]
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (r_mn (by decide) (Rat.natCast_nonneg (a := K))) (Rat.natCast_nonneg (a := K)))
      (ratSq_nonneg L_max)) (rat_mul_pos hμ hμ)
  have h1c : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  refine ⟨rat_div_nonneg hcNN h1c, ?_⟩
  change c / (1 + c) < 1
  have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c from r_le_add_l (by decide)) h1c
  have hne : c / (1 + c) ≠ 1 := fun h => by
    have h1 := congrArg (· * (1 + c)) h
    rw [r_div_mul_cancel (r_ne_gt h1c), Rat.one_mul] at h1
    have h2 := congrArg (· - c) h1
    rw [Rat.sub_self, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact (by decide : (0 : Rat) ≠ 1) h2
  rw [r_div_self (r_ne_gt h1c)] at hdiv
  exact r_lt_of_not_le fun hge => hne (Rat.le_antisymm hdiv hge)
private theorem ratPow_mul_exp (q : Rat) (m b : Nat) :
    ratPow q (m * b) = ratPow (ratPow q m) b := by
  have hadd : ∀ a c : Nat, ratPow q (a + c) = ratPow q a * ratPow q c := fun a c => by
    induction a with
    | zero => simp [ratPow]
    | succ a ih => rw [Nat.succ_add, ratPow_succ, ratPow_succ, ih]; exact (Rat.mul_assoc _ _ _).symm
  induction b with
  | zero => simp [ratPow]
  | succ b ih => rw [Nat.mul_succ, Nat.add_comm, hadd, ratPow_succ, ih]
private theorem ratPow_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    ratPow a k ≤ ratPow b k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ, ratPow_succ]; have h1 := Rat.mul_le_mul_of_nonneg_left ih ha
    have h2 := Rat.mul_le_mul_of_nonneg_right hab (ratPow_nonneg (Rat.le_trans ha hab) k)
    exact r_tr h1 h2
private theorem ratPow_anti_exp {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : Nat} (h : a ≤ b) :
    ratPow q b ≤ ratPow q a := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [ratPow_succ]; have h1 := Rat.mul_le_mul_of_nonneg_right hq1 (ratPow_nonneg hq0 m)
    rw [Rat.one_mul] at h1; exact r_tr h1 ih
private theorem ratPow_half_eq (b : Nat) :
    ratPow ((1 : Rat) / 2) b = 1 / ((2 ^ b : Nat) : Rat) := by
  induction b with
  | zero =>
    unfold ratPow; rw [Nat.pow_zero, show ((1 : Nat) : Rat) = 1 from rfl, r_div_self (by decide)]
  | succ b ih =>
    rw [ratPow_succ, ih, Nat.pow_succ, Rat.natCast_mul]
    have hpos : (0 : Rat) < ((2 ^ b : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos b)
    have hne : ((2 ^ b : Nat) : Rat) ≠ 0 := r_ne_gt hpos
    rw [show ((2 : Nat) : Rat) = 2 from rfl]
    refine r_eq_of_mul_right (r_ne_gt (rat_mul_pos hpos (by decide : (0 : Rat) < 2))) ?_
    rw [show (1 / 2) * (1 / ((2 ^ b : Nat) : Rat)) * (((2 ^ b : Nat) : Rat) * 2) =
        ((1 / 2) * 2) * ((1 / ((2 ^ b : Nat) : Rat)) * ((2 ^ b : Nat) : Rat)) by ac_rfl,
      r_half_mul_two, r_div_mul_cancel hne, Rat.one_mul,
      r_div_mul_cancel (r_ne_gt (rat_mul_pos hpos (by decide : (0 : Rat) < 2)))]
/-- **Logarithmic `O(c_rsc * log₂(H0 / eps))` Geometric Hitting-Time Theorem (`<= std3`):** -/
public theorem l0_rsc_ccd_log_iters_hit {K T : Nat} {μK L_max H0 eps : Rat}
    (hμ : 0 < μK) (hH0 : 0 ≤ H0) (heps : 0 < eps)
    (hT : rscLogIterBound K μK L_max H0 eps ≤ T) :
    ratPow (rscCycleFactorQ K μK L_max) T * H0 ≤ eps := by
  let c := rscCycleRatioC K μK L_max; let q := rscCycleFactorQ K μK L_max
  have ⟨hq0, hq1⟩ := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμ
  by_cases hSmall : H0 ≤ eps
  · have hm := Rat.mul_le_mul_of_nonneg_right (ratPow_le_one hq0 (Rat.le_of_lt hq1) T) hH0
    rw [Rat.one_mul] at hm; exact r_tr hm hSmall
  · have hT' : (max 1 (ratCeilNat c)) * (Nat.log2 (ratCeilNat (H0 / eps)) + 1) ≤ T := by
      unfold rscLogIterBound at hT
      simp only [show ¬(eps ≤ 0) from r_not_le heps, hSmall, decide_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hT; exact hT
    let m := max 1 (ratCeilNat c); let b := Nat.log2 (ratCeilNat (H0 / eps)) + 1
    have hqm : ratPow q m ≤ 1 / 2 := by
      by_cases hc0 : c = 0
      · have hq0_eq : q = 0 := by
          change c / (1 + c) = 0; rw [hc0, Rat.add_zero, Rat.div_def, Rat.zero_mul]
        have hm1 : 1 ≤ m := Nat.le_max_left 1 _
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
        rw [hm', ratPow_succ, hq0_eq, Rat.zero_mul]; exact r_half_nn
      · have hcNN : 0 ≤ c := by
          dsimp only [c, rscCycleRatioC]
          exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
            (r_mn (by decide) (Rat.natCast_nonneg (a := K))) (Rat.natCast_nonneg (a := K)))
            (ratSq_nonneg L_max)) (rat_mul_pos hμ hμ)
        have hcPos : 0 < c := r_lt_of_not_le fun hle => hc0 (Rat.le_antisymm hle hcNN)
        have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
        have hBern := ratPow_le_inv_bernoulli (rat_div_pos hcPos h1cPos) hq1 m
        have hne1 : 1 + c ≠ 0 := r_ne_gt h1cPos
        have hnec : c ≠ 0 := hc0
        have hqPos : 0 < c / (1 + c) := rat_div_pos hcPos h1cPos
        have hrat_eq : (1 - c / (1 + c)) / (c / (1 + c)) = 1 / c := by
          rw [r_one_sub_div_add hne1]
          refine r_eq_of_mul_right (r_ne_gt hqPos) ?_
          rw [r_div_mul_cancel (r_ne_gt hqPos)]
          refine r_eq_of_mul_right hnec ?_
          rw [show (1 / c) * (c / (1 + c)) * c = ((1 / c) * c) * (c / (1 + c)) by ac_rfl,
            r_div_mul_cancel hnec, Rat.one_mul, Rat.div_def (1 : Rat), Rat.one_mul, Rat.div_def c,
            Rat.mul_comm]
        rw [hrat_eq] at hBern
        have h1 := rat_div_le_div_of_nonneg_right (Rat.le_trans (rat_le_ratCeilNat c)
          (Rat.natCast_le_natCast.mpr (Nat.le_max_right 1 (ratCeilNat c)))) hcPos
        rw [r_div_self hnec,
          show (m : Rat) / c = (m : Rat) * (1 / c) by rw [Rat.div_def, Rat.div_def, Rat.one_mul]]
          at h1
        have h2 : (2 : Rat) ≤ 1 + (m : Rat) * (1 / c) := by
          rw [← r_one_add_one]; exact r_al h1
        exact Rat.le_trans hBern (rat_one_div_le_one_div (by decide : (0 : Rat) < 2) h2)
    have hqmb : ratPow q (m * b) ≤ 1 / ((2 ^ b : Nat) : Rat) := by
      rw [ratPow_mul_exp, ← ratPow_half_eq b]; exact ratPow_mono_base (ratPow_nonneg hq0 m) hqm b
    have hceil_lt : H0 / eps ≤ ((2 ^ b : Nat) : Rat) := by
      have h1 := rat_le_ratCeilNat (H0 / eps)
      have h2 := Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := ratCeilNat (H0 / eps)))
      exact r_tr h1 (Rat.le_of_lt h2)
    have h2b_pos : (0 : Rat) < ((2 ^ b : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos b)
    have hdiv_b : (1 / ((2 ^ b : Nat) : Rat)) * H0 ≤ eps := by
      have h1 := rat_div_le_div_of_nonneg_right ((rat_div_le_iff heps).mp hceil_lt) h2b_pos
      have hne : ((2 ^ b : Nat) : Rat) ≠ 0 := r_ne_gt h2b_pos
      rw [show ((2 ^ b : Nat) : Rat) * eps / ((2 ^ b : Nat) : Rat) = eps by
        rw [Rat.mul_comm, Rat.mul_div_cancel hne]] at h1
      rwa [show (1 / ((2 ^ b : Nat) : Rat)) * H0 = H0 / ((2 ^ b : Nat) : Rat) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (ratPow_anti_exp hq0 (Rat.le_of_lt hq1) hT') hqmb) hH0) hdiv_b
/-- **Support-`K` Primal-to-Dual-Gap Bound at `ρ = 0` (`<= std3`):** -/
public theorem l0_rsc_leaf_dualGap_le_of_primal_err {m p : Nat} (P : L0BwenProb m p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    {βstar β : RVec p}
    (hstar : (leafBwenProb P a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ)
    (hβ : (leafBwenProb P a).BoxFeas β) (θ : RVec m) {η : Rat} (hη : 0 < η) :
    let B_a := leafBwenProb P a
    let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
    P.primalL0Obj β - P.nodeDualObj a θ ≤
      (3 + 2 * B_a.boxDiamSq * F_S / η) * (B_a.obj β - B_a.obj βstar) +
      η / 2 + (1 + B_a.boxDiamSq * F_S / η) * normSq (vecSub θ (B_a.res β)) := by
  intro B_a F_S; let Z := leafZeroedBwenProb P a
  have hminZ : ∀ γ, Z.BoxFeas γ → Z.obj βstar ≤ Z.obj γ := fun γ hγ => by
    rw [leafZeroed_obj_eq P a hleaf hstar, leafZeroed_obj_eq P a hleaf hγ]; exact hmin γ hγ
  have hbox := Z.dualGap_le_of_primal_err_box hstar hminZ hβ θ hη
  unfold BwenProblem.dualGap at hbox
  rw [leafZeroed_obj_eq P a hleaf hβ, leafZeroed_obj_eq P a hleaf hstar,
    leafZeroed_dualObj_eq P a hleaf θ, leafZeroed_res_eq P a hleaf hβ,
    leafZeroed_frobSq_eq P a] at hbox
  have hLeafGap := (l0_leaf_complete_of_bwen_subproblem P a hleaf β θ
    (B_a.obj β - B_a.dualObj θ) hβ Rat.le_refl).2.2
  rw [show Z.boxDiamSq = B_a.boxDiamSq from rfl] at hbox
  exact r_tr hLeafGap hbox
public theorem normSq_rescaled_sub {m : Nat} (α : Rat) (r : RVec m) :
    normSq (vecSub (fun i => α * r i) r) = ratSq (1 - α) * normSq r := by
  unfold normSq vecSub; rw [← finSum_mul_left]; refine finSum_congr fun i => ?_
  rw [show α * r i - r i = -(1 - α) * r i by
      rw [Rat.neg_mul, r_sub_mul, Rat.one_mul, r_neg_sub],
    show ratSq (-(1 - α) * r i) = ratSq (-(1 - α)) * ratSq (r i) by unfold ratSq; ac_rfl,
    r_sq_neg]
/-- **Dual-Gap Closure at `ρ = 0` under RSC (`l0_rsc_leaf_dual_gap_closes`, `<= std3`):** -/
public theorem l0_rsc_leaf_dual_gap_closes {m p : Nat} (P : L0BwenProb m p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) {βstar β : RVec p}
    (hstar : (leafBwenProb P a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ)
    (hβ : (leafBwenProb P a).BoxFeas β) (θ : RVec m) {eps δr2 tol : Rat} (htol : 0 < tol)
    (hEps : (leafBwenProb P a).obj β - (leafBwenProb P a).obj βstar ≤ eps)
    (hTheta : normSq (vecSub θ ((leafBwenProb P a).res β)) ≤ δr2)
    (hBud : let D_S := (leafBwenProb P a).boxDiamSq
      let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
      (3 + 4 * D_S * F_S / tol) * eps + (1 + 2 * D_S * F_S / tol) * δr2 ≤ (3 / 4) * tol) :
    P.primalL0Obj β - P.nodeDualObj a θ ≤ tol := by
  let B_a := leafBwenProb P a
  let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
  have hgap := l0_rsc_leaf_dualGap_le_of_primal_err P a hleaf hstar hmin hβ θ
    (rat_div_pos htol (by decide : (0 : Rat) < 2))
  have hDF_nn : 0 ≤ B_a.boxDiamSq * F_S := Rat.mul_nonneg B_a.boxDiamSq_nonneg
    (finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg])
  have hne : tol ≠ 0 := r_ne_gt htol
  have h1 : 2 * B_a.boxDiamSq * F_S / (tol / 2) = 4 * B_a.boxDiamSq * F_S / tol := by
    rw [r_div_half _ hne,
      show 2 * (2 * B_a.boxDiamSq * F_S) = (2 * 2) * B_a.boxDiamSq * F_S by ac_rfl, r_two_mul_two]
  have h2 : B_a.boxDiamSq * F_S / (tol / 2) = 2 * B_a.boxDiamSq * F_S / tol := by
    rw [r_div_half _ hne, Rat.mul_assoc]
  have hm1 := Rat.mul_le_mul_of_nonneg_left hEps (by
    have hd := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) hDF_nn) htol
    rw [← Rat.mul_assoc] at hd; exact r_an (by decide : (0 : Rat) ≤ 3) hd)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hTheta (by
    have hd := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hDF_nn) htol
    rw [← Rat.mul_assoc] at hd; exact r_an (by decide : (0 : Rat) ≤ 1) hd)
  dsimp only [B_a, F_S] at hgap h1 h2 hm1 hm2; rw [h1, h2] at hgap; dsimp only at hBud
  have hq : tol / 2 / 2 = (1 / 4) * tol := by
    refine r_eq_of_mul_right (by decide : (4 : Rat) ≠ 0) ?_
    rw [show tol / 2 / 2 * 4 = (tol / 2 / 2 * 2) * 2 by rw [Rat.mul_assoc, r_two_mul_two],
      r_div_two_mul_two, r_div_two_mul_two,
      show (1 / 4 : Rat) * tol * 4 = ((1 / 4) * 4) * tol by ac_rfl,
      r_quarter_mul_four, Rat.one_mul]
  have hsum := r_add_le (r_add_le hm1 hm2) (Rat.le_refl (a := tol / 2 / 2))
  have h34 : (3 / 4) * tol + tol / 2 / 2 = tol := by
    rw [hq, ← Rat.add_mul, r_three_quarter_add_quarter, Rat.one_mul]
  rw [show (3 + 4 * (leafBwenProb P a).boxDiamSq *
        finSum (fun j => if a j = .fixed1 then P.colSq j else 0) / tol) *
        ((leafBwenProb P a).obj β - (leafBwenProb P a).obj βstar) +
        tol / 2 / 2 +
        (1 + 2 * (leafBwenProb P a).boxDiamSq *
          finSum (fun j => if a j = .fixed1 then P.colSq j else 0) / tol) *
        normSq (vecSub θ ((leafBwenProb P a).res β)) =
      (3 + 4 * (leafBwenProb P a).boxDiamSq *
        finSum (fun j => if a j = .fixed1 then P.colSq j else 0) / tol) *
        ((leafBwenProb P a).obj β - (leafBwenProb P a).obj βstar) +
        (1 + 2 * (leafBwenProb P a).boxDiamSq *
          finSum (fun j => if a j = .fixed1 then P.colSq j else 0) / tol) *
        normSq (vecSub θ ((leafBwenProb P a).res β)) + tol / 2 / 2 by ac_rfl] at hgap
  have hfin := r_ar (c := tol / 2 / 2) hBud
  rw [h34] at hfin
  exact r_tr hgap (r_tr hsum hfin)
/-- **End-to-End `O(log(H0 / tol))` Pure-BSS Leaf Closure under RSC (`<= std3`):** -/
public theorem l0_rsc_leaf_ccd_dual_gap_closes {m p K T : Nat} (P : L0BwenProb m p)
    {μK L_max H0 tol : Rat} (hμ : 0 < μK) (hH0 : 0 ≤ H0) (htol : 0 < tol)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    {βstar : RVec p} (orbit : Nat → RVec p) (hstar : (leafBwenProb P a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ)
    (hOrbFeas : (leafBwenProb P a).BoxFeas (orbit T))
    (hConv : (leafBwenProb P a).obj (orbit T) - (leafBwenProb P a).obj βstar ≤
      ratPow (rscCycleFactorQ K μK L_max) T * H0)
    (hT : let D_S := (leafBwenProb P a).boxDiamSq
      let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
      rscLogIterBound K μK L_max H0 (((3 / 4) * tol) / (3 + 4 * D_S * F_S / tol)) ≤ T) :
    P.primalL0Obj (orbit T) - P.nodeDualObj a ((leafBwenProb P a).res (orbit T)) ≤ tol := by
  let B_a := leafBwenProb P a
  let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
  have hdenPos : 0 < 3 + 4 * B_a.boxDiamSq * F_S / tol := by
    have hFS : 0 ≤ F_S := finSum_nonneg fun j => by
      by_cases h1 : a j = .fixed1 <;> simp [h1, BwenProblem.colSq, normSq_nonneg]
    have hd := rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.mul_nonneg B_a.boxDiamSq_nonneg hFS)) htol
    rw [← Rat.mul_assoc] at hd
    exact r_lt_le (by decide : (0 : Rat) < 3) (r_le_add_r hd)
  let epsTarget := ((3 / 4) * tol) / (3 + 4 * B_a.boxDiamSq * F_S / tol)
  have hhit := l0_rsc_ccd_log_iters_hit hμ hH0
    (rat_div_pos (rat_mul_pos r_three_quarter_pos htol) hdenPos) hT
  have hres0 : normSq (vecSub (B_a.res (orbit T)) (B_a.res (orbit T))) ≤ 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
    exact Rat.le_refl
  refine l0_rsc_leaf_dual_gap_closes P a hleaf hstar hmin hOrbFeas (B_a.res (orbit T)) htol
    (Rat.le_trans hConv hhit) hres0 ?_
  have hne : 3 + 4 * B_a.boxDiamSq * F_S / tol ≠ 0 := r_ne_gt hdenPos
  have hmul : (3 + 4 * B_a.boxDiamSq * F_S / tol) * epsTarget = (3 / 4) * tol := by
    dsimp only [epsTarget]; exact r_mul_div_cancel hne _
  dsimp only [B_a, F_S] at hmul ⊢; rw [Rat.mul_zero, Rat.add_zero, hmul]; exact Rat.le_refl

end

/-! ## 3. Tightened Support-`K` Floating-Point Floor (`l0LeafFpFloorK`) & Interval Closure -/
@[expose] public section
def l0LeafMrK (K : Nat) (M_y M_X M_β : Rat) : Rat := M_y + (K : Rat) * M_X * M_β
def l0LeafCMax (n : Nat) (M_X M_ρ : Rat) : Rat := (n : Rat) * ratSq M_X + M_ρ
def l0LeafLipK (n K : Nat) (M_X : Rat) : Rat := (n : Rat) * (K : Rat) * ratSq M_X
def l0LeafH0K (n : Nat) (M_y : Rat) : Rat := (1 / 2) * (n : Rat) * ratSq M_y
def l0LeafDeltaR0K (K : Nat) (M_y M_X M_β : Rat) : Rat :=
  4 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 4 * (K : Rat) * eta64
def l0LeafDeltaRMaxK (K : Nat) (M_y M_X M_β : Rat) : Rat :=
  24 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 12 * (K : Rat) * eta64
def l0LeafMrHatK (K : Nat) (M_y M_X M_β : Rat) : Rat :=
  l0LeafMrK K M_y M_X M_β + l0LeafDeltaRMaxK K M_y M_X M_β
def l0LeafECycK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) : Rat :=
  let MrK := l0LeafMrK K M_y M_X M_β; let cMax := l0LeafCMax n M_X M_ρ
  let L_K := l0LeafLipK n K M_X; let mg := (n : Rat) * ratSq M_X * M_β + (n : Rat) * M_X * MrK
  let g1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
  let dCol := 2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64
  let dA := (1 + u64) * dCol + u64 * cMax
  let dDiag := (1 + u64) * dCol * M_β + u64 * (n : Rat) * ratSq M_X * M_β + eta64
  let dDot := 2 * (n : Rat) * (n : Rat) * u64 * M_X * l0LeafMrHatK K M_y M_X M_β +
    2 * (n : Rat) * eta64
  let dC := (1 + u64) * (dDot + (n : Rat) * M_X * l0LeafDeltaRMaxK K M_y M_X M_β + dDiag) + u64 * mg
  let ec := ((2 + u64) * u64 * (mg + dC) + dC) / (ρMin / 2) +
    (mg * dA) / ((ρMin / 2) * ρMin) + eta64
  let ePath := (K : Rat) * ((4 / ρMin) * ((cMax / 2) * ratSq ec + g1 * ec) + 2 * ratSq ec)
  let eW := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq ec +
    (K : Rat) * g1 * ec
  (eW + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq ec)) /
    (1 + bwenCycleRatioC K ρMin L_K)
def l0LeafPrimalFpErrK (n K : Nat) (M_X M_y M_β M_lam M_ρ M_lam0 : Rat) : Rat :=
  let MrK := l0LeafMrK K M_y M_X M_β; let Δr := (K : Rat) * (20 * u64 * MrK + 20 * eta64)
  let r2Max := ratSq (MrK + Δr)
  let fitRowErr := 2 * MrK * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := M_lam * M_β + (1 / 2) * M_ρ * ratSq M_β + M_lam0
  let penSumErr := (K : Rat) * (32 * u64 * M_pen1 + (32 + 4 * M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * M_pen1 + halfFitErr + penSumErr
  halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
def l0LeafDualFpErrK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin M_lam0 : Rat) : Rat :=
  let M_rh := l0LeafMrHatK K M_y M_X M_β; let M_yt := (n : Rat) * M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64); let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (K : Rat) * M_lam0; let lam0Err := (K : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (n : Rat) * M_X * M_rh; let δv := (n : Rat) * (20 * u64 * M_v + 20 * eta64)
  let δbar := δv + 4 * u64 * (M_v + δv + M_lam) + 4 * eta64
  let M_bar := M_v + δv + M_lam + δbar; let M_rb := M_ρ * M_β
  let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * ρMin)
  let endErr := 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) + (32 + 4 * M_ρ) * eta64
  let intErr := 32 * u64 * (ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin) +
    (32 + 4 / ρMin) * eta64
  let hc := M_β * δbar + bdyErr + endErr + intErr
  let M_cj1 := (M_v + δv + M_lam) * M_β +
    ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / ρMin + hc
  let conjErr := (K : Rat) * (hc + 8 * u64 * ((K : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr + (K : Rat) * M_cj1 + conjErr
  baseErr + conjErr + 4 * u64 * M_D + 4 * eta64
def l0LeafCcdDualFloorK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) : Rat :=
  let L_K := l0LeafLipK n K M_X
  (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
    (l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin / (1 - bwenCycleFactorQ K ρMin L_K))
def l0LeafDualThetaErrK (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  2 * (n : Rat) * l0LeafMrHatK K M_y M_X M_β * l0LeafDeltaR0K K M_y M_X M_β
/-- **Tightened Support-`K` Leaf IEEE-754 Error Floor (`l0LeafFpFloorK`):** scales ONLY with
`(n, K)` (ambient `p` does not appear!). -/
def l0LeafFpFloorK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin M_lam0 : Rat) : Rat :=
  (1 + 4 * u64) *
    (l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin +
      l0LeafDualThetaErrK n K M_X M_y M_β +
      l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
      l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) + 4 * eta64
/-- **Support-`K` Leaf Iteration Bound (`l0LeafIterBoundK`):** scales ONLY with `(n, K)`. -/
def l0LeafIterBoundK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin M_lam0 tol : Rat) : Nat :=
  let L_K := l0LeafLipK n K M_X
  let fl := l0LeafFpFloorK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0
  let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin)
  bwenCodeIterBound K ρMin L_K 0 (l0LeafH0K n M_y) ((tol - fl) / scale)
end
public section
private theorem rat_mul_le_mul_nn {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  r_tr (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd (r_tr ha hab))
/-- **Support-`K` Primal-Suboptimality → Residual Dual-Gap (`<= std3`):** -/
public theorem bwen_leaf_primal_subopt_to_dual_gap_K {n p K : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) {ρMin cMax eps : Rat} (hρPos : 0 < ρMin)
    (hρLo : ∀ j, a j = .fixed1 → ρMin ≤ P.rho j) (hcMax : ∀ j, a j = .fixed1 → P.curv j ≤ cMax)
    (hcMaxNN : 0 ≤ cMax) {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β)
    (hsub : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj γ ≤ eps) :
    (leafBwenProb P a).obj β - (leafBwenProb P a).dualObj ((leafBwenProb P a).res β) ≤
      (4 * (K : Rat) * cMax / ρMin) * eps := by
  let B_a := leafBwenProb P a; have hdec := B_a.dualGap_decomposition β (B_a.res β)
  have hres0 : normSq (vecSub (B_a.res β) (B_a.res β)) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  have hEpsNN : 0 ≤ eps := by have h := hsub β hβ; rwa [Rat.sub_self] at h
  have hterm : ∀ j : Fin p, B_a.penCoord j (β j) + B_a.conjCoord j (B_a.xtVec (B_a.res β) j) -
      β j * B_a.xtVec (B_a.res β) j ≤ if a j == .fixed1 then (4 * cMax / ρMin) * eps else 0 :=
    fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        change _ ≤ if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
        simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        have hj := hβ j; dsimp only [B_a, leafBwenProb] at hj; simp only [ha, ↓reduceIte] at hj
        rw [show β j = 0 from Rat.le_antisymm hj.2 hj.1,
          show B_a.penCoord j 0 = 0 from P.penCoord_zero j,
          leaf_conjCoord_fixed0 B_a (by dsimp [B_a, leafBwenProb]; simp [ha])
            (by dsimp [B_a, leafBwenProb]; simp [ha]),
          Rat.add_zero, Rat.zero_mul, Rat.sub_self]
        exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hρj : 0 < B_a.rho j := r_lt_le hρPos (hρLo j ha)
        have h1 := bwen_coord_dual_gap_le_coordGain B_a hlamNN hβ j hρj
        have hgainLe : B_a.coordGain β j ≤ eps :=
          hsub _ (B_a.setCoord_boxFeas hβ j (B_a.coordTarget_boxFeas β j))
        have hc1 : 4 * B_a.curv j / B_a.rho j ≤ 4 * cMax / ρMin := by
          have hm := rat_mul_le_mul_nn
            (r_mn (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt (B_a.curv_pos j)))
            (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρj)
            (r_ml (hcMax j ha) (by decide : (0 : Rat) ≤ 4))
            (rat_one_div_le_one_div hρPos (hρLo j ha))
          rwa [show 4 * B_a.curv j * (1 / B_a.rho j) = 4 * B_a.curv j / B_a.rho j by
              rw [Rat.div_def, Rat.div_def, Rat.one_mul],
            show 4 * cMax * (1 / ρMin) = 4 * cMax / ρMin by
              rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at hm
        have h2 := Rat.mul_le_mul_of_nonneg_right hc1 (B_a.coordGain_nonneg hβ j)
        have h3 := Rat.mul_le_mul_of_nonneg_left hgainLe
          (rat_div_nonneg (r_mn (by decide : (0 : Rat) ≤ 4) hcMaxNN) hρPos)
        exact r_tr h1 (r_tr h2 h3)
  have hsum := finSum_le hterm; rw [finSum_ite_bool_const] at hsum
  have hkLe := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
    (Rat.mul_nonneg (rat_div_nonneg (r_mn (by decide : (0 : Rat) ≤ 4) hcMaxNN) hρPos) hEpsNN)
  have halg : (K : Rat) * ((4 * cMax / ρMin) * eps) = (4 * (K : Rat) * cMax / ρMin) * eps := by
    rw [Rat.div_def, Rat.div_def]; ac_rfl
  unfold BwenProblem.dualGap at hdec; rw [hres0, Rat.mul_zero, Rat.zero_add] at hdec
  rw [hdec, ← halg]; exact r_tr hsum hkLe
/-- **Support-`K` Dual Objective Lipschitz Continuity (`<= std3`):** -/
public theorem bwen_leaf_dualObj_sub_le_of_res_err_K {n p K : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {M_X M_y M_β δr MrHatK : Rat} (hMX : 0 ≤ M_X) (_hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hδrNN : 0 ≤ δr)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hbox : ∀ j, (P.lo j).abs ≤ M_β ∧ (P.hi j).abs ≤ M_β)
    {β : RVec p} (hβ : (leafBwenProb P a).BoxFeas β)
    {θ : RVec n} (hMrHat : l0LeafMrK K M_y M_X M_β + δr ≤ MrHatK)
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb P a).res β i).abs ≤ δr) :
    (leafBwenProb P a).dualObj ((leafBwenProb P a).res β) - (leafBwenProb P a).dualObj θ ≤
      2 * (n : Rat) * MrHatK * δr := by
  let B_a := leafBwenProb P a
  have hβAbs : ∀ j : Fin p, (β j).abs ≤ M_β := fun j => by
    have ⟨hlo, hhi⟩ := hβ j; dsimp only [B_a, leafBwenProb] at hlo hhi
    by_cases h0 : a j = .fixed0
    · simp only [h0, ↓reduceIte] at hlo hhi
      rw [show β j = 0 from Rat.le_antisymm hhi hlo, rat_abs_eq]; simp [hMβ]
    · simp only [h0, ↓reduceIte] at hlo hhi
      have ⟨hloA, hhiA⟩ := hbox j; rw [rat_abs_le_iff] at hloA hhiA ⊢
      exact ⟨r_tr hloA.1 hlo, r_tr hhi hhiA.2⟩
  have hResBd : ∀ i : Fin n, (B_a.res β i).abs ≤ l0LeafMrK K M_y M_X M_β := fun i => by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    have htri := rat_abs_add_le (P.y i) (-(finSum fun j => P.X i j * β j))
    rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri
    have hl1 := finSum_abs_le_l1 (fun j => P.X i j * β j); unfold l1Norm at hl1
    have hsum := finSum_le (f := fun j => (P.X i j * β j).abs)
      (g := fun j => if a j == .fixed1 then M_X * M_β else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          change _ ≤ if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
          simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          have hj := hβ j; dsimp only [B_a, leafBwenProb] at hj; simp only [ha, ↓reduceIte] at hj
          rw [show β j = 0 from Rat.le_antisymm hj.2 hj.1]; simp [Rat.mul_zero]
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]; rw [rat_abs_mul]
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (hX i j) (hβAbs j)
    rw [finSum_ite_bool_const] at hsum
    have hk := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K))
      (Rat.mul_nonneg hMX hMβ)
    rw [← Rat.mul_assoc (K : Rat) M_X M_β] at hk
    exact r_tr htri (r_add_le (hy i) (r_tr hl1 (r_tr hsum hk)))
  have hyt : dot B_a.y (B_a.res β) - dot B_a.y θ ≤ (n : Rat) * M_y * δr := by
    unfold dot; rw [← finSum_sub, Rat.mul_assoc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [← r_mul_sub]
    have h1 := rat_le_abs (B_a.y i * (B_a.res β i - θ i))
    rw [rat_abs_mul, show (B_a.res β i - θ i).abs = (θ i - B_a.res β i).abs by
      rw [← rat_abs_neg, r_neg_sub]] at h1
    have hyi : (B_a.y i).abs ≤ M_y := hy i
    exact r_tr h1 (rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hyi (hθErr i))
  have htt : (1 / 2) * normSq θ - (1 / 2) * normSq (B_a.res β) ≤ (n : Rat) * MrHatK * δr := by
    rw [← r_mul_sub]; unfold normSq; rw [← finSum_sub]
    have hsum : finSum (fun i => ratSq (θ i) - ratSq (B_a.res β i)) ≤
        (n : Rat) * (2 * MrHatK * δr) := by
      rw [← finSum_const (n := n)]; refine finSum_le fun i => ?_
      rw [r_sq_sub_sq]
      have h1 := rat_le_abs ((θ i - B_a.res β i) * (θ i + B_a.res β i)); rw [rat_abs_mul] at h1
      have htri1 := rat_abs_add_le (θ i - B_a.res β i) (B_a.res β i)
      rw [r_sub_add_cancel] at htri1
      have htri2 := rat_abs_add_le (θ i) (B_a.res β i); have hti := hθErr i; have hri := hResBd i
      have hθBd : (θ i).abs ≤ MrHatK :=
        r_tr htri1 (r_tr (by rw [Rat.add_comm]; exact r_add_le hri hti) hMrHat)
      have hrBd : (B_a.res β i).abs ≤ MrHatK := r_tr hri (r_tr (r_le_add_r hδrNN) hMrHat)
      have hsumAbs : (θ i + B_a.res β i).abs ≤ 2 * MrHatK := by
        rw [r_two_mul]; exact r_tr htri2 (r_add_le hθBd hrBd)
      have h2 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hti hsumAbs
      rw [show δr * (2 * MrHatK) = 2 * MrHatK * δr by ac_rfl] at h2
      exact r_tr h1 h2
    have hm := r_ml hsum r_half_nn
    rwa [show (1 / 2) * ((n : Rat) * (2 * MrHatK * δr)) =
        ((1 / 2) * 2) * ((n : Rat) * MrHatK * δr) by ac_rfl,
      r_half_mul_two, Rat.one_mul] at hm
  have hconj : finSum (fun j => B_a.conjCoord j (B_a.xtVec θ j)) -
      finSum (fun j => B_a.conjCoord j (B_a.xtVec (B_a.res β) j)) ≤
      (K : Rat) * ((n : Rat) * M_X * M_β * δr) := by
    rw [← finSum_sub]
    have h1 := finSum_le
      (f := fun j => B_a.conjCoord j (B_a.xtVec θ j) - B_a.conjCoord j (B_a.xtVec (B_a.res β) j))
      (g := fun j => if a j == .fixed1 then (n : Rat) * M_X * M_β * δr else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          change _ ≤ if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
          simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          rw [leaf_conjCoord_fixed0 B_a (by dsimp [B_a, leafBwenProb]; simp [ha])
                (by dsimp [B_a, leafBwenProb]; simp [ha]),
              leaf_conjCoord_fixed0 B_a (by dsimp [B_a, leafBwenProb]; simp [ha])
                (by dsimp [B_a, leafBwenProb]; simp [ha]), Rat.sub_self]
          exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have hle := (rat_abs_le_iff).mp (B_a.conjCoord_lipschitz j
            (by dsimp only [B_a, leafBwenProb]; simp only [ha, reduceCtorEq, ↓reduceIte]
                exact (hbox j).1)
            (by dsimp only [B_a, leafBwenProb]; simp only [ha, reduceCtorEq, ↓reduceIte]
                exact (hbox j).2)
            (B_a.xtVec θ j) (B_a.xtVec (B_a.res β) j))
          have hxt : (B_a.xtVec θ j - B_a.xtVec (B_a.res β) j).abs ≤ (n : Rat) * M_X * δr := by
            unfold BwenProblem.xtVec dot BwenProblem.col; rw [← finSum_sub]
            rw [finSum_congr (g := fun i => B_a.X i j * (θ i - B_a.res β i))
              (fun _ => (r_mul_sub _ _ _).symm)]
            refine Rat.le_trans (finSum_abs_le_l1 _) ?_
            rw [Rat.mul_assoc, ← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (hX i j) (hθErr i)
          have hm := Rat.mul_le_mul_of_nonneg_left hxt hMβ
          rw [show M_β * ((n : Rat) * M_X * δr) = (n : Rat) * M_X * M_β * δr by ac_rfl] at hm
          exact r_tr hle.2 hm
    rw [finSum_ite_bool_const] at h1
    have hmulNN := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX) hMβ) hδrNN
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) hmulNN)
  have hcomb := Rat.mul_le_mul_of_nonneg_right
    (by unfold l0LeafMrK at hMrHat; exact r_tr (r_le_add_r hδrNN) hMrHat :
      M_y + (K : Rat) * M_X * M_β ≤ MrHatK)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hδrNN)
  unfold BwenProblem.dualObj
  have hre : (dot B_a.y (B_a.res β) - (1 / 2) * normSq (B_a.res β) -
        finSum (fun j => B_a.conjCoord j (B_a.xtVec (B_a.res β) j))) -
      (dot B_a.y θ - (1 / 2) * normSq θ -
        finSum (fun j => B_a.conjCoord j (B_a.xtVec θ j))) =
      (dot B_a.y (B_a.res β) - dot B_a.y θ) +
      ((1 / 2) * normSq θ - (1 / 2) * normSq (B_a.res β)) +
      (finSum (fun j => B_a.conjCoord j (B_a.xtVec θ j)) -
        finSum (fun j => B_a.conjCoord j (B_a.xtVec (B_a.res β) j))) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hre]
  have htot := r_add_le (r_add_le hyt htt) hconj
  have hfac : (n : Rat) * M_y * δr + (n : Rat) * MrHatK * δr +
      (K : Rat) * ((n : Rat) * M_X * M_β * δr) =
      (M_y + (K : Rat) * M_X * M_β) * ((n : Rat) * δr) + (n : Rat) * MrHatK * δr := by
    rw [Rat.add_mul]; ac_rfl
  rw [hfac] at htot
  have hfin : MrHatK * ((n : Rat) * δr) + (n : Rat) * MrHatK * δr =
      2 * (n : Rat) * MrHatK * δr := by
    rw [show MrHatK * ((n : Rat) * δr) = (n : Rat) * MrHatK * δr by ac_rfl,
      ← r_two_mul ((n : Rat) * MrHatK * δr)]; ac_rfl
  exact r_tr htot (by rw [← hfin]; exact r_ar hcomb)
public theorem l0LeafIterBoundK_hit {n K K_sweeps : Nat}
    {M_X M_y M_β M_lam M_ρ ρMin M_lam0 tol : Rat}
    (hKpos : 1 ≤ K) (hρPos : 0 < ρMin) (hcMaxPos : 0 < l0LeafCMax n M_X M_ρ)
    (hFloor : l0LeafFpFloorK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 < tol)
    (hSweeps : l0LeafIterBoundK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 tol ≤ K_sweeps) :
    let L_K := l0LeafLipK n K M_X
    let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin)
    scale * (ratPow (bwenCycleFactorQ K ρMin L_K) K_sweeps * l0LeafH0K n M_y) +
      l0LeafFpFloorK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 ≤ tol := by
  intro L_K scale
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hscalePos : 0 < scale := rat_mul_pos h1uPos
    (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) (Rat.natCast_pos.mpr hKpos)) hcMaxPos) hρPos)
  let fl := l0LeafFpFloorK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0; let margin := (tol - fl) / scale
  have hH0nn : 0 ≤ l0LeafH0K n M_y := Rat.mul_nonneg
    (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (Rat.natCast_nonneg (a := n))) (ratSq_nonneg M_y)
  have h0div : (0 : Rat) / (1 - bwenCycleFactorQ K ρMin L_K) = 0 := by
    rw [Rat.div_def, Rat.zero_mul]
  have hhit := bwenCodeIterBound_hit (p := K) (ρMin := ρMin) (L := L_K) (E_cyc := 0)
    (H0 := l0LeafH0K n M_y) (tol := margin) hρPos hH0nn
    (by rw [h0div]; exact rat_div_pos (r_sub_pos hFloor) hscalePos) hSweeps
  rw [h0div, Rat.add_zero] at hhit
  have hm := Rat.mul_le_mul_of_nonneg_left hhit (Rat.le_of_lt hscalePos)
  have hne : scale ≠ 0 := r_ne_gt hscalePos
  rw [show scale * margin = tol - fl by dsimp only [margin]; exact r_mul_div_cancel hne _] at hm
  exact r_le_sub_iff.mp hm
/-- **Support-`K` Interval-Arithmetic Leaf Gap Closure (`l0_leaf_gap_closes_K`, `<= std3`):** -/
public theorem l0_leaf_gap_closes_K {n p K K_sweeps : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hKpos : 1 ≤ K)
    (hcard : nodeFixed1Count a ≤ K) {M_X M_y M_β M_lam M_ρ ρMin M_lam0 : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β)
    (hρPos : 0 < ρMin) (hcMaxPos : 0 < l0LeafCMax n M_X M_ρ)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hbox : ∀ j, (P.lo j).abs ≤ M_β ∧ (P.hi j).abs ≤ M_β)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (hρLo : ∀ j, a j = .fixed1 → ρMin ≤ P.rho j) (hρHi : ∀ j, a j = .fixed1 → P.rho j ≤ M_ρ)
    {β : RVec p} {θ : RVec n} {P_hi bestPHi D_lo gap_hi tol : Rat}
    (hβFeas : (leafBwenProb P a).BoxFeas β)
    (hSub : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj γ ≤
        ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y +
          l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin /
            (1 - bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)))
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb P a).res β i).abs ≤ l0LeafDeltaR0K K M_y M_X M_β)
    (hPHi : P_hi ≤ P.primalL0Obj β + l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0)
    (hDLo : P.nodeDualObj a θ - l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 ≤ D_lo)
    (hBestLe : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64))
    (hFloor : l0LeafFpFloorK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 < tol)
    (hSweeps : l0LeafIterBoundK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0 tol ≤ K_sweeps)
    (hBaseNN : 0 ≤ l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin +
      l0LeafDualThetaErrK n K M_X M_y M_β + l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
      l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) : gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  have hcurvLe : ∀ j : Fin p, a j = .fixed1 → P.curv j ≤ l0LeafCMax n M_X M_ρ := fun j hj => by
    unfold BwenProblem.curv BwenProblem.colSq normSq BwenProblem.col l0LeafCMax
    have hcs : finSum (fun i : Fin n => ratSq (P.X i j)) ≤ (n : Rat) * ratSq M_X := by
      rw [← finSum_const (n := n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq M_X]; simp [hMX, hX i j])
    exact r_add_le hcs (hρHi j hj)
  have hDualGapExact := bwen_leaf_primal_subopt_to_dual_gap_K P a hleaf hcard hlamNN hρPos hρLo
    hcurvLe (Rat.le_of_lt hcMaxPos) hβFeas hSub
  have hMrKnn : 0 ≤ l0LeafMrK K M_y M_X M_β := by
    unfold l0LeafMrK
    exact r_an hMy (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hMX) hMβ)
  have hKcu := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt u64_pos))
    hMrKnn
  have hKe := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
  have hΔ0nn : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β := by
    unfold l0LeafDeltaR0K
    rw [show 4 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β =
        4 * ((K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) by ac_rfl,
      show 4 * (K : Rat) * eta64 = 4 * ((K : Rat) * eta64) by ac_rfl]
    exact r_an (r_mn (by decide) hKcu) (r_mn (by decide) hKe)
  have hΔle : l0LeafMrK K M_y M_X M_β + l0LeafDeltaR0K K M_y M_X M_β ≤
      l0LeafMrHatK K M_y M_X M_β := by
    unfold l0LeafMrHatK l0LeafDeltaR0K l0LeafDeltaRMaxK
    refine r_al (r_add_le ?_ ?_)
    · rw [show 4 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β =
          4 * ((K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) by ac_rfl,
        show 24 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β =
          24 * ((K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) by ac_rfl]
      exact r_mr (by decide) hKcu
    · rw [show 4 * (K : Rat) * eta64 = 4 * ((K : Rat) * eta64) by ac_rfl,
        show 12 * (K : Rat) * eta64 = 12 * ((K : Rat) * eta64) by ac_rfl]
      exact r_mr (by decide) hKe
  have hLip := bwen_leaf_dualObj_sub_le_of_res_err_K (MrHatK := l0LeafMrHatK K M_y M_X M_β)
    P a hleaf hcard hMX hMy hMβ hΔ0nn hX hy hbox hβFeas hΔle hθErr
  have hL0Gap := (l0_leaf_complete_of_bwen_subproblem P a hleaf β θ (B_a.obj β - B_a.dualObj θ)
    hβFeas Rat.le_refl).2.2
  have hHit := l0LeafIterBoundK_hit hKpos hρPos hcMaxPos hFloor hSweeps
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hGnn := Rat.mul_nonneg (Rat.le_of_lt h1uPos) hBaseNN
  by_cases hle : bestPHi ≤ D_lo
  · have hg := hGap.1 hle; unfold l0LeafFpFloorK at hFloor
    exact Rat.le_of_lt (r_le_lt (r_tr hg (r_le_add_l hGnn)) hFloor)
  · have hg := hGap.2 (r_lt_of_not_le hle)
    have hbd : bestPHi - D_lo ≤ (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
        (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y) +
        (l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin + l0LeafDualThetaErrK n K M_X M_y M_β +
          l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
          l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) := by
      unfold l0LeafCcdDualFloorK l0LeafDualThetaErrK
      dsimp only [B_a] at hDualGapExact hLip hL0Gap
      have h1 : bestPHi - D_lo ≤
          (P.primalL0Obj β + l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0) -
          (P.nodeDualObj a θ - l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) :=
        r_sub_le (r_tr hBestLe hPHi) hDLo
      rw [show (P.primalL0Obj β + l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0) -
            (P.nodeDualObj a θ - l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) =
          (P.primalL0Obj β - P.nodeDualObj a θ) +
            (l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
              l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1
      have h2 := r_tr h1 (r_ar hL0Gap)
      have h3 : (leafBwenProb P a).obj β - (leafBwenProb P a).dualObj θ ≤
          (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
            (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y +
              l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin /
                (1 - bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X))) +
            2 * (n : Rat) * l0LeafMrHatK K M_y M_X M_β * l0LeafDeltaR0K K M_y M_X M_β := by
        rw [← r_sub_add_sub ((leafBwenProb P a).obj β)
          ((leafBwenProb P a).dualObj ((leafBwenProb P a).res β))]
        exact r_add_le hDualGapExact hLip
      rw [Rat.mul_add] at h3
      have h4 := r_tr h2 (r_ar h3)
      rwa [show (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
              (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y) +
            (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
              (l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin /
                (1 - bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X))) +
            2 * (n : Rat) * l0LeafMrHatK K M_y M_X M_β * l0LeafDeltaR0K K M_y M_X M_β +
            (l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
              l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) =
          (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
              (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y) +
            ((4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
              (l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin /
                (1 - bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X))) +
              2 * (n : Rat) * l0LeafMrHatK K M_y M_X M_β * l0LeafDeltaR0K K M_y M_X M_β +
              l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
              l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) by ac_rfl] at h4
    have hm := r_tr hg (r_ar (Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_of_lt h1uPos)))
    rw [Rat.mul_add, ← Rat.mul_assoc] at hm
    dsimp only at hHit; unfold l0LeafFpFloorK at hHit
    rw [show (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
            (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y) +
          (1 + 4 * u64) *
            (l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin +
              l0LeafDualThetaErrK n K M_X M_y M_β +
              l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
              l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) +
          4 * eta64 =
        (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n M_X M_ρ / ρMin) *
            (ratPow (bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)) K_sweeps * l0LeafH0K n M_y) +
          ((1 + 4 * u64) *
            (l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin +
              l0LeafDualThetaErrK n K M_X M_y M_β +
              l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 +
              l0LeafDualFpErrK n K M_X M_y M_β M_lam M_ρ ρMin M_lam0) +
            4 * eta64) by ac_rfl] at hm
    exact r_tr hm hHit

end

/-! ## 4. Universal `[ArchimedeanField R]` & `Rat` Coercive Unbounded-Box Leaf Lifts -/
@[expose] public def SupportedOnR {R : Type u} [ArchimedeanField R] {p : Nat}
    (S : Fin p → Bool) (v : Fin p → R) : Prop := ∀ j : Fin p, S j = false → v j = 0
@[expose] public def RestrictedStrongConvexR {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P : L0BwenProb m p) (K : Nat) (μK : Rat) : Prop :=
  0 < μK ∧ ∀ (S : Fin p → Bool), finCount S ≤ K →
    ∀ v : Fin p → R, SupportedOnR S v →
      ofRat (R := R) μK * normSqR v ≤ normSqR (P.toBwenProblem.matVecR v)
section ArchCoercive
variable {R : Type u} [ArchimedeanField R]

/-! ### Private Pure-Kernel `[ArchimedeanField R]` Micro-Kit -/

private local instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem ar_not_le {a b : R} (h : a < b) : ¬(b ≤ a) := (lt_iff_le_not_le.mp h).2
private theorem ar_lt_of_not_le {a b : R} (h : ¬(b ≤ a)) : a < b :=
  lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_right h, h⟩
private theorem ar_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h2 (le_trans h h1)
private theorem ar_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ar_lt_of_not_le fun h => ar_not_le h1 (le_trans h2 h)
private theorem ar_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  ar_lt_of_lt_of_le h1 (le_of_lt h2)
private theorem ar_ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  fun heq => ar_not_le h (heq ▸ le_refl b)
private theorem ar_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem ar_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c :=
  ar_lt_of_not_le fun hle => ar_not_le h (le_of_add_le_add_right hle)
private theorem ar_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact ar_add_lt_add_right h c
private theorem ar_add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  ar_lt_trans (ar_add_lt_add_right h1 c) (ar_add_lt_add_left h2 b)
private theorem ar_add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := ar_add_le_add ha hb; rwa [zero_add] at h
private theorem ar_le_add_r {a b : R} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := add_le_add_left hb a; rwa [add_zero] at h
private theorem ar_le_add_l {a b : R} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := add_le_add_right ha b; rwa [zero_add] at h
private theorem ar_lt_add_r {a b : R} (hb : 0 < b) : a < a + b := by
  have h := ar_add_lt_add_left hb a; rwa [add_zero] at h
private theorem ar_sub_self (a : R) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]
private theorem ar_neg_zero : -(0 : R) = 0 :=
  add_left_cancel (c := (0 : R)) (by rw [add_neg_cancel, add_zero])
private theorem ar_zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
private theorem ar_neg_neg (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem ar_neg_add (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, zero_add])
private theorem ar_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg]
private theorem ar_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
private theorem ar_add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
private theorem ar_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem ar_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, ar_mul_sub, mul_comm c a, mul_comm c b]
private theorem ar_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, zero_add, show -a + b + -b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_zero] at h1
private theorem ar_neg_nonneg {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := ar_neg_le_neg h; rwa [ar_neg_zero] at h1
private theorem ar_neg_pos {a : R} (h : a < 0) : 0 < -a :=
  ar_lt_of_not_le fun hle => ar_not_le h (by
    have h1 := ar_neg_le_neg hle; rwa [ar_neg_neg, ar_neg_zero] at h1)
private theorem ar_lt_zero_of_neg_pos {a : R} (h : 0 < -a) : a < 0 := by
  have h1 := ar_add_lt_add_right h a; rwa [zero_add, neg_add_cancel] at h1
private theorem ar_sub_pos {a b : R} (h : b < a) : 0 < a - b := by
  have h1 := ar_add_lt_add_right h (-b); rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
private theorem ar_sub_le_iff {a b c : R} : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by have h1 := add_le_add_right h b; rwa [ar_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-b); rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
     ar_add_sub_cancel] at h1⟩
private theorem ar_le_sub_iff {a b c : R} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by have h1 := add_le_add_right h c; rwa [ar_sub_add_cancel] at h1,
   fun h => by have h1 := add_le_add_right h (-c); rwa [← sub_eq_add_neg, ← sub_eq_add_neg,
     ar_add_sub_cancel] at h1⟩
private theorem ar_sub_lt_iff {a b c : R} : a - b < c ↔ a < c + b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, ar_sub_le_iff, ar_le_sub_iff]
private theorem ar_lt_sub_iff {a b c : R} : a < b - c ↔ a + c < b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, ar_le_sub_iff, ar_sub_le_iff]
private theorem ar_ofRat_two_mul (x : R) : ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, right_distrib, one_mul]
private theorem ar_sq_neg (a : R) : sqR (-a) = sqR a := by
  unfold sqR; rw [neg_mul, mul_neg, ar_neg_neg]
private theorem ar_sq_add (a b : R) : sqR (a + b) = sqR a + ofRat 2 * a * b + sqR b := by
  unfold sqR
  rw [right_distrib, left_distrib, left_distrib, mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← ar_ofRat_two_mul (a * b), mul_assoc]
private theorem ar_sq_sub (a b : R) : sqR (a - b) = sqR a - ofRat 2 * a * b + sqR b := by
  rw [sub_eq_add_neg, ar_sq_add, ar_sq_neg, mul_neg, ← sub_eq_add_neg]
private theorem ar_sq_sub_sq (a b : R) : sqR a - sqR b = (a - b) * (a + b) := by
  unfold sqR
  rw [ar_sub_mul, left_distrib, left_distrib, mul_comm b a, sub_eq_add_neg, sub_eq_add_neg,
    ar_neg_add,
    show a * a + a * b + (-(a * b) + -(b * b)) = a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    add_neg_cancel, add_zero]
private theorem ar_sq_add_sq_sub (a b : R) :
    sqR (a + b) + sqR (a - b) = ofRat 2 * sqR a + ofRat 2 * sqR b := by
  rw [ar_sq_add, ar_sq_sub, sub_eq_add_neg,
    show sqR a + ofRat 2 * a * b + sqR b + (sqR a + -(ofRat 2 * a * b) + sqR b) =
      (sqR a + sqR a) + (ofRat 2 * a * b + -(ofRat 2 * a * b)) + (sqR b + sqR b) by ac_rfl,
    add_neg_cancel, add_zero, ← ar_ofRat_two_mul, ← ar_ofRat_two_mul]

private theorem posPartR_nonneg (x : R) : (0 : R) ≤ posPartR x := by
  unfold posPartR; split
  · assumption
  · exact le_refl 0
private theorem negPartR_nonneg (x : R) : (0 : R) ≤ negPartR x := by
  unfold negPartR; split
  · exact ar_neg_nonneg ‹_›
  · exact le_refl 0
private theorem objR_zero_eq {m p : Nat} (P : L0BwenProb m p) :
    P.toBwenProblem.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq P.y) := by
  have hz : (fun _ : Fin p => (0 : R)) =
      (fun j => ofRat (R := R) ((fun _ : Fin p => (0 : Rat)) j)) :=
    funext fun _ => ofRat_zero.symm
  rw [hz, P.toBwenProblem.objR_ofRat, bwenProblem_obj_eq_unconstrained, bwenUnconstrainedObj_zero]
private theorem absR_box_of_sq_le {q B : Rat} (hB0 : 0 ≤ B) {x : R}
    (hx : sqR x ≤ ofRat (R := R) q) :
    (q ≤ ratSq B → absR x ≤ ofRat B) ∧ (0 < B → q < ratSq B → absR x < ofRat B) := by
  refine ⟨fun hle => le_of_sqR_le (ofRat_nonneg (R := R) hB0) (by
      rw [absR_sq, ← ofRat_sq]; exact le_trans hx (ofRat_le hle)), fun _ hlt => ?_⟩
  have hle : absR x ≤ ofRat B := le_of_sqR_le (ofRat_nonneg (R := R) hB0)
    (by rw [absR_sq, ← ofRat_sq]; exact le_trans hx (ofRat_le (Rat.le_of_lt hlt)))
  by_cases heq : absR x = ofRat B
  · exfalso; have hsq : sqR x = ofRat (R := R) (ratSq B) := by rw [← absR_sq, heq, ofRat_sq]
    exact ar_not_le (ofRat_lt (R := R) hlt) (hsq ▸ hx)
  · exact ar_lt_of_not_le fun hge => heq (le_antisymm hle hge)
private theorem leaf_unbounded_opt_of_sublevel_box_R {m p : Nat} (P : L0BwenProb m p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) {B tol : Rat} (hB0 : 0 ≤ B)
    (hBoxWide : ∀ j, a j = .fixed1 → P.lo j ≤ -B ∧ B ≤ P.hi j) {βOut : RVec p}
    (hrat : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βOut - (leafBwenProb P a).obj γ ≤ tol)
    (hsubBox : ∀ β' : Fin p → R, SupportedOnR (leafSupportMask a) β' →
      P.toBwenProblem.objR β' ≤ ofRat ((1 / 2) * normSq P.y) →
      ∀ j : Fin p, sqR (β' j) ≤ ofRat (ratSq B)) :
    ∀ β' : Fin p → R, SupportedOnR (leafSupportMask a) β' →
      P.toBwenProblem.objR (fun j => ofRat (βOut j)) - P.toBwenProblem.objR β' ≤ ofRat tol := by
  let B_a := leafBwenProb P a
  have hlift := B_a.lift_rat_opt_to_archimedean (R := R) (bound := B_a.obj βOut - tol)
    (fun γ hγ => r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact r_sub_le_iff.mp (hrat γ hγ)))
  intro β' hsupp
  by_cases hsub : P.toBwenProblem.objR β' ≤ ofRat ((1 / 2) * normSq P.y)
  · have hcoord := hsubBox β' hsupp hsub
    have hfeas : B_a.BoxFeasR β' := fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have hz := hsupp j (by unfold leafSupportMask; rw [ha]; rfl)
        dsimp only [B_a, leafBwenProb]; simp [ha, hz, ofRat_zero, le_refl]
      | fixed1 =>
        have habs := absR_le_iff.mp ((absR_box_of_sq_le hB0 (hcoord j)).1 Rat.le_refl)
        dsimp only [B_a, leafBwenProb]; simp only [ha, reduceCtorEq, ↓reduceIte]
        exact ⟨le_trans (by rw [← ofRat_neg]; exact ofRat_le (hBoxWide j ha).1) habs.1,
          le_trans habs.2 (ofRat_le (hBoxWide j ha).2)⟩
    have hbd := hlift β' hfeas; rw [ofRat_sub, ← B_a.objR_ofRat] at hbd
    change B_a.objR (fun j => ofRat (βOut j)) - B_a.objR β' ≤ ofRat tol
    exact ar_sub_le_iff.mpr (by rw [add_comm]; exact ar_sub_le_iff.mp hbd)
  · have h0feas : B_a.BoxFeasR (fun _ : Fin p => (0 : R)) := fun j => by
      dsimp only [B_a, leafBwenProb]; by_cases h0 : a j = .fixed0
      · simp [h0, ofRat_zero, le_refl]
      · simp only [h0, ↓reduceIte]
        exact ⟨by rw [← ofRat_zero (R := R)]; exact ofRat_le (P.hzero j).1,
          by rw [← ofRat_zero (R := R)]; exact ofRat_le (P.hzero j).2⟩
    have hbd := hlift (fun _ => 0) h0feas; rw [ofRat_sub, ← B_a.objR_ofRat] at hbd
    rw [show B_a.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq P.y) from objR_zero_eq P]
      at hbd
    change B_a.objR (fun j => ofRat (βOut j)) - B_a.objR β' ≤ ofRat tol
    change ¬(B_a.objR β' ≤ ofRat ((1 / 2) * normSq P.y)) at hsub
    have hbd' := le_trans hbd (le_of_lt (ar_lt_of_not_le hsub))
    exact ar_sub_le_iff.mpr (by rw [add_comm]; exact ar_sub_le_iff.mp hbd')
public section
/-- **Archimedean Density Lift of Restricted Strong Convexity (`<= std3`):** -/
public theorem rsc_lift_to_archimedean {m p K : Nat} {P : L0BwenProb m p} {μK : Rat}
    (hrsc : RestrictedStrongConvex P K μK) : RestrictedStrongConvexR (R := R) P K μK := by
  let Bfit : BwenProblem m p := {
    X := P.X, y := fun _ => 0, lamPos := fun _ => 0, lamNeg := fun _ => 0, rho := fun _ => 1,
    lo := fun _ => 0, hi := fun _ => 0, hlam := fun _ => r_an Rat.le_refl Rat.le_refl,
    hrho := fun _ => by decide, hbox := fun _ => Rat.le_refl,
    hcurv := fun j => r_lt_le (by decide : (0 : Rat) < 1)
      (r_le_add_l (finSum_nonneg (n := m) fun i => ratSq_nonneg (P.X i j))) }
  let Bid : BwenProblem m p := {
    X := fun _ _ => 0, y := fun _ => 0, lamPos := fun _ => 0, lamNeg := fun _ => 0,
    rho := fun _ => 1 + μK, lo := fun _ => 0, hi := fun _ => 0,
    hlam := fun _ => r_an Rat.le_refl Rat.le_refl,
    hrho := fun _ => r_an (by decide) (Rat.le_of_lt hrsc.1), hbox := fun _ => Rat.le_refl,
    hcurv := fun _ => by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by unfold ratSq; exact Rat.mul_zero 0),
        finSum_zero, Rat.zero_add]
      exact r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (Rat.le_of_lt hrsc.1)) }
  have hfitEq : ∀ w : Fin p → R, Bfit.objR w =
      ofRat (1 / 2) * normSqR (P.toBwenProblem.matVecR w) + ofRat (1 / 2) * normSqR w := fun w => by
    unfold BwenProblem.objR BwenProblem.resR BwenProblem.penCoordR normSqR
    congr 1
    · congr 1; exact finSumR_congr fun i => by
        change sqR (ofRat 0 - P.toBwenProblem.matVecR w i) = _
        rw [ofRat_zero, ar_zero_sub, ar_sq_neg]
    · rw [← finSumR_mul_left]; exact finSumR_congr fun j => by
        change ofRat 0 * _ + ofRat 0 * _ + ofRat (1 / 2) * _ = _
        rw [ofRat_zero, zero_mul, zero_mul, zero_add, zero_add]
  have hidEq : ∀ w : Fin p → R, Bid.objR w = ofRat ((1 + μK) / 2) * normSqR w := fun w => by
    unfold BwenProblem.objR BwenProblem.resR BwenProblem.penCoordR normSqR
    have h1 : finSumR (fun i => sqR (ofRat (R := R) (Bid.y i) - Bid.matVecR w i)) = 0 := by
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun i => by
        have hmv : Bid.matVecR w i = 0 := by
          unfold BwenProblem.matVecR
          rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => by
              change ofRat 0 * _ = 0; rw [ofRat_zero, zero_mul]),
            finSumR_zero]
        rw [hmv]; change sqR (ofRat 0 - 0) = 0; rw [ofRat_zero, ar_sub_self]; exact mul_zero 0),
        finSumR_zero]
    have h2 : finSumR (fun j => ofRat (R := R) (Bid.lamPos j) * posPartR (w j) +
          ofRat (Bid.lamNeg j) * negPartR (w j) + ofRat (Bid.rho j / 2) * sqR (w j)) =
        ofRat ((1 + μK) / 2) * finSumR (fun j => sqR (w j)) := by
      rw [← finSumR_mul_left]; exact finSumR_congr fun j => by
        change ofRat 0 * _ + ofRat 0 * _ + ofRat ((1 + μK) / 2) * _ = _
        rw [ofRat_zero, zero_mul, zero_mul, zero_add, zero_add]
    rw [h1, h2, mul_zero, zero_add]
  refine ⟨hrsc.1, fun S hS v hv => ?_⟩
  have hleObj : Bid.objR v ≤ Bfit.objR v := by
    apply le_of_forall_pos_lt; intro ε hε
    have hε2 : (0 : R) < ε / ofRat 2 := div_pos hε ofRat_two_pos
    rcases Bfit.objR_continuous v hε2 with ⟨δ1, hδ1, hc1⟩
    rcases Bid.objR_continuous v hε2 with ⟨δ2, hδ2, hc2⟩
    let δ := minR δ1 δ2; have hδ : 0 < δ := lt_minR hδ1 hδ2
    have hex : ∀ j : Fin p, ∃ qj : Rat,
        (S j = false → qj = 0) ∧ absR (ofRat (R := R) qj - v j) < δ := fun j => by
      cases hSj : S j with
      | false => exact ⟨0, fun _ => rfl, by
          rw [hv j hSj, ofRat_zero, ar_sub_self, absR_zero]; exact hδ⟩
      | true =>
        have hlt : v j - δ < v j + δ :=
          ar_lt_trans (ar_sub_lt_iff.mpr (ar_lt_add_r hδ)) (ar_lt_add_r hδ)
        rcases exists_rat_between (R := R) hlt with ⟨qj, h1, h2⟩
        refine ⟨qj, (fun hf => by cases hf), absR_lt_iff.mpr ⟨?_, ?_⟩⟩
        · exact ar_lt_sub_iff.mpr (by rwa [add_comm, ← sub_eq_add_neg])
        · exact ar_sub_lt_iff.mpr (by rwa [add_comm])
    let q : RVec p := fun j => Classical.choose (hex j)
    have hq := fun j => Classical.choose_spec (hex j)
    have hratR : Bid.objR (R := R) (fun j => ofRat (q j)) ≤
        Bfit.objR (R := R) (fun j => ofRat (q j)) := by
      rw [hidEq, hfitEq]; have h1 := ofRat_le (R := R) (hrsc.2 S hS q fun j hj => (hq j).1 hj)
      rw [ofRat_mul, ofRat_normSq, ofRat_normSq, show (fun i => ofRat (R := R) (P.matVec q i)) =
          P.toBwenProblem.matVecR (fun j => ofRat (q j)) from funext fun i => by
        unfold BwenProblem.matVec BwenProblem.matVecR
        rw [ofRat_finSum]; exact finSumR_congr fun j => ofRat_mul (P.X i j) (q j)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (ofRat_half_pos (R := R)))
      rw [show ofRat (R := R) ((1 + μK) / 2) = ofRat (1 / 2) + ofRat (1 / 2) * ofRat μK by
        rw [← ofRat_mul, ← ofRat_add]
        exact congrArg ofRat (by
          rw [Rat.div_def (1 + μK), Rat.add_mul, Rat.one_mul,
            Rat.div_def (1 : Rat), Rat.one_mul, Rat.mul_comm]),
        right_distrib, mul_assoc, add_comm (ofRat (1 / 2) * normSqR (P.toBwenProblem.matVecR _))]
      exact add_le_add_left hmul _
    have hn1 := hc1 (fun j => ofRat (q j)) fun j =>
      ar_lt_of_lt_of_le (hq j).2 (minR_le_left δ1 δ2)
    have hn2 := hc2 (fun j => ofRat (q j)) fun j =>
      ar_lt_of_lt_of_le (hq j).2 (minR_le_right δ1 δ2)
    have ha1 := le_absR (Bfit.objR (fun j => ofRat (q j)) - Bfit.objR v)
    have ha2 := neg_le_absR (Bid.objR (fun j => ofRat (q j)) - Bid.objR v)
    have h2e : ε / ofRat 2 + ε / ofRat 2 = ε := by
      have h2ne : ofRat (R := R) 2 ≠ 0 := ar_ne_of_gt (ofRat_two_pos (R := R))
      rw [← ar_ofRat_two_mul, mul_comm, div_mul_cancel h2ne]
    rw [ar_neg_sub] at ha2
    have hlt1 : Bid.objR v < Bid.objR (fun j => ofRat (q j)) + ε / ofRat 2 := by
      rw [add_comm]; exact ar_sub_lt_iff.mp (ar_lt_of_le_of_lt ha2 hn2)
    have hlt2 : Bfit.objR (fun j => ofRat (q j)) < Bfit.objR v + ε / ofRat 2 := by
      rw [add_comm]; exact ar_sub_lt_iff.mp (ar_lt_of_le_of_lt ha1 hn1)
    have hlt3 := ar_lt_trans (ar_lt_of_lt_of_le hlt1 (add_le_add_right hratR _))
      (ar_add_lt_add_right hlt2 _)
    rwa [add_assoc, h2e] at hlt3
  rw [hidEq, hfitEq] at hleObj
  have hmul2 := mul_le_mul_of_nonneg_left hleObj (le_of_lt (ofRat_two_pos (R := R)))
  rw [left_distrib, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show ofRat (R := R) 2 * ofRat ((1 + μK) / 2) = ofRat 1 + ofRat μK by
      rw [← ofRat_mul, ← ofRat_add]
      exact congrArg ofRat (r_mul_div_cancel (by decide) (1 + μK)),
    show ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 by
      rw [← ofRat_mul]; exact congrArg ofRat r_two_mul_half,
    one_mul, one_mul, right_distrib, one_mul, add_comm (normSqR v)] at hmul2
  exact le_of_add_le_add_right hmul2
private theorem ofRat_two_mul_half_y {m : Nat} (y : RVec m) :
    ofRat (R := R) 2 * ofRat ((1 / 2) * normSq y) = ofRat (normSq y) := by
  rw [← ofRat_mul, ← Rat.mul_assoc, r_two_mul_half, Rat.one_mul]
private theorem penCoordR_nonneg_of_lam {m p : Nat} (P : L0BwenProb m p)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) (j : Fin p) (z : R) :
    (0 : R) ≤ P.toBwenProblem.penCoordR j z := by
  unfold BwenProblem.penCoordR
  have h1 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).1) (posPartR_nonneg z)
  have h2 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).2) (negPartR_nonneg z)
  have h3 := mul_nonneg (ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho j)
    (by decide : (0 : Rat) < 2))) (sq_nonneg z)
  exact ar_add_nonneg (ar_add_nonneg h1 h2) h3
/-- Shared L2-coercive sublevel bound in any `[ArchimedeanField R]`. -/
public theorem l0_leaf_coercive_l2_sublevel_R {m p : Nat} (P : L0BwenProb m p)
    (S : Fin p → Bool) {ρMin : Rat} (hρPos : 0 < ρMin)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) (hρS : ∀ j, S j = true → ρMin ≤ P.rho j)
    {β : Fin p → R} (hsupp : SupportedOnR S β)
    (hsub : P.toBwenProblem.objR β ≤ ofRat ((1 / 2) * normSq P.y)) :
    ofRat (R := R) ρMin * normSqR β ≤ ofRat (normSq P.y) ∧
    (∀ j : Fin p, sqR (β j) ≤ ofRat (normSq P.y / ρMin)) := by
  have hfit : (0 : R) ≤ ofRat (1 / 2) * normSqR (P.toBwenProblem.resR β) :=
    mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg _)
  have hl2 : ofRat (R := R) (ρMin / 2) * normSqR β ≤
      finSumR (fun j => P.toBwenProblem.penCoordR j (β j)) := by
    unfold normSqR; rw [← finSumR_mul_left]; refine finSumR_le fun j => ?_
    cases hSj : S j with
    | false =>
      rw [hsupp j hSj]; unfold BwenProblem.penCoordR posPartR negPartR sqR
      simp only [le_refl, ↓reduceIte, ar_neg_zero, mul_zero, add_zero]
    | true =>
      unfold BwenProblem.penCoordR
      have h1 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).1) (posPartR_nonneg (β j))
      have h2 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).2) (negPartR_nonneg (β j))
      have h3 := mul_le_mul_of_nonneg_right
        (ofRat_le (R := R) (rat_div_le_div_of_nonneg_right (hρS j hSj) (by decide : (0 : Rat) < 2)))
        (sq_nonneg (β j))
      exact le_trans h3 (ar_le_add_l (ar_add_nonneg h1 h2))
  unfold BwenProblem.objR at hsub
  have hmul2 := mul_le_mul_of_nonneg_left (le_trans hl2 (le_trans (ar_le_add_l hfit) hsub))
    (le_of_lt (ofRat_two_pos (R := R)))
  rw [← mul_assoc, show ofRat (R := R) 2 * ofRat (ρMin / 2) = ofRat ρMin by
      rw [← ofRat_mul, r_mul_div_cancel (by decide) ρMin],
    ofRat_two_mul_half_y] at hmul2
  refine ⟨hmul2, fun j => ?_⟩
  rw [ofRat_div (normSq P.y) ρMin (r_ne_gt hρPos), le_div_iff (ofRat_pos hρPos)]
  have hm := mul_le_mul_of_nonneg_left (finSumR_le_of_nonneg_single (fun k => sq_nonneg (β k)) j)
    (le_of_lt (ofRat_pos hρPos))
  unfold normSqR at hmul2; rw [mul_comm]; exact le_trans hm hmul2
/-- Shared RSC sublevel bound in any `[ArchimedeanField R]` (`ρ = 0` Pure BSS!). -/
public theorem l0_leaf_coercive_rsc_sublevel_R {m p K : Nat} (P : L0BwenProb m p)
    {μK : Rat} (hrsc : RestrictedStrongConvex P K μK)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) {S : Fin p → Bool} (hS : finCount S ≤ K)
    {β : Fin p → R} (hsupp : SupportedOnR S β)
    (hsub : P.toBwenProblem.objR β ≤ ofRat ((1 / 2) * normSq P.y)) :
    ofRat (R := R) μK * normSqR β ≤ normSqR (P.toBwenProblem.matVecR β) ∧
    normSqR (P.toBwenProblem.matVecR β) ≤ ofRat (4 * normSq P.y) ∧
    (∀ j : Fin p, sqR (β j) ≤ ofRat (4 * normSq P.y / μK)) := by
  have hpenNN : (0 : R) ≤ finSumR (fun k => P.toBwenProblem.penCoordR k (β k)) :=
    finSumR_nonneg fun k => penCoordR_nonneg_of_lam P hlamNN k (β k)
  unfold BwenProblem.objR at hsub
  have hresLe : normSqR (P.toBwenProblem.resR β) ≤ ofRat (normSq P.y) := by
    have h2 := mul_le_mul_of_nonneg_left (le_trans (ar_le_add_r hpenNN) hsub)
      (le_of_lt (ofRat_two_pos (R := R)))
    rw [← mul_assoc, show ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 by
        rw [← ofRat_mul]; exact congrArg ofRat r_two_mul_half,
      one_mul, ofRat_two_mul_half_y] at h2
    exact h2
  have hmvLe : normSqR (P.toBwenProblem.matVecR β) ≤ ofRat (4 * normSq P.y) := by
    have htri : normSqR (P.toBwenProblem.matVecR β) ≤
        ofRat 2 * ofRat (normSq P.y) + ofRat 2 * normSqR (P.toBwenProblem.resR β) := by
      rw [ofRat_normSq]; unfold normSqR BwenProblem.resR
      rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add]; refine finSumR_le fun i => ?_
      have hid := ar_sq_add_sq_sub (ofRat (R := R) (P.y i))
        (ofRat (R := R) (P.y i) - P.toBwenProblem.matVecR β i)
      rw [show ofRat (R := R) (P.y i) - (ofRat (R := R) (P.y i) - P.toBwenProblem.matVecR β i) =
          P.toBwenProblem.matVecR β i by
          simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
          rw [show ofRat (R := R) (P.y i) + (-ofRat (R := R) (P.y i) + P.toBwenProblem.matVecR β i)
              = (ofRat (R := R) (P.y i) + -ofRat (R := R) (P.y i)) + P.toBwenProblem.matVecR β i by
                ac_rfl,
            add_neg_cancel, zero_add]] at hid
      rw [← hid]; exact ar_le_add_l (sq_nonneg _)
    rw [show ofRat (R := R) (4 * normSq P.y) =
      ofRat 2 * ofRat (normSq P.y) + ofRat 2 * ofRat (normSq P.y) by
      rw [← ofRat_mul, ← ofRat_add]
      exact congrArg ofRat (by rw [← Rat.add_mul, r_two_add_two])]
    exact le_trans htri (add_le_add_left (mul_le_mul_of_nonneg_left hresLe
      (le_of_lt ofRat_two_pos)) _)
  have hrscR := (rsc_lift_to_archimedean (R := R) hrsc).2 S hS β hsupp
  refine ⟨hrscR, hmvLe, fun j => ?_⟩
  have hnsBd := le_trans hrscR hmvLe
  rw [ofRat_div (4 * normSq P.y) μK (r_ne_gt hrsc.1), le_div_iff (ofRat_pos hrsc.1)]
  have hm := mul_le_mul_of_nonneg_left (finSumR_le_of_nonneg_single (fun k => sq_nonneg (β k)) j)
    (le_of_lt (ofRat_pos hrsc.1))
  unfold normSqR at hnsBd; rw [mul_comm]; exact le_trans hm hnsBd
/-- **L1-Coercive Unbounded Leaf Minimizer in Box over ANY `[ArchimedeanField R]` (`<= std3`):** -/
public theorem l0_leaf_coercive_l1_in_box_R {m p : Nat} (P : L0BwenProb m p)
    (S : Fin p → Bool) {lamMin : Rat} (hlamPos : 0 < lamMin)
    (hlamS : ∀ j, S j = true → lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    {βstar : Fin p → R} (hsupp : SupportedOnR S βstar)
    (hmin : ∀ γ : Fin p → R, SupportedOnR S γ →
      P.toBwenProblem.objR βstar ≤ P.toBwenProblem.objR γ) :
    ∀ j : Fin p, absR (βstar j) ≤ ofRat (normSq P.y / (2 * lamMin)) := by
  have hsub : P.toBwenProblem.objR βstar ≤ ofRat ((1 / 2) * normSq P.y) := by
    rw [← objR_zero_eq P]; exact hmin (fun _ => 0) (fun _ _ => rfl)
  have hfit : (0 : R) ≤ ofRat (1 / 2) * normSqR (P.toBwenProblem.resR βstar) :=
    mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg _)
  have hl1 : ofRat (R := R) lamMin * finSumR (fun k => absR (βstar k)) ≤
      finSumR (fun k => P.toBwenProblem.penCoordR k (βstar k)) := by
    rw [← finSumR_mul_left]; refine finSumR_le fun k => ?_
    cases hSk : S k with
    | false =>
      rw [hsupp k hSk, absR_zero]; unfold BwenProblem.penCoordR posPartR negPartR sqR
      simp only [le_refl, ↓reduceIte, ar_neg_zero, mul_zero, add_zero]
    | true =>
      unfold BwenProblem.penCoordR
      have h1 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamS k hSk).1)
        (posPartR_nonneg (βstar k))
      have h2 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamS k hSk).2)
        (negPartR_nonneg (βstar k))
      have h3 := mul_nonneg (ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho k)
        (by decide : (0 : Rat) < 2))) (sq_nonneg (βstar k))
      rw [← posPartR_add_negPartR (βstar k), left_distrib]
      exact le_trans (ar_add_le_add h1 h2) (ar_le_add_r h3)
  unfold BwenProblem.objR at hsub
  have hmul2 := mul_le_mul_of_nonneg_left (le_trans hl1 (le_trans (ar_le_add_l hfit) hsub))
    (le_of_lt (ofRat_two_pos (R := R)))
  rw [← mul_assoc, ← ofRat_mul, ofRat_two_mul_half_y] at hmul2
  have h2lPos : 0 < 2 * lamMin := rat_mul_pos (by decide) hlamPos
  intro j; rw [ofRat_div (normSq P.y) (2 * lamMin) (r_ne_gt h2lPos), le_div_iff (ofRat_pos h2lPos)]
  have hsingle := finSumR_le_of_nonneg_single (fun k => absR_nonneg (βstar k)) j
  have hm := mul_le_mul_of_nonneg_left hsingle (le_of_lt (ofRat_pos (R := R) h2lPos))
  rw [mul_comm]; exact le_trans hm hmul2
/-- **L2-Coercive Unbounded Leaf Minimizer in Box over ANY `[ArchimedeanField R]` (`<= std3`):** -/
public theorem l0_leaf_coercive_l2_in_box_R {m p : Nat} (P : L0BwenProb m p) (S : Fin p → Bool)
    {ρMin B : Rat} (hρPos : 0 < ρMin) (hB0 : 0 ≤ B) (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (hρS : ∀ j, S j = true → ρMin ≤ P.rho j) {βstar : Fin p → R} (hsupp : SupportedOnR S βstar)
    (hmin : ∀ γ : Fin p → R, SupportedOnR S γ →
      P.toBwenProblem.objR βstar ≤ P.toBwenProblem.objR γ) :
    ofRat (R := R) ρMin * normSqR βstar ≤ ofRat (normSq P.y) ∧
    (∀ j : Fin p, sqR (βstar j) ≤ ofRat (normSq P.y / ρMin)) ∧
    (normSq P.y / ρMin ≤ ratSq B → ∀ j : Fin p, absR (βstar j) ≤ ofRat B) ∧
    (0 < B → normSq P.y / ρMin < ratSq B → ∀ j : Fin p, absR (βstar j) < ofRat B) := by
  have ⟨hns, hcoord⟩ := l0_leaf_coercive_l2_sublevel_R P S hρPos hlamNN hρS hsupp
    (by rw [← objR_zero_eq P]; exact hmin (fun _ => 0) (fun _ _ => rfl))
  exact ⟨hns, hcoord, fun hle j => (absR_box_of_sq_le hB0 (hcoord j)).1 hle,
    fun hBpos hlt j => (absR_box_of_sq_le hB0 (hcoord j)).2 hBpos hlt⟩
/-- **Sharp RSC Unbounded Leaf Minimizer in Box over ANY `[ArchimedeanField R]` (`<= std3`):**
Even at `∀ j, P.rho j = 0`, under `RestrictedStrongConvex P K μK`, ANY unbounded leaf minimizer
`β*` on `|S| ≤ K` satisfies `ofRat μK * ‖β*‖₂² ≤ ‖X β*‖₂² ≤ ofRat ‖y‖₂²`. -/
public theorem l0_leaf_coercive_rsc_in_box_R {m p K : Nat} (P : L0BwenProb m p)
    {μK B : Rat} (hrsc : RestrictedStrongConvex P K μK) (hB0 : 0 ≤ B)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) {S : Fin p → Bool} (hS : finCount S ≤ K)
    {βstar : Fin p → R} (hsupp : SupportedOnR S βstar)
    (hmin : ∀ γ : Fin p → R, SupportedOnR S γ →
      P.toBwenProblem.objR βstar ≤ P.toBwenProblem.objR γ) :
    ofRat (R := R) μK * normSqR βstar ≤ normSqR (P.toBwenProblem.matVecR βstar) ∧
    normSqR (P.toBwenProblem.matVecR βstar) ≤ ofRat (normSq P.y) ∧
    (∀ j : Fin p, sqR (βstar j) ≤ ofRat (normSq P.y / μK)) ∧
    (normSq P.y / μK ≤ ratSq B → ∀ j : Fin p, absR (βstar j) ≤ ofRat B) ∧
    (0 < B → normSq P.y / μK < ratSq B → ∀ j : Fin p, absR (βstar j) < ofRat B) := by
  let yR : Fin m → R := fun i => ofRat (P.toBwenProblem.y i)
  let A : R := normSqR (P.toBwenProblem.matVecR βstar)
  let D : R := dotR yR (P.toBwenProblem.matVecR βstar)
  have hpen_scale : ∀ (t : R), 0 ≤ t → t ≤ ofRat 1 →
      finSumR (fun j => P.toBwenProblem.penCoordR j (t * βstar j)) ≤
        finSumR (fun j => P.toBwenProblem.penCoordR j (βstar j)) := fun t ht0 ht1 =>
    finSumR_le fun j => by
      unfold BwenProblem.penCoordR
      rw [asym_l1_decomp, asym_l1_decomp, absR_mul, absR_of_nonneg ht0]
      have hnn1 : 0 ≤ ofRat (R := R) (P.lamPos j) * posPartR (βstar j) +
          ofRat (P.lamNeg j) * negPartR (βstar j) := by
        have h1 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).1) (posPartR_nonneg (βstar j))
        have h2 := mul_nonneg (ofRat_nonneg (R := R) (hlamNN j).2) (negPartR_nonneg (βstar j))
        exact ar_add_nonneg h1 h2
      rw [asym_l1_decomp] at hnn1; have h1 := mul_le_mul_of_nonneg_right ht1 hnn1
      rw [one_mul, left_distrib] at h1
      have ht2 : sqR t ≤ ofRat 1 := by
        unfold sqR; have h := mul_le_mul_of_nonneg_left ht1 ht0; rw [mul_one] at h
        exact le_trans h ht1
      have h2 := mul_le_mul_of_nonneg_right ht2 (mul_nonneg
        (ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)))
        (sq_nonneg (βstar j)))
      rw [one_mul] at h2
      rw [show (ofRat (R := R) (P.lamPos j) + ofRat (P.lamNeg j)) / ofRat 2 * (t * absR (βstar j)) +
            (ofRat (P.lamPos j) - ofRat (P.lamNeg j)) / ofRat 2 * (t * βstar j) =
          t * ((ofRat (P.lamPos j) + ofRat (P.lamNeg j)) / ofRat 2 * absR (βstar j)) +
            t * ((ofRat (P.lamPos j) - ofRat (P.lamNeg j)) / ofRat 2 * βstar j) by ac_rfl,
        show sqR (t * βstar j) = sqR t * sqR (βstar j) by unfold sqR; ac_rfl,
        show ofRat (R := R) (P.rho j / 2) * (sqR t * sqR (βstar j)) =
          sqR t * (ofRat (P.rho j / 2) * sqR (βstar j)) by ac_rfl]
      exact ar_add_le_add h1 h2
  have hfit_scale : ∀ t : R, normSqR (P.toBwenProblem.resR (fun j => t * βstar j)) -
      normSqR (P.toBwenProblem.resR βstar) = (ofRat 1 - t) * (ofRat 2 * D - (ofRat 1 + t) * A) :=
    fun t => by
      have hmv : ∀ i : Fin m, P.toBwenProblem.matVecR (fun j => t * βstar j) i =
          t * P.toBwenProblem.matVecR βstar i := fun _ => by
        unfold BwenProblem.matVecR; rw [← finSumR_mul_left]
        exact finSumR_congr fun _ => by dsimp only; ac_rfl
      dsimp only [A, D, yR]; unfold normSqR dotR BwenProblem.resR
      rw [← finSumR_sub, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_sub, ← finSumR_mul_left]
      refine finSumR_congr fun i => ?_; rw [hmv i]
      let yi := ofRat (R := R) (P.toBwenProblem.y i); let ui := P.toBwenProblem.matVecR βstar i
      change sqR (yi - t * ui) - sqR (yi - ui) =
        (ofRat 1 - t) * (ofRat 2 * (yi * ui) - (ofRat 1 + t) * sqR ui)
      rw [ar_sq_sub, ar_sq_sub, ar_mul_sub, ar_sub_mul, one_mul, ← mul_assoc (ofRat 1 - t),
        ← ar_sq_sub_sq, show sqR (ofRat (R := R) 1) = ofRat 1 from one_mul _, ar_sub_mul, one_mul,
        show sqR (t * ui) = sqR t * sqR ui by unfold sqR; ac_rfl,
        show ofRat (R := R) 2 * yi * (t * ui) = t * (ofRat 2 * (yi * ui)) by ac_rfl,
        show ofRat (R := R) 2 * yi * ui = ofRat 2 * (yi * ui) by ac_rfl]
      simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
      rw [show sqR yi + -(t * (ofRat 2 * (yi * ui))) + sqR t * sqR ui +
            (-sqR yi + ofRat 2 * (yi * ui) + -sqR ui) =
          (sqR yi + -sqR yi) +
            (ofRat 2 * (yi * ui) + -(t * (ofRat 2 * (yi * ui))) + (-sqR ui + sqR t * sqR ui)) by
            ac_rfl,
        add_neg_cancel, zero_add]
  have hA_le_D : A ≤ D := by
    by_cases hle : A ≤ D
    · exact hle
    · exfalso
      have hDA : D < A := ar_lt_of_not_le hle
      have hA_pos : 0 < A := by
        have hAnn : 0 ≤ A := normSqR_nonneg _; by_cases h0 : A = 0
        · exfalso
          have hmv0 : ∀ i : Fin m, P.toBwenProblem.matVecR βstar i = 0 := fun i =>
            sqR_eq_zero_iff.mp (by
              have h1 := finSumR_le_of_nonneg_single
                (fun k => sq_nonneg (P.toBwenProblem.matVecR βstar k)) i
              have h2 := sq_nonneg (P.toBwenProblem.matVecR βstar i)
              dsimp only [A] at h0; unfold normSqR at h0
              exact le_antisymm (by rw [← h0]; exact h1) h2)
          have hD0 : D = 0 := by
            dsimp only [D]; unfold dotR
            rw [finSumR_congr (g := fun _ => (0 : R)) (fun i => by rw [hmv0 i, mul_zero]),
              finSumR_zero]
          exact hle (by rw [h0, hD0]; exact le_refl 0)
        · exact ar_lt_of_not_le fun hge => h0 (le_antisymm hge hAnn)
      let t : R := maxR 0 (D / A); have ht0 : 0 ≤ t := le_maxR_left 0 _
      have ht_lt1 : t < ofRat 1 := maxR_lt zero_lt_one ((div_lt_iff hA_pos).mpr (by
        rwa [one_mul]))
      have hopt := hmin (fun j => t * βstar j)
        (fun j hj => by dsimp only; rw [hsupp j hj, mul_zero])
      have hpen := hpen_scale t ht0 (le_of_lt ht_lt1); have hfit := hfit_scale t
      have h2d : ofRat 2 * D - (ofRat 1 + t) * A < 0 := by
        by_cases hD0 : (0 : R) ≤ D / A
        · rw [show t = D / A by dsimp only [t]; unfold maxR; simp [hD0], right_distrib, one_mul,
            div_mul_cancel (ar_ne_of_gt hA_pos), ar_ofRat_two_mul]
          exact ar_sub_lt_iff.mpr (by rw [zero_add]; exact ar_add_lt_add_right hDA D)
        · have hDneg : D < 0 := by
            by_cases h : 0 ≤ D
            · exact absurd (div_nonneg h hA_pos) hD0
            · exact ar_lt_of_not_le h
          rw [show t = 0 by dsimp only [t]; unfold maxR; simp [hD0], add_zero, one_mul,
            ar_ofRat_two_mul]
          have hDD : D + D < 0 := by
            have h := ar_add_lt_add hDneg hDneg; rwa [zero_add] at h
          exact ar_sub_lt_iff.mpr (by rw [zero_add]; exact ar_lt_trans hDD hA_pos)
      have hneg_fit : (ofRat 1 - t) * (ofRat 2 * D - (ofRat 1 + t) * A) < 0 := by
        have hm := mul_pos (ar_sub_pos ht_lt1) (ar_neg_pos h2d)
        rw [mul_neg] at hm; exact ar_lt_zero_of_neg_pos hm
      have hhalf_lt := mul_lt_mul_of_pos_left hneg_fit (ofRat_half_pos (R := R))
      rw [← hfit, mul_zero, ar_mul_sub] at hhalf_lt
      have hfit_lt : ofRat (1 / 2) * normSqR (P.toBwenProblem.resR (fun j => t * βstar j)) <
          ofRat (1 / 2) * normSqR (P.toBwenProblem.resR βstar) := by
        have h := ar_sub_lt_iff.mp hhalf_lt; rwa [zero_add] at h
      unfold BwenProblem.objR at hopt
      have hobj_lt := ar_lt_of_lt_of_le (ar_add_lt_add_right hfit_lt _) (add_le_add_left hpen _)
      exact ar_not_le hobj_lt hopt
  have hA_le_y : A ≤ ofRat (normSq P.y) := by
    rw [ofRat_normSq]; by_cases h0 : A = 0
    · rw [h0]; exact normSqR_nonneg _
    · have hApos : 0 < A := ar_lt_of_not_le fun hle => h0 (le_antisymm hle (normSqR_nonneg _))
      have hsq : A * A ≤ D * D := by
        have h1 := mul_le_mul_of_nonneg_left hA_le_D (le_of_lt hApos)
        have h2 := mul_le_mul_of_nonneg_right hA_le_D (le_trans (le_of_lt hApos) hA_le_D)
        exact le_trans h1 h2
      have hcs := cauchy_schwarz_sqR yR (P.toBwenProblem.matVecR βstar)
      unfold sqR at hcs; dsimp only [A, D, yR] at hsq hcs ⊢
      have hmul : A * A ≤ normSqR yR * A := le_trans hsq hcs
      by_cases hle : A ≤ normSqR yR
      · exact hle
      · exfalso; exact ar_not_le (mul_lt_mul_of_pos_right (ar_lt_of_not_le hle) hApos) hmul
  have hrscR := (rsc_lift_to_archimedean (R := R) hrsc).2 S hS βstar hsupp
  have hcoord : ∀ j : Fin p, sqR (βstar j) ≤ ofRat (R := R) (normSq P.y / μK) := fun j => by
    rw [ofRat_div (normSq P.y) μK (r_ne_gt hrsc.1), le_div_iff (ofRat_pos hrsc.1)]
    have hns : ofRat (R := R) μK * normSqR βstar ≤ ofRat (normSq P.y) := le_trans hrscR hA_le_y
    have hsingle := finSumR_le_of_nonneg_single (fun k => sq_nonneg (βstar k)) j
    have hm := mul_le_mul_of_nonneg_left hsingle (le_of_lt (ofRat_pos hrsc.1))
    unfold normSqR at hns; rw [mul_comm]; exact le_trans hm hns
  exact ⟨hrscR, hA_le_y, hcoord,
    fun hle j => (absR_box_of_sq_le hB0 (hcoord j)).1 hle,
    fun hBpos hlt j => (absR_box_of_sq_le hB0 (hcoord j)).2 hBpos hlt⟩
/-- **Unbounded `[-∞, +∞]` Leaf Optimality Lift (L2 Case, Zero Minimizer Existence):** -/
public theorem l0_leaf_coercive_l2_unbounded_opt_R {m p : Nat} (P : L0BwenProb m p)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) {ρMin B tol : Rat}
    (hρPos : 0 < ρMin) (hB0 : 0 ≤ B) (hBsq : normSq P.y / ρMin ≤ ratSq B)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) (hρS : ∀ j, a j = .fixed1 → ρMin ≤ P.rho j)
    (hBoxWide : ∀ j, a j = .fixed1 → P.lo j ≤ -B ∧ B ≤ P.hi j) {βOut : RVec p}
    (hrat : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βOut - (leafBwenProb P a).obj γ ≤ tol) :
    ∀ β' : Fin p → R, SupportedOnR (leafSupportMask a) β' →
      P.toBwenProblem.objR (fun j => ofRat (βOut j)) - P.toBwenProblem.objR β' ≤ ofRat tol :=
  leaf_unbounded_opt_of_sublevel_box_R P a hleaf hB0 hBoxWide hrat fun _ hsupp hsub j =>
    le_trans ((l0_leaf_coercive_l2_sublevel_R P (leafSupportMask a) hρPos hlamNN
      (fun k hk => hρS k (by unfold leafSupportMask at hk; simpa using hk)) hsupp hsub).2 j)
      (ofRat_le hBsq)
/-- **Unbounded `[-∞, +∞]` Leaf Optimality Lift (Pure-BSS RSC Case):** -/
public theorem l0_leaf_coercive_rsc_unbounded_opt_R {m p K : Nat} (P : L0BwenProb m p)
    {μK B tol : Rat} (hrsc : RestrictedStrongConvex P K μK) (hB0 : 0 ≤ B)
    (hBsq : 4 * normSq P.y / μK ≤ ratSq B) (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (hBoxWide : ∀ j, a j = .fixed1 → P.lo j ≤ -B ∧ B ≤ P.hi j) {βOut : RVec p}
    (hrat : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj βOut - (leafBwenProb P a).obj γ ≤ tol) :
    ∀ β' : Fin p → R, SupportedOnR (leafSupportMask a) β' →
      P.toBwenProblem.objR (fun j => ofRat (βOut j)) - P.toBwenProblem.objR β' ≤ ofRat tol :=
  leaf_unbounded_opt_of_sublevel_box_R P a hleaf hB0 hBoxWide hrat fun _ hsupp hsub j =>
    le_trans ((l0_leaf_coercive_rsc_sublevel_R P hrsc hlamNN hcard hsupp hsub).2.2 j)
      (ofRat_le hBsq)
end
end ArchCoercive

/-! ## 5. Exact `Rat` Specializations of Coercive Unbounded-Box Leaf Theorems -/
public section
private theorem objR_rat_eq {m p : Nat} (P : L0BwenProb m p) (β : RVec p) :
    P.toBwenProblem.objR (R := Rat) β = bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho β :=
  P.toBwenProblem.objR_ofRat (R := Rat) β
private theorem absR_rat (x : Rat) : absR x = x.abs := (ofRat_abs (R := Rat) x).symm
private theorem sqR_rat (x : Rat) : sqR x = ratSq x := (ofRat_sq (R := Rat) x).symm
private theorem normSqR_rat {n : Nat} (u : RVec n) : normSqR u = normSq u :=
  (ofRat_normSq (R := Rat) u).symm
private theorem matVecR_rat {m p : Nat} (P : L0BwenProb m p) (β : RVec p) :
    P.toBwenProblem.matVecR (R := Rat) β = P.matVec β :=
  funext fun _ => by unfold BwenProblem.matVecR BwenProblem.matVec; exact (ofRat_finSum _).symm
/-- **L1-Coercive Leaf Minimizer in Box over `Rat` (`<= std3`):** -/
public theorem l0_leaf_coercive_l1_in_box {m p : Nat} (P : L0BwenProb m p) (S : Fin p → Bool)
    {lamMin : Rat} (hlamPos : 0 < lamMin)
    (hlamS : ∀ j, S j = true → lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j)
    {βstar : RVec p} (hsupp : SupportedOn S βstar)
    (hmin : ∀ γ : RVec p, SupportedOn S γ →
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ) :
    ∀ j : Fin p, (βstar j).abs ≤ normSq P.y / (2 * lamMin) := fun j => by
  have h := l0_leaf_coercive_l1_in_box_R (R := Rat) P S hlamPos hlamS hsupp (fun γ hγ => by
    rw [objR_rat_eq, objR_rat_eq]; exact hmin γ hγ) j
  rwa [absR_rat] at h
/-- Direct full-support composition with `CoerciveSublevel.{l1,l2}_coercive_opt_in_box`. -/
public theorem l0_coercive_full_opt_in_box {m p : Nat} (P : L0BwenProb m p) {βstar : RVec p}
    (hmin : ∀ γ : RVec p, bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ) :
    (∀ lamMin : Rat, 0 < lamMin → (∀ j, lamMin ≤ P.lamPos j ∧ lamMin ≤ P.lamNeg j) →
      ∀ j : Fin p, (βstar j).abs ≤ normSq P.y / (2 * lamMin)) ∧
    (∀ rhoMin M : Rat, 0 < rhoMin → (∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) →
      (∀ j, rhoMin ≤ P.rho j) → 0 ≤ M → normSq P.y ≤ rhoMin * ratSq M →
      ∀ j : Fin p, (βstar j).abs ≤ M) :=
  ⟨fun _ hlp hlam => l1_coercive_opt_in_box P.X P.y P.lamPos P.lamNeg P.rho hlp hlam P.hrho hmin,
   fun _ _ hrp hlam hrho hM0 hMsq =>
     l2_coercive_opt_in_box P.X P.y P.lamPos P.lamNeg P.rho hrp hlam hrho hM0 hMsq hmin⟩
/-- **L2-Coercive Leaf Minimizer in Box over `Rat` (`l0_leaf_coercive_l2_in_box`, `<= std3`):** -/
public theorem l0_leaf_coercive_l2_in_box {m p : Nat} (P : L0BwenProb m p) (S : Fin p → Bool)
    {ρMin B : Rat} (hρPos : 0 < ρMin) (hB0 : 0 ≤ B) (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    (hρS : ∀ j, S j = true → ρMin ≤ P.rho j) {βstar : RVec p} (hsupp : SupportedOn S βstar)
    (hmin : ∀ γ : RVec p, SupportedOn S γ →
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ) :
    let F0 := bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho (fun _ => 0)
    normSq βstar ≤ 2 * F0 / ρMin ∧ (∀ j : Fin p, ratSq (βstar j) ≤ 2 * F0 / ρMin) ∧
    (2 * F0 / ρMin ≤ ratSq B → ∀ j : Fin p, (βstar j).abs ≤ B) ∧
    (0 < B → 2 * F0 / ρMin < ratSq B → ∀ j : Fin p, (βstar j).abs < B) := by
  intro F0
  have hF0 : 2 * F0 = normSq P.y := by
    dsimp only [F0]; rw [bwenUnconstrainedObj_zero, ← Rat.mul_assoc, r_two_mul_half, Rat.one_mul]
  have h := l0_leaf_coercive_l2_in_box_R (R := Rat) P S hρPos hB0 hlamNN hρS hsupp (fun γ hγ => by
    rw [objR_rat_eq, objR_rat_eq]; exact hmin γ hγ)
  have hnsR : normSq βstar ≤ normSq P.y / ρMin := by
    rw [rat_le_div_iff hρPos]; have h1 := h.1; rw [normSqR_rat] at h1
    change ρMin * normSq βstar ≤ normSq P.y at h1; rwa [Rat.mul_comm] at h1
  rw [hF0]; exact ⟨hnsR, fun j => by have := h.2.1 j; rwa [sqR_rat] at this,
    fun hle j => by have := h.2.2.1 hle j; rwa [absR_rat] at this,
    fun hBpos hlt j => by have := h.2.2.2 hBpos hlt j; rwa [absR_rat] at this⟩
/-- **RSC Sublevel-Set Box Bound over `Rat` (`ρ = 0`, `<= std3`):** -/
public theorem l0_leaf_coercive_rsc_sublevel_in_box {m p K : Nat} (P : L0BwenProb m p) {μK : Rat}
    (hrsc : RestrictedStrongConvex P K μK) (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    {S : Fin p → Bool} (hS : finCount S ≤ K) {β : RVec p} (hsupp : SupportedOn S β)
    (hsub : bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho β ≤ (1 / 2) * normSq P.y) :
    μK * normSq β ≤ normSq (P.matVec β) ∧ normSq (P.matVec β) ≤ 4 * normSq P.y ∧
    (∀ j : Fin p, ratSq (β j) ≤ 4 * normSq P.y / μK) := by
  have h := l0_leaf_coercive_rsc_sublevel_R (R := Rat) P hrsc hlamNN hS hsupp
    (by rw [objR_rat_eq]; exact hsub)
  have h1 := h.1; have h2 := h.2.1
  rw [matVecR_rat, normSqR_rat, normSqR_rat] at h1; rw [matVecR_rat, normSqR_rat] at h2
  exact ⟨h1, h2, fun j => by have := h.2.2 j; rwa [sqR_rat] at this⟩
/-- **Sharp RSC Unbounded Leaf Minimizer (`l0_leaf_coercive_rsc_in_box`, `<= std3`):** -/
public theorem l0_leaf_coercive_rsc_in_box {m p K : Nat} (P : L0BwenProb m p)
    {μK B : Rat} (hrsc : RestrictedStrongConvex P K μK) (hB0 : 0 ≤ B)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j) {S : Fin p → Bool} (hS : finCount S ≤ K)
    {βstar : RVec p} (hsupp : SupportedOn S βstar)
    (hmin : ∀ γ : RVec p, SupportedOn S γ →
      bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho βstar ≤
        bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho γ) :
    let F0 := bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho (fun _ => 0)
    μK * normSq βstar ≤ normSq (P.matVec βstar) ∧ normSq (P.matVec βstar) ≤ normSq P.y ∧
    (∀ j : Fin p, ratSq (βstar j) ≤ 2 * F0 / μK) ∧
    (2 * F0 / μK ≤ ratSq B → ∀ j : Fin p, (βstar j).abs ≤ B) ∧
    (0 < B → 2 * F0 / μK < ratSq B → ∀ j : Fin p, (βstar j).abs < B) := by
  intro F0
  have hF0 : 2 * F0 = normSq P.y := by
    dsimp only [F0]; rw [bwenUnconstrainedObj_zero, ← Rat.mul_assoc, r_two_mul_half, Rat.one_mul]
  have h := l0_leaf_coercive_rsc_in_box_R (R := Rat) P hrsc hB0 hlamNN hS hsupp (fun γ hγ => by
    rw [objR_rat_eq, objR_rat_eq]; exact hmin γ hγ)
  have h1 := h.1; have h2 := h.2.1
  rw [matVecR_rat, normSqR_rat, normSqR_rat] at h1; rw [matVecR_rat, normSqR_rat] at h2; rw [hF0]
  exact ⟨h1, h2, fun j => by have := h.2.2.1 j; rwa [sqR_rat] at this,
    fun hle j => by have := h.2.2.2.1 hle j; rwa [absR_rat] at this,
    fun hBpos hlt j => by have := h.2.2.2.2 hBpos hlt j; rwa [absR_rat] at this⟩
end

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/
#assert_std3 rsc_colSq_ge_mu
#assert_std3 l0_rsc_leaf_strongly_convex
#assert_std3 l0_rsc_leaf_quadratic_growth
#assert_std3 normSq_matVec_le_of_supportedOn
#assert_std3 rsc_corr_diff_sq_le
#assert_std3 l0_rsc_virtual_target_gap_le
#assert_std3 l0_rsc_ccd_cycle_contraction
#assert_std3 rscCycleFactorQ_bounds
#assert_std3 l0_rsc_ccd_log_iters_hit
#assert_std3 l0_rsc_leaf_dualGap_le_of_primal_err
#assert_std3 l0_rsc_leaf_dual_gap_closes
#assert_std3 l0_rsc_leaf_ccd_dual_gap_closes
#assert_std3 bwen_leaf_primal_subopt_to_dual_gap_K
#assert_std3 bwen_leaf_dualObj_sub_le_of_res_err_K
#assert_std3 l0LeafIterBoundK_hit
#assert_std3 l0_leaf_gap_closes_K
#assert_std3 rsc_lift_to_archimedean
#assert_std3 l0_leaf_coercive_l2_sublevel_R
#assert_std3 l0_leaf_coercive_rsc_sublevel_R
#assert_std3 l0_leaf_coercive_l1_in_box_R
#assert_std3 l0_leaf_coercive_l2_in_box_R
#assert_std3 l0_leaf_coercive_rsc_in_box_R
#assert_std3 l0_leaf_coercive_l2_unbounded_opt_R
#assert_std3 l0_leaf_coercive_rsc_unbounded_opt_R
#assert_std3 l0_leaf_coercive_l1_in_box
#assert_std3 l0_coercive_full_opt_in_box
#assert_std3 l0_leaf_coercive_l2_in_box
#assert_std3 l0_leaf_coercive_rsc_sublevel_in_box
#assert_std3 l0_leaf_coercive_rsc_in_box

end LeanQbe.T.Examples.NumOpt.Spec
