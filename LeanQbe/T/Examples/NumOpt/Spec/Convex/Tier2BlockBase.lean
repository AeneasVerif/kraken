/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Wire
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
public import LeanQbe.T.Examples.NumOpt.Interval.Float64Rat
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Tier2BlockConvergence`: Disjoint-Block Perturbed CD Contraction (`<= std3`)

Zero-Mathlib (`Init`/`Rat` only, `<= std3`) finite-precision convergence theory generalizing
`BwenConvergence.perturbed_ccd_cycle_contraction` (`ρMin > 0`) from scalar Tier-1 coordinates
to arbitrary disjoint Tier-2 blocks (`BWEN`, `ELITIST`, `GROUP_SGL`) with arbitrary extended
box constraints (`Option Rat`, covering BOTH finite boxes and unconstrained problems):

1. **Extended `Option Rat` Clamping & 1D Optimality (`scalar_optClamped_soft_excess`):**
   Exact quadratic excess for finite, half-infinite, and unconstrained 1D soft-thresholding.
2. **Unified `UnifiedProb` Objective Expansion, Coercivity, & Minkowski `NormBounds`:**
   - Global quadratic expansion `unifiedObj_sub_expansion`.
   - Sublevel coercivity `abs_le_of_unifiedObj_le`
     (`P.unifiedObj β s ≤ (ρMin/2) M_β² → |β_j| ≤ M_β`).
   - Pure-`Rat` Minkowski norm bound `normBounds_add_l1` (zero `Real.sqrt`!).
   - Global objective transfer bound `unifiedObj_sub_le_of_coord_err`.
3. **Elitist / BWEN Block Exact Coordinate Descent Theory (`elitist_coord_quadratic_excess`,
   `elitist_coord_subgrad_lower`, `elitist_coord_obj_lipschitz_excess`).**
4. **Group-SGL Exact Rational Proximal-Gradient & Bisection Theory (Zero `Real.sqrt`!):**
   - Monotonicity, universal sublinearity (`sglProxCoord_sublinear`), and global Lipschitzness
     (`sglProxCoord_lipschitz`) of `x_j(t)` across ALL boxes (`0 ∈ Box` and `0 ∉ Box`).
   - Exact `k`-step rational bisection `sglRatBisect` producing virtual targets `w_g = x(b_k)`
     with exact `NormBounds` witness `s_w = b_k` and optimality slack `2 * gw * T0 / 2^k`
     (`sgl_virtual_target_quadratic_excess`), plus Frobenius majorization (`sgl_majorization_quad`).
   - Exact closed-form equivalence for unconstrained uniform-`ρ` Group/SGL (`sgl_unb_target_close`).
5. **Master Theorem (`perturbed_tier2_block_cycle_contraction`):**
   Combines disjoint block subgradient bounds + path descent + `ρMin > 0` strong convexity into
   non-accumulating geometric contraction with constant floor across ALL three block kinds!
6. **Static A Priori Regime (`Tier2BlockRegime`) & Computable Iteration Bound
   (`tier2CodeIterBound`, `tier2CodeIterBound_hit`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_le_of_not_le {a b : Rat} (h : ¬(a ≤ b)) : b ≤ a := Rat.le_of_lt (Rat.not_le.mp h)
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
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
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le (Rat.le_refl (a := a)) hb
  rwa [r_sub_zero] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_eq_sub_sub (a b c : Rat) : a - b = (a - c) - (b - c) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a + -c + (-b + c) = a + -b + (c + -c) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_one_div_mul_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) :
    1 / d * (d * x) = x := by
  rw [← Rat.mul_assoc, r_div_mul_cancel hd, Rat.one_mul]
private theorem r_zero_div (d : Rat) : (0 : Rat) / d = 0 := by
  rw [Rat.div_def, Rat.zero_mul]
private theorem r_add_div (a b d : Rat) : (a + b) / d = a / d + b / d := by
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
private theorem r_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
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
private theorem r_sq_sub_expand (r d : Rat) :
    (r - d) * (r - d) - r * r = d * d + (-2) * (d * r) := by
  have h := r_sq_sub r d; unfold ratSq at h; rw [h]
  simp only [Rat.sub_eq_add_neg, Rat.neg_mul]
  rw [show r * r + -(2 * r * d) + d * d + -(r * r) =
      (r * r + -(r * r)) + (d * d + -(2 * (d * r))) by ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add]
private theorem r_half_sq_sub (w a b : Rat) :
    (w / 2) * ratSq a - (w / 2) * ratSq b = (w / 2) * ratSq (a - b) + w * b * (a - b) := by
  rw [r_sq_sub, Rat.mul_add, r_mul_sub, r_mul_sub,
    show (w / 2) * (2 * a * b) = (w / 2 * 2) * (a * b) by ac_rfl, r_div_two_mul_two]
  unfold ratSq
  simp only [Rat.sub_eq_add_neg]
  have h2 : (w / 2) * (b * b) + (w / 2) * (b * b) = w * (b * b) := by
    rw [← r_two_mul, show 2 * ((w / 2) * (b * b)) = (w / 2 * 2) * (b * b) by ac_rfl,
      r_div_two_mul_two]
  rw [show (w / 2) * (a * a) + -(w * (a * b)) + (w / 2) * (b * b) + (w * b * a + -(w * b * b)) =
      (w / 2) * (a * a) + (w / 2) * (b * b) + (-(w * (a * b)) + w * b * a) + -(w * (b * b)) by
      ac_rfl,
    show -(w * (a * b)) + w * b * a = -(w * (a * b)) + w * (a * b) by ac_rfl,
    Rat.neg_add_cancel, Rat.add_zero, ← h2, Rat.neg_add,
    show (w / 2) * (a * a) + (w / 2) * (b * b) + (-((w / 2) * (b * b)) + -((w / 2) * (b * b))) =
      (w / 2) * (a * a) + ((w / 2) * (b * b) + -((w / 2) * (b * b))) + -((w / 2) * (b * b)) by
      ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem r_lt_add_one (a : Rat) : a < a + 1 := by
  have h : (0 : Rat) < 1 := by decide
  exact Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := -a) hle
    rwa [Rat.add_comm a 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1)
private theorem r_sub_one_lt (a : Rat) : a - 1 < a := by
  have h := r_lt_add_one (a - 1); rwa [r_sub_add_cancel] at h
private theorem r_abs_sub_le_of_between {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a).abs ≤ (c - a).abs := by
  have hnn : 0 ≤ b - a := r_sub_nn h1
  rw [rat_abs_eq (b - a), ite_eq_left hnn]
  exact r_tr (r_sub_le h2 Rat.le_refl) (rat_le_abs (c - a))
private theorem r_abs_sub_le_of_between_r {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (c - b).abs ≤ (c - a).abs := by
  have hnn : 0 ≤ c - b := r_sub_nn h2
  rw [rat_abs_eq (c - b), ite_eq_left hnn]
  exact r_tr (r_sub_le Rat.le_refl h1) (rat_le_abs (c - a))
private theorem r_penCoord_sub_decomp (P : UnifiedProb) (j : Fin P.p) (z t : Rat) :
    P.penCoord j z - P.penCoord j t =
      ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
       (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t)) +
      (P.rho j / 2) * ratSq (z - t) + P.rho j * t * (z - t) := by
  unfold UnifiedProb.penCoord
  rw [r_add_sub_add, r_half_sq_sub, ← Rat.add_assoc]

/-! ## 1. Extended `Option Rat` Clamping & 1D Optimality -/

/-- Extended rational clamping onto `[lo, hi]` where `none` denotes `-∞` / `+∞`. -/
@[expose] public def optClamp (lo hi : Option Rat) (x : Rat) : Rat :=
  let x1 := match lo with | some l => if x < l then l else x | none => x
  match hi with | some h => if h < x1 then h else x1 | none => x1

/-- Extended zero-clamped baseline `optClamp (P.lo j) (P.hi j) 0`. -/
@[expose] public def optZeroClamp (P : UnifiedProb) : RVec P.p :=
  fun j => optClamp (P.lo j) (P.hi j) 0

public section

theorem optClamp_sat {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) (x : Rat) :
    loSat lo (optClamp lo hi x) ∧ hiSat hi (optClamp lo hi x) := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨trivial, trivial⟩
    | some h =>
      unfold optClamp loSat hiSat; dsimp only
      split
      · exact ⟨trivial, Rat.le_refl⟩
      · rename_i hnot; exact ⟨trivial, Rat.not_lt.mp hnot⟩
  | some l =>
    cases hi with
    | none =>
      unfold optClamp loSat hiSat; dsimp only
      split
      · exact ⟨Rat.le_refl, trivial⟩
      · rename_i hnot; exact ⟨Rat.not_lt.mp hnot, trivial⟩
    | some h =>
      unfold optBoundLe at hbox
      have hle : l ≤ h := of_decide_eq_true hbox
      unfold optClamp loSat hiSat; dsimp only
      let x1 := if x < l then l else x
      have hl1 : l ≤ x1 := by
        dsimp only [x1]; split
        · exact Rat.le_refl
        · rename_i hnot; exact Rat.not_lt.mp hnot
      change l ≤ (if h < x1 then h else x1) ∧ (if h < x1 then h else x1) ≤ h
      split
      · exact ⟨hle, Rat.le_refl⟩
      · rename_i hnot; exact ⟨hl1, Rat.not_lt.mp hnot⟩

theorem optClamp_eq_self {lo hi : Option Rat} {x : Rat}
    (hlo : loSat lo x) (hhi : hiSat hi x) : optClamp lo hi x = x := by
  cases lo with
  | none =>
    cases hi with
    | none => rfl
    | some h =>
      unfold optClamp; unfold hiSat at hhi; dsimp only
      rw [ite_eq_right (Rat.not_lt.mpr hhi)]
  | some l =>
    cases hi with
    | none =>
      unfold optClamp; unfold loSat at hlo; dsimp only
      rw [ite_eq_right (Rat.not_lt.mpr hlo)]
    | some h =>
      unfold optClamp; unfold loSat at hlo; unfold hiSat at hhi; dsimp only
      rw [ite_eq_right (Rat.not_lt.mpr hlo), ite_eq_right (Rat.not_lt.mpr hhi)]

theorem optClamp_nonexpansive {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) (x y : Rat) :
    (optClamp lo hi x - optClamp lo hi y).abs ≤ (x - y).abs := by
  cases lo with
  | none =>
    cases hi with
    | none => unfold optClamp; exact Rat.le_refl
    | some h =>
      unfold optClamp; dsimp only
      by_cases hx : h < x <;> by_cases hy : h < y <;> simp only [hx, hy, ↓reduceIte]
      · rw [Rat.sub_self, show (0 : Rat).abs = 0 by decide]; exact rat_abs_nonneg _
      · exact r_abs_sub_le_of_between (Rat.not_lt.mp hy) (Rat.le_of_lt hx)
      · rw [← r_neg_sub h x, rat_abs_neg, ← r_neg_sub y x, rat_abs_neg]
        exact r_abs_sub_le_of_between (Rat.not_lt.mp hx) (Rat.le_of_lt hy)
      · exact Rat.le_refl
  | some l =>
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases hx : x < l <;> by_cases hy : y < l <;> simp only [hx, hy, ↓reduceIte]
      · rw [Rat.sub_self, show (0 : Rat).abs = 0 by decide]; exact rat_abs_nonneg _
      · rw [← r_neg_sub y l, rat_abs_neg, ← r_neg_sub y x, rat_abs_neg]
        exact r_abs_sub_le_of_between_r (Rat.le_of_lt hx) (Rat.not_lt.mp hy)
      · exact r_abs_sub_le_of_between_r (Rat.le_of_lt hy) (Rat.not_lt.mp hx)
      · exact Rat.le_refl
    | some h =>
      have hle : l ≤ h := of_decide_eq_true hbox
      have hEq : ∀ z, optClamp (some l) (some h) z = ratClamp l h z := fun z => by
        unfold optClamp ratClamp; dsimp only
        by_cases h1 : z < l
        · simp only [h1, ↓reduceIte, Rat.not_lt.mpr hle]
        · simp only [h1, ↓reduceIte]
      rw [hEq x, hEq y]
      exact ratClamp_nonexpansive hle

theorem optClamp_abs_le_of_zero_in {lo hi : Option Rat}
    (hlo : loSat lo 0) (hhi : hiSat hi 0) (x : Rat) :
    (optClamp lo hi x).abs ≤ x.abs := by
  have hbox : optBoundLe lo hi = true := by
    cases lo <;> cases hi <;> unfold optBoundLe <;> unfold loSat at hlo <;> unfold hiSat at hhi
    · rfl
    · rfl
    · rfl
    · exact decide_eq_true (Rat.le_trans hlo hhi)
  have hne := optClamp_nonexpansive hbox x 0
  rw [optClamp_eq_self hlo hhi, r_sub_zero, r_sub_zero] at hne
  exact hne

theorem optZeroClamp_boxFeas (P : UnifiedProb) : P.BoxFeas (optZeroClamp P) :=
  fun j => optClamp_sat (P.hbox j) 0

/-- Exact 1D optimality quadratic excess on arbitrary `Option Rat` bounds `[lo, hi]`. -/
public theorem scalar_optClamped_soft_excess {d lp ln g z : Rat} {lo hi : Option Rat}
    (hd : 0 < d) (hlam : 0 ≤ lp + ln) (hbox : optBoundLe lo hi = true)
    (hz : loSat lo z ∧ hiSat hi z) :
    let t := optClamp lo hi (ratSoftAsym lp ln g / d)
    ((d / 2) * ratSq z - g * z + lp * ratPosPart z + ln * ratNegPart z) -
    ((d / 2) * ratSq t - g * t + lp * ratPosPart t + ln * ratNegPart t) ≥
      (d / 2) * ratSq (z - t) := by
  intro t
  let u := ratSoftAsym lp ln g / d
  let mLo : Rat := (if z ≤ u then z else u) - 1
  let mHi : Rat := (if z ≤ u then u else z) + 1
  let lo' : Rat := match lo with | some l => l | none => mLo
  let hi' : Rat := match hi with | some h => h | none => mHi
  have hminZ : (if z ≤ u then z else u) ≤ z := by
    split
    · exact Rat.le_refl
    · rename_i h; exact r_le_of_not_le h
  have hminU : (if z ≤ u then z else u) ≤ u := by
    split
    · assumption
    · exact Rat.le_refl
  have hmaxZ : z ≤ if z ≤ u then u else z := by
    split
    · assumption
    · exact Rat.le_refl
  have hmaxU : u ≤ if z ≤ u then u else z := by
    split
    · exact Rat.le_refl
    · rename_i h; exact r_le_of_not_le h
  have hmLoZ : mLo < z := r_lt_le (r_sub_one_lt _) hminZ
  have hmLoU : mLo < u := r_lt_le (r_sub_one_lt _) hminU
  have hzMHi : z < mHi := r_le_lt hmaxZ (r_lt_add_one _)
  have huMHi : u < mHi := r_le_lt hmaxU (r_lt_add_one _)
  have hlo' : lo' ≤ z := by
    cases lo with
    | none => exact Rat.le_of_lt hmLoZ
    | some l => exact hz.1
  have hhi' : z ≤ hi' := by
    cases hi with
    | none => exact Rat.le_of_lt hzMHi
    | some h => exact hz.2
  have hbox' : lo' ≤ hi' := Rat.le_trans hlo' hhi'
  have htEq : t = ratClamp lo' hi' u := by
    cases lo with
    | none =>
      cases hi with
      | none =>
        change optClamp none none u = ratClamp mLo mHi u
        unfold optClamp ratClamp; dsimp only
        rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hmLoU)),
          ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt huMHi))]
      | some h =>
        change optClamp none (some h) u = ratClamp mLo h u
        unfold optClamp ratClamp; dsimp only
        rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hmLoU))]
    | some l =>
      cases hi with
      | none =>
        change optClamp (some l) none u = ratClamp l mHi u
        unfold optClamp ratClamp; dsimp only
        by_cases h1 : u < l
        · simp only [h1, ↓reduceIte]
        · simp only [h1, ↓reduceIte, Rat.not_lt.mpr (Rat.le_of_lt huMHi)]
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true hbox
        change optClamp (some l) (some h) u = ratClamp l h u
        unfold optClamp ratClamp; dsimp only
        by_cases h1 : u < l
        · simp only [h1, ↓reduceIte, Rat.not_lt.mpr hlh]
        · simp only [h1, ↓reduceIte]
  have hex := BwenProblem.scalar_clamped_soft_excess hd hlam hbox' ⟨hlo', hhi'⟩ (g := g)
  dsimp only [u] at htEq
  rwa [← htEq] at hex

/-! ## 2. Unified `UnifiedProb` Correlation, Expansion, Coercivity, & `NormBounds` -/

namespace UnifiedProb

/-- Column squared norm `‖X_j‖₂²`. -/
@[expose] public def colSq (P : UnifiedProb) (j : Fin P.p) : Rat := normSq (P.col j)

/-- Correlation `X_jᵀ (y - X β)`. -/
@[expose] public def corr (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) : Rat :=
  dot (P.col j) (P.res β)

/-- Global coordinatewise correlation Lipschitz constant `L`. -/
@[expose] public def CorrelationLipschitz (P : UnifiedProb) (L : Rat) : Prop :=
  ∀ (β γ : RVec P.p) (j : Fin P.p),
    ratSq (P.corr β j - P.corr γ j) ≤ ratSq L * normSq (vecSub β γ)

/-- Block-slice squared norm `∑_{j ∈ g} (v j)²`. -/
@[expose] public def blockNormSq (P : UnifiedProb) (g : Fin P.effNg) (v : RVec P.p) : Rat :=
  rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (v j))

/-- Block-slice `ℓ₁` norm `∑_{j ∈ g} |v j|`. -/
@[expose] public def blockL1 (P : UnifiedProb) (g : Fin P.effNg) (v : RVec P.p) : Rat :=
  rangeSum (P.g0 g) (P.g1 g) (fun j => (v j).abs)

/-- Replace coordinates in block `g` of `β` with `v`. -/
@[expose] public def setBlock (P : UnifiedProb) (g : Fin P.effNg) (β v : RVec P.p) : RVec P.p :=
  fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then v j else β j

/-- Update a single block's norm bound entry `s g := val`. -/
@[expose] public def setNorm (P : UnifiedProb) (s : Fin P.effNg → Rat) (g : Fin P.effNg)
    (val : Rat) : Fin P.effNg → Rat :=
  fun k => if k = g then val else s k

theorem res_setCoord (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) (z : Rat) (i : Fin P.n) :
    P.res (setCoord β j z) i = P.res β i - (z - β j) * P.X i j := by
  unfold res vecSub matVec
  have hd : finSum (fun k => P.X i k * setCoord β j z k) - finSum (fun k => P.X i k * β k) =
      P.X i j * z - P.X i j * β j := by
    rw [← finSum_sub]
    have hc : finSum (fun k => P.X i k * setCoord β j z k - P.X i k * β k) =
        finSum (fun k => if k = j then P.X i j * z - P.X i j * β j else 0) :=
      finSum_congr fun k => by
        unfold setCoord
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  rw [r_sub_mul, Rat.mul_comm z, Rat.mul_comm (β j), ← hd]
  exact r_sub_eq_sub_sub _ _ _

theorem res_sub_of_block (P : UnifiedProb) {g : Fin P.effNg} {γ β : RVec P.p}
    (hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → γ j = β j) (i : Fin P.n) :
    P.res γ i = P.res β i - rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * (γ j - β j)) := by
  unfold res vecSub matVec rangeSum
  have hd : finSum (fun j => P.X i j * γ j) - finSum (fun j => P.X i j * β j) =
      finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j * (γ j - β j) else 0) := by
    rw [← finSum_sub]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr]; exact (r_mul_sub _ _ _).symm
    · simp only [hr, ↓reduceIte]; rw [hOut j hr, Rat.sub_self]
  rw [← hd]
  exact r_sub_eq_sub_sub _ _ _

theorem correlationLipschitz_of_entry_bound (P : UnifiedProb) {M_X : Rat}
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) :
    P.CorrelationLipschitz ((P.n : Rat) * (P.p : Rat) * ratSq M_X) := by
  intro β γ j
  have hdiff : P.corr β j - P.corr γ j = -dot (P.col j) (P.matVec (vecSub β γ)) := by
    unfold corr dot col res vecSub matVec
    rw [← finSum_sub]
    have h1 : finSum (fun i => P.X i j * (P.y i - finSum (fun k => P.X i k * β k)) -
        P.X i j * (P.y i - finSum (fun k => P.X i k * γ k))) =
        finSum (fun i => (-1 : Rat) * (P.X i j * finSum (fun k => P.X i k * (β k - γ k)))) := by
      refine finSum_congr fun i => ?_
      have hs : finSum (fun k => P.X i k * β k) - finSum (fun k => P.X i k * γ k) =
          finSum (fun k => P.X i k * (β k - γ k)) := by
        rw [← finSum_sub]; exact finSum_congr fun k => (r_mul_sub _ _ _).symm
      rw [← r_mul_sub, r_neg_one_mul, ← Rat.mul_neg, ← hs]
      congr 1
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show P.y i + -(finSum fun k => P.X i k * β k) +
            (-P.y i + finSum fun k => P.X i k * γ k) =
          (P.y i + -P.y i) + (-(finSum fun k => P.X i k * β k) +
            finSum fun k => P.X i k * γ k) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    rw [h1, finSum_mul_left, r_neg_one_mul]
  rw [hdiff, r_sq_neg]
  have hcs1 := cauchy_schwarz_sq (P.col j) (P.matVec (vecSub β γ))
  have hcol_le : normSq (P.col j) ≤ (P.n : Rat) * ratSq M_X := by
    unfold normSq col; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hMX_nn : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i j)) (hX i j)
    rw [rat_abs_eq M_X]; simp [hMX_nn, hX i j]
  have hmv_le : normSq (P.matVec (vecSub β γ)) ≤
      ((P.n : Rat) * (P.p : Rat) * ratSq M_X) * normSq (vecSub β γ) := by
    have hconst : ((P.n : Rat) * (P.p : Rat) * ratSq M_X) * normSq (vecSub β γ) =
        (P.n : Rat) * (((P.p : Rat) * ratSq M_X) * normSq (vecSub β γ)) := by ac_rfl
    rw [hconst, ← finSum_const (n := P.n)]
    change finSum (fun i => ratSq (finSum fun k => P.X i k * vecSub β γ k)) ≤ _
    refine finSum_le fun i => ?_
    have hcs2 := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β γ)
    have hrow : normSq (fun k => P.X i k) ≤ (P.p : Rat) * ratSq M_X := by
      unfold normSq; rw [← finSum_const (n := P.p)]
      refine finSum_le fun k => rat_sq_le_sq_of_abs_le ?_
      have hMX_nn : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i k)) (hX i k)
      rw [rat_abs_eq M_X]; simp [hMX_nn, hX i k]
    have hm := Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg (vecSub β γ))
    unfold dot at hcs2; exact r_tr hcs2 hm
  have hprod : normSq (P.col j) * normSq (P.matVec (vecSub β γ)) ≤
      ((P.n : Rat) * ratSq M_X) * (((P.n : Rat) * (P.p : Rat) * ratSq M_X) *
        normSq (vecSub β γ)) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcol_le (normSq_nonneg (P.matVec (vecSub β γ)))
    have h2 := Rat.mul_le_mul_of_nonneg_left hmv_le
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg M_X))
    exact r_tr h1 h2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hp_sq : (P.p : Rat) ≤ (P.p : Rat) * (P.p : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hp1 (Rat.natCast_nonneg (a := P.p))
    rwa [Rat.mul_one] at hm
  have hcoef_le : ((P.n : Rat) * ratSq M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq M_X) ≤
      ratSq ((P.n : Rat) * (P.p : Rat) * ratSq M_X) := by
    have hnn : 0 ≤ (P.n : Rat) * (P.n : Rat) * ratSq (ratSq M_X) :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have hm := Rat.mul_le_mul_of_nonneg_left hp_sq hnn
    have hL : (P.n : Rat) * (P.n : Rat) * ratSq (ratSq M_X) * (P.p : Rat) =
        ((P.n : Rat) * ratSq M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq M_X) := by
      unfold ratSq; ac_rfl
    have hR : (P.n : Rat) * (P.n : Rat) * ratSq (ratSq M_X) * ((P.p : Rat) * (P.p : Rat)) =
        ratSq ((P.n : Rat) * (P.p : Rat) * ratSq M_X) := by
      unfold ratSq; ac_rfl
    rwa [hL, hR] at hm
  have hfinal := Rat.mul_le_mul_of_nonneg_right hcoef_le (normSq_nonneg (vecSub β γ))
  rw [Rat.mul_assoc] at hfinal
  exact r_tr hcs1 (r_tr hprod hfinal)

/-- Exact global quadratic expansion of `P.unifiedObj γ sγ - P.unifiedObj w sw` around ANY `w`. -/
public theorem unifiedObj_sub_expansion (P : UnifiedProb) (γ w : RVec P.p)
    (sγ sw : Fin P.effNg → Rat) :
    P.unifiedObj γ sγ - P.unifiedObj w sw =
      (1 / 2) * normSq (vecSub (P.matVec γ) (P.matVec w)) +
      finSum (fun g : Fin P.effNg =>
        P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j))) := by
  unfold unifiedObj
  have hres : normSq (P.res γ) - normSq (P.res w) =
      normSq (vecSub (P.matVec γ) (P.matVec w)) -
      2 * finSum (fun j => P.corr w j * (γ j - w j)) := by
    have hdiff : ∀ i : Fin P.n, P.res γ i = P.res w i - (P.matVec γ i - P.matVec w i) := by
      intro i; unfold res vecSub; exact r_sub_eq_sub_sub _ _ _
    have hns : normSq (P.res γ) - normSq (P.res w) =
        normSq (vecSub (P.matVec γ) (P.matVec w)) -
        2 * dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) := by
      unfold normSq dot vecSub ratSq; rw [← finSum_sub]
      have hc : finSum (fun i => P.res γ i * P.res γ i - P.res w i * P.res w i) =
          finSum (fun i => (P.matVec γ i - P.matVec w i) * (P.matVec γ i - P.matVec w i) +
            (-2) * ((P.matVec γ i - P.matVec w i) * P.res w i)) :=
        finSum_congr fun i => by rw [hdiff i]; exact r_sq_sub_expand _ _
      rw [hc, finSum_add, finSum_mul_left, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    have hdot : dot (vecSub (P.matVec γ) (P.matVec w)) (P.res w) =
        finSum (fun j => P.corr w j * (γ j - w j)) := by
      have hsub_mv : vecSub (P.matVec γ) (P.matVec w) = P.matVec (vecSub γ w) := by
        funext i; unfold vecSub matVec; rw [← finSum_sub]
        exact finSum_congr fun j => (r_mul_sub _ _ _).symm
      rw [hsub_mv, P.dot_matVec]
      exact finSum_congr fun j => by unfold vecSub corr xtVec; exact Rat.mul_comm _ _
    rw [hns, hdot]
  have hpart : finSum (fun j => P.corr w j * (γ j - w j)) =
      finSum (fun g : Fin P.effNg =>
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j))) :=
    (finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _).symm
  rw [finSum_sub, finSum_sub, ← hpart, r_add_sub_add, ← r_mul_sub, hres, r_mul_sub]
  have hhalf : (1 / 2 : Rat) * (2 * finSum (fun j => P.corr w j * (γ j - w j))) =
      finSum (fun j => P.corr w j * (γ j - w j)) := by
    rw [← Rat.mul_assoc, r_div_two_mul_two, Rat.one_mul]
  rw [hhalf]; simp only [Rat.sub_eq_add_neg]; ac_rfl

/-- Strong-convexity coercivity: `(ρMin / 2) * ‖β‖₂² ≤ P.unifiedObj β s` for all `NormBounds`. -/
public theorem unifiedObj_ge_half_rhoMin_normSq (P : UnifiedProb) {ρMin : Rat}
    (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j) {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hs : P.NormBounds β s) :
    (ρMin / 2) * normSq β ≤ P.unifiedObj β s := by
  unfold unifiedObj
  have hfit : 0 ≤ (1 / 2) * normSq (P.res β) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hpen : (ρMin / 2) * normSq β ≤ finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) := by
    unfold normSq
    rw [← finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun j => ratSq (β j)), ← finSum_mul_left]
    refine finSum_le fun g => ?_
    have hbase : (ρMin / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) ≤
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) := by
      unfold rangeSum; rw [← finSum_mul_left]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr]; unfold penCoord
        have h1 := Rat.mul_nonneg (P.hlamPos j) (rat_posPart_nonneg (β j))
        have h2 := Rat.mul_nonneg (P.hlamNeg j) (rat_negPart_nonneg (β j))
        have h3 := Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (β j))
        exact r_tr h3 (r_le_add_l (r_an h1 h2))
      · simp only [hr, ↓reduceIte]; rw [Rat.mul_zero]; exact Rat.le_refl
    unfold blockPen; cases P.gKind g
    · exact hbase
    · have hex : 0 ≤ (P.gWeight g / 2) *
          ratSq (rangeSum (P.g0 g) (P.g1 g) (fun j => (β j).abs)) :=
        Rat.mul_nonneg (rat_div_nonneg (P.hgWeight g) (by decide)) (ratSq_nonneg _)
      exact r_tr hbase (r_le_add_r hex)
    · have hex : 0 ≤ P.gWeight g * s g := Rat.mul_nonneg (P.hgWeight g) (hs g).1
      exact r_tr hbase (r_le_add_r hex)
  exact r_tr hpen (r_le_add_l hfit)

/-- Sublevel coordinate magnitude bound from strong convexity (`ρMin > 0`, works even without
finite box constraints!). -/
public theorem abs_le_of_unifiedObj_le (P : UnifiedProb) {ρMin M_β : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j) (hMβ : 0 ≤ M_β)
    {β : RVec P.p} {s : Fin P.effNg → Rat} (hs : P.NormBounds β s)
    (hObj : P.unifiedObj β s ≤ (ρMin / 2) * ratSq M_β) (j : Fin P.p) :
    (β j).abs ≤ M_β := by
  have hcoerc := P.unifiedObj_ge_half_rhoMin_normSq hρLe hs
  have hsingle : ratSq (β j) ≤ normSq β :=
    finSum_le_of_nonneg_single (fun k => ratSq_nonneg (β k)) j
  have hρ2 : 0 < ρMin / 2 := rat_div_pos hρ (by decide)
  have hsq : ratSq (β j) ≤ ratSq M_β := by
    have hmul : (ρMin / 2) * ratSq (β j) ≤ (ρMin / 2) * ratSq M_β :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsingle (Rat.le_of_lt hρ2))
        (Rat.le_trans hcoerc hObj)
    have hinv := rat_div_pos (by decide : (0 : Rat) < 1) hρ2
    have h2 := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt hinv)
    have hne : ρMin / 2 ≠ 0 := r_ne_gt hρ2
    rwa [r_one_div_mul_mul_cancel hne, r_one_div_mul_mul_cancel hne] at h2
  exact rat_abs_le_of_sq_le hMβ hsq

/-- Pure-`Rat` `ℓ₂ ≤ ℓ₁` slice inequality: `blockNormSq g v ≤ ratSq (blockL1 g v)`. -/
public theorem blockNormSq_le_blockL1_sq (P : UnifiedProb) (g : Fin P.effNg) (v : RVec P.p) :
    P.blockNormSq g v ≤ ratSq (P.blockL1 g v) := by
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  let vs := sliceVec (P.g0 g) (P.g1 g) hg1p v
  have h1 : P.blockNormSq g v = normSq vs :=
    (finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (v j))).symm
  have h2 : P.blockL1 g v = l1Norm vs :=
    (finSum_slice_eq_rangeSum hg01 hg1p (fun j => (v j).abs)).symm
  rw [h1, h2]
  exact normSq_le_l1Norm_sq vs

/-- Pure-`Rat` `NormBounds` from `blockL1` (zero `Real.sqrt`!). -/
public theorem normBounds_of_l1 (P : UnifiedProb) (β : RVec P.p) :
    P.NormBounds β (fun g => P.blockL1 g β) := fun g =>
  ⟨rangeSum_nonneg (fun j _ _ => rat_abs_nonneg (β j)), P.blockNormSq_le_blockL1_sq g β⟩

/-- Pure-`Rat` Minkowski triangle inequality for `NormBounds`: adding `blockL1 g (γ - w)` to a
valid norm bound `sw g` yields a valid norm bound for `γ` (zero `Real.sqrt`!). -/
public theorem normBounds_add_l1_single (P : UnifiedProb) (g : Fin P.effNg)
    {w γ : RVec P.p} {sw : Rat} (hsw0 : 0 ≤ sw) (hsw : P.blockNormSq g w ≤ ratSq sw) :
    let d := P.blockL1 g (vecSub γ w)
    0 ≤ sw + d ∧ P.blockNormSq g γ ≤ ratSq (sw + d) := by
  intro d
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  have hd0 : 0 ≤ d := rangeSum_nonneg (fun j _ _ => rat_abs_nonneg _)
  refine ⟨r_an hsw0 hd0, ?_⟩
  let ws := sliceVec (P.g0 g) (P.g1 g) hg1p w
  let ds := sliceVec (P.g0 g) (P.g1 g) hg1p (vecSub γ w)
  have hnw : normSq ws ≤ ratSq sw := by
    rwa [show normSq ws = P.blockNormSq g w from
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (w j))]
  have hnd : normSq ds ≤ ratSq d := by
    have h1 : normSq ds = P.blockNormSq g (vecSub γ w) :=
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (γ j - w j))
    rw [h1]; exact P.blockNormSq_le_blockL1_sq g (vecSub γ w)
  have hcs := cauchy_schwarz_sq ws ds
  have hdotSq : ratSq (dot ws ds) ≤ ratSq (sw * d) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hnw (normSq_nonneg ds)
    have h2 := Rat.mul_le_mul_of_nonneg_left hnd (ratSq_nonneg sw)
    have h3 : ratSq sw * ratSq d = ratSq (sw * d) := by unfold ratSq; ac_rfl
    exact r_tr hcs (r_tr h1 (h3 ▸ h2))
  have hdotLe : dot ws ds ≤ sw * d :=
    r_tr (rat_le_abs (dot ws ds)) (rat_abs_le_of_sq_le (Rat.mul_nonneg hsw0 hd0) hdotSq)
  have hγEq : P.blockNormSq g γ = normSq ws + 2 * dot ws ds + normSq ds := by
    have h1 : P.blockNormSq g γ =
        finSum (fun t : Fin (P.g1 g - P.g0 g) => ratSq (ws t + ds t)) := by
      unfold blockNormSq
      have h2 := finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (γ j))
      rw [← h2]; refine finSum_congr fun t => ?_
      dsimp only [ws, ds, sliceVec, vecSub]; congr 1
      rw [Rat.add_comm, r_sub_add_cancel]
    rw [h1]; unfold normSq dot
    have hc : finSum (fun t => ratSq (ws t + ds t)) =
        finSum (fun t => ratSq (ws t) + (2 * (ws t * ds t) + ratSq (ds t))) :=
      finSum_congr fun t => by rw [r_sq_add, Rat.add_assoc, Rat.mul_assoc]
    rw [hc, finSum_add, finSum_add, finSum_mul_left, ← Rat.add_assoc]
  rw [hγEq, r_sq_add]
  have h2dot : 2 * dot ws ds ≤ 2 * sw * d := by
    rw [Rat.mul_assoc]; exact r_ml hdotLe (by decide : (0 : Rat) ≤ 2)
  exact r_add_le (r_add_le hnw h2dot) hnd

public theorem normBounds_add_l1 (P : UnifiedProb) {w : RVec P.p} {sw : Fin P.effNg → Rat}
    (hsw : P.NormBounds w sw) (γ : RVec P.p) :
    P.NormBounds γ (fun g => sw g + P.blockL1 g (vecSub γ w)) := fun g =>
  P.normBounds_add_l1_single g (hsw g).1 (hsw g).2

theorem blockPen_congr (P : UnifiedProb) (g : Fin P.effNg) {γ β : RVec P.p} {s : Rat}
    (heq : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → γ j = β j) :
    P.blockPen g γ s = P.blockPen g β s := by
  unfold blockPen
  have h1 : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) :=
    rangeSum_congr fun j h1 h2 => by rw [heq j h1 h2]
  have h2 : rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => (β j).abs) :=
    rangeSum_congr fun j h1 h2 => by rw [heq j h1 h2]
  rw [h1, h2]

theorem blockSize_le_p (P : UnifiedProb) (g : Fin P.effNg) :
    (P.g1 g - P.g0 g : Nat) ≤ P.p :=
  Nat.le_trans (Nat.sub_le (P.g1 g) (P.g0 g)) (P.g1_le_p g)

theorem rangeSum_const_le_p (P : UnifiedProb) (g : Fin P.effNg) {c : Rat} (hc : 0 ≤ c) :
    rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => c) ≤ (P.p : Rat) * c := by
  have h1 : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => c) ≤ finSum (fun _ : Fin P.p => c) :=
    finSum_le fun j => by by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp [hr, hc]
  rwa [finSum_const] at h1

theorem rangeSum_const_eq_size (P : UnifiedProb) (g : Fin P.effNg) (c : Rat) :
    rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => c) = ((P.g1 g - P.g0 g : Nat) : Rat) * c := by
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  rw [← finSum_slice_eq_rangeSum hg01 hg1p (fun _ => c), finSum_const]

theorem finSum_blockSize_eq_p (P : UnifiedProb) :
    finSum (fun g : Fin P.effNg => ((P.g1 g - P.g0 g : Nat) : Rat)) = (P.p : Rat) := by
  have h1 : finSum (fun g : Fin P.effNg => ((P.g1 g - P.g0 g : Nat) : Rat)) =
      finSum (fun g : Fin P.effNg =>
        rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ) (fun _ : Fin P.p => (1 : Rat))) :=
    finSum_congr fun g => by
      change _ = rangeSum (P.g0 g) (P.g1 g) (fun _ : Fin P.p => (1 : Rat))
      rw [P.rangeSum_const_eq_size g 1, Rat.mul_one]
  rw [h1, finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono, finSum_const,
    Rat.mul_one]

theorem l1_asym_sub_le' {lp ln M_lam z t : Rat}
    (hlp0 : 0 ≤ lp) (hlpM : lp ≤ M_lam) (hln0 : 0 ≤ ln) (hlnM : ln ≤ M_lam) :
    (lp * ratPosPart z + ln * ratNegPart z) - (lp * ratPosPart t + ln * ratNegPart t) ≤
      M_lam * (z - t).abs := by
  have hMnn : 0 ≤ M_lam := Rat.le_trans hlp0 hlpM
  have hp : ∀ x : Rat, 0 ≤ x → ratPosPart x = x ∧ ratNegPart x = 0 := fun x hx => by
    unfold ratPosPart ratNegPart
    by_cases h0 : x ≤ 0
    · have hx0 : x = 0 := Rat.le_antisymm h0 hx
      subst hx0; simp
    · simp [hx, h0]
  have hn : ∀ x : Rat, ¬(0 ≤ x) → ratPosPart x = 0 ∧ ratNegPart x = -x := fun x hx => by
    unfold ratPosPart ratNegPart; have hx' : x ≤ 0 := r_le_of_not_le hx
    simp [hx, hx']
  by_cases hz : 0 ≤ z <;> by_cases ht : 0 ≤ t
  · rw [(hp z hz).1, (hp z hz).2, (hp t ht).1, (hp t ht).2,
      Rat.mul_zero, Rat.add_zero, Rat.add_zero, ← r_mul_sub]
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_le_abs (z - t)) hlp0
    have h2 := Rat.mul_le_mul_of_nonneg_right hlpM (rat_abs_nonneg (z - t))
    exact r_tr h1 h2
  · rw [(hp z hz).1, (hp z hz).2, (hn t ht).1, (hn t ht).2,
      Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.zero_add]
    have hnt : 0 ≤ -t := r_neg_nn (r_le_of_not_le ht)
    have h1 := Rat.mul_nonneg hln0 hnt
    have h2 := Rat.mul_le_mul_of_nonneg_right hlpM hz
    have hza : z ≤ (z - t).abs := by
      have hzt : z ≤ z - t := by rw [Rat.sub_eq_add_neg]; exact r_le_add_r hnt
      exact r_tr hzt (rat_le_abs (z - t))
    have h3 := Rat.mul_le_mul_of_nonneg_left hza hMnn
    exact r_tr (r_sub_le_self h1) (r_tr h2 h3)
  · rw [(hn z hz).1, (hn z hz).2, (hp t ht).1, (hp t ht).2,
      Rat.mul_zero, Rat.zero_add, Rat.mul_zero, Rat.add_zero]
    have hnz : 0 ≤ -z := r_neg_nn (r_le_of_not_le hz)
    have h1 := Rat.mul_nonneg hlp0 ht
    have h2 := Rat.mul_le_mul_of_nonneg_right hlnM hnz
    have hza : -z ≤ (z - t).abs := by
      have hzt : -z ≤ -(z - t) := by
        rw [r_neg_sub, Rat.sub_eq_add_neg, Rat.add_comm]; exact r_le_add_r ht
      exact r_tr hzt (rat_neg_le_abs (z - t))
    have h3 := Rat.mul_le_mul_of_nonneg_left hza hMnn
    exact r_tr (r_sub_le_self h1) (r_tr h2 h3)
  · rw [(hn z hz).1, (hn z hz).2, (hn t ht).1, (hn t ht).2,
      Rat.mul_zero, Rat.zero_add, Rat.zero_add, ← r_mul_sub]
    have heq : -z - -t = -(z - t) := by
      rw [r_neg_sub, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
    rw [heq]
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_neg_le_abs (z - t)) hln0
    have h2 := Rat.mul_le_mul_of_nonneg_right hlnM (rat_abs_nonneg (z - t))
    exact r_tr h1 h2

theorem res_abs_le_of_bounds (P : UnifiedProb) {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (_hMβ : 0 ≤ M_β)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    {β : RVec P.p} (hβ : ∀ j, (β j).abs ≤ M_β) (i : Fin P.n) :
    (P.res β i).abs ≤ M_y + (P.p : Rat) * M_X * M_β := by
  unfold res vecSub matVec
  have h1 := rat_abs_add_le (P.y i) (-(finSum fun j => P.X i j * β j))
  rw [← Rat.sub_eq_add_neg, rat_abs_neg] at h1
  have h2 := finSum_abs_le_l1 (fun j => P.X i j * β j)
  have h3 : l1Norm (fun j => P.X i j * β j) ≤ (P.p : Rat) * (M_X * M_β) := by
    unfold l1Norm; rw [← finSum_const (n := P.p)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (β j))
    have hb := Rat.mul_le_mul_of_nonneg_left (hβ j) hMX
    exact r_tr ha hb
  rw [Rat.mul_assoc]
  exact r_tr h1 (r_add_le (hy i) (r_tr h2 h3))

theorem corr_abs_le_of_bounds (P : UnifiedProb) {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    {β : RVec P.p} (hβ : ∀ j, (β j).abs ≤ M_β) (j : Fin P.p) :
    (P.corr β j).abs ≤ (P.n : Rat) * M_X * (M_y + (P.p : Rat) * M_X * M_β) := by
  have _ := hMy
  unfold corr dot col
  have h1 := finSum_abs_le_l1 (fun i => P.X i j * P.res β i)
  have h2 : l1Norm (fun i => P.X i j * P.res β i) ≤
      (P.n : Rat) * (M_X * (M_y + (P.p : Rat) * M_X * M_β)) := by
    unfold l1Norm; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    have hr := P.res_abs_le_of_bounds hMX hMβ hX hy hβ i
    have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (P.res β i))
    have hb := Rat.mul_le_mul_of_nonneg_left hr hMX
    exact r_tr ha hb
  rw [Rat.mul_assoc]; exact r_tr h1 h2

/-- **Global Tier-2 Virtual-Target Objective Transfer Bound (`<= std3`):**
Covers ALL three block kinds (`.bwen`, `.elitist`, `.groupSgl`) uniformly! -/
public theorem unifiedObj_sub_le_of_coord_err (P : UnifiedProb)
    {M_X M_y M_β M_lam M_ρ M_w eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam)
    (hMρ : 0 ≤ M_ρ) (hMw : 0 ≤ M_w) (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ) (hgw : ∀ g, P.gWeight g ≤ M_w)
    {γ w : RVec P.p} {sγ sw : Fin P.effNg → Rat}
    (hw : ∀ j, (w j).abs ≤ M_β) (herr : ∀ j, (γ j - w j).abs ≤ eT)
    (hsDiff : ∀ g : Fin P.effNg, P.gKind g = .groupSgl → sγ g - sw g ≤ P.blockL1 g (vecSub γ w)) :
    let M_r := M_y + (P.p : Rat) * M_X * M_β
    let G_1 := (P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β + M_w * ((P.p : Rat) * M_β + 1)
    P.unifiedObj γ sγ - P.unifiedObj w sw ≤
      ((P.p : Rat) * ((P.n : Rat) * (P.p : Rat) * ratSq M_X + M_ρ + (P.p : Rat) * M_w) / 2) *
        ratSq eT +
      (P.p : Rat) * G_1 * eT := by
  intro M_r G_1
  have hexp := P.unifiedObj_sub_expansion γ w sγ sw
  have hmv : normSq (vecSub (P.matVec γ) (P.matVec w)) ≤
      (P.n : Rat) * ((P.p : Rat) * (P.p : Rat) * ratSq M_X * ratSq eT) := by
    unfold normSq vecSub matVec; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => ?_
    have hdiff : finSum (fun j => P.X i j * γ j) - finSum (fun j => P.X i j * w j) =
        finSum (fun j => P.X i j * (γ j - w j)) := by
      rw [← finSum_sub]; exact finSum_congr fun j => (r_mul_sub _ _ _).symm
    rw [hdiff]
    have habs1 := finSum_abs_le_l1 (fun j => P.X i j * (γ j - w j))
    have habs2 : l1Norm (fun j => P.X i j * (γ j - w j)) ≤ (P.p : Rat) * (M_X * eT) := by
      unfold l1Norm; rw [← finSum_const (n := P.p)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      have ha := Rat.mul_le_mul_of_nonneg_right (hX i j) (rat_abs_nonneg (γ j - w j))
      have hb := Rat.mul_le_mul_of_nonneg_left (herr j) hMX
      exact r_tr ha hb
    have hle : (finSum (fun j => P.X i j * (γ j - w j))).abs ≤ ((P.p : Rat) * M_X * eT).abs := by
      have hnn : 0 ≤ (P.p : Rat) * M_X * eT :=
        Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hMX) heT
      rw [rat_abs_eq ((P.p : Rat) * M_X * eT), ite_eq_left hnn, Rat.mul_assoc]
      exact r_tr habs1 habs2
    have hsq := rat_sq_le_sq_of_abs_le hle
    have heq : ratSq ((P.p : Rat) * M_X * eT) =
        (P.p : Rat) * (P.p : Rat) * ratSq M_X * ratSq eT := by unfold ratSq; ac_rfl
    rwa [heq] at hsq
  have hblocks : finSum (fun g : Fin P.effNg =>
        P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j))) ≤
      (P.p : Rat) * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) := by
    have hcoord : ∀ j : Fin P.p,
        P.penCoord j (γ j) - P.penCoord j (w j) - P.corr w j * (γ j - w j) ≤
          (M_ρ / 2) * ratSq eT +
          ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT := fun j => by
      have hcorr_le : -(P.corr w j * (γ j - w j)) ≤ ((P.n : Rat) * M_X * M_r) * eT := by
        have h1 := rat_le_abs (-(P.corr w j * (γ j - w j)))
        rw [rat_abs_neg, rat_abs_mul] at h1
        have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hw j
        have hm1 := Rat.mul_le_mul_of_nonneg_right hc (rat_abs_nonneg (γ j - w j))
        have hMrNN : 0 ≤ M_r := r_an hMy (r_mn (r_mn r_nn hMX) hMβ)
        have hm2 := Rat.mul_le_mul_of_nonneg_left (herr j)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) hMX) hMrNN)
        exact r_tr h1 (r_tr hm1 hm2)
      have hl1 : (P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
          (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) ≤ M_lam * eT := by
        have h1 := l1_asym_sub_le' (P.hlamPos j) (hlam j).1 (P.hlamNeg j) (hlam j).2
          (z := γ j) (t := w j)
        exact r_tr h1 (Rat.mul_le_mul_of_nonneg_left (herr j) hMlam)
      have hsq_le : ratSq (γ j - w j) ≤ ratSq eT := by
        refine rat_sq_le_sq_of_abs_le ?_
        rw [rat_abs_eq eT]; simp [heT, herr j]
      have hrho_q : (P.rho j / 2) * ratSq (γ j - w j) ≤ (M_ρ / 2) * ratSq eT := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (hrho j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (γ j - w j))
        have h2 := Rat.mul_le_mul_of_nonneg_left hsq_le
          (rat_div_nonneg hMρ (by decide : (0 : Rat) < 2))
        exact r_tr h1 h2
      have hrho_l : P.rho j * w j * (γ j - w j) ≤ (M_ρ * M_β) * eT := by
        have h1 := rat_le_abs (P.rho j * w j * (γ j - w j))
        rw [rat_abs_mul, rat_abs_mul] at h1
        have hra : (P.rho j).abs = P.rho j := by rw [rat_abs_eq]; simp [P.hrho j]
        rw [hra] at h1
        have hm1 := Rat.mul_le_mul_of_nonneg_right (hrho j) (rat_abs_nonneg (w j))
        have hm2 := Rat.mul_le_mul_of_nonneg_left (hw j) hMρ
        have hm3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hm1 hm2)
          (rat_abs_nonneg (γ j - w j))
        have hm4 := Rat.mul_le_mul_of_nonneg_left (herr j) (Rat.mul_nonneg hMρ hMβ)
        exact r_tr h1 (r_tr hm3 hm4)
      rw [r_penCoord_sub_decomp P j (γ j) (w j), Rat.sub_eq_add_neg _ (P.corr w j * (γ j - w j))]
      have hlin := r_add_le (r_add_le hcorr_le hl1) hrho_l
      rw [← Rat.add_mul, ← Rat.add_mul] at hlin
      have hsum := r_add_le hrho_q hlin
      have hL : ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
            (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
            (P.rho j / 2) * ratSq (γ j - w j) + P.rho j * w j * (γ j - w j) +
            -(P.corr w j * (γ j - w j)) =
          (P.rho j / 2) * ratSq (γ j - w j) +
            (-(P.corr w j * (γ j - w j)) +
              ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
               (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
              P.rho j * w j * (γ j - w j)) := by ac_rfl
      rwa [hL]
    have hblk : ∀ g : Fin P.effNg,
        P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
        ((P.g1 g - P.g0 g : Nat) : Rat) *
          (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) := fun g => by
      let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
      have hszLeP : sz ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (P.blockSize_le_p g)
      have hszNN : 0 ≤ sz := Rat.natCast_nonneg
      have hbase_le : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
          sz * ((M_ρ / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT) := by
        rw [← P.rangeSum_const_eq_size g]
        unfold rangeSum; rw [← finSum_sub, ← finSum_sub]
        refine finSum_le fun j => ?_
        by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
        · simp only [hr]; exact hcoord j
        · simp only [hr, ↓reduceIte, Rat.sub_self]; exact Rat.le_refl
      have hMwP_nn : 0 ≤ sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) :=
        Rat.mul_nonneg hszNN (Rat.mul_nonneg (rat_div_nonneg
          (Rat.mul_nonneg Rat.natCast_nonneg hMw) (by decide)) (ratSq_nonneg eT))
      have hMwL_nn : 0 ≤ sz * ((M_w * ((P.p : Rat) * M_β + 1)) * eT) :=
        Rat.mul_nonneg hszNN (Rat.mul_nonneg (Rat.mul_nonneg hMw
          (r_an (r_mn r_nn hMβ) (by decide : (0 : Rat) ≤ 1))) heT)
      have hL1err : P.blockL1 g (vecSub γ w) ≤ sz * eT := by
        unfold blockL1 vecSub; rw [← P.rangeSum_const_eq_size g eT]
        exact rangeSum_le fun j _ _ => herr j
      have hrhs_eq : sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) =
          sz * ((M_ρ / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT) +
          (sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) +
            sz * ((M_w * ((P.p : Rat) * M_β + 1)) * eT)) := by
        dsimp only [G_1]
        simp only [r_add_div, Rat.add_mul, Rat.mul_add]; ac_rfl
      change P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
        sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT)
      rw [hrhs_eq]
      unfold blockPen; cases hk : P.gKind g
      · exact r_tr hbase_le (r_le_add_r (r_an hMwP_nn hMwL_nn))
      · -- `.elitist`: `(gw/2)*(L1(γ)² - L1(w)²) ≤ (M_w/2)*(sz*eT)² + M_w*(sz*M_β)*(sz*eT)`
        have hdL1 : (P.blockL1 g γ - P.blockL1 g w).abs ≤ sz * eT := by
          have h1 : P.blockL1 g γ - P.blockL1 g w =
              rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs - (w j).abs) := by
            unfold blockL1 rangeSum; rw [← finSum_sub]
            exact finSum_congr fun j => by
              split
              · rfl
              · exact Rat.sub_self
          rw [h1]
          have h2 : (rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs - (w j).abs)).abs ≤
              P.blockL1 g (vecSub γ w) := by
            unfold rangeSum blockL1 vecSub
            refine Rat.le_trans (finSum_abs_le_l1 _) (finSum_le fun j => ?_)
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr]; exact rat_abs_sub_abs_le (γ j) (w j)
            · simp only [hr, ↓reduceIte]; decide
          exact Rat.le_trans h2 hL1err
        have hwL1 : P.blockL1 g w ≤ sz * M_β := by
          unfold blockL1; rw [← P.rangeSum_const_eq_size g M_β]
          exact rangeSum_le fun j _ _ => hw j
        have hwL1_nn : 0 ≤ P.blockL1 g w := rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
        have hsq_d : ratSq (P.blockL1 g γ - P.blockL1 g w) ≤ ratSq (sz * eT) := by
          refine rat_sq_le_sq_of_abs_le ?_
          rw [rat_abs_eq (sz * eT), ite_eq_left (Rat.mul_nonneg hszNN heT)]; exact hdL1
        have hq_el : (P.gWeight g / 2) * ratSq (P.blockL1 g γ - P.blockL1 g w) ≤
            sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) := by
          have h1 := Rat.mul_le_mul_of_nonneg_right
            (rat_div_le_div_of_nonneg_right (hgw g) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (P.blockL1 g γ - P.blockL1 g w))
          have h2 := Rat.mul_le_mul_of_nonneg_left hsq_d
            (rat_div_nonneg hMw (by decide : (0 : Rat) < 2))
          have h3 : (M_w / 2) * ratSq (sz * eT) = (sz * sz * M_w / 2) * ratSq eT := by
            unfold ratSq; simp only [Rat.div_def]; ac_rfl
          have h4 := Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_left hszLeP hszNN) hMw
          have h5 := Rat.mul_le_mul_of_nonneg_right
            (rat_div_le_div_of_nonneg_right h4 (by decide : (0 : Rat) < 2)) (ratSq_nonneg eT)
          have h6 : (sz * (P.p : Rat) * M_w / 2) * ratSq eT =
              sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) := by
            simp only [Rat.div_def]; ac_rfl
          exact r_tr h1 (r_tr h2 (by rw [h3, ← h6]; exact h5))
        have hl_el : P.gWeight g * P.blockL1 g w * (P.blockL1 g γ - P.blockL1 g w) ≤
            sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
          have h1 := Rat.mul_le_mul_of_nonneg_left
            (Rat.le_trans (rat_le_abs _) hdL1) (Rat.mul_nonneg (P.hgWeight g) hwL1_nn)
          have h2 := Rat.mul_le_mul_of_nonneg_right (hgw g) hwL1_nn
          have h3 := Rat.mul_le_mul_of_nonneg_left hwL1 hMw
          have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h2 h3) (Rat.mul_nonneg hszNN heT)
          have h5 : M_w * (sz * M_β) * (sz * eT) = sz * (M_w * (sz * M_β) * eT) := by ac_rfl
          have h6 : M_w * (sz * M_β) ≤ M_w * ((P.p : Rat) * M_β + 1) :=
            Rat.mul_le_mul_of_nonneg_left
              (r_tr (Rat.mul_le_mul_of_nonneg_right hszLeP hMβ)
                (r_le_add_r (by decide : (0 : Rat) ≤ 1)))
              hMw
          have h7 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h6 heT) hszNN
          exact r_tr h1 (r_tr h4 (h5 ▸ h7))
        have hexpand := r_half_sq_sub (P.gWeight g) (P.blockL1 g γ) (P.blockL1 g w)
        change (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) +
            (P.gWeight g / 2) * ratSq (P.blockL1 g γ)) -
          (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) +
            (P.gWeight g / 2) * ratSq (P.blockL1 g w)) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤ _
        rw [r_add_sub_add, show ∀ a b c : Rat, a + b - c = (a - c) + b by
            intro a b c; simp only [Rat.sub_eq_add_neg]; ac_rfl, hexpand]
        exact r_add_le hbase_le (r_add_le hq_el hl_el)
      · -- `.groupSgl`: `gw * (sγ g - sw g) ≤ M_w * sz * eT`
        have hs1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (hsDiff g hk) hL1err) (P.hgWeight g)
        have hs2 := Rat.mul_le_mul_of_nonneg_right (hgw g) (Rat.mul_nonneg hszNN heT)
        have hs3 : M_w * (sz * eT) ≤ sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
          have h1 : 0 ≤ M_w * ((P.p : Rat) * M_β) * eT :=
            Rat.mul_nonneg (Rat.mul_nonneg hMw (Rat.mul_nonneg Rat.natCast_nonneg hMβ)) heT
          have h2 := Rat.mul_nonneg hszNN h1
          have heq : sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) =
              sz * (M_w * ((P.p : Rat) * M_β) * eT) + M_w * (sz * eT) := by
            rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.mul_add]; ac_rfl
          rw [heq]; exact r_le_add_l h2
        rw [r_add_sub_add, show ∀ a b c : Rat, a + b - c = (a - c) + b by
            intro a b c; simp only [Rat.sub_eq_add_neg]; ac_rfl, ← r_mul_sub]
        exact r_add_le hbase_le (r_tr (r_tr hs1 (r_tr hs2 hs3)) (r_le_add_l hMwP_nn))
    have hsum := finSum_le hblk
    have hpull : finSum (fun g : Fin P.effNg =>
        ((P.g1 g - P.g0 g : Nat) : Rat) *
          (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT)) =
        (P.p : Rat) * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) := by
      have h1 : finSum (fun g : Fin P.effNg =>
          ((P.g1 g - P.g0 g : Nat) : Rat) *
            (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT)) =
          (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) *
            finSum (fun g : Fin P.effNg => ((P.g1 g - P.g0 g : Nat) : Rat)) := by
        rw [← finSum_mul_left]; exact finSum_congr fun g => Rat.mul_comm _ _
      rw [h1, P.finSum_blockSize_eq_p, Rat.mul_comm]
    rwa [hpull] at hsum
  have hhalf := r_ml hmv (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
  have hcomb := r_add_le hhalf hblocks
  have hcomb_eq : (1 / 2) * ((P.n : Rat) * ((P.p : Rat) * (P.p : Rat) * ratSq M_X * ratSq eT)) +
      (P.p : Rat) * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) =
      ((P.p : Rat) * ((P.n : Rat) * (P.p : Rat) * ratSq M_X + M_ρ + (P.p : Rat) * M_w) / 2) *
        ratSq eT +
      (P.p : Rat) * G_1 * eT := by
    simp only [Rat.div_def, Rat.one_mul, Rat.mul_add, Rat.add_mul]; ac_rfl
  rw [hexp]; exact r_tr hcomb (hcomb_eq ▸ Rat.le_refl)

/-! ## 3. Exact Elitist / BWEN Coordinate-Step Theory -/

/-- Effective Elitist weight on block `g` (`0` for `.bwen`, `P.gWeight g` otherwise). -/
@[expose] public def elitistEffWeight (P : UnifiedProb) (g : Fin P.effNg) : Rat :=
  if P.gKind g = .bwen then 0 else P.gWeight g

/-- Sum of `|β k|` over `k ∈ g, k ≠ j`. -/
@[expose] public def elitistOtherL1 (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p)
    (j : Fin P.p) : Rat :=
  rangeSum (P.g0 g) (P.g1 g) (fun k => if k = j then 0 else (β k).abs)

/-- Exact 1D Elitist/BWEN coordinate minimizer matching `bwen_vsolv_update_group_elitist`. -/
@[expose] public def elitistCoordTarget (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p)
    (j : Fin P.p) : Rat :=
  let gw := P.elitistEffWeight g
  let a := P.colSq j + P.rho j + gw
  let c := P.colSq j * β j + P.corr β j
  let addL1 := gw * P.elitistOtherL1 g β j
  optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j + addL1) (P.lamNeg j + addL1) c / a)

theorem elitistEffWeight_nonneg (P : UnifiedProb) (g : Fin P.effNg) :
    0 ≤ P.elitistEffWeight g := by
  unfold elitistEffWeight; split
  · decide
  · exact P.hgWeight g

theorem elitistOtherL1_nonneg (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p) (j : Fin P.p) :
    0 ≤ P.elitistOtherL1 g β j :=
  rangeSum_nonneg fun k _ _ => by
    split
    · decide
    · exact rat_abs_nonneg _

theorem blockL1_eq_abs_add_other (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p)
    {j : Fin P.p} (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g) :
    P.blockL1 g β = (β j).abs + P.elitistOtherL1 g β j := by
  unfold blockL1 elitistOtherL1 rangeSum
  have hc : finSum (fun k : Fin P.p =>
      if P.g0 g ≤ k.val ∧ k.val < P.g1 g then (β k).abs else 0) =
      finSum (fun k : Fin P.p =>
        (if k = j then (β j).abs else 0) +
        (if P.g0 g ≤ k.val ∧ k.val < P.g1 g then if k = j then 0 else (β k).abs else 0)) :=
    finSum_congr fun k => by
      by_cases hkj : k = j
      · subst hkj; simp [hj0, hj1, Rat.add_zero]
      · by_cases hr : P.g0 g ≤ k.val ∧ k.val < P.g1 g <;> simp [hkj, hr, Rat.zero_add]
  rw [hc, finSum_add, finSum_ite_eq]

theorem elitistOtherL1_setCoord (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p)
    (j : Fin P.p) (z : Rat) :
    P.elitistOtherL1 g (setCoord β j z) j = P.elitistOtherL1 g β j := by
  unfold elitistOtherL1
  refine rangeSum_congr fun k _ _ => ?_
  by_cases hkj : k = j
  · simp [hkj]
  · unfold setCoord; simp [hkj]

theorem elitistCoordTarget_sat (P : UnifiedProb) (g : Fin P.effNg) (β : RVec P.p) (j : Fin P.p) :
    loSat (P.lo j) (P.elitistCoordTarget g β j) ∧ hiSat (P.hi j) (P.elitistCoordTarget g β j) :=
  optClamp_sat (P.hbox j) _

/-- Exact 1D objective expansion for a coordinate update inside a `.bwen` or `.elitist` block
(or a `.groupSgl` block with `gWeight = 0`). -/
public theorem elitist_obj_setCoord_sub (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    (β : RVec P.p) (s : Fin P.effNg → Rat) {j : Fin P.p}
    (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g) (z : Rat) :
    let gw := P.elitistEffWeight g
    let S := P.elitistOtherL1 g β j
    P.unifiedObj (setCoord β j z) s - P.unifiedObj β s =
      (P.colSq j / 2) * ratSq (z - β j) - P.corr β j * (z - β j) +
      (P.penCoord j z - P.penCoord j (β j)) +
      (gw / 2) * (ratSq (z.abs + S) - ratSq ((β j).abs + S)) := by
  intro gw S
  unfold unifiedObj
  have hres : normSq (P.res (setCoord β j z)) - normSq (P.res β) =
      P.colSq j * ratSq (z - β j) - 2 * (z - β j) * P.corr β j := by
    unfold normSq colSq corr dot col ratSq; rw [← finSum_sub]
    have hc : finSum (fun i => P.res (setCoord β j z) i * P.res (setCoord β j z) i -
          P.res β i * P.res β i) =
        finSum (fun i => ((z - β j) * (z - β j)) * (P.X i j * P.X i j) +
          (-2 * (z - β j)) * (P.X i j * P.res β i)) :=
      finSum_congr fun i => by rw [P.res_setCoord, r_sq_sub_expand]; ac_rfl
    rw [hc, finSum_add, finSum_mul_left, finSum_mul_left]
    unfold normSq ratSq
    rw [Rat.mul_comm ((z - β j) * (z - β j)), Rat.neg_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
  have hblk_diff : finSum (fun g' : Fin P.effNg => P.blockPen g' (setCoord β j z) (s g')) -
      finSum (fun g' : Fin P.effNg => P.blockPen g' β (s g')) =
      P.blockPen g (setCoord β j z) (s g) - P.blockPen g β (s g) := by
    rw [← finSum_sub]
    have hc : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' (setCoord β j z) (s g') - P.blockPen g' β (s g')) =
        finSum (fun g' : Fin P.effNg =>
          if g' = g then P.blockPen g (setCoord β j z) (s g) - P.blockPen g β (s g) else 0) :=
      finSum_congr fun g' => by
        by_cases hgg : g' = g
        · subst hgg; simp
        · simp only [hgg, ↓reduceIte]
          have hdisj : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' →
              setCoord β j z k = β k := fun k hk0 hk1 => by
            have hkj : k ≠ j := by
              intro heq; subst heq
              have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
                fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
              have hne : g'.val ≠ g.val := fun hv => hgg (Fin.ext hv)
              unfold g0 at hj0 hk0; unfold g1 at hj1 hk1
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have hptr := hle g'.succ g.castSucc (Nat.succ_le_of_lt hlt)
                exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hk1 hptr) hj0
              · have hptr := hle g.succ g'.castSucc (Nat.succ_le_of_lt hgt)
                exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hj1 hptr) hk0
            unfold setCoord; simp [hkj]
          rw [P.blockPen_congr g' hdisj, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have hpenJ : rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (setCoord β j z k)) -
      rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k)) =
      P.penCoord j z - P.penCoord j (β j) := by
    unfold rangeSum; rw [← finSum_sub]
    have hc : finSum (fun k =>
        (if P.g0 g ≤ k.val ∧ k.val < P.g1 g then P.penCoord k (setCoord β j z k) else 0) -
        (if P.g0 g ≤ k.val ∧ k.val < P.g1 g then P.penCoord k (β k) else 0)) =
        finSum (fun k => if k = j then P.penCoord j z - P.penCoord j (β j) else 0) :=
      finSum_congr fun k => by
        by_cases hkj : k = j
        · subst hkj; unfold setCoord; simp [hj0, hj1]
        · unfold setCoord
          by_cases hr : P.g0 g ≤ k.val ∧ k.val < P.g1 g <;> simp [hkj, hr, Rat.sub_self]
    rw [hc, finSum_ite_eq]
  have hL1z : P.blockL1 g (setCoord β j z) = z.abs + S := by
    rw [P.blockL1_eq_abs_add_other g (setCoord β j z) hj0 hj1, P.elitistOtherL1_setCoord]
    unfold setCoord; simp [S]
  have hL1b : P.blockL1 g β = (β j).abs + S := P.blockL1_eq_abs_add_other g β hj0 hj1
  have hobj_split : (1 / 2) * normSq (P.res (setCoord β j z)) +
        finSum (fun g' : Fin P.effNg => P.blockPen g' (setCoord β j z) (s g')) -
      ((1 / 2) * normSq (P.res β) + finSum (fun g' : Fin P.effNg => P.blockPen g' β (s g'))) =
      (1 / 2) * (normSq (P.res (setCoord β j z)) - normSq (P.res β)) +
      (P.blockPen g (setCoord β j z) (s g) - P.blockPen g β (s g)) := by
    rw [r_add_sub_add, ← r_mul_sub, hblk_diff]
  have hquad : (1 / 2) * (P.colSq j * ratSq (z - β j) - 2 * (z - β j) * P.corr β j) =
      (P.colSq j / 2) * ratSq (z - β j) - P.corr β j * (z - β j) := by
    rw [r_mul_sub,
      show (1 / 2 : Rat) * (2 * (z - β j) * P.corr β j) =
        ((1 / 2 : Rat) * 2) * (P.corr β j * (z - β j)) by ac_rfl,
      r_div_two_mul_two, Rat.one_mul]
    congr 1; simp only [Rat.div_def, Rat.one_mul]; ac_rfl
  rw [hobj_split, hres, hquad]
  rcases hkind with hkb | hke | hgw0
  · have hgwz : gw = 0 := by dsimp only [gw]; unfold elitistEffWeight; simp [hkb]
    unfold blockPen
    rw [hkb, hgwz, hpenJ, r_zero_div, Rat.zero_mul, Rat.add_zero]
  · have hgwE : gw = P.gWeight g := by dsimp only [gw]; unfold elitistEffWeight; simp [hke]
    unfold blockPen; rw [hke, ← hgwE]
    have hpen1 : (rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (setCoord β j z k)) +
        (gw / 2) * ratSq (P.blockL1 g (setCoord β j z))) -
      (rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k)) +
        (gw / 2) * ratSq (P.blockL1 g β)) =
      (P.penCoord j z - P.penCoord j (β j)) +
        (gw / 2) * (ratSq (z.abs + S) - ratSq ((β j).abs + S)) := by
      rw [r_add_sub_add, hpenJ, ← r_mul_sub, hL1z, hL1b]
    unfold blockL1 at hpen1; rw [hpen1, ← Rat.add_assoc]
  · have hgwz : gw = 0 := by
      dsimp only [gw]; unfold elitistEffWeight
      split
      · rfl
      · exact hgw0
    unfold blockPen; rw [hgwz, r_zero_div, Rat.zero_mul, Rat.add_zero]
    cases P.gKind g <;> dsimp only
    · rw [hpenJ]
    · rw [hgw0, r_zero_div, Rat.zero_mul, Rat.add_zero, Rat.zero_mul, Rat.add_zero, hpenJ]
    · rw [hgw0, Rat.zero_mul, Rat.add_zero, Rat.add_zero, hpenJ]

/-- **Exact Elitist / BWEN 1D Quadratic Excess (`<= std3`):** -/
public theorem elitist_coord_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    (β : RVec P.p) (s : Fin P.effNg → Rat) {j : Fin P.p}
    (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g)
    (hcurv : 0 < P.colSq j + P.rho j + P.elitistEffWeight g)
    {z : Rat} (hz : loSat (P.lo j) z ∧ hiSat (P.hi j) z) :
    let t := P.elitistCoordTarget g β j
    let a := P.colSq j + P.rho j + P.elitistEffWeight g
    P.unifiedObj (setCoord β j z) s - P.unifiedObj (setCoord β j t) s ≥
      (a / 2) * ratSq (z - t) := by
  intro t a
  let gw := P.elitistEffWeight g
  let S := P.elitistOtherL1 g β j
  let c := P.colSq j * β j + P.corr β j
  have hlam : 0 ≤ (P.lamPos j + gw * S) + (P.lamNeg j + gw * S) := by
    have hgwS := Rat.mul_nonneg (P.elitistEffWeight_nonneg g) (P.elitistOtherL1_nonneg g β j)
    exact r_an (r_an (P.hlamPos j) hgwS) (r_an (P.hlamNeg j) hgwS)
  have hex := scalar_optClamped_soft_excess hcurv hlam (P.hbox j) hz (g := c)
  have h1 := P.elitist_obj_setCoord_sub g hkind β s hj0 hj1 z
  have h2 := P.elitist_obj_setCoord_sub g hkind β s hj0 hj1 t
  have hsub : P.unifiedObj (setCoord β j z) s - P.unifiedObj (setCoord β j t) s =
      ((a / 2) * ratSq z - c * z + (P.lamPos j + gw * S) * ratPosPart z +
        (P.lamNeg j + gw * S) * ratNegPart z) -
      ((a / 2) * ratSq t - c * t + (P.lamPos j + gw * S) * ratPosPart t +
        (P.lamNeg j + gw * S) * ratNegPart t) := by
    have hre : ∀ x : Rat, (gw / 2) * ratSq (x.abs + S) =
        (gw / 2) * ratSq x + gw * S * ratPosPart x + gw * S * ratNegPart x +
        (gw / 2) * ratSq S := fun x => by
      rw [r_sq_add, rat_abs_sq x, Rat.mul_add, Rat.mul_add,
        show (gw / 2) * (2 * x.abs * S) = (gw / 2 * 2) * (S * x.abs) by ac_rfl,
        r_div_two_mul_two, ← rat_posPart_add_negPart x, Rat.mul_add, Rat.mul_add]
      have hm1 : gw * (S * ratPosPart x) = gw * S * ratPosPart x := by ac_rfl
      have hm2 : gw * (S * ratNegPart x) = gw * S * ratNegPart x := by ac_rfl
      rw [hm1, hm2]; ac_rfl
    have hterm : ∀ x : Rat,
        (P.colSq j / 2) * ratSq (x - β j) - P.corr β j * (x - β j) + P.penCoord j x +
          (gw / 2) * ratSq (x.abs + S) =
        ((a / 2) * ratSq x - c * x + (P.lamPos j + gw * S) * ratPosPart x +
          (P.lamNeg j + gw * S) * ratNegPart x) +
        ((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j + (gw / 2) * ratSq S) := fun x => by
      rw [r_sq_sub, Rat.mul_add, r_mul_sub, r_mul_sub, hre x]
      unfold penCoord
      dsimp only [a, c, gw]
      rw [r_add_div, r_add_div, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul,
        show (P.colSq j / 2) * (2 * x * β j) = (P.colSq j / 2 * 2) * (β j * x) by ac_rfl,
        r_div_two_mul_two]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      have hm1 : P.colSq j * (β j * x) = P.colSq j * β j * x := by ac_rfl
      rw [hm1]; ac_rfl
    have hshift : ∀ x : Rat,
        (P.colSq j / 2) * ratSq (x - β j) - P.corr β j * (x - β j) +
          (P.penCoord j x - P.penCoord j (β j)) +
          (gw / 2) * (ratSq (x.abs + S) - ratSq ((β j).abs + S)) =
        ((a / 2) * ratSq x - c * x + (P.lamPos j + gw * S) * ratPosPart x +
          (P.lamNeg j + gw * S) * ratNegPart x) +
        (((P.colSq j / 2) * ratSq (β j) + P.corr β j * β j + (gw / 2) * ratSq S) -
          (P.penCoord j (β j) + (gw / 2) * ratSq ((β j).abs + S))) := fun x => by
      rw [r_mul_sub (gw / 2),
        show (P.colSq j / 2) * ratSq (x - β j) - P.corr β j * (x - β j) +
            (P.penCoord j x - P.penCoord j (β j)) +
            ((gw / 2) * ratSq (x.abs + S) - (gw / 2) * ratSq ((β j).abs + S)) =
          ((P.colSq j / 2) * ratSq (x - β j) - P.corr β j * (x - β j) + P.penCoord j x +
            (gw / 2) * ratSq (x.abs + S)) -
          (P.penCoord j (β j) + (gw / 2) * ratSq ((β j).abs + S)) by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        hterm x]
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [r_sub_eq_sub_sub _ _ (P.unifiedObj β s), h1, h2]
    dsimp only [gw, S] at hshift ⊢
    rw [hshift z, hshift t, r_add_sub_add, Rat.sub_self, Rat.add_zero]
  rw [hsub]; exact hex

/-- **Magic Elitist / BWEN Single-Coordinate Subgradient Lower Bound (`<= std3`):**
For `hat := setCoord β j t` where `t = P.elitistCoordTarget g β j`:
`penCoord j z - penCoord j t + gw * blockL1 g hat * (|z| - |t|) ≥
  corr hat j * (z - t) + (rho j / 2) * (z - t)²`! -/
public theorem elitist_coord_subgrad_lower (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    (β : RVec P.p) {j : Fin P.p}
    (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g)
    (hcurv : 0 < P.colSq j + P.rho j + P.elitistEffWeight g)
    {z : Rat} (hz : loSat (P.lo j) z ∧ hiSat (P.hi j) z) :
    let t := P.elitistCoordTarget g β j
    let hat := setCoord β j t
    let gw := P.elitistEffWeight g
    P.penCoord j z - P.penCoord j t + gw * P.blockL1 g hat * (z.abs - t.abs) ≥
      P.corr hat j * (z - t) + (P.rho j / 2) * ratSq (z - t) := by
  intro t hat gw
  have hset_eq : setCoord hat j z = setCoord β j z := by
    funext i; dsimp only [hat]; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  have hhatj : hat j = t := by dsimp only [hat]; unfold setCoord; simp
  have hex := P.elitist_coord_quadratic_excess g hkind β (fun _ => 0) hj0 hj1 hcurv hz
  have hsub := P.elitist_obj_setCoord_sub g hkind hat (fun _ => 0) hj0 hj1 z
  rw [hset_eq, hhatj] at hsub
  have hL1hat : P.blockL1 g hat = t.abs + P.elitistOtherL1 g hat j := by
    have h := P.blockL1_eq_abs_add_other g hat hj0 hj1
    rwa [hhatj] at h
  have hkey : (gw / 2) * (ratSq (z.abs + P.elitistOtherL1 g hat j) -
        ratSq (t.abs + P.elitistOtherL1 g hat j) - ratSq (z - t)) ≤
      gw * P.blockL1 g hat * (z.abs - t.abs) := by
    rw [hL1hat]
    let O := P.elitistOtherL1 g hat j
    have halg : (gw / 2) * (ratSq (z.abs + O) - ratSq (t.abs + O) - ratSq (z - t)) =
        gw * (t * (z - t) + O * (z.abs - t.abs)) := by
      rw [r_sq_add, r_sq_add, r_sq_sub, rat_abs_sq z, rat_abs_sq t]
      have hinner :
          ratSq z + 2 * z.abs * O + ratSq O - (ratSq t + 2 * t.abs * O + ratSq O) -
            (ratSq z - 2 * z * t + ratSq t) =
          2 * (t * (z - t) + O * (z.abs - t.abs)) := by
        unfold ratSq
        rw [Rat.mul_add, r_mul_sub, r_mul_sub, r_mul_sub, r_mul_sub]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show z * z + 2 * z.abs * O + O * O + (-(t * t) + -(2 * t.abs * O) + -(O * O)) +
              (-(z * z) + 2 * z * t + -(t * t)) =
            (z * z + -(z * z)) + (O * O + -(O * O)) +
              (2 * z * t + (-(t * t) + -(t * t)) + (2 * z.abs * O + -(2 * t.abs * O))) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add,
          ← Rat.neg_add, ← r_two_mul (t * t),
          show 2 * (t * z) = 2 * z * t by ac_rfl,
          show 2 * (O * z.abs) = 2 * z.abs * O by ac_rfl,
          show 2 * (O * t.abs) = 2 * t.abs * O by ac_rfl]
      rw [hinner,
        show (gw / 2) * (2 * (t * (z - t) + O * (z.abs - t.abs))) =
          (gw / 2 * 2) * (t * (z - t) + O * (z.abs - t.abs)) by ac_rfl,
        r_div_two_mul_two]
    have htz : t * z ≤ t.abs * z.abs := by
      rw [← rat_abs_mul]; exact rat_le_abs (t * z)
    have htt : t * t = t.abs * t.abs := (rat_abs_sq t).symm
    have hcmp : t * (z - t) ≤ t.abs * (z.abs - t.abs) := by
      rw [r_mul_sub, r_mul_sub, htt]; exact r_sub_le htz Rat.le_refl
    have hsum : t * (z - t) + O * (z.abs - t.abs) ≤ (t.abs + O) * (z.abs - t.abs) := by
      rw [Rat.add_mul]; exact r_ar hcmp
    have hmul := Rat.mul_le_mul_of_nonneg_left hsum (P.elitistEffWeight_nonneg g)
    rw [halg, Rat.mul_assoc]; exact hmul
  dsimp only [t, hat, gw] at hex hsub hkey ⊢
  rw [hsub] at hex
  have hshift := r_ar (c := -((P.colSq j / 2) * ratSq (z - t)) + P.corr hat j * (z - t) +
      -((gw / 2) * ratSq (z - t))) hex
  have hL : ((P.colSq j + P.rho j + gw) / 2) * ratSq (z - t) +
        (-((P.colSq j / 2) * ratSq (z - t)) + P.corr hat j * (z - t) +
          -((gw / 2) * ratSq (z - t))) =
      P.corr hat j * (z - t) + (P.rho j / 2) * ratSq (z - t) := by
    rw [r_add_div, r_add_div, Rat.add_mul, Rat.add_mul]
    rw [show (P.colSq j / 2) * ratSq (z - t) + (P.rho j / 2) * ratSq (z - t) +
          (gw / 2) * ratSq (z - t) +
          (-((P.colSq j / 2) * ratSq (z - t)) + P.corr hat j * (z - t) +
            -((gw / 2) * ratSq (z - t))) =
        ((P.colSq j / 2) * ratSq (z - t) + -((P.colSq j / 2) * ratSq (z - t))) +
        ((gw / 2) * ratSq (z - t) + -((gw / 2) * ratSq (z - t))) +
        (P.corr hat j * (z - t) + (P.rho j / 2) * ratSq (z - t)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
  have hR : ((P.colSq j / 2) * ratSq (z - t) - P.corr hat j * (z - t) +
          (P.penCoord j z - P.penCoord j t) +
          (gw / 2) * (ratSq (z.abs + P.elitistOtherL1 g hat j) -
            ratSq (t.abs + P.elitistOtherL1 g hat j))) +
        (-((P.colSq j / 2) * ratSq (z - t)) + P.corr hat j * (z - t) +
          -((gw / 2) * ratSq (z - t))) =
      (P.penCoord j z - P.penCoord j t) +
        (gw / 2) * (ratSq (z.abs + P.elitistOtherL1 g hat j) -
          ratSq (t.abs + P.elitistOtherL1 g hat j) - ratSq (z - t)) := by
    rw [r_mul_sub (gw / 2) _ (ratSq (z - t))]
    have hcancel : ∀ a b c d e : Rat,
        (a - b + c + d) + (-a + b + -e) = c + (d - e) := fun a b c d e => by
      simp only [Rat.sub_eq_add_neg]
      rw [show a + -b + c + d + (-a + b + -e) =
          (a + -a) + (-b + b) + (c + (d + -e)) by ac_rfl,
        Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add]
    exact hcancel _ _ _ _ _
  rw [hL, hR] at hshift
  exact r_tr hshift (r_al hkey)

/-- 1D Elitist/BWEN objective Lipschitz-plus-quadratic excess for a rounded coordinate step. -/
public theorem elitist_coord_obj_lipschitz_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    {M_X M_y M_β M_lam M_ρ M_w eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam)
    (hMρ : 0 ≤ M_ρ) (hMw : 0 ≤ M_w) (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ) (hgw : P.gWeight g ≤ M_w)
    {β : RVec P.p} (hβ : ∀ k, (β k).abs ≤ M_β) (s : Fin P.effNg → Rat)
    {j : Fin P.p} (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g)
    {z t : Rat} (ht : t.abs ≤ M_β) (herr : (z - t).abs ≤ eT) :
    let M_r := M_y + (P.p : Rat) * M_X * M_β
    let c_max := (P.n : Rat) * ratSq M_X + M_ρ + M_w
    let G_1 := (P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β + M_w * (P.p : Rat) * M_β
    P.unifiedObj (setCoord β j z) s - P.unifiedObj (setCoord β j t) s ≤
      (c_max / 2) * ratSq eT + G_1 * eT := by
  intro M_r c_max G_1
  let βt := setCoord β j t
  have hβt_bd : ∀ k, (βt k).abs ≤ M_β := fun k => by
    dsimp only [βt]; unfold setCoord; split
    · exact ht
    · exact hβ k
  have hset : setCoord βt j z = setCoord β j z := by
    funext k; dsimp only [βt]; unfold setCoord; by_cases hk : k = j <;> simp [hk]
  have hsub := P.elitist_obj_setCoord_sub g hkind βt s hj0 hj1 z
  rw [hset, show βt j = t by dsimp only [βt]; unfold setCoord; simp] at hsub
  have hcol_le : P.colSq j ≤ (P.n : Rat) * ratSq M_X := by
    unfold colSq normSq col; rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq M_X]; simp [hMX, hX i j]
  have hgw_le : P.elitistEffWeight g ≤ M_w := by
    unfold elitistEffWeight; split
    · exact hMw
    · exact hgw
  have hsq_le : ratSq (z - t) ≤ ratSq eT := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT]; simp [heT, herr]
  have hsq_abs_le : ratSq (z.abs - t.abs) ≤ ratSq eT := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT]; simp [heT]
    exact Rat.le_trans (rat_abs_sub_abs_le z t) herr
  have hquad1 : ((P.colSq j + P.rho j) / 2) * ratSq (z - t) ≤
      (((P.n : Rat) * ratSq M_X + M_ρ) / 2) * ratSq eT := by
    have hsumLe : P.colSq j + P.rho j ≤ (P.n : Rat) * ratSq M_X + M_ρ :=
      r_add_le hcol_le (hrho j)
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right hsumLe (by decide : (0 : Rat) < 2)) (ratSq_nonneg (z - t))
    have hsumNN : 0 ≤ (P.n : Rat) * ratSq M_X + M_ρ :=
      r_an (r_mn r_nn (ratSq_nonneg M_X)) hMρ
    have h2 := Rat.mul_le_mul_of_nonneg_left hsq_le
      (rat_div_nonneg hsumNN (by decide : (0 : Rat) < 2))
    exact r_tr h1 h2
  have hcorr_le : -(P.corr βt j * (z - t)) ≤ ((P.n : Rat) * M_X * M_r) * eT := by
    have h1 := rat_le_abs (-(P.corr βt j * (z - t)))
    rw [rat_abs_neg, rat_abs_mul] at h1
    have hc := P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hβt_bd j
    have hm1 := Rat.mul_le_mul_of_nonneg_right hc (rat_abs_nonneg (z - t))
    have hMrNN : 0 ≤ M_r := r_an hMy (r_mn (r_mn r_nn hMX) hMβ)
    have hm2 := Rat.mul_le_mul_of_nonneg_left herr
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) hMX) hMrNN)
    exact r_tr h1 (r_tr hm1 hm2)
  have hl1 : (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t) ≤ M_lam * eT := by
    have h1 := l1_asym_sub_le' (P.hlamPos j) (hlam j).1 (P.hlamNeg j) (hlam j).2 (z := z) (t := t)
    exact r_tr h1 (Rat.mul_le_mul_of_nonneg_left herr hMlam)
  have hrho_l : P.rho j * t * (z - t) ≤ (M_ρ * M_β) * eT := by
    have h1 := rat_le_abs (P.rho j * t * (z - t))
    rw [rat_abs_mul, rat_abs_mul] at h1
    have hra : (P.rho j).abs = P.rho j := by rw [rat_abs_eq]; simp [P.hrho j]
    rw [hra] at h1
    have hm1 := Rat.mul_le_mul_of_nonneg_right (hrho j) (rat_abs_nonneg t)
    have hm2 := Rat.mul_le_mul_of_nonneg_left ht hMρ
    have hm3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hm1 hm2) (rat_abs_nonneg (z - t))
    have hm4 := Rat.mul_le_mul_of_nonneg_left herr (Rat.mul_nonneg hMρ hMβ)
    exact r_tr h1 (r_tr hm3 hm4)
  have hel_le : (P.elitistEffWeight g / 2) *
      (ratSq (z.abs + P.elitistOtherL1 g βt j) - ratSq (t.abs + P.elitistOtherL1 g βt j)) ≤
      (M_w / 2) * ratSq eT + (M_w * (P.p : Rat) * M_β) * eT := by
    let L1t := t.abs + P.elitistOtherL1 g βt j
    have hL1t_eq : L1t = P.blockL1 g βt := by
      have h := P.blockL1_eq_abs_add_other g βt hj0 hj1
      rw [show βt j = t by dsimp only [βt]; unfold setCoord; simp] at h
      exact h.symm
    have hL1t_nn : 0 ≤ L1t := by rw [hL1t_eq]; exact rangeSum_nonneg fun k _ _ => rat_abs_nonneg _
    have hL1t_le : L1t ≤ (P.p : Rat) * M_β := by
      rw [hL1t_eq]; unfold blockL1
      exact Rat.le_trans (rangeSum_le fun k _ _ => hβt_bd k) (P.rangeSum_const_le_p g hMβ)
    have hexp2 : (P.elitistEffWeight g / 2) *
        (ratSq (z.abs + P.elitistOtherL1 g βt j) - ratSq (t.abs + P.elitistOtherL1 g βt j)) =
        (P.elitistEffWeight g / 2) * ratSq (z.abs - t.abs) +
        P.elitistEffWeight g * L1t * (z.abs - t.abs) := by
      have hsubO : (z.abs + P.elitistOtherL1 g βt j) - (t.abs + P.elitistOtherL1 g βt j) =
          z.abs - t.abs := by
        rw [r_add_sub_add, Rat.sub_self, Rat.add_zero]
      rw [r_mul_sub, r_half_sq_sub, hsubO]
    rw [hexp2]
    have hq2 : (P.elitistEffWeight g / 2) * ratSq (z.abs - t.abs) ≤ (M_w / 2) * ratSq eT := by
      have h1 := Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right hgw_le (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (z.abs - t.abs))
      have h2 := Rat.mul_le_mul_of_nonneg_left hsq_abs_le
        (rat_div_nonneg hMw (by decide : (0 : Rat) < 2))
      exact r_tr h1 h2
    have hl2 : P.elitistEffWeight g * L1t * (z.abs - t.abs) ≤ (M_w * (P.p : Rat) * M_β) * eT := by
      have hdiff_le : z.abs - t.abs ≤ eT :=
        Rat.le_trans (rat_le_abs _) (Rat.le_trans (rat_abs_sub_abs_le z t) herr)
      have h1 := Rat.mul_le_mul_of_nonneg_left hdiff_le
        (Rat.mul_nonneg (P.elitistEffWeight_nonneg g) hL1t_nn)
      have h2 := Rat.mul_le_mul_of_nonneg_right hgw_le hL1t_nn
      have h3 := Rat.mul_le_mul_of_nonneg_left hL1t_le hMw
      have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h2 h3) heT
      rw [Rat.mul_assoc M_w]
      exact r_tr h1 h4
    exact r_add_le hq2 hl2
  rw [r_penCoord_sub_decomp P j z t] at hsub
  have hL : P.unifiedObj (setCoord β j z) s - P.unifiedObj (setCoord β j t) s =
      ((P.colSq j + P.rho j) / 2) * ratSq (z - t) + -(P.corr βt j * (z - t)) +
      ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
       (P.lamPos j * ratPosPart t + P.lamNeg j * ratNegPart t)) +
      P.rho j * t * (z - t) +
      (P.elitistEffWeight g / 2) *
        (ratSq (z.abs + P.elitistOtherL1 g βt j) - ratSq (t.abs + P.elitistOtherL1 g βt j)) := by
    rw [hsub, r_add_div, Rat.add_mul, Rat.sub_eq_add_neg _ (P.corr βt j * (z - t))]; ac_rfl
  have hR : ((((P.n : Rat) * ratSq M_X + M_ρ) / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r) * eT +
      M_lam * eT + (M_ρ * M_β) * eT) +
      ((M_w / 2) * ratSq eT + (M_w * (P.p : Rat) * M_β) * eT) =
      (c_max / 2) * ratSq eT + G_1 * eT := by
    dsimp only [c_max, G_1]
    simp only [r_add_div, Rat.add_mul]; ac_rfl
  rw [hL, ← hR]
  exact r_add_le (r_add_le (r_add_le (r_add_le hquad1 hcorr_le) hl1) hrho_l) hel_le

end UnifiedProb

end

end LeanQbe.T.Examples.NumOpt.Spec
