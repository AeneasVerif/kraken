/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockBase
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Tier2BlockConvergence`: Disjoint-Block Perturbed CD Contraction (`<= std3`)

Zero-Mathlib (`Init`/`Rat` only, `<= std3`) finite-precision convergence theory generalizing
`BwenConvergence.perturbed_ccd_cycle_contraction` (`ρMin > 0`) to arbitrary disjoint Tier-2
blocks (`BWEN`, `ELITIST`, `GROUP_SGL`):
1. Exact rational Group-SGL proximal-gradient & bisection theory (`sglRatBisect`,
   `sgl_virtual_target_quadratic_excess`, `sgl_majorization_quad`, `sgl_zeroX_quadratic_excess`,
   `sgl_unb_closedForm_close_to_bisect`, `sgl_singleton_quadratic_excess`).
2. Per-block suboptimality lower bounds (`sgl_block_subgrad_lower`, `elitist_block_subgrad_lower`).
3. Static a priori regime (`Tier2BlockRegime`) and computable iteration bound (`codeIterBound`).
4. Master perturbed disjoint-block CD contraction (`perturbed_tier2_block_cycle_contraction`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 0. Private Pure-Kernel `Rat` & `optClamp` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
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
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_lt_neg {a b : Rat} : -a < -b ↔ b < a :=
  ⟨fun h => r_lt_of_not_le fun hle => r_not_le h (Rat.neg_le_neg hle),
   fun h => r_lt_of_not_le fun hle => r_not_le h (by
     have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_neg, Rat.neg_neg] at h1)⟩
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -b + (b + -c) = (-b + b) + (a + -c) by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
private theorem r_sub_sub_cancel_r (a b c : Rat) : (a - c) - (b - c) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a + -c + (-b + c) = (c + -c) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
private theorem r_add_sub_add_r (a b c : Rat) : (a + c) - (b + c) = a - b := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a + c + (-b + -c) = (c + -c) + (a + -b) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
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
private theorem r_four_eq : (2 : Rat) * 2 = 4 := by
  change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel 1 (by decide : (1 : Rat) ≠ 0); rwa [Rat.one_mul] at h
private theorem r_div_one (x : Rat) : x / 1 = x := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_div_add (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_div_eq_of_mul {a b c : Rat} (hb : b ≠ 0) (h : a * b = c) : a = c / b :=
  (Rat.mul_div_cancel (a := a) hb).symm.trans (congrArg (· / b) h)
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := r_div_two_mul_two 1
private theorem r_div_sq {d : Rat} (hd : d ≠ 0) (x : Rat) :
    ratSq (x / d) = (1 / ratSq d) * ratSq x := by
  have hd2 : ratSq d ≠ 0 := fun h0 => by
    have h1 := congrArg (· * d⁻¹) h0; unfold ratSq at h1
    rw [Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one, Rat.zero_mul] at h1
    exact hd h1
  refine (r_div_eq_of_mul (c := ratSq x) hd2 ?_).trans ?_
  · unfold ratSq
    rw [show x / d * (x / d) * (d * d) = (x / d * d) * (x / d * d) by ac_rfl,
      r_div_mul_cancel hd]
  · rw [Rat.div_def, Rat.div_def 1, Rat.one_mul, Rat.mul_comm]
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
private theorem r_half_sq_diff (c a b : Rat) :
    (c / 2) * ratSq a - (c / 2) * ratSq b = (c / 2) * ratSq (a - b) + c * b * (a - b) := by
  rw [r_sq_sub, Rat.mul_add, r_mul_sub, r_mul_sub (c * b),
    show (c / 2) * (2 * a * b) = c * b * a by
      rw [show (c / 2) * (2 * a * b) = (c / 2 * 2) * (b * a) by ac_rfl, r_div_two_mul_two]; ac_rfl,
    show c * b * b = (c / 2) * ratSq b + (c / 2) * ratSq b by
      unfold ratSq; rw [← r_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2, r_div_two_mul_two]; ac_rfl]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show (c / 2) * ratSq a + -(c * b * a) + (c / 2) * ratSq b +
        (c * b * a + (-((c / 2) * ratSq b) + -((c / 2) * ratSq b))) =
      (c * b * a + -(c * b * a)) + ((c / 2) * ratSq b + -((c / 2) * ratSq b)) +
      ((c / 2) * ratSq a + -((c / 2) * ratSq b)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
private theorem r_young_plus {d : Rat} (hd : 0 < d) (r x : Rat) :
    -(1 / (2 * d)) * ratSq r ≤ r * x + (d / 2) * ratSq x := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r + d * x)) h2d
  have halg : ratSq (r + d * x) / (2 * d) =
      (1 / (2 * d)) * ratSq r + r * x + (d / 2) * ratSq x := by
    rw [r_sq_add, r_div_add, r_div_add]
    have h1 : ratSq r / (2 * d) = (1 / (2 * d)) * ratSq r := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x :=
      (r_div_eq_of_mul (r_ne_gt h2d) (by
        unfold ratSq
        rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl)).symm
    rw [h1, h2, h3]
  rw [halg, Rat.add_assoc] at hdiv
  have h1 := r_ar (c := -((1 / (2 * d)) * ratSq r)) hdiv
  rw [Rat.zero_add, Rat.add_comm ((1 / (2 * d)) * ratSq r), Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero, ← Rat.neg_mul] at h1
  exact h1
private theorem r_posPart_nn {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; simp [h]
private theorem r_posPart_np {x : Rat} (h : x ≤ 0) : ratPosPart x = 0 := by
  unfold ratPosPart; by_cases h0 : 0 ≤ x
  · simp [Rat.le_antisymm h h0]
  · simp [h0]
private theorem r_negPart_nn {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · simp [Rat.le_antisymm h0 h]
  · simp [h0]
private theorem r_negPart_np {x : Rat} (h : x ≤ 0) : ratNegPart x = -x := by
  unfold ratNegPart; simp [h]
private theorem r_one_sub_div_add {d : Rat} (hd : 1 + d ≠ 0) :
    1 - d / (1 + d) = 1 / (1 + d) :=
  r_div_eq_of_mul hd (by rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel hd, r_add_sub_cancel])
private theorem r_div_add_one_lt_one {c : Rat} (hc : 0 ≤ c) : c / (1 + c) < 1 := by
  have h1c : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hc)
  refine Rat.not_le.mp fun hle => ?_
  have hm := r_mr hle (Rat.le_of_lt h1c)
  rw [Rat.one_mul, r_div_mul_cancel (r_ne_gt h1c)] at hm
  have h2 := r_ar (c := -c) hm
  rw [Rat.add_neg_cancel, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
  exact r_not_le (by decide : (0 : Rat) < 1) h2
private theorem r_bisect_step {a b T0 : Rat} {k : Nat} (hdiff : b - a = T0 / pow2Nat k) :
    b - (a + b) / 2 = (b - a) / 2 ∧ (a + b) / 2 - a = (b - a) / 2 ∧
    (b - a) / 2 = T0 / pow2Nat (k + 1) := by
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h2pos := pow2Nat_pos k
  refine ⟨r_div_eq_of_mul h2ne ?_, r_div_eq_of_mul h2ne ?_, ?_⟩
  · rw [r_sub_mul, r_div_two_mul_two, Rat.mul_comm b 2, r_two_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show b + b + (-a + -b) = (b + -b) + (b + -a) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  · rw [r_sub_mul, r_div_two_mul_two, Rat.mul_comm a 2, r_two_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show a + b + (-a + -a) = (a + -a) + (b + -a) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  · rw [hdiff]; change (T0 / pow2Nat k) / 2 = T0 / (2 * pow2Nat k)
    refine r_div_eq_of_mul (r_ne_gt (rat_mul_pos (by decide) h2pos)) ?_
    rw [show (T0 / pow2Nat k) / 2 * (2 * pow2Nat k) = ((T0 / pow2Nat k) / 2 * 2) * pow2Nat k
      by ac_rfl, r_div_two_mul_two, r_div_mul_cancel (r_ne_gt h2pos)]
private theorem r_normSq_tri2 {p : Nat} (a b c : RVec p) :
    normSq (vecSub a c) ≤ 2 * normSq (vecSub b a) + 2 * normSq (vecSub b c) := by
  unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  refine finSum_le fun k => ?_
  have hsq := rat_sq_add_le_two_mul (a k - b k) (b k - c k)
  rwa [r_sub_add_sub, r_sq_sub_comm (a k) (b k)] at hsq
private theorem r_sgl_div_same_sign {s d1 d2 : Rat} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd21 : d2 ≤ d1) :
    (0 ≤ s / d1 ∧ s / d1 ≤ s / d2) ∨ (s / d2 ≤ s / d1 ∧ s / d1 ≤ 0) := by
  have hinv := rat_one_div_le_one_div hd2 hd21
  by_cases hs : 0 ≤ s
  · left
    have hm := r_ml hinv hs
    rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul, ← Rat.div_def, ← Rat.div_def] at hm
    exact ⟨rat_div_nonneg hs hd1, hm⟩
  · right
    have hs' : 0 ≤ -s := r_neg_nn (Rat.le_of_lt (r_lt_of_not_le hs))
    have h1 := Rat.neg_le_neg (rat_div_nonneg hs' hd1)
    rw [Rat.div_def, Rat.neg_mul, Rat.neg_neg, Rat.neg_zero, ← Rat.div_def] at h1
    have h2 := Rat.neg_le_neg (r_ml hinv hs')
    rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_mul,
      Rat.neg_neg, Rat.neg_neg, ← Rat.div_def, ← Rat.div_def] at h2
    exact ⟨h2, h1⟩
private theorem r_optNeg_bound {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) :
    optBoundLe (hi.map (-·)) (lo.map (-·)) = true := by
  cases lo <;> cases hi <;> simp only [Option.map, optBoundLe] at hbox ⊢
  exact decide_eq_true (Rat.neg_le_neg (of_decide_eq_true hbox))
private theorem r_optClamp_neg {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) (u : Rat) :
    optClamp (hi.map (-·)) (lo.map (-·)) (-u) = -(optClamp lo hi u) := by
  cases lo with
  | none =>
    cases hi with
    | none => rfl
    | some h =>
      simp only [Option.map, optClamp]
      by_cases hu : h < u
      · rw [ite_eq_left (r_neg_lt_neg.mpr hu), ite_eq_left hu]
      · rw [ite_eq_right (fun hh => hu (r_neg_lt_neg.mp hh)), ite_eq_right hu]
  | some l =>
    cases hi with
    | none =>
      simp only [Option.map, optClamp]
      by_cases hu : u < l
      · rw [ite_eq_left (r_neg_lt_neg.mpr hu), ite_eq_left hu]
      · rw [ite_eq_right (fun hh => hu (r_neg_lt_neg.mp hh)), ite_eq_right hu]
    | some h =>
      have hlh : l ≤ h := of_decide_eq_true hbox
      simp only [Option.map, optClamp]
      by_cases huL : u < l
      · rw [ite_eq_left huL, ite_eq_right (fun hh => r_not_le hh hlh),
          ite_eq_right (fun hh => r_not_le (r_lt_tr (r_neg_lt_neg.mp hh) huL) hlh),
          ite_eq_left (r_neg_lt_neg.mpr huL)]
      · by_cases huH : h < u
        · rw [ite_eq_right huL, ite_eq_left huH, ite_eq_left (r_neg_lt_neg.mpr huH),
            ite_eq_right (fun hh => r_not_le (r_neg_lt_neg.mp hh) hlh)]
        · rw [ite_eq_right huL, ite_eq_right huH,
            ite_eq_right (fun hh => huH (r_neg_lt_neg.mp hh)),
            ite_eq_right (fun hh => huL (r_neg_lt_neg.mp hh))]
private theorem r_optClamp_pos_cases {lo hi : Option Rat} (hbox : optBoundLe lo hi = true)
    {u1 u2 : Rat} (h12 : u1 ≤ u2) :
    optClamp lo hi u1 = optClamp lo hi u2 ∨
    (u1 ≤ optClamp lo hi u1 ∧ optClamp lo hi u1 ≤ optClamp lo hi u2 ∧ optClamp lo hi u2 ≤ u2) := by
  cases lo with
  | none =>
    cases hi with
    | none => exact Or.inr ⟨Rat.le_refl, h12, Rat.le_refl⟩
    | some h =>
      unfold optClamp; dsimp only
      by_cases h1 : h < u1
      · rw [ite_eq_left h1, ite_eq_left (r_lt_le h1 h12)]; exact Or.inl rfl
      · rw [ite_eq_right h1]; by_cases h2 : h < u2
        · rw [ite_eq_left h2]
          exact Or.inr ⟨Rat.le_refl, r_le_of_not_lt h1, Rat.le_of_lt h2⟩
        · rw [ite_eq_right h2]; exact Or.inr ⟨Rat.le_refl, h12, Rat.le_refl⟩
  | some l =>
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases h1 : u1 < l
      · rw [ite_eq_left h1]; by_cases h2 : u2 < l
        · rw [ite_eq_left h2]; exact Or.inl rfl
        · rw [ite_eq_right h2]
          exact Or.inr ⟨Rat.le_of_lt h1, r_le_of_not_lt h2, Rat.le_refl⟩
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (r_le_lt h12 h2))]
        exact Or.inr ⟨Rat.le_refl, h12, Rat.le_refl⟩
    | some h =>
      have hlh : l ≤ h := of_decide_eq_true hbox
      have hnh : ¬(h < l) := fun hh => r_not_le hh hlh
      unfold optClamp; dsimp only
      by_cases h1l : u1 < l
      · rw [ite_eq_left h1l, ite_eq_right hnh]; by_cases h2l : u2 < l
        · rw [ite_eq_left h2l, ite_eq_right hnh]; exact Or.inl rfl
        · rw [ite_eq_right h2l]; by_cases h2h : h < u2
          · rw [ite_eq_left h2h]; exact Or.inr ⟨Rat.le_of_lt h1l, hlh, Rat.le_of_lt h2h⟩
          · rw [ite_eq_right h2h]
            exact Or.inr ⟨Rat.le_of_lt h1l, r_le_of_not_lt h2l, Rat.le_refl⟩
      · rw [ite_eq_right h1l, ite_eq_right (fun h2 => h1l (r_le_lt h12 h2))]
        by_cases h1h : h < u1
        · rw [ite_eq_left h1h, ite_eq_left (r_lt_le h1h h12)]; exact Or.inl rfl
        · rw [ite_eq_right h1h]; by_cases h2h : h < u2
          · rw [ite_eq_left h2h]
            exact Or.inr ⟨Rat.le_refl, r_le_of_not_lt h1h, Rat.le_of_lt h2h⟩
          · rw [ite_eq_right h2h]; exact Or.inr ⟨Rat.le_refl, h12, Rat.le_refl⟩
private theorem r_optClamp_pos_abs_le {lo hi : Option Rat} (hbox : optBoundLe lo hi = true)
    {u1 u2 κ : Rat} (hκ : 1 ≤ κ) (hu0 : 0 ≤ u1) (h12 : u1 ≤ u2) (hκu : u2 ≤ κ * u1) :
    (optClamp lo hi u2).abs ≤ κ * (optClamp lo hi u1).abs := by
  rcases r_optClamp_pos_cases hbox h12 with heq | ⟨hu1c, hc12, hc2u⟩
  · rw [heq]; have h := r_mr hκ (rat_abs_nonneg (optClamp lo hi u2)); rwa [Rat.one_mul] at h
  · have hc10 : 0 ≤ optClamp lo hi u1 := r_tr hu0 hu1c
    rw [rat_abs_eq (optClamp lo hi u2), ite_eq_left (r_tr hc10 hc12),
      rat_abs_eq (optClamp lo hi u1), ite_eq_left hc10]
    exact r_tr hc2u (r_tr hκu (r_ml hu1c (r_tr (by decide : (0 : Rat) ≤ 1) hκ)))
private theorem r_optClamp_pos_mono {lo hi : Option Rat} (hbox : optBoundLe lo hi = true)
    {u1 u2 : Rat} (hu0 : 0 ≤ u1) (h12 : u1 ≤ u2) :
    (optClamp lo hi u1).abs ≤ (optClamp lo hi u2).abs := by
  rcases r_optClamp_pos_cases hbox h12 with heq | ⟨hu1c, hc12, _⟩
  · rw [heq]; exact Rat.le_refl
  · have hc10 : 0 ≤ optClamp lo hi u1 := r_tr hu0 hu1c
    rw [rat_abs_eq (optClamp lo hi u1), ite_eq_left hc10,
      rat_abs_eq (optClamp lo hi u2), ite_eq_left (r_tr hc10 hc12)]
    exact hc12
private theorem block_disjoint_of_ne (P : UnifiedProb) {g g' : Fin P.effNg} (hne : g' ≠ g)
    {k : Nat} (h0 : P.g0 g' ≤ k) (h1 : k < P.g1 g') : ¬(P.g0 g ≤ k ∧ k < P.g1 g) := by
  intro ⟨hg0, hg1⟩
  have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
    fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
  rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
  · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le h1 (hle g'.succ g.castSucc hlt)) hg0
  · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hg1 (hle g.succ g'.castSucc hgt)) h0

public section

namespace UnifiedProb

/-! ## 4. Exact Rational Group-SGL Proximal-Gradient & Bisection Theory (Zero `Real.sqrt`!) -/

/-- Exact scalar-prox coordinate map `x_j(t)` for a `GROUP_SGL` block at radius `t > 0`. -/
@[expose] public def sglProxCoord (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (j : Fin P.p) (t : Rat) : Rat :=
  let z := Lg * β j + P.corr β j
  optClamp (P.lo j) (P.hi j)
    (ratSoftAsym (P.lamPos j) (P.lamNeg j) z / (Lg + P.rho j + P.gWeight g / t))

/-- Exact `t = +∞` (`w_g = 0`) proximal-gradient coordinate `x_∞, j`. -/
@[expose] public def sglProxInfCoord (P : UnifiedProb) (Lg : Rat)
    (β : RVec P.p) (j : Fin P.p) : Rat :=
  let z := Lg * β j + P.corr β j
  optClamp (P.lo j) (P.hi j)
    (ratSoftAsym (P.lamPos j) (P.lamNeg j) z / (Lg + P.rho j))

/-- Squared Euclidean norm `‖x(t)‖₂²` on block `g`. -/
@[expose] public def sglProxNormSq (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (t : Rat) : Rat :=
  rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.sglProxCoord g Lg β j t))

/-- Pure-`Rat` `k`-step exact rational bisection on `‖x(t)‖₂² = t²` over `[0, T0]`. -/
@[expose] public def sglRatBisect (P : UnifiedProb) (g : Fin P.effNg) (Lg : Rat)
    (β : RVec P.p) (T0 : Rat) : Nat → Rat × Rat
  | 0 => (0, T0)
  | k + 1 =>
    let (a, b) := sglRatBisect P g Lg β T0 k
    let m := (a + b) / 2
    if ratSq m < P.sglProxNormSq g Lg β m then (m, b) else (a, m)

theorem optClamp_mono_of_same_sign {lo hi : Option Rat} {u1 u2 : Rat}
    (hbox : optBoundLe lo hi = true)
    (hsign : (0 ≤ u1 ∧ u1 ≤ u2) ∨ (u2 ≤ u1 ∧ u1 ≤ 0)) :
    (optClamp lo hi u1).abs ≤ (optClamp lo hi u2).abs := by
  rcases hsign with ⟨hu0, hu12⟩ | ⟨hu21, hu0⟩
  · exact r_optClamp_pos_mono hbox hu0 hu12
  · have h := r_optClamp_pos_mono (r_optNeg_bound hbox) (r_neg_nn hu0) (Rat.neg_le_neg hu21)
    rwa [r_optClamp_neg hbox, r_optClamp_neg hbox, rat_abs_neg, rat_abs_neg] at h

theorem optClamp_abs_le_scale {lo hi : Option Rat} {u1 u2 κ : Rat}
    (hbox : optBoundLe lo hi = true) (hκ : 1 ≤ κ)
    (hsign : (0 ≤ u1 ∧ u1 ≤ u2 ∧ u2 ≤ κ * u1) ∨ (κ * u1 ≤ u2 ∧ u2 ≤ u1 ∧ u1 ≤ 0)) :
    (optClamp lo hi u2).abs ≤ κ * (optClamp lo hi u1).abs := by
  rcases hsign with ⟨hu0, hu12, huκ⟩ | ⟨huκ, hu21, hu0⟩
  · exact r_optClamp_pos_abs_le hbox hκ hu0 hu12 huκ
  · have hκ' : -u2 ≤ κ * (-u1) := by rw [Rat.mul_neg]; exact Rat.neg_le_neg huκ
    have h := r_optClamp_pos_abs_le (r_optNeg_bound hbox) hκ (r_neg_nn hu0)
      (Rat.neg_le_neg hu21) hκ'
    rwa [r_optClamp_neg hbox, r_optClamp_neg hbox, rat_abs_neg, rat_abs_neg] at h

/-- Monotonicity of `|sglProxCoord|` in `t > 0` across ALL boxes. -/
public theorem sglProxCoord_mono_abs (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (_hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) (j : Fin P.p) :
    (P.sglProxCoord g Lg β j t1).abs ≤ (P.sglProxCoord g Lg β j t2).abs := by
  have ht2 : 0 < t2 := r_lt_le ht1 h12
  have hgw := P.hgWeight g
  have hd2 : 0 < Lg + P.rho j + P.gWeight g / t2 :=
    r_lt_le (hApos j) (r_le_add_r (rat_div_nonneg hgw ht2))
  have hd21 : Lg + P.rho j + P.gWeight g / t2 ≤ Lg + P.rho j + P.gWeight g / t1 := by
    have hm := r_ml (rat_one_div_le_one_div ht1 h12) hgw
    rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul, ← Rat.div_def, ← Rat.div_def] at hm
    exact r_al hm
  unfold sglProxCoord; dsimp only
  exact optClamp_mono_of_same_sign (P.hbox j) (r_sgl_div_same_sign (r_lt_le hd2 hd21) hd2 hd21)

public theorem sglProxNormSq_mono (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) :
    P.sglProxNormSq g Lg β t1 ≤ P.sglProxNormSq g Lg β t2 :=
  rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le (P.sglProxCoord_mono_abs g hLg hApos ht1 h12 β j)

public theorem sglProxCoord_abs_le_inf (P : UnifiedProb) (g : Fin P.effNg) {Lg t : Rat}
    (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j) (ht : 0 < t) (β : RVec P.p) (j : Fin P.p) :
    (P.sglProxCoord g Lg β j t).abs ≤ (P.sglProxInfCoord Lg β j).abs := by
  have hd21 : Lg + P.rho j ≤ Lg + P.rho j + P.gWeight g / t :=
    r_le_add_r (rat_div_nonneg (P.hgWeight g) ht)
  unfold sglProxCoord sglProxInfCoord; dsimp only
  exact optClamp_mono_of_same_sign (P.hbox j)
    (r_sgl_div_same_sign (r_lt_le (hApos j) hd21) (hApos j) hd21)

/-- **Universal Sublinearity of `x_j(t)` Across ALL Boxes (`<= std3`):**
For `0 < t1 ≤ t2` and `0 < A_min ≤ Lg + rho j`:
`|x_j(t2)| ≤ ((t2 / t1) * ((A_min * t1 + gw) / (A_min * t2 + gw))) * |x_j(t1)|`! -/
public theorem sglProxCoord_sublinear (P : UnifiedProb) (g : Fin P.effNg) {Lg A_min t1 t2 : Rat}
    (hApos : 0 < A_min) (hALe : ∀ j : Fin P.p, A_min ≤ Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) (j : Fin P.p) :
    let κ := (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g))
    (P.sglProxCoord g Lg β j t2).abs ≤ κ * (P.sglProxCoord g Lg β j t1).abs := by
  intro κ
  have ht2 : 0 < t2 := r_lt_le ht1 h12
  have hgw := P.hgWeight g
  let A := Lg + P.rho j
  have hAA : A_min ≤ A := hALe j
  have hA : 0 < A := r_lt_le hApos hAA
  let d1 := A + P.gWeight g / t1
  let d2 := A + P.gWeight g / t2
  have hd2 : 0 < d2 := r_lt_le hA (r_le_add_r (rat_div_nonneg hgw ht2))
  have hd21 : d2 ≤ d1 := by
    have hm := r_ml (rat_one_div_le_one_div ht1 h12) hgw
    rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul, ← Rat.div_def, ← Rat.div_def] at hm
    exact r_al hm
  have hd1 : 0 < d1 := r_lt_le hd2 hd21
  have hden2 : 0 < A * t2 + P.gWeight g := r_lt_le (rat_mul_pos hA ht2) (r_le_add_r hgw)
  have hdenM2 : 0 < A_min * t2 + P.gWeight g := r_lt_le (rat_mul_pos hApos ht2) (r_le_add_r hgw)
  have hκGe1 : 1 ≤ κ := by
    dsimp only [κ]
    have hnum : t1 * (A_min * t2 + P.gWeight g) ≤ t2 * (A_min * t1 + P.gWeight g) := by
      rw [Rat.mul_add, Rat.mul_add, show t1 * (A_min * t2) = t2 * (A_min * t1) by ac_rfl]
      exact r_al (r_mr h12 hgw)
    have hpos := rat_mul_pos ht1 hdenM2
    have hdiv := rat_div_le_div_of_nonneg_right hnum hpos
    rw [(r_div_eq_of_mul (r_ne_gt hpos) (Rat.one_mul _)).symm,
      (r_div_eq_of_mul (r_ne_gt hpos) (by
        rw [show (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g)) *
            (t1 * (A_min * t2 + P.gWeight g)) =
          (t2 / t1 * t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g) *
            (A_min * t2 + P.gWeight g)) by ac_rfl,
          r_div_mul_cancel (r_ne_gt ht1), r_div_mul_cancel (r_ne_gt hdenM2)])).symm] at hdiv
    exact hdiv
  have hratio : d1 / d2 ≤ κ := by
    have hd12 : d1 / d2 = (t2 / t1) * ((A * t1 + P.gWeight g) / (A * t2 + P.gWeight g)) :=
      (r_div_eq_of_mul (r_ne_gt hd2) (by
        have hdt2 : d2 * t2 = A * t2 + P.gWeight g := by
          dsimp only [d2]; rw [Rat.add_mul, r_div_mul_cancel (r_ne_gt ht2)]
        have hdt1 : d1 * t1 = A * t1 + P.gWeight g := by
          dsimp only [d1]; rw [Rat.add_mul, r_div_mul_cancel (r_ne_gt ht1)]
        rw [show (t2 / t1) * ((A * t1 + P.gWeight g) / (A * t2 + P.gWeight g)) * d2 =
            ((A * t1 + P.gWeight g) / (A * t2 + P.gWeight g) * (d2 * t2)) / t1 by
            rw [Rat.div_def t2, Rat.div_def (_ * _)]; ac_rfl,
          hdt2, r_div_mul_cancel (r_ne_gt hden2), ← hdt1, Rat.mul_div_cancel (r_ne_gt ht1)])).symm
    rw [hd12]; dsimp only [κ]
    refine r_ml ?_ (rat_div_nonneg (Rat.le_of_lt ht2) ht1)
    rw [rat_div_le_iff hden2]
    have hcross : (A * t1 + P.gWeight g) * (A_min * t2 + P.gWeight g) ≤
        (A_min * t1 + P.gWeight g) * (A * t2 + P.gWeight g) := by
      have hdiff := r_mn (r_mn hgw (r_sub_nn hAA)) (r_sub_nn h12)
      rw [r_mul_sub (P.gWeight g) A A_min, r_mul_sub, r_sub_mul, r_sub_mul] at hdiff
      have heq : ∀ a1 a2 u1 u2 w : Rat,
          (a2 * u1 + w) * (a1 * u2 + w) - (a1 * u1 + w) * (a2 * u2 + w) =
          w * a1 * u2 - w * a2 * u2 - (w * a1 * u1 - w * a2 * u1) := fun a1 a2 u1 u2 w => by
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.mul_add, Rat.mul_add]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show a1 * u1 * (a2 * u2) = a2 * u1 * (a1 * u2) by ac_rfl,
          show a2 * u1 * w = w * a2 * u1 by ac_rfl, show w * (a1 * u2) = w * a1 * u2 by ac_rfl,
          show a1 * u1 * w = w * a1 * u1 by ac_rfl, show w * (a2 * u2) = w * a2 * u2 by ac_rfl,
          show a2 * u1 * (a1 * u2) + w * a2 * u1 + (w * a1 * u2 + w * w) +
                (-(a2 * u1 * (a1 * u2)) + -(w * a1 * u1) + (-(w * a2 * u2) + -(w * w))) =
              (a2 * u1 * (a1 * u2) + -(a2 * u1 * (a1 * u2))) + (w * w + -(w * w)) +
              (w * a1 * u2 + -(w * a2 * u2) + (-(w * a1 * u1) + w * a2 * u1)) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
      rw [← heq A A_min t1 t2 (P.gWeight g)] at hdiff; exact r_le_of_sub_nn hdiff
    have hdiv := rat_div_le_div_of_nonneg_right hcross hdenM2
    rwa [Rat.mul_div_cancel (r_ne_gt hdenM2),
      show (A_min * t1 + P.gWeight g) * (A * t2 + P.gWeight g) / (A_min * t2 + P.gWeight g) =
        (A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g) * (A * t2 + P.gWeight g) by
        rw [Rat.div_def, Rat.div_def]; ac_rfl] at hdiv
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  unfold sglProxCoord; dsimp only
  refine optClamp_abs_le_scale (P.hbox j) hκGe1 ?_
  have h1d2_le : 1 / d2 ≤ κ * (1 / d1) := by
    have hm := r_mr hratio (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hd1)
    rwa [show d1 / d2 * (1 / d1) = 1 / d2 by
      rw [Rat.div_def d1 d2, Rat.div_def 1 d1, Rat.one_mul,
        show d1 * d2⁻¹ * d1⁻¹ = (d1 * d1⁻¹) * d2⁻¹ by ac_rfl,
        Rat.mul_inv_cancel d1 (r_ne_gt hd1), Rat.one_mul, Rat.div_def, Rat.one_mul]] at hm
  rcases r_sgl_div_same_sign (s := s) hd1 hd2 hd21 with ⟨h0, h12s⟩ | ⟨h21s, h0⟩
  · have hs : 0 ≤ s := by
      have hm := r_mr h0 (Rat.le_of_lt hd1)
      rwa [Rat.zero_mul, r_div_mul_cancel (r_ne_gt hd1)] at hm
    have h3 := r_ml h1d2_le hs
    rw [Rat.div_def 1 d2, Rat.div_def 1 d1, Rat.one_mul, Rat.one_mul,
      show s * (κ * d1⁻¹) = κ * (s / d1) by rw [Rat.div_def]; ac_rfl, ← Rat.div_def] at h3
    exact Or.inl ⟨h0, h12s, h3⟩
  · have hs' : 0 ≤ -s := r_neg_nn (by
      have hm := r_mr h0 (Rat.le_of_lt hd1)
      rwa [Rat.zero_mul, r_div_mul_cancel (r_ne_gt hd1)] at hm)
    have h3 := Rat.neg_le_neg (r_ml h1d2_le hs')
    rw [Rat.div_def 1 d2, Rat.div_def 1 d1, Rat.one_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_mul,
      Rat.neg_neg, Rat.neg_neg, show s * (κ * d1⁻¹) = κ * (s / d1) by rw [Rat.div_def]; ac_rfl,
      ← Rat.div_def] at h3
    exact Or.inr ⟨h3, h21s, h0⟩

public theorem sglProxNormSq_sublinear (P : UnifiedProb) (g : Fin P.effNg) {Lg A_min t1 t2 : Rat}
    (hApos : 0 < A_min) (hALe : ∀ j : Fin P.p, A_min ≤ Lg + P.rho j)
    (ht1 : 0 < t1) (h12 : t1 ≤ t2) (β : RVec P.p) :
    let κ := (t2 / t1) * ((A_min * t1 + P.gWeight g) / (A_min * t2 + P.gWeight g))
    P.sglProxNormSq g Lg β t2 ≤ ratSq κ * P.sglProxNormSq g Lg β t1 := by
  intro κ
  have ht2 : 0 < t2 := r_lt_le ht1 h12
  have hgw := P.hgWeight g
  have hκ0 : 0 ≤ κ := r_mn (rat_div_nonneg (Rat.le_of_lt ht2) ht1)
    (rat_div_nonneg (r_an (Rat.le_of_lt (rat_mul_pos hApos ht1)) hgw)
      (r_lt_le (rat_mul_pos hApos ht2) (r_le_add_r hgw)))
  unfold sglProxNormSq rangeSum; rw [← finSum_mul_left]
  refine finSum_le fun j => ?_
  by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
  · simp only [hr, and_self, ↓reduceIte]
    have hsq := rat_sq_le_sq_of_abs_le (a := P.sglProxCoord g Lg β j t2)
      (b := κ * (P.sglProxCoord g Lg β j t1).abs)
      (by rw [rat_abs_eq (κ * _), ite_eq_left (r_mn hκ0 (rat_abs_nonneg _))]
          exact P.sglProxCoord_sublinear g hApos hALe ht1 h12 β j)
    rwa [show ratSq (κ * (P.sglProxCoord g Lg β j t1).abs) =
        ratSq κ * ratSq (P.sglProxCoord g Lg β j t1) by
      rw [show ratSq (κ * (P.sglProxCoord g Lg β j t1).abs) =
          ratSq κ * ratSq (P.sglProxCoord g Lg β j t1).abs by unfold ratSq; ac_rfl,
        rat_abs_sq]] at hsq
  · simp only [hr, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl

/-- **Global Zero-Singularity Lipschitzness of `sglProxCoord` in `t > 0` (`<= std3`):** -/
public theorem sglProxCoord_lipschitz (P : UnifiedProb) (g : Fin P.effNg) {Lg t1 t2 : Rat}
    (hLg : 0 ≤ Lg) (hgw : 0 < P.gWeight g) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (β : RVec P.p) (j : Fin P.p) :
    let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    (P.sglProxCoord g Lg β j t2 - P.sglProxCoord g Lg β j t1).abs ≤
      (s.abs / P.gWeight g) * (t2 - t1).abs := by
  intro s
  let A := Lg + P.rho j
  have hA0 : 0 ≤ A := r_an hLg (P.hrho j)
  have hden1 : 0 < A * t1 + P.gWeight g := r_lt_le hgw (r_le_add_l (r_mn hA0 (Rat.le_of_lt ht1)))
  have hden2 : 0 < A * t2 + P.gWeight g := r_lt_le hgw (r_le_add_l (r_mn hA0 (Rat.le_of_lt ht2)))
  unfold sglProxCoord
  refine r_tr (optClamp_nonexpansive (P.hbox j) _ _) ?_
  have heq : s / (A + P.gWeight g / t2) - s / (A + P.gWeight g / t1) =
      (s * P.gWeight g * (t2 - t1)) / ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) := by
    have hsimp : ∀ t : Rat, 0 < t → 0 < A * t + P.gWeight g →
        s / (A + P.gWeight g / t) = (s * t) / (A * t + P.gWeight g) := fun t ht hdt => by
      have hd : 0 < A + P.gWeight g / t := r_lt_le (rat_div_pos hgw ht) (r_le_add_l hA0)
      refine (r_div_eq_of_mul (r_ne_gt hd) ?_).symm
      have hm2 : (s * t) / (A * t + P.gWeight g) * (A + P.gWeight g / t) * t = s * t := by
        rw [show (s * t) / (A * t + P.gWeight g) * (A + P.gWeight g / t) * t =
            (s * t) / (A * t + P.gWeight g) * ((A + P.gWeight g / t) * t) by ac_rfl,
          Rat.add_mul A, r_div_mul_cancel (r_ne_gt ht), r_div_mul_cancel (r_ne_gt hdt)]
      exact (r_div_eq_of_mul (r_ne_gt ht) hm2).trans (Rat.mul_div_cancel (r_ne_gt ht))
    rw [hsimp t2 ht2 hden2, hsimp t1 ht1 hden1]
    let d1 := A * t1 + P.gWeight g; let d2 := A * t2 + P.gWeight g
    refine r_div_eq_of_mul (r_ne_gt (rat_mul_pos hden2 hden1)) ?_
    rw [r_sub_mul,
      show s * t2 / d2 * (d2 * d1) = (s * t2 / d2 * d2) * d1 by ac_rfl,
      r_div_mul_cancel (r_ne_gt hden2),
      show s * t1 / d1 * (d2 * d1) = (s * t1 / d1 * d1) * d2 by ac_rfl,
      r_div_mul_cancel (r_ne_gt hden1)]
    dsimp only [d1, d2]; rw [Rat.mul_add, Rat.mul_add, r_mul_sub]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show s * t1 * (A * t2) = s * t2 * (A * t1) by ac_rfl,
      show s * t2 * P.gWeight g = s * P.gWeight g * t2 by ac_rfl,
      show s * t1 * P.gWeight g = s * P.gWeight g * t1 by ac_rfl,
      show s * t2 * (A * t1) + s * P.gWeight g * t2 +
            (-(s * t2 * (A * t1)) + -(s * P.gWeight g * t1)) =
          (s * t2 * (A * t1) + -(s * t2 * (A * t1))) +
          (s * P.gWeight g * t2 + -(s * P.gWeight g * t1)) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  change (s / (A + P.gWeight g / t2) - s / (A + P.gWeight g / t1)).abs ≤ _
  rw [heq]
  have hprodPos := rat_mul_pos hden2 hden1
  have habsDiv : ((s * P.gWeight g * (t2 - t1)) /
      ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g))).abs =
      (s.abs * P.gWeight g * (t2 - t1).abs) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) := by
    have hm := rat_abs_mul ((s * P.gWeight g * (t2 - t1)) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)))
      ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g))
    rw [rat_abs_eq ((A * t2 + _) * _), ite_eq_left (Rat.le_of_lt hprodPos),
      r_div_mul_cancel (r_ne_gt hprodPos), rat_abs_mul, rat_abs_mul,
      rat_abs_eq (P.gWeight g), ite_eq_left (Rat.le_of_lt hgw)] at hm
    exact r_div_eq_of_mul (r_ne_gt hprodPos) hm.symm
  rw [habsDiv]
  have hdenGe : P.gWeight g * P.gWeight g ≤ (A * t2 + P.gWeight g) * (A * t1 + P.gWeight g) :=
    r_tr (r_mr (r_le_add_l (r_mn hA0 (Rat.le_of_lt ht2))) (Rat.le_of_lt hgw))
      (r_ml (r_le_add_l (r_mn hA0 (Rat.le_of_lt ht1))) (Rat.le_of_lt hden2))
  have hm := r_ml (rat_one_div_le_one_div (rat_mul_pos hgw hgw) hdenGe)
    (r_mn (r_mn (rat_abs_nonneg s) (Rat.le_of_lt hgw)) (rat_abs_nonneg (t2 - t1)))
  rwa [show s.abs * P.gWeight g * (t2 - t1).abs *
        (1 / ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g))) =
      (s.abs * P.gWeight g * (t2 - t1).abs) /
        ((A * t2 + P.gWeight g) * (A * t1 + P.gWeight g)) by
      rw [Rat.div_def 1, Rat.one_mul, ← Rat.div_def],
    show s.abs * P.gWeight g * (t2 - t1).abs * (1 / (P.gWeight g * P.gWeight g)) =
      (s.abs / P.gWeight g) * (t2 - t1).abs by
      have hm2 := r_div_eq_of_mul
        (a := s.abs * P.gWeight g * (t2 - t1).abs * (1 / (P.gWeight g * P.gWeight g)))
        (c := (s.abs / P.gWeight g) * (t2 - t1).abs * (P.gWeight g * P.gWeight g))
        (r_ne_gt (rat_mul_pos hgw hgw)) (by
          rw [Rat.mul_assoc, r_div_mul_cancel (r_ne_gt (rat_mul_pos hgw hgw)), Rat.mul_one,
            show s.abs / P.gWeight g * (t2 - t1).abs * (P.gWeight g * P.gWeight g) =
              (s.abs / P.gWeight g * P.gWeight g) * P.gWeight g * (t2 - t1).abs by ac_rfl,
            r_div_mul_cancel (r_ne_gt hgw)])
      exact hm2.trans (Rat.mul_div_cancel (r_ne_gt (rat_mul_pos hgw hgw)))] at hm

/-- Exact invariants of `k`-step pure-`Rat` bisection `sglRatBisect`. -/
public theorem sglRatBisect_inv (P : UnifiedProb) (g : Fin P.effNg) {Lg T0 : Rat} (β : RVec P.p)
    (hT0 : 0 < T0) (hTop : P.sglProxNormSq g Lg β T0 ≤ ratSq T0) (k : Nat) :
    let (a, b) := P.sglRatBisect g Lg β T0 k
    0 ≤ a ∧ a < b ∧ b ≤ T0 ∧ b - a = T0 / pow2Nat k ∧
    P.sglProxNormSq g Lg β b ≤ ratSq b ∧
    (0 < a → ratSq a < P.sglProxNormSq g Lg β a) := by
  induction k with
  | zero =>
    unfold sglRatBisect pow2Nat
    exact ⟨by decide, hT0, Rat.le_refl, by rw [r_sub_zero, r_div_one], hTop,
      fun h => absurd Rat.le_refl (r_not_le h)⟩
  | succ k ih =>
    unfold sglRatBisect; dsimp only at ih ⊢
    rcases ih with ⟨ha0, hab, hbT0, hdiff, hbOk, haOk⟩
    let a := (P.sglRatBisect g Lg β T0 k).1; let b := (P.sglRatBisect g Lg β T0 k).2
    let m := (a + b) / 2
    have ⟨hbm, hma, hhalf⟩ := r_bisect_step hdiff
    have hdpos : 0 < (b - a) / 2 := rat_div_pos (r_sub_pos hab) (by decide)
    have ham : a < m := r_lt_of_not_le fun h => r_not_le hdpos (by
      have hh := r_sub_le h (Rat.le_refl (a := a)); rw [Rat.sub_self, hma] at hh; exact hh)
    have hmb : m < b := r_lt_of_not_le fun h => r_not_le hdpos (by
      have hh := r_sub_le h (Rat.le_refl (a := m)); rw [Rat.sub_self, hbm] at hh; exact hh)
    by_cases hgt : ratSq m < P.sglProxNormSq g Lg β m
    · rw [ite_eq_left hgt]
      exact ⟨r_tr ha0 (Rat.le_of_lt ham), hmb, hbT0, hbm.trans hhalf, hbOk, fun _ => hgt⟩
    · rw [ite_eq_right hgt]
      exact ⟨ha0, ham, r_tr (Rat.le_of_lt hmb) hbT0, hma.trans hhalf, r_le_of_not_lt hgt, haOk⟩

/-- **Master Pure-`Rat` SGL Virtual Target Optimality Theorem (`<= std3`, Zero `Real.sqrt`!):**
For ANY exact rational bisection bracket `(a, b)` with `0 ≤ a < b`, `‖x(b)‖₂² ≤ b²`, and
`0 < a → a² < ‖x(a)‖₂²`, setting `w_j = x_j(b)` on block `g` and `s_w = b` achieves the EXACT
quadratic excess inequality with slack `≤ 2 * gw * (b - a)` (NO `1/b` division singularity!). -/
public theorem sgl_virtual_target_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    {Lg a b : Rat} (hkind : P.gKind g = .groupSgl)
    (hLg : 0 ≤ Lg) (hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j)
    (ha0 : 0 ≤ a) (hab : a < b)
    (β : RVec P.p)
    (hbOk : P.sglProxNormSq g Lg β b ≤ ratSq b)
    (haOk : 0 < a → ratSq a < P.sglProxNormSq g Lg β a)
    {y : RVec P.p} {sy : Rat}
    (hyBox : P.BoxFeas y) (hsy0 : 0 ≤ sy) (hsy : P.blockNormSq g y ≤ ratSq sy) :
    let w := P.setBlock g β (fun j => P.sglProxCoord g Lg β j b)
    let Q := fun (v : RVec P.p) (sv : Rat) =>
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (v j - β j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (v j - β j)) +
      P.blockPen g v sv
    Q y sy - Q w b ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) -
      2 * P.gWeight g * (b - a) := by
  intro w Q
  have hbPos : 0 < b := r_le_lt ha0 hab
  have hgw := P.hgWeight g
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ((Lg / 2) * ratSq (y j - β j) - P.corr β j * (y j - β j) + P.penCoord j (y j)) -
      ((Lg / 2) * ratSq (w j - β j) - P.corr β j * (w j - β j) + P.penCoord j (w j)) +
      (P.gWeight g / b) * (w j * (y j - w j)) ≥
      ((Lg + P.rho j) / 2) * ratSq (y j - w j) := fun j hj0 hj1 => by
    have hdPos : 0 < Lg + P.rho j + P.gWeight g / b :=
      r_lt_le (hApos j) (r_le_add_r (rat_div_nonneg hgw hbPos))
    have hex := scalar_optClamped_soft_excess hdPos (r_an (P.hlamPos j) (P.hlamNeg j))
      (P.hbox j) (hyBox j) (g := Lg * β j + P.corr β j)
    dsimp only at hex
    have hwj : w j = optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) /
          (Lg + P.rho j + P.gWeight g / b)) := by
      dsimp only [w]; unfold setBlock; simp only [hj0, hj1, and_self, ↓reduceIte]; rfl
    rw [← hwj] at hex
    have hQuadEq : ∀ v : Rat,
        (Lg / 2) * ratSq (v - β j) - P.corr β j * (v - β j) + P.penCoord j v =
        ((Lg + P.rho j) / 2) * ratSq v - (Lg * β j + P.corr β j) * v +
          P.lamPos j * ratPosPart v + P.lamNeg j * ratNegPart v +
          ((Lg / 2) * ratSq (β j) + P.corr β j * β j) := fun v => by
      unfold penCoord
      rw [r_sq_sub, r_div_add, Rat.add_mul (Lg / 2), Rat.mul_add (Lg / 2), r_mul_sub (Lg / 2),
        r_mul_sub (P.corr β j), Rat.add_mul (Lg * β j),
        show (Lg / 2) * (2 * v * β j) = Lg * β j * v by
          rw [show (Lg / 2) * (2 * v * β j) = (Lg / 2 * 2) * (β j * v) by ac_rfl,
            r_div_two_mul_two]; ac_rfl]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have hLhsEq : ((Lg / 2) * ratSq (y j - β j) - P.corr β j * (y j - β j) + P.penCoord j (y j)) -
        ((Lg / 2) * ratSq (w j - β j) - P.corr β j * (w j - β j) + P.penCoord j (w j)) +
        (P.gWeight g / b) * (w j * (y j - w j)) +
        ((P.gWeight g / b) / 2) * ratSq (y j - w j) =
      (((Lg + P.rho j + P.gWeight g / b) / 2) * ratSq (y j) - (Lg * β j + P.corr β j) * y j +
          P.lamPos j * ratPosPart (y j) + P.lamNeg j * ratNegPart (y j)) -
        (((Lg + P.rho j + P.gWeight g / b) / 2) * ratSq (w j) - (Lg * β j + P.corr β j) * w j +
          P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) := by
      rw [hQuadEq (y j), hQuadEq (w j), r_add_sub_add_r, Rat.add_assoc (_ - _),
        show (P.gWeight g / b) * (w j * (y j - w j)) + ((P.gWeight g / b) / 2) * ratSq (y j - w j) =
          ((P.gWeight g / b) / 2) * ratSq (y j) - ((P.gWeight g / b) / 2) * ratSq (w j) by
          rw [r_half_sq_diff, Rat.mul_assoc, Rat.add_comm],
        r_div_add (Lg + P.rho j), Rat.add_mul ((Lg + P.rho j) / 2),
        Rat.add_mul ((Lg + P.rho j) / 2)]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [← hLhsEq, r_div_add (Lg + P.rho j), Rat.add_mul] at hex
    have h1 := r_ar (c := -(((P.gWeight g / b) / 2) * ratSq (y j - w j))) hex
    rwa [Rat.add_assoc, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero] at h1
  have hsum :
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - β j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - β j)) +
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j))) -
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (w j - β j)) +
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j))) +
      (P.gWeight g / b) * rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (y j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) := by
    have h1 := rangeSum_le hcoord
    unfold rangeSum at h1 ⊢
    have hL : finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ((Lg / 2) * ratSq (y j - β j) - P.corr β j * (y j - β j) + P.penCoord j (y j)) -
          ((Lg / 2) * ratSq (w j - β j) - P.corr β j * (w j - β j) + P.penCoord j (w j)) +
          (P.gWeight g / b) * (w j * (y j - w j)) else 0) =
        ((Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (y j - β j) else 0) -
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.corr β j * (y j - β j) else 0) +
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.penCoord j (y j) else 0)) -
        ((Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (w j - β j) else 0) -
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.corr β j * (w j - β j) else 0) +
         finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.penCoord j (w j) else 0)) +
        (P.gWeight g / b) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then w j * (y j - w j) else 0) := by
      simp only [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.sub_self, Rat.add_zero]
    have hR : finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ((Lg + P.rho j) / 2) * ratSq (y j - w j) else 0) =
        (Lg / 2) *
          finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then ratSq (y j - w j) else 0) +
        finSum (fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          (P.rho j / 2) * ratSq (y j - w j) else 0) := by
      rw [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; rw [r_div_add, Rat.add_mul]
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
    rw [hL, hR] at h1; exact h1
  have hwNormEq : P.blockNormSq g w = P.sglProxNormSq g Lg β b := by
    unfold blockNormSq sglProxNormSq
    refine rangeSum_congr fun j hj0 hj1 => ?_
    dsimp only [w]; unfold setBlock; simp [hj0, hj1]
  have hcsTerm : (P.gWeight g / b) * rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) ≤
      P.gWeight g * sy - P.gWeight g * b + 2 * P.gWeight g * (b - a) := by
    have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
    have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
    let ws := sliceVec (P.g0 g) (P.g1 g) hg1p w
    let ys := sliceVec (P.g0 g) (P.g1 g) hg1p y
    have hnw : normSq ws ≤ ratSq b := by
      rw [show normSq ws = P.blockNormSq g w from
        finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (w j)), hwNormEq]; exact hbOk
    have hny : normSq ys ≤ ratSq sy := by
      rwa [show normSq ys = P.blockNormSq g y from
        finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (y j))]
    have hdotSq : ratSq (dot ws ys) ≤ ratSq (b * sy) :=
      r_tr (cauchy_schwarz_sq ws ys) (r_tr (r_mr hnw (normSq_nonneg ys))
        ((show ratSq b * ratSq sy = ratSq (b * sy) by unfold ratSq; ac_rfl) ▸
          r_ml hny (ratSq_nonneg b)))
    have hdotLe : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) ≤ b * sy := by
      rw [← finSum_slice_eq_rangeSum hg01 hg1p (fun j => w j * y j)]
      exact r_tr (rat_le_abs _)
        (rat_abs_le_of_sq_le (r_mn (Rat.le_of_lt hbPos) hsy0) hdotSq)
    have hgap : ratSq b - P.blockNormSq g w ≤ 2 * b * (b - a) := by
      rw [hwNormEq]
      by_cases haP : 0 < a
      · have hle_w := r_tr (Rat.le_of_lt (haOk haP))
          (P.sglProxNormSq_mono g hLg hApos haP (Rat.le_of_lt hab) β)
        have hsq : ratSq b - ratSq a ≤ 2 * b * (b - a) := by
          have hnn := ratSq_nonneg (b - a)
          have heq : 2 * b * (b - a) - (ratSq b - ratSq a) = ratSq (b - a) := by
            rw [r_sq_sub, r_mul_sub, show 2 * b * b = ratSq b + ratSq b by
              unfold ratSq; rw [Rat.mul_assoc, r_two_mul]]
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show ratSq b + ratSq b + -(2 * b * a) + (-ratSq b + ratSq a) =
                (ratSq b + -ratSq b) + (ratSq b + -(2 * b * a) + ratSq a) by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]
          rw [← heq] at hnn; exact r_le_of_sub_nn hnn
        exact r_tr (r_sub_le Rat.le_refl hle_w) hsq
      · have haZ : a = 0 := Rat.le_antisymm (r_le_of_not_lt haP) ha0
        have hsq : ratSq b ≤ 2 * b * b := by
          rw [show 2 * b * b = ratSq b + ratSq b by unfold ratSq; rw [Rat.mul_assoc, r_two_mul]]
          exact r_le_add_r (ratSq_nonneg b)
        rw [haZ, r_sub_zero]
        have hnn : 0 ≤ P.sglProxNormSq g Lg β b := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
        have hsub := r_sub_le (Rat.le_refl (a := ratSq b)) hnn
        rw [r_sub_zero] at hsub; exact r_tr hsub hsq
    have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * (y j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) - P.blockNormSq g w := by
      unfold blockNormSq rangeSum ratSq; rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact r_mul_sub _ _ _
      · simp only [hr, ↓reduceIte, Rat.sub_self]
    rw [hsplit]
    have hnum : rangeSum (P.g0 g) (P.g1 g) (fun j => w j * y j) - P.blockNormSq g w ≤
        b * sy - ratSq b + 2 * b * (b - a) := by
      have h1 := r_add_le (r_sub_le hdotLe (Rat.le_refl (a := ratSq b))) hgap
      rwa [r_sub_add_sub] at h1
    have hm := r_ml hnum (rat_div_nonneg hgw hbPos)
    have hEqR : (P.gWeight g / b) * (b * sy - ratSq b + 2 * b * (b - a)) =
        P.gWeight g * sy - P.gWeight g * b + 2 * P.gWeight g * (b - a) := by
      unfold ratSq
      rw [Rat.mul_add, r_mul_sub,
        show (P.gWeight g / b) * (b * sy) = (P.gWeight g / b * b) * sy by ac_rfl,
        show (P.gWeight g / b) * (b * b) = (P.gWeight g / b * b) * b by ac_rfl,
        show (P.gWeight g / b) * (2 * b * (b - a)) = 2 * (P.gWeight g / b * b) * (b - a) by ac_rfl,
        r_div_mul_cancel (r_ne_gt hbPos)]
    rwa [hEqR] at hm
  dsimp only [Q]; unfold blockPen; rw [hkind]
  have hcomb := r_tr hsum (r_al hcsTerm)
  have hrearr := r_sub_le hcomb (Rat.le_refl (a := 2 * P.gWeight g * (b - a)))
  rw [← Rat.add_assoc, r_add_sub_cancel] at hrearr
  rwa [show ∀ a1 a2 p1 p2 s1 s2 : Rat,
        (a1 + p1) - (a2 + p2) + (s1 - s2) = (a1 + (p1 + s1)) - (a2 + (p2 + s2)) by
      intro _ _ _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hrearr

/-- Frobenius majorization on block `g`: `‖X(γ - β)‖₂² ≤ Lg * blockNormSq g (γ - β)` whenever
`∑_{j ∈ g} ‖X_j‖₂² ≤ Lg` and `γ` agrees with `β` outside block `g`. -/
public theorem sgl_majorization_quad (P : UnifiedProb) (g : Fin P.effNg) {Lg : Rat}
    (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {γ β : RVec P.p}
    (hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → γ j = β j) :
    normSq (vecSub (P.matVec γ) (P.matVec β)) ≤ Lg * P.blockNormSq g (vecSub γ β) := by
  have hg01 : P.g0 g ≤ P.g1 g := Nat.le_of_lt (P.hgPtrMono g)
  have hg1p : P.g1 g ≤ P.p := P.g1_le_p g
  have hlt_p : ∀ t : Fin (P.g1 g - P.g0 g), P.g0 g + t.val < P.p := fun t =>
    Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' t.isLt) hg1p
  have hrow : ∀ i : Fin P.n,
      ratSq (P.matVec γ i - P.matVec β i) ≤
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) * P.blockNormSq g (vecSub γ β) := by
    intro i
    have hdiff : P.matVec γ i - P.matVec β i =
        finSum (fun t : Fin (P.g1 g - P.g0 g) =>
          P.X i ⟨P.g0 g + t.val, hlt_p t⟩ * (γ ⟨P.g0 g + t.val, hlt_p t⟩ -
            β ⟨P.g0 g + t.val, hlt_p t⟩)) := by
      rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => P.X i j * (γ j - β j))]
      unfold matVec rangeSum; rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact (r_mul_sub _ _ _).symm
      · simp only [hr, ↓reduceIte, hOut j hr, Rat.sub_self]
    rw [hdiff]
    have hcs := cauchy_schwarz_sq
      (fun t : Fin (P.g1 g - P.g0 g) => P.X i ⟨P.g0 g + t.val, hlt_p t⟩)
      (fun t : Fin (P.g1 g - P.g0 g) => γ ⟨P.g0 g + t.val, hlt_p t⟩ - β ⟨P.g0 g + t.val, hlt_p t⟩)
    have h1 : normSq (fun t : Fin (P.g1 g - P.g0 g) => P.X i ⟨P.g0 g + t.val, hlt_p t⟩) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) :=
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (P.X i j))
    have h2 : normSq (fun t : Fin (P.g1 g - P.g0 g) =>
          γ ⟨P.g0 g + t.val, hlt_p t⟩ - β ⟨P.g0 g + t.val, hlt_p t⟩) =
        P.blockNormSq g (vecSub γ β) :=
      finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (γ j - β j))
    unfold dot at hcs; rw [h1, h2] at hcs; exact hcs
  have hsum : normSq (vecSub (P.matVec γ) (P.matVec β)) ≤
      finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
        P.blockNormSq g (vecSub γ β) := by
    have hmul : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
          P.blockNormSq g (vecSub γ β) =
        finSum (fun i : Fin P.n =>
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) *
            P.blockNormSq g (vecSub γ β)) := by
      rw [Rat.mul_comm, ← finSum_mul_left]
      exact finSum_congr fun i => Rat.mul_comm _ _
    rw [hmul]; exact finSum_le hrow
  have hswap : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) := by
    unfold rangeSum colSq normSq col; rw [finSum_swap]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr]; rfl
    · simp only [hr, ↓reduceIte, finSum_zero]
  rw [hswap] at hsum
  have hnn : 0 ≤ P.blockNormSq g (vecSub γ β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  exact r_tr hsum (r_mr hLg hnn)

/-- Exact `k`-step rational square-root bracket `(lo, hi)` with `lo² ≤ a ≤ hi²` and
`hi - lo = T0 / 2^k` (zero `Real.sqrt`!). -/
@[expose] public def ratSqrtBracket (a T0 : Rat) : Nat → Rat × Rat
  | 0 => (0, T0)
  | k + 1 =>
    let (lo, hi) := ratSqrtBracket a T0 k
    let m := (lo + hi) / 2
    if ratSq m < a then (m, hi) else (lo, m)

public theorem ratSqrtBracket_inv {a T0 : Rat} (ha : 0 ≤ a) (hT0 : 0 ≤ T0) (hTop : a ≤ ratSq T0)
    (k : Nat) :
    let (lo, hi) := ratSqrtBracket a T0 k
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ T0 ∧ hi - lo = T0 / pow2Nat k ∧
    ratSq lo ≤ a ∧ a ≤ ratSq hi := by
  induction k with
  | zero =>
    unfold ratSqrtBracket pow2Nat ratSq
    exact ⟨by decide, hT0, Rat.le_refl, by rw [r_sub_zero, r_div_one],
      by rw [Rat.mul_zero]; exact ha, hTop⟩
  | succ k ih =>
    unfold ratSqrtBracket; dsimp only at ih ⊢
    rcases ih with ⟨hlo0, hlohi, hhiT0, hdiff, hloSq, hhiSq⟩
    let lo := (ratSqrtBracket a T0 k).1; let hi := (ratSqrtBracket a T0 k).2
    let m := (lo + hi) / 2
    have ⟨hhm, hml, hhalf⟩ := r_bisect_step hdiff
    have hdnn : 0 ≤ (hi - lo) / 2 := rat_div_nonneg (r_sub_nn hlohi) (by decide)
    have hlm : lo ≤ m := r_le_of_sub_nn (hml ▸ hdnn)
    have hmh : m ≤ hi := r_le_of_sub_nn (hhm ▸ hdnn)
    by_cases hlt : ratSq m < a
    · rw [ite_eq_left hlt]
      exact ⟨r_tr hlo0 hlm, hmh, hhiT0, hhm.trans hhalf, Rat.le_of_lt hlt, hhiSq⟩
    · rw [ite_eq_right hlt]
      exact ⟨hlo0, hlm, r_tr hmh hhiT0, hml.trans hhalf, hloSq, r_le_of_not_lt hlt⟩

private theorem penCoord_zeroClamp_excess (P : UnifiedProb) (j : Fin P.p) {y : Rat}
    (hsat : loSat (P.lo j) y ∧ hiSat (P.hi j) y) :
    let w := optClamp (P.lo j) (P.hi j) 0
    P.penCoord j y - P.penCoord j w ≥ (P.rho j / 2) * ratSq (y - w) ∧ w.abs ≤ y.abs := by
  intro w
  have hlp := P.hlamPos j; have hln := P.hlamNeg j; have hrh := P.hrho j
  have hcase : w = 0 ∨ (0 < w ∧ w ≤ y) ∨ (y ≤ w ∧ w < 0) := by
    dsimp only [w]; unfold optClamp
    cases hlo : P.lo j with
    | none =>
      cases hhi : P.hi j with
      | none => exact Or.inl rfl
      | some h =>
        rw [hhi] at hsat; dsimp only [hiSat] at hsat ⊢
        by_cases hh : h < 0
        · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨hsat.2, hh⟩)
        · rw [ite_eq_right hh]; exact Or.inl rfl
    | some l =>
      rw [hlo] at hsat; dsimp only [loSat] at hsat
      cases hhi : P.hi j with
      | none =>
        dsimp only
        by_cases hl : 0 < l
        · rw [ite_eq_left hl]; exact Or.inr (Or.inl ⟨hl, hsat.1⟩)
        · rw [ite_eq_right hl]; exact Or.inl rfl
      | some h =>
        rw [hhi] at hsat; dsimp only [hiSat] at hsat ⊢
        have hlh : l ≤ h := by
          have := P.hbox j; rw [hlo, hhi] at this; exact of_decide_eq_true this
        by_cases hl : 0 < l
        · rw [ite_eq_left hl, ite_eq_right (fun hh => r_not_le hh hlh)]
          exact Or.inr (Or.inl ⟨hl, hsat.1⟩)
        · rw [ite_eq_right hl]
          by_cases hh : h < 0
          · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨hsat.2, hh⟩)
          · rw [ite_eq_right hh]; exact Or.inl rfl
  rcases hcase with hw0 | ⟨hwPos, hwy⟩ | ⟨hyw, hwNeg⟩
  · rw [hw0]; unfold penCoord
    have hp0 : P.lamPos j * ratPosPart 0 + P.lamNeg j * ratNegPart 0 +
        (P.rho j / 2) * ratSq 0 = 0 := by
      rw [r_posPart_nn Rat.le_refl, r_negPart_nn Rat.le_refl,
        show ratSq (0 : Rat) = 0 from Rat.mul_zero 0,
        Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
    rw [hp0, r_sub_zero, r_sub_zero, show (0 : Rat).abs = 0 by decide]
    exact ⟨r_le_add_l (r_an (r_mn hlp (rat_posPart_nonneg y)) (r_mn hln (rat_negPart_nonneg y))),
      rat_abs_nonneg y⟩
  · have hy0 : 0 ≤ y := r_tr (Rat.le_of_lt hwPos) hwy
    refine ⟨?_, by
      rw [rat_abs_eq w, ite_eq_left (Rat.le_of_lt hwPos), rat_abs_eq y, ite_eq_left hy0]
      exact hwy⟩
    unfold penCoord
    rw [r_posPart_nn hy0, r_negPart_nn hy0, r_posPart_nn (Rat.le_of_lt hwPos),
      r_negPart_nn (Rat.le_of_lt hwPos), Rat.mul_zero, Rat.add_zero, Rat.add_zero,
      show P.lamPos j * y + (P.rho j / 2) * ratSq y -
          (P.lamPos j * w + (P.rho j / 2) * ratSq w) =
        P.lamPos j * (y - w) + ((P.rho j / 2) * ratSq y - (P.rho j / 2) * ratSq w) by
        rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      r_half_sq_diff, Rat.add_comm ((P.rho j / 2) * ratSq (y - w)), ← Rat.add_assoc]
    exact r_le_add_l (r_an (r_mn hlp (r_sub_nn hwy))
      (r_mn (r_mn hrh (Rat.le_of_lt hwPos)) (r_sub_nn hwy)))
  · have hy0 : y ≤ 0 := r_tr hyw (Rat.le_of_lt hwNeg)
    refine ⟨?_, by
      rw [rat_abs_eq w, ite_eq_right (r_not_le hwNeg),
        rat_abs_eq y, ite_eq_right (r_not_le (r_le_lt hyw hwNeg))]
      exact Rat.neg_le_neg hyw⟩
    unfold penCoord
    rw [r_posPart_np hy0, r_negPart_np hy0, r_posPart_np (Rat.le_of_lt hwNeg),
      r_negPart_np (Rat.le_of_lt hwNeg), Rat.mul_zero, Rat.zero_add, Rat.zero_add,
      show P.lamNeg j * -y + (P.rho j / 2) * ratSq y -
          (P.lamNeg j * -w + (P.rho j / 2) * ratSq w) =
        P.lamNeg j * (w - y) + ((P.rho j / 2) * ratSq y - (P.rho j / 2) * ratSq w) by
        rw [r_mul_sub, Rat.mul_neg, Rat.mul_neg]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
      r_half_sq_diff, Rat.add_comm ((P.rho j / 2) * ratSq (y - w)), ← Rat.add_assoc]
    have hterm : 0 ≤ P.rho j * w * (y - w) := by
      have hm := r_mn hrh (r_mn (r_neg_nn (Rat.le_of_lt hwNeg)) (r_sub_nn hyw))
      rwa [← r_neg_sub y w, Rat.mul_neg (-w), Rat.neg_mul, Rat.neg_neg, ← Rat.mul_assoc] at hm
    exact r_le_add_l (r_an (r_mn hln (r_sub_nn hyw)) hterm)

/-- Exact SGL optimality when `X_g = 0` (`Lg = 0`): `w_j = optClamp lo hi 0` with rational
norm bound `sw = (ratSqrtBracket (blockNormSq g w) (blockL1 g w) k).2` and slack
`≤ gw * blockL1 g w / 2^k`! -/
public theorem sgl_zeroX_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .groupSgl) (hX0 : ∀ i : Fin P.n, ∀ j : Fin P.p,
      P.g0 g ≤ j.val → j.val < P.g1 g → P.X i j = 0)
    (β : RVec P.p) (k : Nat) {y : RVec P.p} {sy : Rat}
    (hyBox : P.BoxFeas y) (hsy0 : 0 ≤ sy) (hsy : P.blockNormSq g y ≤ ratSq sy) :
    let w := P.setBlock g β (optZeroClamp P)
    let sw := (ratSqrtBracket (P.blockNormSq g w) (P.blockL1 g w) k).2
    0 ≤ sw ∧ P.blockNormSq g w ≤ ratSq sw ∧
    (P.blockPen g y sy - P.blockPen g w sw -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) -
        P.gWeight g * (P.blockL1 g w / pow2Nat k)) := by
  intro w sw
  have hcorr0 : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → P.corr β j = 0 := fun j h0 h1 => by
    unfold corr dot col
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hX0 i j h0 h1, Rat.zero_mul]),
      finSum_zero]
  have hcorrSum0 : rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (y j - w j)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte, hcorr0 j hr.1 hr.2, Rat.zero_mul]
      · simp [hr]), finSum_zero]
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.penCoord j (y j) - P.penCoord j (w j) ≥ (P.rho j / 2) * ratSq (y j - w j) ∧
      (w j).abs ≤ (y j).abs := fun j hj0 hj1 => by
    have hwj : w j = optClamp (P.lo j) (P.hi j) 0 := by
      dsimp only [w]; unfold setBlock optZeroClamp; simp [hj0, hj1]
    rw [hwj]; exact penCoord_zeroClamp_excess P j (hyBox j)
  have hbr := ratSqrtBracket_inv (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    (rangeSum_nonneg fun j _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq g w) k
  rcases hbr with ⟨hlo0, hlohi, _, hdiff, hloSq, hhiSq⟩
  refine ⟨r_tr hlo0 hlohi, hhiSq, ?_⟩
  have hbn_le : P.blockNormSq g w ≤ P.blockNormSq g y :=
    rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le (hcoord j h0 h1).2
  have hloLeSy : (ratSqrtBracket (P.blockNormSq g w) (P.blockL1 g w) k).1 ≤ sy :=
    rat_le_of_sq_le hlo0 hsy0 (r_tr hloSq (r_tr hbn_le hsy))
  have hgwTerm := r_ml (show sw - sy ≤ P.blockL1 g w / pow2Nat k by
    dsimp only [sw]; unfold blockL1; rw [← hdiff]
    exact r_sub_le Rat.le_refl hloLeSy) (P.hgWeight g)
  have hpenSum : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (y j - w j)) := by
    unfold rangeSum; rw [← finSum_sub]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]; exact (hcoord j hr.1 hr.2).1
    · simp only [hr, ↓reduceIte, Rat.sub_self]; exact Rat.le_refl
  rw [hcorrSum0, r_sub_zero]; unfold blockPen; rw [hkind]
  have h1 := r_sub_le hpenSum hgwTerm
  rwa [show rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) - P.gWeight g * (sw - sy) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (y j)) + P.gWeight g * sy -
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) + P.gWeight g * sw) by
      rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1

/-- **Exact Closed-Form Unconstrained Uniform-`ρ` Group-SGL Target Equivalence (`<= std3`):**
When `lo = none, hi = none, rho j = rho0 > 0` on block `g`, the closed-form group soft-thresholding
`x_j = max(0, 1 - gw / ‖s‖₂) * s_j / (Lg + rho0)` matches `sglProxCoord P g Lg β j b` for any
rational bisection bracket `(a, b)`! -/
public theorem sgl_unb_closedForm_close_to_bisect (P : UnifiedProb) (g : Fin P.effNg)
    {Lg rho0 a b sNorm : Rat}
    (hLg : 0 ≤ Lg) (hρ0 : 0 < rho0) (hgw : 0 < P.gWeight g)
    (hUnb : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.lo j = none ∧ P.hi j = none ∧ P.rho j = rho0)
    (ha0 : 0 ≤ a) (hab : a < b)
    (β : RVec P.p)
    (hbOk : P.sglProxNormSq g Lg β b ≤ ratSq b)
    (haOk : 0 < a → ratSq a < P.sglProxNormSq g Lg β a)
    (hsNorm0 : 0 ≤ sNorm)
    (hsNormSq : ratSq sNorm =
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)))) :
    let tEx := if P.gWeight g < sNorm then (sNorm - P.gWeight g) / (Lg + rho0) else 0
    (b - tEx).abs ≤ b - a := by
  intro tEx
  have hA : 0 < Lg + rho0 := r_lt_le hρ0 (r_le_add_l hLg)
  have hFormula : ∀ t : Rat, 0 < t →
      P.sglProxNormSq g Lg β t = ratSq (sNorm / (Lg + rho0 + P.gWeight g / t)) := fun t ht => by
    let D := Lg + rho0 + P.gWeight g / t
    have hdPos : 0 < D := r_lt_le hA (r_le_add_r (Rat.le_of_lt (rat_div_pos hgw ht)))
    unfold sglProxNormSq
    have hc : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.sglProxCoord g Lg β j t)) =
        (1 / ratSq D) *
          rangeSum (P.g0 g) (P.g1 g) (fun j =>
            ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) := by
      unfold rangeSum; rw [← finSum_mul_left]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]
        have ⟨hlo, hhi, hrh⟩ := hUnb j hr.1 hr.2
        unfold sglProxCoord; rw [hlo, hhi, hrh]; unfold optClamp; dsimp only
        exact r_div_sq (r_ne_gt hdPos) _
      · simp only [hr, ↓reduceIte, Rat.mul_zero]
    rw [hc, ← hsNormSq, ← r_div_sq (r_ne_gt hdPos)]
  have hbPos : 0 < b := r_le_lt ha0 hab
  have hble : sNorm / (Lg + rho0 + P.gWeight g / b) ≤ b :=
    rat_le_of_sq_le
      (rat_div_nonneg hsNorm0 (r_lt_le hA (r_le_add_r (Rat.le_of_lt (rat_div_pos hgw hbPos)))))
      (Rat.le_of_lt hbPos) (hFormula b hbPos ▸ hbOk)
  have hbGe : tEx ≤ b := by
    dsimp only [tEx]; by_cases hgs : P.gWeight g < sNorm
    · rw [ite_eq_left hgs]
      have hden : 0 < Lg + rho0 + P.gWeight g / b :=
        r_lt_le hA (r_le_add_r (Rat.le_of_lt (rat_div_pos hgw hbPos)))
      rw [rat_div_le_iff hden, Rat.mul_add, r_mul_div_cancel (r_ne_gt hbPos)] at hble
      rw [rat_div_le_iff hA]; exact r_sub_le_iff.mpr hble
    · rw [ite_eq_right hgs]; exact Rat.le_of_lt hbPos
  have haLe : a ≤ tEx := by
    by_cases haP : 0 < a
    · have haGt := hFormula a haP ▸ haOk haP
      have hden : 0 < Lg + rho0 + P.gWeight g / a :=
        r_lt_le hA (r_le_add_r (Rat.le_of_lt (rat_div_pos hgw haP)))
      have hlt : a < sNorm / (Lg + rho0 + P.gWeight g / a) :=
        r_lt_of_not_le fun hge => r_not_le haGt (rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_eq, rat_abs_eq, ite_eq_left (rat_div_nonneg hsNorm0 hden),
            ite_eq_left (Rat.le_of_lt haP)]; exact hge))
      have hmul := Rat.mul_lt_mul_of_pos_right hlt hden
      rw [r_div_mul_cancel (r_ne_gt hden), Rat.mul_add, r_mul_div_cancel (r_ne_gt haP)] at hmul
      have hsGt : P.gWeight g < sNorm :=
        r_lt_tr (r_lt_of_not_le fun hle => r_not_le (rat_mul_pos haP hA) (by
          have h1 := r_ar (c := -P.gWeight g) hle
          rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1)) hmul
      dsimp only [tEx]; rw [ite_eq_left hsGt, rat_le_div_iff hA]
      exact r_le_of_sub_nn (by
        have h1 := r_sub_nn (Rat.le_of_lt hmul)
        rwa [show sNorm - (a * (Lg + rho0) + P.gWeight g) =
            sNorm - P.gWeight g - a * (Lg + rho0) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1)
    · rw [Rat.le_antisymm (r_le_of_not_lt haP) ha0]; dsimp only [tEx]
      by_cases hgs : P.gWeight g < sNorm
      · rw [ite_eq_left hgs]; exact rat_div_nonneg (Rat.le_of_lt (r_sub_pos hgs)) hA
      · rw [ite_eq_right hgs]; exact Rat.le_refl
  rw [rat_abs_eq, ite_eq_left (r_sub_nn hbGe)]; exact r_sub_le Rat.le_refl haLe

/-- **Singleton SGL (`|g| = 1`) Exact 1D Quadratic Excess (`<= std3`):** -/
public theorem sgl_singleton_quadratic_excess (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .groupSgl) {j0 : Fin P.p}
    (hg0 : P.g0 g = j0.val) (hg1 : P.g1 g = j0.val + 1)
    (hcurv : 0 < P.colSq j0 + P.rho j0) (β : RVec P.p) (s : Fin P.effNg → Rat)
    {z : Rat} (hz : loSat (P.lo j0) z ∧ hiSat (P.hi j0) z) :
    let gw := P.gWeight g
    let a := P.colSq j0 + P.rho j0
    let c := P.colSq j0 * β j0 + P.corr β j0
    let t := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + gw) (P.lamNeg j0 + gw) c / a)
    P.unifiedObj (setCoord β j0 z) (P.setNorm s g z.abs) -
    P.unifiedObj (setCoord β j0 t) (P.setNorm s g t.abs) ≥
      (a / 2) * ratSq (z - t) := by
  intro gw a c t
  have hlam : 0 ≤ (P.lamPos j0 + gw) + (P.lamNeg j0 + gw) :=
    r_an (r_an (P.hlamPos j0) (P.hgWeight g)) (r_an (P.hlamNeg j0) (P.hgWeight g))
  have hex := scalar_optClamped_soft_excess hcurv hlam (P.hbox j0) hz (g := c)
  have hresDiff : ∀ x : Rat, normSq (P.res (setCoord β j0 x)) - normSq (P.res β) =
      P.colSq j0 * ratSq (x - β j0) - 2 * (x - β j0) * P.corr β j0 := fun x => by
    unfold normSq colSq corr dot col; rw [← finSum_sub]
    have hc : finSum (fun i => ratSq (P.res (setCoord β j0 x) i) - ratSq (P.res β i)) =
        finSum (fun i => ratSq (x - β j0) * ratSq (P.X i j0) +
          (-(2 * (x - β j0))) * (P.X i j0 * P.res β i)) :=
      finSum_congr fun i => by
        rw [P.res_setCoord, r_sq_sub]
        let d := x - β j0
        change ratSq (P.res β i) - 2 * P.res β i * (d * P.X i j0) + ratSq (d * P.X i j0) -
            ratSq (P.res β i) = ratSq d * ratSq (P.X i j0) + (-(2 * d)) * (P.X i j0 * P.res β i)
        unfold ratSq
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_mul,
          show P.res β i * P.res β i + -(2 * P.res β i * (d * P.X i j0)) +
                d * P.X i j0 * (d * P.X i j0) + -(P.res β i * P.res β i) =
              (P.res β i * P.res β i + -(P.res β i * P.res β i)) +
              d * d * (P.X i j0 * P.X i j0) + -(2 * d * (P.X i j0 * P.res β i)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
    rw [hc, finSum_add, finSum_mul_left, finSum_mul_left, Rat.mul_comm (ratSq _),
      Rat.neg_mul, ← Rat.sub_eq_add_neg]; rfl
  have hpenDiff : ∀ x : Rat,
      finSum (fun g' : Fin P.effNg => P.blockPen g' (setCoord β j0 x) (P.setNorm s g x.abs g')) -
      finSum (fun g' : Fin P.effNg => P.blockPen g' β (s g')) =
      (P.penCoord j0 x + gw * x.abs) - (P.penCoord j0 (β j0) + gw * s g) := fun x => by
    rw [← finSum_sub]
    have hsing : ∀ f : Fin P.p → Rat, rangeSum (P.g0 g) (P.g1 g) f = f j0 := fun f => by
      unfold rangeSum
      rw [finSum_congr (g := fun k : Fin P.p => if k = j0 then f j0 else 0) (fun k => by
        by_cases hkj : k = j0
        · subst hkj; simp [hg0, hg1]
        · have hnot : ¬(P.g0 g ≤ k.val ∧ k.val < P.g1 g) := by
            rw [hg0, hg1]; intro ⟨h1, h2⟩
            exact (fun hv => hkj (Fin.ext hv)) (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1)
          simp [hkj, hnot]), finSum_ite_eq]
    rw [finSum_congr (g := fun g' : Fin P.effNg =>
        if g' = g then (P.penCoord j0 x + gw * x.abs) - (P.penCoord j0 (β j0) + gw * s g) else 0)
      (fun g' => by
        by_cases hgg : g' = g
        · subst hgg; simp only [↓reduceIte]; unfold blockPen setNorm
          rw [hkind, hsing (fun k => P.penCoord k (setCoord β j0 x k)),
            hsing (fun k => P.penCoord k (β k))]
          simp only [↓reduceIte, setCoord]; rfl
        · simp only [hgg, ↓reduceIte]; unfold setNorm; simp only [hgg, ↓reduceIte]
          have hdisj : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' →
              setCoord β j0 x k = β k := fun k hk0 hk1 => by
            have hkj : k ≠ j0 := fun heq =>
              block_disjoint_of_ne P hgg hk0 hk1
                (heq ▸ ⟨hg0 ▸ Nat.le_refl _, hg1 ▸ Nat.lt_succ_self _⟩)
            unfold setCoord; simp [hkj]
          rw [P.blockPen_congr g' hdisj, Rat.sub_self]), finSum_ite_eq]
  have hdiffObj : P.unifiedObj (setCoord β j0 z) (P.setNorm s g z.abs) -
      P.unifiedObj (setCoord β j0 t) (P.setNorm s g t.abs) =
      (1 / 2) * ((normSq (P.res (setCoord β j0 z)) - normSq (P.res β)) -
        (normSq (P.res (setCoord β j0 t)) - normSq (P.res β))) +
      ((P.penCoord j0 z + gw * z.abs) - (P.penCoord j0 t + gw * t.abs)) := by
    unfold unifiedObj
    rw [show ∀ a1 a2 b1 b2 : Rat, (1 / 2) * a1 + b1 - ((1 / 2) * a2 + b2) =
          (1 / 2) * (a1 - a2) + (b1 - b2) by
        intro _ _ _ _; rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      ← r_sub_sub_cancel_r (normSq (P.res (setCoord β j0 z)))
        (normSq (P.res (setCoord β j0 t))) (normSq (P.res β)),
      ← r_sub_sub_cancel_r
        (finSum fun g' => P.blockPen g' (setCoord β j0 z) (P.setNorm s g z.abs g'))
        (finSum fun g' => P.blockPen g' (setCoord β j0 t) (P.setNorm s g t.abs g'))
        (finSum fun g' => P.blockPen g' β (s g')),
      hpenDiff z, hpenDiff t, r_sub_sub_cancel_r (P.penCoord j0 z + gw * z.abs)]
  rw [hdiffObj, hresDiff z, hresDiff t]
  have hQuad : ∀ x : Rat,
      (1 / 2) * (P.colSq j0 * ratSq (x - β j0) - 2 * (x - β j0) * P.corr β j0) +
        (P.penCoord j0 x + gw * x.abs) =
      ((a / 2) * ratSq x - c * x + (P.lamPos j0 + gw) * ratPosPart x +
        (P.lamNeg j0 + gw) * ratNegPart x) +
        ((1 / 2) * (P.colSq j0 * ratSq (β j0)) + P.corr β j0 * β j0) := fun x => by
    dsimp only [a, c, gw]; unfold penCoord
    rw [← rat_posPart_add_negPart x, r_sq_sub, r_mul_sub (1 / 2), Rat.mul_add (P.colSq j0),
      r_mul_sub (P.colSq j0), Rat.mul_add (1 / 2), r_mul_sub (1 / 2),
      r_mul_sub 2 x (β j0), r_sub_mul (2 * x),
      show (1 / 2) * (2 * x * P.corr β j0 - 2 * β j0 * P.corr β j0) =
        x * P.corr β j0 - β j0 * P.corr β j0 by
        rw [r_mul_sub, show (1 / 2) * (2 * x * P.corr β j0) = ((1 / 2) * 2) * (x * P.corr β j0)
            by ac_rfl,
          show (1 / 2) * (2 * β j0 * P.corr β j0) = ((1 / 2) * 2) * (β j0 * P.corr β j0) by ac_rfl,
          r_half_mul_two, Rat.one_mul, Rat.one_mul],
      show (1 / 2) * (P.colSq j0 * (2 * x * β j0)) = P.colSq j0 * β j0 * x by
        rw [show (1 / 2) * (P.colSq j0 * (2 * x * β j0)) =
          ((1 / 2) * 2) * (P.colSq j0 * β j0 * x) by ac_rfl, r_half_mul_two, Rat.one_mul],
      r_div_add, Rat.add_mul (P.colSq j0 / 2), Rat.add_mul (P.colSq j0 * β j0),
      Rat.mul_add (P.gWeight g), Rat.add_mul (P.lamPos j0), Rat.add_mul (P.lamNeg j0),
      show (P.colSq j0 / 2) * ratSq x = (1 / 2) * (P.colSq j0 * ratSq x) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [r_mul_sub (1 / 2),
    show ∀ u1 u2 v1 v2 : Rat, (u1 - u2) + (v1 - v2) = (u1 + v1) - (u2 + v2) by
      intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
    hQuad z, hQuad t, r_add_sub_add_r]
  exact hex

/-- **Block-Local Objective Lipschitz Excess for `GROUP_SGL` (`<= std3`):** -/
public theorem sgl_block_obj_lipschitz_excess (P : UnifiedProb) (g : Fin P.effNg)
    {M_X M_y M_β M_lam M_ρ M_w Lg eT : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam)
    (hMρ : 0 ≤ M_ρ) (hMw : 0 ≤ M_w) (heT : 0 ≤ eT)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrho : ∀ j, P.rho j ≤ M_ρ) (hgw : P.gWeight g ≤ M_w)
    (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {γ w : RVec P.p} {sγ sw : Fin P.effNg → Rat}
    (hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → γ j = w j)
    (hsOut : ∀ g' : Fin P.effNg, g' ≠ g → sγ g' = sw g')
    (hw : ∀ j, (w j).abs ≤ M_β) (herr : ∀ j, (γ j - w j).abs ≤ eT)
    (hsDiff : P.gKind g = .groupSgl → sγ g - sw g ≤ P.blockL1 g (vecSub γ w)) :
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    let M_r := M_y + (P.p : Rat) * M_X * M_β
    let G_1 := (P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β + M_w * ((P.p : Rat) * M_β + 1)
    P.unifiedObj γ sγ - P.unifiedObj w sw ≤
      (sz * (Lg + M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + sz * G_1 * eT := by
  intro sz M_r G_1
  have hexp := P.unifiedObj_sub_expansion γ w sγ sw
  have hbn_le : P.blockNormSq g (vecSub γ w) ≤ sz * ratSq eT := by
    unfold blockNormSq vecSub; rw [← P.rangeSum_const_eq_size g (ratSq eT)]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq eT, ite_eq_left heT]; exact herr j
  have hLgNN : 0 ≤ Lg := Rat.le_trans (rangeSum_nonneg fun j _ _ => normSq_nonneg _) hLg
  have hmv2 : (1 / 2) * normSq (vecSub (P.matVec γ) (P.matVec w)) ≤ (sz * Lg / 2) * ratSq eT := by
    have h2 := r_ml (r_tr (P.sgl_majorization_quad g hLg hOut) (r_ml hbn_le hLgNN))
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    rwa [show (1 / 2) * (Lg * (sz * ratSq eT)) = (sz * Lg / 2) * ratSq eT by
      rw [Rat.div_def 1, Rat.one_mul, Rat.div_def (sz * Lg)]; ac_rfl] at h2
  have hsum_single : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' γ (sγ g') - P.blockPen g' w (sw g') -
          rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr w j * (γ j - w j))) =
      P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) := by
    rw [finSum_congr (g := fun g' : Fin P.effNg =>
        if g' = g then P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) else 0)
      (fun g' => by
        by_cases hgg : g' = g
        · subst hgg; simp
        · simp only [hgg, ↓reduceIte]
          have hdisj : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → γ k = w k :=
            fun k hk0 hk1 => hOut k (block_disjoint_of_ne P hgg hk0 hk1)
          rw [P.blockPen_congr g' hdisj, hsOut g' hgg, Rat.sub_self]
          have hcorr0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr w j * (γ j - w j)) = 0 := by
            unfold rangeSum
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
              by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
              · simp only [hr, and_self, ↓reduceIte, hdisj k hr.1 hr.2, Rat.sub_self, Rat.mul_zero]
              · simp [hr]), finSum_zero]
          rw [hcorr0, Rat.sub_self]), finSum_ite_eq]
  have hszNN : 0 ≤ sz := Rat.natCast_nonneg
  have hszLeP : sz ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (P.blockSize_le_p g)
  have hL1err : P.blockL1 g (vecSub γ w) ≤ sz * eT := by
    unfold blockL1 vecSub; rw [← P.rangeSum_const_eq_size g eT]
    exact rangeSum_le fun j _ _ => herr j
  have hMrNN : 0 ≤ M_r := r_an hMy (r_mn (r_mn (r_nn (n := P.p)) hMX) hMβ)
  have hbase_le : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
      sz * ((M_ρ / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT) := by
    rw [← P.rangeSum_const_eq_size g]; unfold rangeSum; rw [← finSum_sub, ← finSum_sub]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]
      have hcorr_le : -(P.corr w j * (γ j - w j)) ≤ ((P.n : Rat) * M_X * M_r) * eT := by
        have h1 := rat_le_abs (-(P.corr w j * (γ j - w j)))
        rw [rat_abs_neg, rat_abs_mul] at h1
        exact r_tr h1 (r_tr (r_mr (P.corr_abs_le_of_bounds hMX hMy hMβ hX hy hw j)
          (rat_abs_nonneg _)) (r_ml (herr j) (r_mn (r_mn (r_nn (n := P.n)) hMX) hMrNN)))
      have hl1 : (P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
          (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j)) ≤ M_lam * eT :=
        r_tr (l1_asym_sub_le' (P.hlamPos j) (hlam j).1 (P.hlamNeg j) (hlam j).2
          (z := γ j) (t := w j)) (r_ml (herr j) hMlam)
      have hrho_q : (P.rho j / 2) * ratSq (γ j - w j) ≤ (M_ρ / 2) * ratSq eT :=
        r_tr (r_mr (rat_div_le_div_of_nonneg_right (hrho j) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg (γ j - w j)))
          (r_ml (rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq eT, ite_eq_left heT]; exact herr j))
            (rat_div_nonneg hMρ (by decide : (0 : Rat) < 2)))
      have hrho_l : P.rho j * w j * (γ j - w j) ≤ (M_ρ * M_β) * eT := by
        have h1 := rat_le_abs (P.rho j * w j * (γ j - w j))
        rw [rat_abs_mul, rat_abs_mul, rat_abs_eq (P.rho j), ite_eq_left (P.hrho j)] at h1
        exact r_tr h1 (r_tr (r_mr (r_tr (r_mr (hrho j) (rat_abs_nonneg _)) (r_ml (hw j) hMρ))
          (rat_abs_nonneg _)) (r_ml (herr j) (r_mn hMρ hMβ)))
      have hpen_decomp : P.penCoord j (γ j) - P.penCoord j (w j) =
          ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
           (P.lamPos j * ratPosPart (w j) + P.lamNeg j * ratNegPart (w j))) +
          (P.rho j / 2) * ratSq (γ j - w j) + P.rho j * w j * (γ j - w j) := by
        unfold penCoord
        rw [Rat.add_assoc (_ - _), ← r_half_sq_diff]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      rw [hpen_decomp,
        show ∀ u v q c : Rat, u + q + v - c = q + (-c + u + v) by
          intro _ _ _ _; simp only [Rat.sub_eq_add_neg]; ac_rfl,
        Rat.add_mul, Rat.add_mul]
      exact r_add_le hrho_q (r_add_le (r_add_le hcorr_le hl1) hrho_l)
    · simp only [hr, ↓reduceIte, Rat.sub_self]; exact Rat.le_refl
  have hMwP_nn : 0 ≤ sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) :=
    r_mn hszNN (r_mn (rat_div_nonneg (r_mn r_nn hMw) (by decide)) (ratSq_nonneg eT))
  have hMwL_nn : 0 ≤ sz * ((M_w * ((P.p : Rat) * M_β + 1)) * eT) :=
    r_mn hszNN (r_mn (r_mn hMw (r_an (r_mn (r_nn (n := P.p)) hMβ) (by decide))) heT)
  have hsplitR : sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) =
      sz * ((M_ρ / 2) * ratSq eT + ((P.n : Rat) * M_X * M_r + M_lam + M_ρ * M_β) * eT) +
      sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) +
      sz * ((M_w * ((P.p : Rat) * M_β + 1)) * eT) := by
    dsimp only [G_1]; simp only [Rat.div_def, Rat.mul_add, Rat.add_mul]; ac_rfl
  have hpenG : P.blockPen g γ (sγ g) - P.blockPen g w (sw g) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤
      sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) := by
    rw [hsplitR]; unfold blockPen; cases hk : P.gKind g
    · exact r_tr hbase_le (r_tr (r_le_add_r hMwP_nn) (r_le_add_r hMwL_nn))
    · have hdL1 : (P.blockL1 g γ - P.blockL1 g w).abs ≤ sz * eT := by
        have h1 : P.blockL1 g γ - P.blockL1 g w =
            rangeSum (P.g0 g) (P.g1 g) (fun j => (γ j).abs - (w j).abs) := by
          unfold blockL1 rangeSum; rw [← finSum_sub]
          exact finSum_congr fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp [hr, Rat.sub_self]
        rw [h1]
        refine r_tr (r_tr (finSum_abs_le_l1 _) (finSum_le fun j => ?_)) hL1err
        by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sub_abs_le (γ j) (w j)
        · simp only [hr, ↓reduceIte]; decide
      have hwL1 : P.blockL1 g w ≤ sz * M_β := by
        unfold blockL1; rw [← P.rangeSum_const_eq_size g M_β]; exact rangeSum_le fun j _ _ => hw j
      have hwL1_nn : 0 ≤ P.blockL1 g w := rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
      have hsq_d : ratSq (P.blockL1 g γ - P.blockL1 g w) ≤ ratSq (sz * eT) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_eq (sz * eT), ite_eq_left (r_mn hszNN heT)]; exact hdL1)
      have hq_el : (P.gWeight g / 2) * ratSq (P.blockL1 g γ - P.blockL1 g w) ≤
          sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) := by
        have h1 := r_mr (rat_div_le_div_of_nonneg_right hgw (by decide : (0 : Rat) < 2))
          (ratSq_nonneg (P.blockL1 g γ - P.blockL1 g w))
        have h2 := r_ml hsq_d (rat_div_nonneg hMw (by decide : (0 : Rat) < 2))
        have h5 := r_mr (rat_div_le_div_of_nonneg_right (r_mr (r_ml hszLeP hszNN) hMw)
          (by decide : (0 : Rat) < 2)) (ratSq_nonneg eT)
        rw [show (M_w / 2) * ratSq (sz * eT) = (sz * sz * M_w / 2) * ratSq eT by
          unfold ratSq; rw [Rat.div_def M_w, Rat.div_def (sz * sz * M_w)]; ac_rfl] at h2
        rw [show sz * (P.p : Rat) * M_w / 2 * ratSq eT =
          sz * ((((P.p : Rat) * M_w) / 2) * ratSq eT) by
          rw [Rat.div_def (sz * (P.p : Rat) * M_w), Rat.div_def ((P.p : Rat) * M_w)]; ac_rfl] at h5
        exact r_tr h1 (r_tr h2 h5)
      have hl_el : P.gWeight g * P.blockL1 g w * (P.blockL1 g γ - P.blockL1 g w) ≤
          sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
        have h1 := r_ml (r_tr (rat_le_abs _) hdL1) (r_mn (P.hgWeight g) hwL1_nn)
        have h4 := r_mr (r_tr (r_mr hgw hwL1_nn) (r_ml hwL1 hMw)) (r_mn hszNN heT)
        have h7 := r_ml (r_mr (r_ml (r_tr (r_mr hszLeP hMβ)
          (r_le_add_r (by decide : (0 : Rat) ≤ 1))) hMw) heT) hszNN
        rw [show M_w * (sz * M_β) * (sz * eT) = sz * (M_w * (sz * M_β) * eT) by ac_rfl] at h4
        exact r_tr h1 (r_tr h4 h7)
      change (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (γ j)) +
          (P.gWeight g / 2) * ratSq (P.blockL1 g γ)) -
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j)) +
          (P.gWeight g / 2) * ratSq (P.blockL1 g w)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (γ j - w j)) ≤ _
      rw [show ∀ a1 a2 b1 b2 c : Rat, (a1 + b1) - (a2 + b2) - c = (a1 - a2 - c) + (b1 - b2) by
          intro _ _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        r_half_sq_diff, ← Rat.add_assoc]
      exact r_add_le (r_add_le hbase_le hq_el) hl_el
    · have hs1 := r_ml (r_tr (hsDiff hk) hL1err) (P.hgWeight g)
      have hs2 := r_mr hgw (r_mn hszNN heT)
      have hs3 : M_w * (sz * eT) ≤ sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) := by
        have h2 := r_ml (r_ml (r_mr (r_le_add_l (b := 1)
          (r_mn (r_nn (n := P.p)) hMβ)) heT) hMw) hszNN
        rwa [Rat.one_mul, show sz * (M_w * eT) = M_w * (sz * eT) by ac_rfl,
          show sz * (M_w * (((P.p : Rat) * M_β + 1) * eT)) =
            sz * (M_w * ((P.p : Rat) * M_β + 1) * eT) by ac_rfl] at h2
      have hsub := r_add_le (r_tr hbase_le (r_le_add_r hMwP_nn)) (r_tr hs1 (r_tr hs2 hs3))
      rwa [show ∀ a1 a2 c g1 g2 w : Rat,
            a1 - a2 - c + w * (g1 - g2) = (a1 + w * g1) - (a2 + w * g2) - c by
          intro _ _ _ _ _ _; rw [r_mul_sub]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hsub
  rw [hsum_single] at hexp
  have hfin := r_add_le hmv2 hpenG
  rw [← hexp] at hfin
  rwa [show (sz * Lg / 2) * ratSq eT +
        sz * (((M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + G_1 * eT) =
      (sz * (Lg + M_ρ + (P.p : Rat) * M_w) / 2) * ratSq eT + sz * G_1 * eT by
    simp only [Rat.div_def, Rat.mul_add, Rat.add_mul]; ac_rfl] at hfin

/-! ## 5. Per-Block Suboptimality & Path-Descent Discharges (`<= std3`) -/

private theorem blockSeq_pre_eq (P : UnifiedProb) (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (j : Fin P.p) {m : Nat} (hm : m ≤ P.effNg) (hge : P.gPtr ⟨m, Nat.lt_succ_of_le hm⟩ ≤ j.val) :
    βSeq ⟨m, Nat.lt_succ_of_le hm⟩ j = βSeq ⟨0, Nat.zero_lt_succ _⟩ j := by
  have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
    fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
  induction m with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < P.effNg := Nat.lt_of_succ_le hm
    have hnot : ¬(P.g0 ⟨k, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨k, hkLt⟩) := fun ⟨_, h1⟩ =>
      Nat.not_le.mpr h1 hge
    have hstep := hLoc ⟨k, hkLt⟩ j hnot
    have hkLe : k ≤ P.effNg := Nat.le_of_lt hkLt
    have hge' : P.gPtr ⟨k, Nat.lt_succ_of_le hkLe⟩ ≤ j.val :=
      Nat.le_trans
        (hle ⟨k, Nat.lt_succ_of_le hkLe⟩ ⟨k + 1, Nat.lt_succ_of_le hm⟩ (Nat.le_succ k)) hge
    exact hstep.trans (ih hkLe hge')

private theorem blockSeq_post_eq (P : UnifiedProb) (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (j : Fin P.p) {m : Nat} (hm : m ≤ P.effNg) (hlt : j.val < P.gPtr ⟨m, Nat.lt_succ_of_le hm⟩) :
    βSeq ⟨P.effNg, Nat.lt_succ_self _⟩ j = βSeq ⟨m, Nat.lt_succ_of_le hm⟩ j := by
  have hle : ∀ a b : Fin (P.effNg + 1), a.val ≤ b.val → P.gPtr a ≤ P.gPtr b :=
    fun _ _ hab => fin_mono_of_adj P.gPtr (fun t => Nat.le_of_lt (P.hgPtrMono t)) hab
  have aux : ∀ d : Nat, (hd : m + d ≤ P.effNg) →
      βSeq ⟨m + d, Nat.lt_succ_of_le hd⟩ j = βSeq ⟨m, Nat.lt_succ_of_le hm⟩ j := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hkLt : m + d < P.effNg := Nat.lt_of_succ_le hd
      have hnot : ¬(P.g0 ⟨m + d, hkLt⟩ ≤ j.val ∧ j.val < P.g1 ⟨m + d, hkLt⟩) := fun ⟨h0, _⟩ =>
        Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt
          (hle ⟨m, Nat.lt_succ_of_le hm⟩ ⟨m + d, Nat.lt_succ_of_le (Nat.le_of_lt hkLt)⟩
            (Nat.le_add_right m d))) h0
      have hstep := hLoc ⟨m + d, hkLt⟩ j hnot
      have heq : (⟨m + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (P.effNg + 1)) =
          (⟨m + d, hkLt⟩ : Fin P.effNg).succ := Fin.ext (Nat.add_assoc m d 1).symm
      rw [heq, hstep]; exact ih (Nat.le_of_lt hkLt)
  have hfin := aux (P.effNg - m) (Nat.le_of_eq (Nat.add_sub_of_le hm))
  have heq : (⟨m + (P.effNg - m), Nat.lt_succ_of_le (Nat.le_of_eq (Nat.add_sub_of_le hm))⟩ :
      Fin (P.effNg + 1)) = ⟨P.effNg, Nat.lt_succ_self _⟩ := Fin.ext (Nat.add_sub_of_le hm)
  rwa [heq] at hfin

/-- Exact disjoint-block Pythagorean helper for `normSq (vecSub final β_g) ≤ D_cyc`. -/
public theorem normSq_final_sub_blockState_le (P : UnifiedProb)
    (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (g : Fin P.effNg) :
    let β0 := βSeq ⟨0, Nat.zero_lt_succ _⟩
    let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    normSq (vecSub βFinal (βSeq g.castSucc)) ≤ normSq (vecSub βFinal β0) := by
  intro β0 βFinal
  unfold normSq vecSub
  refine finSum_le fun j => ?_
  by_cases hlt : j.val < P.g0 g
  · have hfin := blockSeq_post_eq P βSeq hLoc j (Nat.le_of_lt g.isLt) hlt
    rw [show βFinal j = βSeq g.castSucc j from hfin, Rat.sub_self,
      show ratSq (0 : Rat) = 0 from Rat.mul_zero 0]
    exact ratSq_nonneg _
  · have hEq := blockSeq_pre_eq P βSeq hLoc j (Nat.le_of_lt g.isLt) (Nat.le_of_not_lt hlt)
    rw [show βSeq g.castSucc j = β0 j from hEq]; exact Rat.le_refl

/-- **SGL Block Suboptimality Lower Bound (`<= std3`):**
Transforms `sgl_virtual_target_quadratic_excess` (or `sgl_zeroX_quadratic_excess`) on block `g`
into the canonical `hBlockOpt` summand via Young's inequality! -/
public theorem sgl_block_subgrad_lower (P : UnifiedProb) (g : Fin P.effNg)
    {ρMin L_corr Lg D_cyc ε_virt : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L_corr) (_hLg0 : 0 ≤ Lg)
    {β_g β_next βFinal w : RVec P.p} {sw_g : Rat}
    (hOutG : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β_next j = βFinal j)
    (hβgDist : normSq (vecSub βFinal β_g) ≤ D_cyc)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (hQuad :
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j)) +
      P.blockPen g βstar (sStar g) -
      ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
       rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j)) +
       P.blockPen g w sw_g) ≥
      (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j)) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt) :
    let Δ2 := normSq (vecSub βFinal w)
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) *
        ((4 * sz * ratSq L_corr) * (D_cyc + 2 * Δ2) +
         (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
           2 * P.blockNormSq g (vecSub βFinal w))) - ε_virt := by
  intro Δ2 sz
  have hrearr : P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
        (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt := by
    have hsplit :
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
        (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => Lg * (w j - β_g j) * (βstar j - w j)) := by
      unfold rangeSum; simp only [← finSum_mul_left, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]
        have h1 := r_half_sq_diff Lg (βstar j - β_g j) (w j - β_g j)
        rw [r_sub_sub_cancel_r] at h1
        rw [h1, Rat.add_comm ((Lg / 2) * ratSq (βstar j - w j)), r_add_sub_cancel]
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.sub_self]
    have hcomb : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
          (P.rho j / 2) * ratSq (βstar j - w j)) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => Lg * (w j - β_g j) * (βstar j - w j)) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) := by
      unfold rangeSum; simp only [← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]
        rw [r_sub_mul, r_sub_mul, ← r_mul_sub (P.corr β_g j), r_sub_sub_cancel_r]
      · simp only [hr, ↓reduceIte, Rat.sub_self, Rat.add_zero]
    rw [hcomb, ← hsplit]
    let A := (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j))
    let B := (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j))
    let C := rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j))
    have hshift := r_ar (c := -C + -A + B) hQuad
    have hR : (A + P.blockPen g βstar (sStar g)) - (B + P.blockPen g w sw_g) + (-C + -A + B) =
        P.blockPen g βstar (sStar g) - P.blockPen g w sw_g - C := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show A + P.blockPen g βstar (sStar g) + (-B + -P.blockPen g w sw_g) + (-C + -A + B) =
          (A + -A) + (-B + B) + (P.blockPen g βstar (sStar g) + -P.blockPen g w sw_g + -C)
        by ac_rfl, Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add]
    have hL : (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j)) +
          rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt +
          (-C + -A + B) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (βstar j - β_g j)) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β_g j * (w j - β_g j)) - C -
          ((Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - β_g j)) -
            (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (w j - β_g j)) -
            (Lg / 2) * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j - w j))) +
          rangeSum (P.g0 g) (P.g1 g) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - ε_virt := by
      dsimp only [A, B]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    change _ ≤
      (A + P.blockPen g βstar (sStar g)) - (B + P.blockPen g w sw_g) + (-C + -A + B) at hshift
    rwa [hL, hR] at hshift
  have hyoung : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) * (βstar j - w j) +
        (P.rho j / 2) * ratSq (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) * rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j))) := by
    unfold rangeSum; rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hr, and_self, ↓reduceIte]
      exact r_tr (r_young_plus hρ _ _) (r_al (r_mr
        (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)))
    · simp only [hr, ↓reduceIte, Rat.mul_zero]; exact Rat.le_refl
  have htri_bw : normSq (vecSub β_g w) ≤ 2 * D_cyc + 2 * Δ2 :=
    r_tr (r_normSq_tri2 β_g βFinal w) (r_ar (r_ml hβgDist (by decide : (0 : Rat) ≤ 2)))
  have hsum_r2 : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j))) ≤
      (4 * sz * ratSq L_corr) * (D_cyc + 2 * Δ2) +
      (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
        2 * P.blockNormSq g (vecSub βFinal w)) := by
    have hsplit_r : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        ratSq (P.corr β_g j - P.corr w j - Lg * (w j - β_g j)) ≤
          2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2)) +
          (4 * ratSq Lg) *
            (ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j)) := fun j h0 h1 => by
      have hsq := rat_sq_add_le_two_mul (P.corr β_g j - P.corr w j) (-(Lg * (w j - β_g j)))
      rw [← Rat.sub_eq_add_neg, r_sq_neg,
        show ratSq (Lg * (w j - β_g j)) = ratSq Lg * ratSq (w j - β_g j) by
          unfold ratSq; ac_rfl] at hsq
      have hlip := r_tr (hLip β_g w j) (r_ml htri_bw (ratSq_nonneg L_corr))
      have hwb : ratSq (w j - β_g j) ≤
          2 * ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j) := by
        have h2 := rat_sq_add_le_two_mul (w j - βFinal j) (βFinal j - β_g j)
        rw [r_sub_add_sub, r_sq_sub_comm (w j) (βFinal j),
          show ratSq (βFinal j - β_g j) = ratSq (β_next j - β_g j) by rw [hOutG j h0 h1],
          Rat.add_comm] at h2
        exact h2
      have hterm2 : 2 * (ratSq Lg * ratSq (w j - β_g j)) ≤
          (4 * ratSq Lg) * (ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j)) := by
        have h1' := r_ml (r_ml hwb (ratSq_nonneg Lg)) (by decide : (0 : Rat) ≤ 2)
        have h2le4 : 4 * ratSq Lg * ratSq (βFinal j - w j) ≤
            4 * ratSq Lg * (2 * ratSq (βFinal j - w j)) := by
          have hnn := r_mn (r_mn (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg Lg))
            (ratSq_nonneg (βFinal j - w j))
          rw [Rat.mul_comm 2, ← Rat.mul_assoc, Rat.mul_comm _ 2, r_two_mul]; exact r_le_add_r hnn
        have h4 : ∀ a b : Rat, 2 * (a * (2 * b)) = 4 * a * b := fun a b => by
          rw [show 2 * (a * (2 * b)) = (2 * 2) * a * b by ac_rfl, r_four_eq]
        rw [Rat.mul_add (ratSq Lg), Rat.mul_add 2, h4, h4] at h1'
        rw [Rat.mul_add (4 * ratSq Lg)]; exact r_tr h1' (r_al h2le4)
      exact r_tr hsq (r_add_le (r_ml hlip (by decide : (0 : Rat) ≤ 2)) hterm2)
    have hsum1 := rangeSum_le hsplit_r
    have hsumR : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2)) +
          (4 * ratSq Lg) * (ratSq (β_next j - β_g j) + 2 * ratSq (βFinal j - w j))) =
        sz * (2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2))) +
        (4 * ratSq Lg) * (P.blockNormSq g (vecSub β_next β_g) +
          2 * P.blockNormSq g (vecSub βFinal w)) := by
      rw [rangeSum_add, P.rangeSum_const_eq_size g]; congr 1
      unfold blockNormSq vecSub rangeSum
      simp only [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte, Rat.mul_add]
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
    rw [hsumR] at hsum1
    have hszL_nn : 0 ≤ 4 * sz * ratSq L_corr := r_mn (r_mn (by decide) r_nn) (ratSq_nonneg L_corr)
    have hmono := r_ml (show D_cyc + Δ2 ≤ D_cyc + 2 * Δ2 by
      rw [r_two_mul, ← Rat.add_assoc]; exact r_le_add_r (normSq_nonneg _)) hszL_nn
    rw [show sz * (2 * (ratSq L_corr * (2 * D_cyc + 2 * Δ2))) =
        (4 * sz * ratSq L_corr) * (D_cyc + Δ2) by
      rw [← Rat.mul_add 2 D_cyc Δ2,
        show sz * (2 * (ratSq L_corr * (2 * (D_cyc + Δ2)))) =
          ((2 * 2) * sz * ratSq L_corr) * (D_cyc + Δ2) by ac_rfl, r_four_eq]] at hsum1
    exact r_tr hsum1 (r_ar hmono)
  have hmul := Rat.neg_le_neg (r_ml hsum_r2
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (rat_mul_pos (by decide : (0 : Rat) < 2) hρ)))
  rw [← Rat.neg_mul, ← Rat.neg_mul] at hmul
  exact r_tr (r_sub_le (r_tr hmul hyoung) Rat.le_refl) hrearr

/-- **Elitist / BWEN Block Suboptimality Lower Bound (`<= std3`):**
For a `.bwen` or `.elitist` block `g` updated coordinate-by-coordinate along duplicate-free
steps covering `[g0, g1)`, yields the canonical `hBlockOpt` summand! -/
public theorem elitist_block_subgrad_lower (P : UnifiedProb) (g : Fin P.effNg)
    (hkind : P.gKind g = .bwen ∨ P.gKind g = .elitist ∨ P.gWeight g = 0)
    {ρMin L_corr M_w D_cyc : Rat}
    (hρ : 0 < ρMin) (hρLe : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    (hLip : P.CorrelationLipschitz L_corr) (hMw : P.elitistEffWeight g ≤ M_w)
    {βFinal w : RVec P.p} {sw_g : Rat}
    (hat : Fin P.p → RVec P.p)
    (hHatDist : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      normSq (vecSub βFinal (hat j)) ≤ ratSq (βFinal j - w j) + D_cyc)
    (hCoordSub : ∀ (j : Fin P.p) (z : Rat), P.g0 g ≤ j.val → j.val < P.g1 g →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g (hat j) * (z.abs - (w j).abs) ≥
      P.corr (hat j) j * (z - w j) + (P.rho j / 2) * ratSq (z - w j))
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} (hstar : P.BoxFeas βstar) :
    let Δ2 := normSq (vecSub βFinal w)
    let sz : Rat := ((P.g1 g - P.g0 g : Nat) : Rat)
    P.blockPen g βstar (sStar g) - P.blockPen g w sw_g -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) ≥
      -(1 / (2 * ρMin)) *
        ((4 * sz * (ratSq L_corr + (P.p : Rat) * ratSq M_w)) * (D_cyc + 2 * Δ2)) := by
  intro Δ2 sz
  have hgwNN := P.elitistEffWeight_nonneg g
  have hpen_ge : P.blockPen g βstar (sStar g) - P.blockPen g w sw_g ≥
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) := by
    have hsplit : rangeSum (P.g0 g) (P.g1 g) (fun j =>
          P.penCoord j (βstar j) - P.penCoord j (w j) +
          P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) =
        (rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (βstar j)) -
         rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (w j))) +
        P.elitistEffWeight g * P.blockL1 g w * (P.blockL1 g βstar - P.blockL1 g w) := by
      unfold blockL1 rangeSum; simp only [← finSum_mul_left, ← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]
      · simp only [hr, ↓reduceIte, Rat.sub_self, Rat.mul_zero, Rat.add_zero]
    rw [hsplit]
    rcases hkind with hkb | hke | hgw0
    · have hgwz : P.elitistEffWeight g = 0 := by unfold elitistEffWeight; simp [hkb]
      unfold blockPen; rw [hkb, hgwz, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
    · have hgwE : P.elitistEffWeight g = P.gWeight g := by unfold elitistEffWeight; simp [hke]
      unfold blockPen; rw [hke, hgwE]
      have hsq := r_mn (rat_div_nonneg (P.hgWeight g) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (P.blockL1 g βstar - P.blockL1 g w))
      rw [show ∀ a1 a2 b1 b2 : Rat, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) by
          intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        r_half_sq_diff]
      exact r_al (r_le_add_l hsq)
    · have hgwz : P.elitistEffWeight g = 0 := by
        unfold elitistEffWeight; split
        · rfl
        · exact hgw0
      have h02 : (0 : Rat) / 2 = 0 := by rw [Rat.div_def, Rat.zero_mul]
      unfold blockPen; rw [hgwz, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
      cases P.gKind g <;> simp only [hgw0, h02, Rat.zero_mul, Rat.add_zero] <;> exact Rat.le_refl
  have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs) -
        P.corr w j * (βstar j - w j) ≥
      -(1 / (2 * ρMin)) * (4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2)) := by
    intro j hj0 hj1
    have hsub := hCoordSub j (βstar j) hj0 hj1 (hstar j)
    let r1 := (P.corr (hat j) j - P.corr w j).abs
    let r2 := P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w).abs
    let r := r1 + r2
    let d := (βstar j - w j).abs
    have hlin : (P.corr (hat j) j - P.corr w j) * (βstar j - w j) -
        P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs) ≥ -(r * d) := by
      have h1 : -(r1 * d) ≤ (P.corr (hat j) j - P.corr w j) * (βstar j - w j) := by
        have ha := Rat.neg_le_neg
          (rat_neg_le_abs ((P.corr (hat j) j - P.corr w j) * (βstar j - w j)))
        rwa [Rat.neg_neg, rat_abs_mul] at ha
      have h2 : P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs) ≤ r2 * d := by
        have ha := rat_le_abs (P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
          ((βstar j).abs - (w j).abs))
        rw [rat_abs_mul, rat_abs_mul, rat_abs_eq (P.elitistEffWeight g), ite_eq_left hgwNN] at ha
        exact r_tr ha (r_ml (rat_abs_sub_abs_le (βstar j) (w j))
          (r_mn hgwNN (rat_abs_nonneg _)))
      have hcomb := r_sub_le h1 h2
      rwa [show -(r1 * d) - r2 * d = -(r * d) by
        dsimp only [r]; rw [Rat.add_mul, Rat.neg_add, Rat.sub_eq_add_neg]] at hcomb
    have hyoung : -(1 / (2 * ρMin)) * ratSq r ≤ -(r * d) + (ρMin / 2) * ratSq d := by
      have h := r_young_plus hρ (-r) d
      rwa [r_sq_neg, Rat.neg_mul r d] at h
    have hρj : (ρMin / 2) * ratSq d ≤ (P.rho j / 2) * ratSq (βstar j - w j) := by
      rw [rat_abs_sq]
      exact r_mr (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg _)
    have hhw : normSq (vecSub (hat j) w) ≤ 2 * (D_cyc + 2 * Δ2) := by
      have hsingle : ratSq (βFinal j - w j) ≤ Δ2 :=
        finSum_le_of_nonneg_single (fun k => ratSq_nonneg (βFinal k - w k)) j
      have h3 := r_tr (r_normSq_tri2 (hat j) βFinal w)
        (r_ar (r_ml (r_tr (hHatDist j hj0 hj1) (r_ar hsingle)) (by decide : (0 : Rat) ≤ 2)))
      rwa [show 2 * (Δ2 + D_cyc) + 2 * Δ2 = 2 * (D_cyc + 2 * Δ2) by
        rw [Rat.mul_add 2, Rat.mul_add 2, r_two_mul Δ2, Rat.mul_add 2, r_two_mul Δ2]; ac_rfl] at h3
    have hr1Sq : ratSq r1 ≤ ratSq L_corr * (2 * (D_cyc + 2 * Δ2)) := by
      dsimp only [r1]; rw [rat_abs_sq]
      exact r_tr (hLip (hat j) w j) (r_ml hhw (ratSq_nonneg L_corr))
    have hr2Sq : ratSq r2 ≤ (P.p : Rat) * ratSq M_w * (2 * (D_cyc + 2 * Δ2)) := by
      have hL1diff : (P.blockL1 g (hat j) - P.blockL1 g w).abs ≤
          finSum (fun k : Fin P.p => (hat j k - w k).abs) := by
        have h1 : P.blockL1 g (hat j) - P.blockL1 g w =
            rangeSum (P.g0 g) (P.g1 g) (fun k => (hat j k).abs - (w k).abs) := by
          unfold blockL1 rangeSum; rw [← finSum_sub]
          exact finSum_congr fun k => by
            by_cases hr : P.g0 g ≤ k.val ∧ k.val < P.g1 g <;> simp [hr, Rat.sub_self]
        rw [h1]; unfold rangeSum
        refine r_tr (finSum_abs_le_l1 _) (finSum_le fun k => ?_)
        by_cases hr : P.g0 g ≤ k.val ∧ k.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sub_abs_le (hat j k) (w k)
        · simp only [hr, ↓reduceIte]; exact r_tr (by decide) (rat_abs_nonneg _)
      have hL1Sq : ratSq (P.blockL1 g (hat j) - P.blockL1 g w) ≤
          (P.p : Rat) * normSq (vecSub (hat j) w) := by
        have h1 := rat_sq_le_sq_of_abs_le (a := P.blockL1 g (hat j) - P.blockL1 g w)
          (b := finSum (fun k : Fin P.p => (hat j k - w k).abs))
          (by rw [rat_abs_eq (finSum _),
                ite_eq_left (finSum_nonneg fun k => rat_abs_nonneg _)]; exact hL1diff)
        have h2 := finSum_sq_le_n_mul_sum_sq (fun k : Fin P.p => (hat j k - w k).abs)
        rw [show normSq (fun k : Fin P.p => (hat j k - w k).abs) = normSq (vecSub (hat j) w) from
          finSum_congr fun k => rat_abs_sq _] at h2
        exact r_tr h1 h2
      have hgwSq : ratSq (P.elitistEffWeight g) ≤ ratSq M_w :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_eq, rat_abs_eq, ite_eq_left hgwNN, ite_eq_left (r_tr hgwNN hMw)]; exact hMw)
      rw [show ratSq r2 = ratSq (P.elitistEffWeight g) *
          ratSq (P.blockL1 g (hat j) - P.blockL1 g w) by
        dsimp only [r2]
        rw [show ratSq (P.elitistEffWeight g * _) =
          ratSq (P.elitistEffWeight g) * ratSq ((P.blockL1 g (hat j) - P.blockL1 g w).abs) by
          unfold ratSq; ac_rfl, rat_abs_sq]]
      have hfin := r_tr (r_mr hgwSq (ratSq_nonneg _))
        (r_ml (r_tr hL1Sq (r_ml hhw r_nn)) (ratSq_nonneg M_w))
      rwa [show ratSq M_w * ((P.p : Rat) * (2 * (D_cyc + 2 * Δ2))) =
          (P.p : Rat) * ratSq M_w * (2 * (D_cyc + 2 * Δ2)) by ac_rfl] at hfin
    have hrSq : ratSq r ≤ 4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2) := by
      have h3 := r_tr (rat_sq_add_le_two_mul r1 r2)
        (r_add_le (r_ml hr1Sq (by decide : (0 : Rat) ≤ 2)) (r_ml hr2Sq (by decide : (0 : Rat) ≤ 2)))
      rwa [show 2 * (ratSq L_corr * (2 * (D_cyc + 2 * Δ2))) +
            2 * ((P.p : Rat) * ratSq M_w * (2 * (D_cyc + 2 * Δ2))) =
          4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2) by
        have h4 : ∀ a b : Rat, 2 * (a * (2 * b)) = 4 * a * b := fun a b => by
          rw [show 2 * (a * (2 * b)) = (2 * 2) * a * b by ac_rfl, r_four_eq]
        rw [h4, h4, Rat.mul_add 4, Rat.add_mul]] at h3
    have hmul := Rat.neg_le_neg (r_ml hrSq (rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
      (rat_mul_pos (by decide : (0 : Rat) < 2) hρ)))
    rw [← Rat.neg_mul, ← Rat.neg_mul] at hmul
    have hlow := r_tr hmul (r_tr hyoung (r_add_le hlin hρj))
    have hdiff := r_ar (c := -(P.corr w j * (βstar j - w j)) +
      -(P.elitistEffWeight g * (P.blockL1 g (hat j) - P.blockL1 g w) *
        ((βstar j).abs - (w j).abs))) hsub
    rw [show ∀ a b c q d' : Rat, a * d' + q + (-(b * d') + -c) = (a - b) * d' - c + q by
          intro _ _ _ _ _; rw [r_sub_mul]; simp only [Rat.sub_eq_add_neg]; ac_rfl,
      show ∀ p e h1 h2 ad c : Rat,
            p + e * h1 * ad + (-c + -(e * (h1 - h2) * ad)) = p + e * h2 * ad - c by
          intro p e h1 h2 ad c
          rw [r_mul_sub e, r_sub_mul]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show p + e * h1 * ad + (-c + (-(e * h1 * ad) + e * h2 * ad)) =
              (e * h1 * ad + -(e * h1 * ad)) + (p + e * h2 * ad + -c) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at hdiff
    exact r_tr hlow hdiff
  have hsum := rangeSum_le hcoord
  rw [P.rangeSum_const_eq_size g] at hsum
  have hL : rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs) -
        P.corr w j * (βstar j - w j)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        P.penCoord j (βstar j) - P.penCoord j (w j) +
        P.elitistEffWeight g * P.blockL1 g w * ((βstar j).abs - (w j).abs)) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j)) := by
    unfold rangeSum; rw [← finSum_sub]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g <;> simp [hr, Rat.sub_self]
  rw [hL, show sz * (-(1 / (2 * ρMin)) *
      (4 * (ratSq L_corr + (P.p : Rat) * ratSq M_w) * (D_cyc + 2 * Δ2))) =
    -(1 / (2 * ρMin)) *
      ((4 * sz * (ratSq L_corr + (P.p : Rat) * ratSq M_w)) * (D_cyc + 2 * Δ2)) by ac_rfl] at hsum
  exact r_tr hsum (r_sub_le hpen_ge Rat.le_refl)

end UnifiedProb

/-! ## 6. Static A Priori Regime (`Tier2BlockRegime`) & Computable Iteration Bound -/

/-- Exact a priori Tier-2 block-cycle contraction ratio `c` and factor `q = c / (1 + c)`. -/
@[expose] public def tier2CycleRatioC (C_blk ρMin : Rat) : Rat :=
  (2 * C_blk) / ratSq ρMin

@[expose] public def tier2CycleFactorQ (C_blk ρMin : Rat) : Rat :=
  let c := tier2CycleRatioC C_blk ρMin
  c / (1 + c)

/-- Static a priori strong-convexity, magnitude, and no-overflow regime for arbitrary Tier-2
`UnifiedProb` (`BWEN` + `ELITIST` + `GROUP_SGL`, finite box OR unconstrained!). -/
public structure Tier2BlockRegime (P : UnifiedProb) where
  M_X : Rat
  M_y : Rat
  M_β : Rat
  M_lam : Rat
  M_ρ : Rat
  M_w : Rat
  wMin : Rat
  ρMin : Rat
  L_corr : Rat
  L_max : Rat
  hMX : 0 ≤ M_X
  hMy : 0 ≤ M_y
  hMβ : 0 ≤ M_β
  hMlam : 0 ≤ M_lam
  hMρ : 0 ≤ M_ρ
  hMw : 0 ≤ M_w
  hwMinPos : 0 < wMin
  hρMinPos : 0 < ρMin
  hLmaxPos : 0 < L_max
  hX : ∀ i j, (P.X i j).abs ≤ M_X
  hy : ∀ i, (P.y i).abs ≤ M_y
  hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam
  hrhoHi : ∀ j, P.rho j ≤ M_ρ
  hrhoLo : ∀ j, ρMin ≤ P.rho j
  hgwHi : ∀ g, P.gWeight g ≤ M_w
  hgwLo : ∀ g, P.gKind g = .groupSgl → 0 < P.gWeight g → wMin ≤ P.gWeight g
  hLip : P.CorrelationLipschitz L_corr
  hLmaxGe : 64 * (P.n : Rat) * (P.p : Rat) * ratSq M_X + 66 * (P.p : Rat) ≤ L_max
  /-- A priori no-overflow envelope (`> 150` bits below `ivMaxFinP > 2^1023`). -/
  hNoOverflow :
    M_X ≤ pow2Z 100 ∧ M_y ≤ pow2Z 100 ∧ M_β ≤ pow2Z 100 ∧
    M_lam ≤ pow2Z 100 ∧ M_ρ ≤ pow2Z 100 ∧ M_w ≤ pow2Z 100 ∧
    pow2Z (-50) ≤ ρMin ∧ pow2Z (-50) ≤ wMin ∧
    L_max ≤ pow2Z 300 ∧
    (2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ ρMin / 2)

namespace Tier2BlockRegime

variable {P : UnifiedProb} (R : Tier2BlockRegime P)

@[expose] public def M_r : Rat := R.M_y + (P.p : Rat) * R.M_X * R.M_β

@[expose] public def c_max : Rat := (P.n : Rat) * ratSq R.M_X + R.M_ρ + R.M_w

@[expose] public def M_g : Rat :=
  (P.n : Rat) * ratSq R.M_X * R.M_β + (P.n : Rat) * R.M_X * R.M_r

@[expose] public def M_z : Rat :=
  R.L_max * R.M_β + (P.n : Rat) * R.M_X * R.M_r

@[expose] public def G_1 : Rat :=
  (P.n : Rat) * R.M_X * R.M_r + R.M_lam + R.M_ρ * R.M_β + R.M_w * ((P.p : Rat) * R.M_β + 1)

@[expose] public def δ_r0 : Rat := 2 * (P.p : Rat) * u64 * R.M_r + 2 * (P.p : Rat) * eta64

@[expose] public def δ_rMax : Rat := 12 * (P.p : Rat) * u64 * R.M_r + 6 * (P.p : Rat) * eta64

@[expose] public def M_rHat : Rat := R.M_r + R.δ_rMax

@[expose] public def δ_col : Rat :=
  2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X + 2 * (P.n : Rat) * eta64

@[expose] public def δ_dot : Rat :=
  2 * (P.n : Rat) * (P.n : Rat) * u64 * R.M_X * R.M_rHat + 2 * (P.n : Rat) * eta64

@[expose] public def δ_drift : Rat := (P.n : Rat) * R.M_X * R.δ_rMax

@[expose] public def δ_diag : Rat :=
  (1 + u64) * R.δ_col * R.M_β + u64 * (P.n : Rat) * ratSq R.M_X * R.M_β + eta64

@[expose] public def δ_c : Rat :=
  (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g

@[expose] public def δ_a_elit : Rat :=
  (1 + u64) * ((1 + u64) * R.δ_col + u64 * R.c_max) + u64 * (R.c_max + R.δ_col)

/-- Drift bound for `s_g` across at most `p` coordinates in `bwen_vsolv_update_group_elitist`. -/
@[expose] public def δ_sg : Rat :=
  16 * (P.p : Rat) * (P.p : Rat) * u64 * R.M_β + 8 * (P.p : Rat) * eta64

@[expose] public def δ_lam_elit : Rat :=
  (1 + u64) * (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) +
  u64 * (R.M_lam + R.M_w * (P.p : Rat) * R.M_β)

/-- Per-coordinate rounding accuracy of `bwen_vsolv_update_group_elitist` (and singleton SGL). -/
@[expose] public def ε_elit : Rat :=
  ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
    (R.ρMin / 2) +
  (R.M_g * R.δ_a_elit) / ((R.ρMin / 2) * R.ρMin) + eta64

@[expose] public def δ_z : Rat :=
  (1 + u64) * (R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64) + u64 * R.M_z

/-- Upper bound on exact SGL group radius `T0 = p * (M_z / ρMin + M_β) + 1`. -/
@[expose] public def T0_sgl : Rat :=
  (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) + 1

/-- Relative evaluation error of `bwen_vsolv_sgl_bisect_t` for `t ≥ 2^-400`. -/
@[expose] public def γ_sgl_rel : Rat :=
  (4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin +
  16 * (P.p : Rat) * u64

/-- Per-coordinate accuracy of `bwen_vsolv_update_group_sgl` (both closed-form & 52-step bisect). -/
@[expose] public def ε_sgl : Rat :=
  R.ε_elit +
  (R.M_z / R.wMin) *
    ((6 * u64 * R.T0_sgl + 4 * eta64) + (R.T0_sgl / pow2Nat 100) +
     (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
  R.T0_sgl * R.γ_sgl_rel +
  (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin +
  pow2Z (-330)

/-- Unified per-coordinate accuracy across all 3 Tier-2 block kinds. -/
@[expose] public def ε_blk : Rat := R.ε_sgl

/-- Exact rational virtual-target bisection slack across all `effNg ≤ p` blocks (`k = 100`). -/
@[expose] public def E_virt : Rat :=
  (P.p : Rat) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100))

@[expose] public def Δ2_bd : Rat := (P.p : Rat) * ratSq R.ε_blk

@[expose] public def E_step_blk : Rat :=
  ((R.L_max + R.M_ρ + (P.p : Rat) * R.M_w) / 2) * ratSq R.ε_blk + R.G_1 * R.ε_blk

@[expose] public def E_path : Rat :=
  (P.p : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) + (4 / R.ρMin) * R.E_virt

@[expose] public def E_w : Rat :=
  ((P.p : Rat) * ((P.n : Rat) * (P.p : Rat) * ratSq R.M_X + R.M_ρ + (P.p : Rat) * R.M_w) / 2) *
    ratSq R.ε_blk +
  (P.p : Rat) * R.G_1 * R.ε_blk

@[expose] public def C_glob : Rat :=
  4 * (P.p : Rat) * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w)

@[expose] public def C_loc : Rat := 4 * ratSq R.L_max

@[expose] public def C_blk : Rat := R.C_glob + R.C_loc

@[expose] public def q_blk : Rat := tier2CycleFactorQ R.C_blk R.ρMin

@[expose] public def E_cyc : Rat :=
  (R.E_w + R.E_virt + (R.C_blk / (2 * R.ρMin)) * (R.E_path + 2 * R.Δ2_bd)) /
    (1 + tier2CycleRatioC R.C_blk R.ρMin)

/-- Computable a priori Tier-2 block-CD iteration bound `K(tol) : Nat` (`<= std3`). -/
@[expose] public def codeIterBound (H0 tol : Rat) : Nat :=
  let c := tier2CycleRatioC R.C_blk R.ρMin
  let margin := tol - R.E_cyc / (1 - R.q_blk)
  if margin ≤ 0 || H0 ≤ margin then 0
  else max 1 (ratCeilNat (c * (H0 / margin)))

public theorem M_r_nonneg : 0 ≤ R.M_r := r_an R.hMy (r_mn (r_mn r_nn R.hMX) R.hMβ)
public theorem c_max_nonneg : 0 ≤ R.c_max :=
  r_an (r_an (r_mn r_nn (ratSq_nonneg R.M_X)) R.hMρ) R.hMw
public theorem M_g_nonneg : 0 ≤ R.M_g :=
  r_an (r_mn (r_mn r_nn (ratSq_nonneg R.M_X)) R.hMβ) (r_mn (r_mn r_nn R.hMX) R.M_r_nonneg)
public theorem M_z_nonneg : 0 ≤ R.M_z :=
  r_an (r_mn (Rat.le_of_lt R.hLmaxPos) R.hMβ) (r_mn (r_mn r_nn R.hMX) R.M_r_nonneg)
public theorem G_1_nonneg : 0 ≤ R.G_1 :=
  r_an (r_an (r_an (r_mn (r_mn r_nn R.hMX) R.M_r_nonneg) R.hMlam) (r_mn R.hMρ R.hMβ))
    (r_mn R.hMw (r_an (r_mn r_nn R.hMβ) (by decide)))
public theorem C_blk_nonneg : 0 ≤ R.C_blk :=
  r_an (r_mn (r_mn (by decide) r_nn)
      (r_an (ratSq_nonneg R.L_corr) (r_mn r_nn (ratSq_nonneg R.M_w))))
    (r_mn (by decide) (ratSq_nonneg R.L_max))
public theorem q_blk_bounds : 0 ≤ R.q_blk ∧ R.q_blk < 1 := by
  unfold q_blk tier2CycleFactorQ tier2CycleRatioC
  have hcNN : 0 ≤ (2 * R.C_blk) / ratSq R.ρMin :=
    rat_div_nonneg (r_mn (by decide) R.C_blk_nonneg) (rat_mul_pos R.hρMinPos R.hρMinPos)
  exact ⟨rat_div_nonneg hcNN (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)),
    r_div_add_one_lt_one hcNN⟩
public theorem δ_r0_nonneg : 0 ≤ R.δ_r0 :=
  r_an (r_mn (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
public theorem δ_rMax_nonneg : 0 ≤ R.δ_rMax :=
  r_an (r_mn (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
public theorem M_rHat_nonneg : 0 ≤ R.M_rHat := r_an R.M_r_nonneg R.δ_rMax_nonneg
public theorem δ_col_nonneg : 0 ≤ R.δ_col :=
  r_an (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)) (ratSq_nonneg R.M_X))
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
public theorem δ_dot_nonneg : 0 ≤ R.δ_dot :=
  r_an (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)) R.hMX)
      R.M_rHat_nonneg)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
public theorem δ_drift_nonneg : 0 ≤ R.δ_drift := r_mn (r_mn r_nn R.hMX) R.δ_rMax_nonneg
public theorem δ_diag_nonneg : 0 ≤ R.δ_diag :=
  r_an (r_an (r_mn (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos)) R.δ_col_nonneg) R.hMβ)
      (r_mn (r_mn (r_mn (Rat.le_of_lt u64_pos) r_nn) (ratSq_nonneg R.M_X)) R.hMβ))
    (Rat.le_of_lt eta64_pos)
public theorem δ_c_nonneg : 0 ≤ R.δ_c :=
  r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos))
      (r_an (r_an R.δ_dot_nonneg R.δ_drift_nonneg) R.δ_diag_nonneg))
    (r_mn (Rat.le_of_lt u64_pos) R.M_g_nonneg)
public theorem δ_a_elit_nonneg : 0 ≤ R.δ_a_elit :=
  r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos))
      (r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos)) R.δ_col_nonneg)
        (r_mn (Rat.le_of_lt u64_pos) R.c_max_nonneg)))
    (r_mn (Rat.le_of_lt u64_pos) (r_an R.c_max_nonneg R.δ_col_nonneg))
public theorem δ_sg_nonneg : 0 ≤ R.δ_sg :=
  r_an (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)) R.hMβ)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))
public theorem δ_lam_elit_nonneg : 0 ≤ R.δ_lam_elit :=
  r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos))
      (r_an (r_an (r_mn R.hMw R.δ_sg_nonneg)
          (r_mn (r_mn (Rat.le_of_lt u64_pos) R.hMw) (r_an (r_mn r_nn R.hMβ) R.δ_sg_nonneg)))
        (Rat.le_of_lt eta64_pos)))
    (r_mn (Rat.le_of_lt u64_pos) (r_an R.hMlam (r_mn (r_mn R.hMw r_nn) R.hMβ)))
public theorem ε_elit_nonneg : 0 ≤ R.ε_elit := by
  unfold ε_elit
  have hρ2 : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
  exact r_an (r_an
    (rat_div_nonneg (r_an (r_an (r_an (r_mn (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos))
      (Rat.le_of_lt u64_pos)) (r_an R.M_g_nonneg R.δ_c_nonneg)) R.δ_c_nonneg) R.δ_lam_elit_nonneg)
      (r_mn (Rat.le_of_lt u64_pos) (r_an R.hMlam R.hMw))) hρ2)
    (rat_div_nonneg (r_mn R.M_g_nonneg R.δ_a_elit_nonneg) (rat_mul_pos hρ2 R.hρMinPos)))
    (Rat.le_of_lt eta64_pos)
public theorem δ_z_nonneg : 0 ≤ R.δ_z :=
  r_an (r_mn (r_an (by decide) (Rat.le_of_lt u64_pos))
      (r_an (r_an (r_an R.δ_dot_nonneg R.δ_drift_nonneg)
          (r_mn (r_mn (Rat.le_of_lt u64_pos) (Rat.le_of_lt R.hLmaxPos)) R.hMβ))
        (Rat.le_of_lt eta64_pos)))
    (r_mn (Rat.le_of_lt u64_pos) R.M_z_nonneg)
public theorem T0_sgl_pos : 0 < R.T0_sgl :=
  r_lt_le (by decide : (0 : Rat) < 1)
    (r_le_add_l (r_mn r_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)))
public theorem γ_sgl_rel_nonneg : 0 ≤ R.γ_sgl_rel :=
  r_an (rat_div_nonneg (r_mn (r_mn (by decide) r_nn)
      (r_an (r_an R.δ_z_nonneg (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos))
          (r_an R.M_z_nonneg R.δ_z_nonneg)))
        (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (by decide) (Rat.le_of_lt eta64_pos)))))
      R.hwMinPos)
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos))
public theorem ε_sgl_nonneg : 0 ≤ R.ε_sgl :=
  r_an (r_an (r_an (r_an R.ε_elit_nonneg
    (r_mn (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
      (r_an (r_an (r_an (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt R.T0_sgl_pos))
          (r_mn (by decide) (Rat.le_of_lt eta64_pos)))
        (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
        (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos))
          R.γ_sgl_rel_nonneg))))
    (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg))
    (rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos))
      (r_an R.M_z_nonneg R.δ_z_nonneg))) R.hρMinPos))
    (Rat.le_of_lt (pow2Z_pos (-330)))
public theorem ε_blk_nonneg : 0 ≤ R.ε_blk := R.ε_sgl_nonneg
public theorem E_virt_nonneg : 0 ≤ R.E_virt :=
  r_mn r_nn (r_mn (r_mn (by decide) R.hMw)
    (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
public theorem Δ2_bd_nonneg : 0 ≤ R.Δ2_bd := r_mn r_nn (ratSq_nonneg R.ε_blk)
public theorem E_step_blk_nonneg : 0 ≤ R.E_step_blk :=
  r_an (r_mn (rat_div_nonneg (r_an (r_an (Rat.le_of_lt R.hLmaxPos) R.hMρ) (r_mn r_nn R.hMw))
      (by decide))
      (ratSq_nonneg R.ε_blk))
    (r_mn R.G_1_nonneg R.ε_blk_nonneg)
public theorem E_path_nonneg : 0 ≤ R.E_path :=
  r_an (r_mn r_nn (r_an (r_mn (rat_div_nonneg (by decide) R.hρMinPos) R.E_step_blk_nonneg)
      (r_mn (by decide) (ratSq_nonneg R.ε_blk))))
    (r_mn (rat_div_nonneg (by decide) R.hρMinPos) R.E_virt_nonneg)
public theorem E_w_nonneg : 0 ≤ R.E_w :=
  r_an (r_mn (rat_div_nonneg (r_mn r_nn (r_an (r_an (r_mn (r_mn r_nn r_nn) (ratSq_nonneg R.M_X))
      R.hMρ) (r_mn r_nn R.hMw))) (by decide)) (ratSq_nonneg R.ε_blk))
    (r_mn (r_mn r_nn R.G_1_nonneg) R.ε_blk_nonneg)
public theorem E_cyc_nonneg : 0 ≤ R.E_cyc := by
  unfold E_cyc tier2CycleRatioC
  have hcNN : 0 ≤ (2 * R.C_blk) / ratSq R.ρMin :=
    rat_div_nonneg (r_mn (by decide) R.C_blk_nonneg) (rat_mul_pos R.hρMinPos R.hρMinPos)
  exact rat_div_nonneg (r_an (r_an R.E_w_nonneg R.E_virt_nonneg)
    (r_mn (rat_div_nonneg R.C_blk_nonneg (rat_mul_pos (by decide) R.hρMinPos))
      (r_an R.E_path_nonneg (r_mn (by decide) R.Δ2_bd_nonneg))))
    (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))

/-- Direct hitting-time consequence of `R.codeIterBound H0 tol` for `contractive_floor_step`. -/
public theorem codeIterBound_hit {H0 tol : Rat} {K : Nat}
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - R.q_blk) < tol)
    (hK : R.codeIterBound H0 tol ≤ K) :
    ratPow R.q_blk K * H0 + R.E_cyc / (1 - R.q_blk) ≤ tol := by
  let c := tier2CycleRatioC R.C_blk R.ρMin
  have hcNN : 0 ≤ c :=
    rat_div_nonneg (r_mn (by decide) R.C_blk_nonneg) (rat_mul_pos R.hρMinPos R.hρMinPos)
  have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  have ⟨hq0, hq1⟩ := R.q_blk_bounds
  have hMarginPos : 0 < tol - R.E_cyc / (1 - R.q_blk) := r_sub_pos hFloor
  by_cases hSmall : H0 ≤ tol - R.E_cyc / (1 - R.q_blk)
  · have hqLe1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
    have h2 := r_mr hqLe1 hH0nn; rw [Rat.one_mul] at h2
    have h3 := r_ar (c := R.E_cyc / (1 - R.q_blk)) (r_tr h2 hSmall)
    rwa [r_sub_add_cancel] at h3
  · have hK' : (if (tol - R.E_cyc / (1 - R.q_blk) ≤ 0 || H0 ≤ tol - R.E_cyc / (1 - R.q_blk))
        then 0 else max 1 (ratCeilNat (c * (H0 / (tol - R.E_cyc / (1 - R.q_blk)))))) ≤ K := hK
    have hnot1 : ¬(tol - R.E_cyc / (1 - R.q_blk) ≤ 0) := r_not_le hMarginPos
    simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
    by_cases hc0 : c = 0
    · have hqZ : R.q_blk = 0 := by change c / (1 + c) = 0; rw [hc0, Rat.div_def, Rat.zero_mul]
      cases K with
      | zero => exact absurd (Nat.le_trans (Nat.le_max_left 1 _) hK') (Nat.not_succ_le_zero 0)
      | succ k =>
        rw [ratPow_succ, show R.q_blk * ratPow R.q_blk k * H0 = 0 by
          rw [hqZ, Rat.zero_mul, Rat.zero_mul], Rat.zero_add]
        exact Rat.le_of_lt hFloor
    · have hcPos : 0 < c := r_lt_of_not_le fun hle => hc0 (Rat.le_antisymm hle hcNN)
      have hqPos : 0 < R.q_blk := rat_div_pos hcPos h1cPos
      have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
      have h1q_q : (1 - R.q_blk) / R.q_blk = 1 / c := by
        change (1 - c / (1 + c)) / (c / (1 + c)) = 1 / c
        rw [r_one_sub_div_add (r_ne_gt h1cPos)]
        have hm : (1 / c) * (c / (1 + c)) = 1 / (1 + c) := by
          rw [Rat.div_def 1 c, Rat.div_def c, Rat.div_def 1 (1 + c), Rat.one_mul, Rat.one_mul,
            ← Rat.mul_assoc, Rat.inv_mul_cancel c (r_ne_gt hcPos), Rat.one_mul]
        exact (congrArg (· / (c / (1 + c))) hm.symm).trans (Rat.mul_div_cancel (r_ne_gt hqPos))
      rw [h1q_q] at hBern
      have hK_ge : c * (H0 / (tol - R.E_cyc / (1 - R.q_blk))) ≤ (K : Rat) :=
        r_tr (rat_le_ratCeilNat _)
          (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
      have hdenGe : H0 / (tol - R.E_cyc / (1 - R.q_blk)) ≤ 1 + (K : Rat) * (1 / c) := by
        have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
        rw [Rat.mul_comm c, Rat.mul_div_cancel (r_ne_gt hcPos),
          show (K : Rat) / c = (K : Rat) * (1 / c) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at h1
        exact r_tr h1 (r_le_add_l (by decide : (0 : Rat) ≤ 1))
      have hH0Pos : 0 < H0 := r_lt_le hMarginPos (Rat.le_of_lt (r_lt_of_not_le hSmall))
      have hinv := rat_one_div_le_one_div (rat_div_pos hH0Pos hMarginPos) hdenGe
      let M := tol - R.E_cyc / (1 - R.q_blk)
      have hinvEq : 1 / (H0 / M) = M / H0 := by
        have hm : (M / H0) * (H0 / M) = 1 := by
          rw [Rat.div_def M H0, Rat.div_def H0 M,
            show M * H0⁻¹ * (H0 * M⁻¹) = (M * M⁻¹) * (H0⁻¹ * H0) by ac_rfl,
            Rat.mul_inv_cancel M (r_ne_gt hMarginPos), Rat.inv_mul_cancel H0 (r_ne_gt hH0Pos),
            Rat.one_mul]
        exact (congrArg (· / (H0 / M)) hm.symm).trans
          (Rat.mul_div_cancel (r_ne_gt (rat_div_pos hH0Pos hMarginPos)))
      change 1 / (1 + (K : Rat) * (1 / c)) ≤ 1 / (H0 / M) at hinv
      rw [hinvEq] at hinv
      have hmul := r_mr (r_tr hBern hinv) hH0nn
      rw [r_div_mul_cancel (r_ne_gt hH0Pos)] at hmul
      have hfin := r_ar (c := R.E_cyc / (1 - R.q_blk)) hmul
      rwa [r_sub_add_cancel] at hfin

end Tier2BlockRegime

/-! ## 7. Master Perturbed Disjoint-Block CD Geometric Contraction (`<= std3`) -/

namespace UnifiedProb

/-- **MAIN THEOREM — Perturbed Disjoint-Block CD Geometric Contraction (`<= std3`):**
For ANY `UnifiedProb` `P` with `0 < ρMin`, `∀ j, ρMin ≤ P.rho j`, disjoint block trajectory
`βSeq : Fin (P.effNg + 1) → RVec P.p`, `sSeq : Fin (P.effNg + 1) → (Fin P.effNg → Rat)` with
`βSeq 0 = β0`, `βSeq effNg = βFinal`, virtual target `(w, sw)`, and per-block:
- Suboptimality lower bound (`hBlockOpt`)
- Path descent bound (`hBlockDesc`)
- Objective transfer `P.unifiedObj βFinal sFinal - P.unifiedObj w sw ≤ E_w`,
establishes the **non-accumulating geometric contraction with constant floor**:
`P.unifiedObj βFinal sFinal - P.unifiedObj β* s* ≤
  q * (P.unifiedObj β0 s0 - P.unifiedObj β* s*) + E_cyc`! -/
public theorem perturbed_tier2_block_cycle_contraction (P : UnifiedProb)
    {ρMin C_glob C_loc E_w E_virt E_path : Rat}
    (hρ : 0 < ρMin) (hCglob : 0 ≤ C_glob) (hCloc : 0 ≤ C_loc)
    (βSeq : Fin (P.effNg + 1) → RVec P.p)
    (sSeq : Fin (P.effNg + 1) → (Fin P.effNg → Rat))
    (w : RVec P.p) (sw : Fin P.effNg → Rat)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (_hstar : P.BoxFeas βstar) (_hsStar : P.NormBounds βstar sStar)
    (hLoc : ∀ (g : Fin P.effNg) (j : Fin P.p),
      ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → βSeq g.succ j = βSeq g.castSucc j)
    (hEw : P.unifiedObj (βSeq ⟨P.effNg, Nat.lt_succ_self _⟩)
        (sSeq ⟨P.effNg, Nat.lt_succ_self _⟩) - P.unifiedObj w sw ≤ E_w)
    (hBlockOpt :
      let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
      let D_cyc := normSq (vecSub βFinal (βSeq ⟨0, Nat.zero_lt_succ _⟩))
      let Δ2 := normSq (vecSub βFinal w)
      finSum (fun g : Fin P.effNg =>
        P.blockPen g βstar (sStar g) - P.blockPen g w (sw g) -
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr w j * (βstar j - w j))) ≥
        -(1 / (2 * ρMin)) *
          (C_glob * (D_cyc + 2 * Δ2) +
           C_loc * (finSum (fun g : Fin P.effNg =>
              P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) +
            2 * finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)))) -
          E_virt)
    (hBlockDesc :
      finSum (fun g : Fin P.effNg =>
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) ≤
      (4 / ρMin) *
        (P.unifiedObj (βSeq ⟨0, Nat.zero_lt_succ _⟩) (sSeq ⟨0, Nat.zero_lt_succ _⟩) -
         P.unifiedObj (βSeq ⟨P.effNg, Nat.lt_succ_self _⟩)
           (sSeq ⟨P.effNg, Nat.lt_succ_self _⟩)) + E_path) :
    let β0 := βSeq ⟨0, Nat.zero_lt_succ _⟩
    let s0 := sSeq ⟨0, Nat.zero_lt_succ _⟩
    let βFinal := βSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    let sFinal := sSeq ⟨P.effNg, Nat.lt_succ_self _⟩
    let Δ2 := normSq (vecSub βFinal w)
    let C_blk := C_glob + C_loc
    let c := tier2CycleRatioC C_blk ρMin
    let q := tier2CycleFactorQ C_blk ρMin
    let E_cyc := (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2)) / (1 + c)
    P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar ≤
      q * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + E_cyc := by
  intro β0 s0 βFinal sFinal Δ2 C_blk c q E_cyc
  -- Exact disjoint-block Pythagorean identity:
  -- `∑_g blockNormSq g (βSeq g.succ - βSeq g.castSucc) = normSq (βFinal - β0)`
  have hAgreeBefore : ∀ (g : Fin P.effNg) (j : Fin P.p), P.g0 g ≤ j.val → j.val < P.g1 g →
      βSeq g.castSucc j = β0 j ∧ βSeq g.succ j = βFinal j := fun g j hj0 hj1 =>
    ⟨blockSeq_pre_eq P βSeq hLoc j (Nat.le_of_lt g.isLt) hj0,
     (blockSeq_post_eq P βSeq hLoc j g.isLt hj1).symm⟩
  have hPyth : finSum (fun g : Fin P.effNg =>
        P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) =
      normSq (vecSub βFinal β0) := by
    have hcongr : finSum (fun g : Fin P.effNg =>
          P.blockNormSq g (vecSub (βSeq g.succ) (βSeq g.castSucc))) =
        finSum (fun g : Fin P.effNg =>
          rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ) (fun j => ratSq (βFinal j - β0 j))) :=
      finSum_congr fun g => rangeSum_congr fun j hj0 hj1 => by
        have ⟨h1, h2⟩ := hAgreeBefore g j hj0 hj1
        unfold vecSub; rw [h1, h2]
    rw [hcongr, finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
  have hΔ2Part : finSum (fun g : Fin P.effNg => P.blockNormSq g (vecSub βFinal w)) = Δ2 := by
    change finSum (fun g : Fin P.effNg =>
      rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ) (fun j => ratSq (vecSub βFinal w j))) = Δ2
    rw [finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
  have hexp := P.unifiedObj_sub_expansion βstar w sStar sw
  have hmat_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec βstar) (P.matVec w)) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  dsimp only [β0, βFinal, Δ2] at hBlockOpt hBlockDesc hPyth hΔ2Part ⊢
  rw [hPyth, hΔ2Part] at hBlockOpt
  rw [hPyth] at hBlockDesc
  have hCblkNN : 0 ≤ C_blk := r_an hCglob hCloc
  have h2ρ : 0 < 2 * ρMin := rat_mul_pos (by decide) hρ
  have hvg : P.unifiedObj w sw - P.unifiedObj βstar sStar ≤
      (C_blk / (2 * ρMin)) * (normSq (vecSub βFinal β0) + 2 * Δ2) + E_virt := by
    have hcomb : ∀ x : Rat, -(1 / (2 * ρMin)) * (C_glob * x + C_loc * x) =
        -((C_blk / (2 * ρMin)) * x) := fun x => by
      dsimp only [C_blk]
      rw [← Rat.add_mul, Rat.div_def 1, Rat.one_mul, Rat.div_def (C_glob + C_loc), Rat.neg_mul]
      congr 1; ac_rfl
    rw [hcomb] at hBlockOpt
    have hge := r_tr hBlockOpt (r_le_add_l hmat_nn)
    rw [← hexp] at hge
    have hneg := Rat.neg_le_neg hge
    rw [r_neg_sub, Rat.sub_eq_add_neg (-_), Rat.neg_add, Rat.neg_neg, Rat.neg_neg] at hneg
    exact hneg
  have hcoefNN : 0 ≤ C_blk / (2 * ρMin) := rat_div_nonneg hCblkNN h2ρ
  have hpathMul := r_ml (by
    have h1 := r_ar (c := 2 * Δ2) hBlockDesc; rwa [Rat.add_assoc] at h1) hcoefNN
  have hce : (C_blk / (2 * ρMin)) * (4 / ρMin) = c := by
    dsimp only [c, tier2CycleRatioC]; unfold ratSq
    refine r_div_eq_of_mul (r_ne_gt (rat_mul_pos hρ hρ)) ?_
    rw [← r_four_eq, show (C_blk / (2 * ρMin)) * (2 * 2 / ρMin) * (ρMin * ρMin) =
        (C_blk / (2 * ρMin) * (2 * ρMin)) * (2 / ρMin * ρMin) by
          rw [Rat.div_def (2 * 2), Rat.div_def 2]; ac_rfl,
      r_div_mul_cancel (r_ne_gt h2ρ), r_div_mul_cancel (r_ne_gt hρ), Rat.mul_comm]
  have hdist : (C_blk / (2 * ρMin)) *
      ((4 / ρMin) * (P.unifiedObj β0 s0 - P.unifiedObj βFinal sFinal) + (E_path + 2 * Δ2)) =
      c * ((P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) -
           (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar)) +
      (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2) := by
    rw [Rat.mul_add, ← Rat.mul_assoc, hce, r_sub_sub_cancel_r]
  rw [hdist] at hpathMul
  have hraw : P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar ≤
      c * ((P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) -
           (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar)) +
      (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2)) := by
    have hsum := r_add_le hEw (r_tr hvg (r_ar hpathMul))
    rw [r_sub_add_sub] at hsum
    rwa [show ∀ a b c' d : Rat, a + (b + c' + d) = b + (a + d + c') by
      intro _ _ _ _; ac_rfl] at hsum
  have hcNN : 0 ≤ c := rat_div_nonneg (r_mn (by decide) hCblkNN) (rat_mul_pos hρ hρ)
  have h1c : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  have hrearr : (1 + c) * (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar) ≤
      c * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) +
      (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2)) := by
    rw [r_mul_sub] at hraw
    have h1 := r_ar (c := c * (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar)) hraw
    rwa [show ∀ x : Rat, x + c * x = (1 + c) * x by intro _; rw [Rat.add_mul, Rat.one_mul],
      show ∀ a b e : Rat, a - b + e + b = a + e by
        intro a b e; rw [show a - b + e + b = (a - b + b) + e by ac_rfl, r_sub_add_cancel]] at h1
  have hdiv := rat_div_le_div_of_nonneg_right hrearr h1c
  have hl : (1 + c) * (P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar) / (1 + c) =
      P.unifiedObj βFinal sFinal - P.unifiedObj βstar sStar := by
    rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt h1c)]
  have hr : (c * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) +
      (E_w + E_virt + (C_blk / (2 * ρMin)) * (E_path + 2 * Δ2))) / (1 + c) =
      q * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + E_cyc := by
    rw [r_div_add]
    change c * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) / (1 + c) + E_cyc =
      (c / (1 + c)) * (P.unifiedObj β0 s0 - P.unifiedObj βstar sStar) + E_cyc
    rw [Rat.div_def (c * _), Rat.div_def c]; ac_rfl
  rw [hl, hr] at hdiv; exact hdiv

end UnifiedProb

end

end LeanQbe.T.Examples.NumOpt.Spec
