/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.Tier2BlockConvergence
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.Convex.Tier2DualGapTermination`: Pure Tier-0 Tier-2 Dual-Gap Termination (`<= std3`)

Closes the Tier-1 / Tier-2 asymmetry for `ELITIST_L12` and `GROUP_SGL` (and heterogeneous block
mixes with `ρMin > 0` under arbitrary finite, half-infinite, or unconstrained box bounds):
1. **Exact Arbitrary-Box Coordinate Conjugate (`UnifiedProb.optConjCoord`)** for `ρ_j > 0` with
   the exact 3-line strong-concavity gap identity:
   `P.penCoord j z* + P.optConjCoord j w - w * z* ≤ (w - w*)² / (2 * P.rho j)`.
2. **Exact Tier-2 Infimal-Convolution Strong Duality (`tier2_strong_duality`)**:
   Constructs the exact KKT block split `u*` and conjugate `h1*` for `BWEN`, `ELITIST`, and
   `GROUP_SGL` blocks such that every coordinate `β* j` maximizes `(v* j - u* j) z - penCoord j z`
   and strong duality holds with ZERO gap at `(β*, θ* = res β*)`.
3. **Exact First-Order Cancellation (`tier2_dual_gap_le_of_primal_err`)**:
   Proves that under `Tier2BlockRegime P` and strict block complementarity `Tier2StrictComp`,
   every first-order `O(√ε)` term cancels identically across Fit, `BWEN`, `ELITIST`, and
   `GROUP_SGL` blocks, giving a pure **linear-in-`ε`** infimal-convolution dual gap bound
   `P.unifiedObj β s - D_infconv(θ, u, h1) ≤ C_t2 * ε + E_t2_fp`!
4. **Computable `tier2DualGapFloor` & `tier2DualGapIterBound`**:
   Guarantees that once `max_iters ≥ tier2DualGapIterBound`, `bwen_verified_solve_arena`
   certifies `gap_hi ≤ tol` and halts with `obs.rc = 1#64`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

@[expose] public section

/-! ## 1. Arbitrary-Box Coordinate Conjugate (`ρ_j > 0`) & Strong-Concavity Identity -/

/-- Exact 1D Fenchel conjugate `sup_{z ∈ [lo j, hi j]} (v * z - penCoord j z)` when `0 < P.rho j`
(supports finite, half-infinite, and unconstrained `Option Rat` box bounds!). -/
def UnifiedProb.optConjCoord (P : UnifiedProb) (j : Fin P.p) (v : Rat) : Rat :=
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
  v * z - P.penCoord j z

/-- Block infimal-convolution conjugate split `h1` term (`u_max² / (2 gw)` for Elitist, `0`
otherwise). -/
def tier2BlockH1 (P : UnifiedProb) (g : Fin P.effNg) (uMax : Rat) : Rat :=
  match P.gKind g with
  | .elitist => if 0 < P.gWeight g then ratSq uMax / (2 * P.gWeight g) else 0
  | _ => 0

/-- Strict block complementarity (`δ_sc > 0`) at a `UnifiedProb` global minimizer `(β*, s*)`:
- `ELITIST` (`gw > 0`): active coords satisfy `|β* j| ≥ δ_sc`; zero coords sit strictly inside the
  subdifferential `-(ln_j + cap*) + δ_sc ≤ v* j ≤ lp_j + cap* - δ_sc`.
- `GROUP_SGL` (`gw > 0`): active blocks satisfy `s* g = ‖β*_g‖₂ ≥ δ_sc`; zero blocks sit strictly
  inside the dual ball `‖soft(v*_g)‖₂ ≤ gw - δ_sc` (and `0 ∈ [lo, hi]` on the block). -/
def Tier2StrictComp (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (δ_sc : Rat) : Prop :=
  0 < δ_sc ∧
  P.BoxFeas βstar ∧ P.NormBounds βstar sStar ∧
  (∀ (γ : RVec P.p) (sγ : Fin P.effNg → Rat),
    P.BoxFeas γ → P.NormBounds γ sγ → P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ) ∧
  (∀ g : Fin P.effNg,
    let vstar := P.xtVec (P.res βstar)
    (P.gKind g = .elitist → 0 < P.gWeight g →
      let capStar := P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        δ_sc ≤ (βstar j).abs ∨
        (βstar j = 0 ∧ -(P.lamNeg j + capStar) + δ_sc ≤ vstar j ∧
          vstar j ≤ P.lamPos j + capStar - δ_sc)) ∧
    (P.gKind g = .groupSgl → 0 < P.gWeight g →
      rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (βstar j)) = ratSq (sStar g) ∧
      (δ_sc ≤ sStar g ∨
        (sStar g = 0 ∧ δ_sc ≤ P.gWeight g ∧
          rangeSum (P.g0 g) (P.g1 g)
            (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (vstar j))) ≤
            ratSq (P.gWeight g - δ_sc)))))

/-- Inactive-zero identification predicate for a primal iterate `β` relative to `(β*, s*)`. -/
def Tier2InactiveIdentified (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (β : RVec P.p) : Prop :=
  ∀ g : Fin P.effNg,
    (P.gKind g = .elitist → 0 < P.gWeight g →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → βstar j = 0 → β j = 0) ∧
    (P.gKind g = .groupSgl → 0 < P.gWeight g → sStar g = 0 →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β j = 0)

/-- Exact KKT block split `u*` for `(P, β*, s*)` at `v* = Xᵀ res(β*)`. -/
def tier2KktSplit (P : UnifiedProb) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat)
    (g : Fin P.effNg) (j : Fin P.p) : Rat :=
  let vstar := P.xtVec (P.res βstar)
  match P.gKind g with
  | .bwen => 0
  | .elitist =>
    if 0 < P.gWeight g then
      let cap := P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs)
      if 0 < βstar j then cap
      else if βstar j < 0 then -cap
      else ratClamp (-cap) cap (vstar j)
    else 0
  | .groupSgl =>
    if 0 < P.gWeight g then
      if 0 < sStar g then (P.gWeight g / sStar g) * βstar j
      else ratSoftAsym (P.lamPos j) (P.lamNeg j) (vstar j)
    else 0

/-- Linear primal-to-dual gap amplification factor `C_t2_dual` for Tier-2 (`ELITIST` + `GROUP_SGL`)
under `R : Tier2BlockRegime P` and strict complementarity margin `δ_sc > 0`. -/
def tier2DualGapAmp (P : UnifiedProb) (R : Tier2BlockRegime P) (δ_sc : Rat) : Rat :=
  let L_x := (P.n : Rat) * (P.p : Rat) * ratSq R.M_X
  let C_u := (P.p : Rat) * R.M_w + 4 * R.M_w / δ_sc
  let C_w := 2 * (L_x + ratSq C_u / R.ρMin)
  2 + ((P.p : Rat) * R.M_w + 2 * R.M_w / δ_sc) / R.ρMin + C_w / R.ρMin

/-- Computable primal error threshold `ε_dual` so that BOTH:
1. `‖β - β*‖₂ ≤ δ_sc / 2` (active-sign & active-group-norm identification),
2. `‖β - β*‖₂` small enough that strictly inactive Elitist coords & SGL blocks stay strictly inside
   the soft-thresholding deadzone during the final block cycle, AND
3. `tier2DualGapAmp * ε_dual ≤ tol / 4`! -/
def tier2PrimalTargetForDual (P : UnifiedProb) (R : Tier2BlockRegime P)
    (δ_sc tol : Rat) : Rat :=
  let amp := tier2DualGapAmp P R δ_sc
  let e1 := tol / (4 * amp)
  let e2 := (R.ρMin / 8) * ratSq (δ_sc / 2)
  let L_dead := 2 * ((P.n : Rat) * (P.p : Rat) * ratSq R.M_X + (P.p : Rat) * R.M_w + 1)
  let e3 := (R.ρMin / 8) * ratSq (δ_sc / (4 * L_dead))
  min e1 (min e2 e3)

end

/-! ## 2. Pure 1D Conjugate & Exact Cancellation Lemmas (`<= std3`) -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem t2_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem t2_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (t2_tr h h1)
private theorem t2_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (t2_tr h2 h)
private theorem t2_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  t2_lt_le h1 (Rat.le_of_lt h2)
private theorem t2_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem t2_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem t2_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem t2_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
private theorem t2_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem t2_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem t2_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem t2_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem t2_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem t2_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem t2_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  t2_tr (t2_ar h1) (t2_al h2)
private theorem t2_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact t2_add_le h1 (Rat.neg_le_neg h2)
private theorem t2_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := t2_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem t2_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := t2_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem t2_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := t2_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem t2_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := t2_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem t2_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := t2_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem t2_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a :=
  t2_lt_of_not_le fun hle => t2_not_le h (by
    have h1 := t2_sub_le hle (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1)
private theorem t2_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem t2_neg_pos {a : Rat} (h : a < 0) : 0 < -a :=
  t2_lt_of_not_le fun hle => t2_not_le h (by
    have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_zero, Rat.neg_neg] at h1)
private theorem t2_neg_lt_zero {a : Rat} (h : 0 < a) : -a < 0 :=
  t2_lt_of_not_le fun hle => t2_not_le h (by
    have h1 := Rat.neg_le_neg hle; rwa [Rat.neg_zero, Rat.neg_neg] at h1)
private theorem t2_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem t2_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem t2_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem t2_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem t2_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem t2_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem t2_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem t2_four_eq : (2 : Rat) * 2 = 4 := by
  change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]
private theorem t2_div_add (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
private theorem t2_div_sub (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.sub_eq_add_neg, t2_div_add, Rat.div_def (-b), Rat.neg_mul, ← Rat.div_def,
    ← Rat.sub_eq_add_neg]
private theorem rat_div_mul_cancel_t2 {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]
private theorem rat_mul_div_cancel_t2 {a b : Rat} (hb : b ≠ 0) : a * b / b = a :=
  Rat.mul_div_cancel hb
private theorem t2_div_eq_of_mul {a b c : Rat} (hb : b ≠ 0) (h : a * b = c) : a = c / b :=
  (Rat.mul_div_cancel (a := a) hb).symm.trans (congrArg (· / b) h)
private theorem t2_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  rat_div_mul_cancel_t2 (by decide : (2 : Rat) ≠ 0)
private theorem t2_half_mul_two : (1 / 2 : Rat) * 2 = 1 := t2_div_two_mul_two 1
private theorem t2_sq_zero : ratSq (0 : Rat) = 0 := Rat.mul_zero 0
private theorem t2_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem t2_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq; rw [t2_sub_mul, t2_mul_sub, t2_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← t2_two_mul (a * b), ← Rat.mul_assoc]
private theorem t2_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  have h := t2_sq_sub a (-b)
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.mul_neg, t2_sq_neg, Rat.sub_eq_add_neg, Rat.neg_neg] at h
  exact h
private theorem t2_half_sq_diff (c a b : Rat) :
    (c / 2) * ratSq a - (c / 2) * ratSq b = c * b * (a - b) + (c / 2) * ratSq (a - b) := by
  rw [t2_sq_sub, Rat.mul_add, t2_mul_sub (c / 2), t2_mul_sub (c * b),
    show (c / 2) * (2 * a * b) = c * b * a by
      rw [show (c / 2) * (2 * a * b) = (c / 2 * 2) * (b * a) by ac_rfl, t2_div_two_mul_two]; ac_rfl,
    show c * b * b = (c / 2) * ratSq b + (c / 2) * ratSq b by
      unfold ratSq; rw [← t2_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2, t2_div_two_mul_two]; ac_rfl]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show c * b * a + (-((c / 2) * ratSq b) + -((c / 2) * ratSq b)) +
        ((c / 2) * ratSq a + -(c * b * a) + (c / 2) * ratSq b) =
      (c * b * a + -(c * b * a)) + ((c / 2) * ratSq b + -((c / 2) * ratSq b)) +
      ((c / 2) * ratSq a + -((c / 2) * ratSq b)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
private theorem t2_posPart_nn {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; simp [h]
private theorem t2_posPart_np {x : Rat} (h : x ≤ 0) : ratPosPart x = 0 := by
  unfold ratPosPart; by_cases h0 : 0 ≤ x
  · simp [Rat.le_antisymm h h0]
  · simp [h0]
private theorem t2_negPart_nn {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · simp [Rat.le_antisymm h0 h]
  · simp [h0]
private theorem t2_negPart_np {x : Rat} (h : x ≤ 0) : ratNegPart x = -x := by
  unfold ratNegPart; simp [h]
private theorem t2_pos_sub_neg (x : Rat) : ratPosPart x - ratNegPart x = x := by
  by_cases h : 0 ≤ x
  · rw [t2_posPart_nn h, t2_negPart_nn h, t2_sub_zero]
  · have hle : x ≤ 0 := Rat.le_of_lt (t2_lt_of_not_le h)
    rw [t2_posPart_np hle, t2_negPart_np hle, t2_zero_sub, Rat.neg_neg]
private theorem t2_le_posPart (x : Rat) : x ≤ ratPosPart x := by
  by_cases h : 0 ≤ x
  · rw [t2_posPart_nn h]; exact Rat.le_refl
  · rw [t2_posPart_np (Rat.le_of_lt (t2_lt_of_not_le h))]; exact Rat.le_of_lt (t2_lt_of_not_le h)
private theorem t2_negPart_eq_pos_neg (x : Rat) : ratNegPart x = ratPosPart (-x) := by
  by_cases h : x ≤ 0
  · rw [t2_negPart_np h, t2_posPart_nn (t2_neg_nn h)]
  · have hge : 0 ≤ x := Rat.le_of_lt (t2_lt_of_not_le h)
    rw [t2_negPart_nn hge, t2_posPart_np (Rat.le_of_lt (t2_neg_lt_zero (t2_lt_of_not_le h)))]
private theorem t2_posPart_conv {t u z : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ratPosPart ((1 - t) * u + t * z) ≤ (1 - t) * ratPosPart u + t * ratPosPart z := by
  have h1t : 0 ≤ 1 - t := t2_sub_nn ht1
  by_cases hc : 0 ≤ (1 - t) * u + t * z
  · rw [t2_posPart_nn hc]
    exact t2_add_le (t2_ml (t2_le_posPart u) h1t) (t2_ml (t2_le_posPart z) ht0)
  · rw [t2_posPart_np (Rat.le_of_lt (t2_lt_of_not_le hc))]
    exact t2_an (t2_mn h1t (rat_posPart_nonneg u)) (t2_mn ht0 (rat_posPart_nonneg z))
private theorem t2_negPart_conv {t u z : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ratNegPart ((1 - t) * u + t * z) ≤ (1 - t) * ratNegPart u + t * ratNegPart z := by
  rw [t2_negPart_eq_pos_neg, t2_negPart_eq_pos_neg, t2_negPart_eq_pos_neg,
    Rat.neg_add, ← Rat.mul_neg, ← Rat.mul_neg]
  exact t2_posPart_conv ht0 ht1

private theorem rangeSum_sub_t2 {p : Nat} (g0 g1 : Nat) (f h : Fin p → Rat) :
    rangeSum g0 g1 (fun j => f j - h j) = rangeSum g0 g1 f - rangeSum g0 g1 h := by
  unfold rangeSum; rw [← finSum_sub]
  refine finSum_congr fun j => ?_
  by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp [hr, Rat.sub_self]

private theorem rangeSum_mul_left_t2 {p : Nat} (g0 g1 : Nat) (c : Rat) (f : Fin p → Rat) :
    rangeSum g0 g1 (fun j => c * f j) = c * rangeSum g0 g1 f := by
  unfold rangeSum; rw [← finSum_mul_left]
  refine finSum_congr fun j => ?_
  by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp [hr, Rat.mul_zero]

private theorem rangeSum_cs_t2 {p : Nat} (g0 g1 : Nat) (u v : Fin p → Rat) :
    ratSq (rangeSum g0 g1 (fun j => u j * v j)) ≤
      rangeSum g0 g1 (fun j => ratSq (u j)) * rangeSum g0 g1 (fun j => ratSq (v j)) := by
  have h := cauchy_schwarz_sq
    (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then u j else 0)
    (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then v j else 0)
  have hd : dot (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then u j else 0)
      (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then v j else 0) =
      rangeSum g0 g1 (fun j => u j * v j) := by
    unfold dot rangeSum
    exact finSum_congr fun j => by by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp [hr, Rat.mul_zero]
  have hsq_if : ∀ f : Fin p → Rat,
      normSq (fun j : Fin p => if g0 ≤ j.val ∧ j.val < g1 then f j else 0) =
      rangeSum g0 g1 (fun j => ratSq (f j)) := fun f => by
    unfold normSq rangeSum
    exact finSum_congr fun j => by
      by_cases hr : g0 ≤ j.val ∧ j.val < g1 <;> simp [hr, t2_sq_zero]
  rw [hd, hsq_if u, hsq_if v] at h; exact h

private theorem rangeSum_le_single_t2 {p g0 g1 : Nat} {f : Fin p → Rat}
    (hnn : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → 0 ≤ f j)
    {j : Fin p} (hj0 : g0 ≤ j.val) (hj1 : j.val < g1) :
    f j ≤ rangeSum g0 g1 f := by
  unfold rangeSum
  have hle := finSum_le_of_nonneg_single (n := p)
    (f := fun k => if g0 ≤ k.val ∧ k.val < g1 then f k else 0)
    (fun k => by by_cases hr : g0 ≤ k.val ∧ k.val < g1 <;> simp [hr, hnn]) j
  simpa [hj0, hj1] using hle

private theorem rat_min_le_left_t2 (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Rat.le_refl
  · rw [ite_eq_right h]; exact Rat.le_of_lt (t2_lt_of_not_le h)

private theorem rat_min_le_right_t2 (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

private theorem rat_lt_min_t2 {a b c : Rat} (h1 : c < a) (h2 : c < b) : c < min a b := by
  change c < (if a ≤ b then a else b)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h1
  · rw [ite_eq_right h]; exact h2

private theorem partition_unique_block_t2 (m : Nat) (ptr : Fin (m + 1) → Nat)
    (hmono : ∀ g : Fin m, ptr g.castSucc < ptr g.succ)
    (k : Nat) (hk0 : ptr ⟨0, Nat.zero_lt_succ m⟩ ≤ k) (hkm : k < ptr ⟨m, Nat.lt_succ_self m⟩) :
    ∃ g : Fin m, ptr g.castSucc ≤ k ∧ k < ptr g.succ ∧
      ∀ g' : Fin m, ptr g'.castSucc ≤ k ∧ k < ptr g'.succ → g' = g := by
  have hptr_mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → ptr a ≤ ptr b :=
    fun hab => fin_mono_of_adj ptr (fun r => Nat.le_of_lt (hmono r)) hab
  have hex : ∀ r : Nat, (hr : r ≤ m) → k < ptr ⟨r, Nat.lt_succ_of_le hr⟩ →
      ∃ g : Fin m, g.val < r ∧ ptr g.castSucc ≤ k ∧ k < ptr g.succ := by
    intro r; induction r with
    | zero => intro _ hlt; exact absurd hk0 (Nat.not_le.mpr hlt)
    | succ r ih =>
      intro hr hlt
      by_cases hp : k < ptr ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
      · obtain ⟨g, hg, h0, h1⟩ := ih (Nat.le_of_succ_le hr) hp
        exact ⟨g, Nat.lt_succ_of_lt hg, h0, h1⟩
      · exact ⟨⟨r, hr⟩, Nat.lt_succ_self _, Nat.le_of_not_lt hp, hlt⟩
  obtain ⟨g, _, h0, h1⟩ := hex m (Nat.le_refl m) hkm
  refine ⟨g, h0, h1, fun g' ⟨h0', h1'⟩ => ?_⟩
  apply Fin.ext
  by_cases heq : g'.val = g.val
  · exact heq
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · exact absurd h0 (Nat.not_le.mpr
        (Nat.lt_of_lt_of_le h1' (hptr_mono (a := g'.succ) (b := g.castSucc) hlt)))
    · exact absurd h0' (Nat.not_le.mpr
        (Nat.lt_of_lt_of_le h1 (hptr_mono (a := g.succ) (b := g'.castSucc) hgt)))

private theorem rat_le_of_sq_le_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ratSq a ≤ ratSq b) : a ≤ b :=
  rat_le_of_sq_le ha hb h

private theorem rat_mul_le_mul_t2 {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

private theorem rat_abs_div_pos_t2 {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  have hm := rat_abs_mul (a / b) b
  rw [rat_div_mul_cancel_t2 (t2_ne_gt hb), rat_abs_eq b, ite_eq_left (Rat.le_of_lt hb)] at hm
  exact t2_div_eq_of_mul (t2_ne_gt hb) hm.symm

public section

theorem optClamp_boxFeas {lo hi : Option Rat} (hbox : optBoundLe lo hi = true) (x : Rat) :
    loSat lo (optClamp lo hi x) ∧ hiSat hi (optClamp lo hi x) :=
  optClamp_sat hbox x

private theorem ratSoftAsym_opt_quad {lp ln ρ v z zstar : Rat}
    (hlp : 0 ≤ lp) (hln : 0 ≤ ln) (hρ : 0 < ρ)
    (hz : zstar = ratSoftAsym lp ln v / ρ) :
    v * z - (lp * ratPosPart z + ln * ratNegPart z + (ρ / 2) * ratSq z) ≤
      v * zstar - (lp * ratPosPart zstar + ln * ratNegPart zstar + (ρ / 2) * ratSq zstar) -
        (ρ / 2) * ratSq (z - zstar) := by
  have hmul : ρ * zstar = ratSoftAsym lp ln v := by
    rw [hz, Rat.mul_comm, rat_div_mul_cancel_t2 (t2_ne_gt hρ)]
  have hdiff : (v * z - (ρ / 2) * ratSq z) - (v * zstar - (ρ / 2) * ratSq zstar) =
      (v - ρ * zstar) * (z - zstar) - (ρ / 2) * ratSq (z - zstar) := by
    rw [show (v * z - (ρ / 2) * ratSq z) - (v * zstar - (ρ / 2) * ratSq zstar) =
          v * (z - zstar) - ((ρ / 2) * ratSq z - (ρ / 2) * ratSq zstar) by
        rw [t2_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
      t2_half_sq_diff, t2_sub_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  have hsub : (v - ρ * zstar) * (z - zstar) ≤
      (lp * ratPosPart z + ln * ratNegPart z) -
      (lp * ratPosPart zstar + ln * ratNegPart zstar) := by
    rw [hmul]; unfold ratSoftAsym
    by_cases h1 : lp < v
    · simp only [h1, ↓reduceIte]
      have hzpos : 0 ≤ zstar := by
        rw [hz]; unfold ratSoftAsym; simp only [h1, ↓reduceIte]
        exact rat_div_nonneg (Rat.le_of_lt (t2_sub_pos h1)) hρ
      rw [t2_posPart_nn hzpos, t2_negPart_nn hzpos, Rat.mul_zero, Rat.add_zero,
        show v - (v - lp) = lp by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show v + (-v + lp) = (v + -v) + lp by ac_rfl, Rat.add_neg_cancel, Rat.zero_add],
        t2_mul_sub]
      refine t2_sub_le ?_ Rat.le_refl
      have hnn := t2_mn (t2_an hlp hln) (rat_negPart_nonneg z)
      have hid : lp * ratPosPart z + ln * ratNegPart z - lp * z = (lp + ln) * ratNegPart z := by
        conv => lhs; rhs; rw [← t2_pos_sub_neg z]
        rw [t2_mul_sub, Rat.add_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show lp * ratPosPart z + ln * ratNegPart z +
              (-(lp * ratPosPart z) + lp * ratNegPart z) =
            (lp * ratPosPart z + -(lp * ratPosPart z)) +
            (lp * ratNegPart z + ln * ratNegPart z) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
      rw [← hid] at hnn; exact t2_le_of_sub_nn hnn
    · by_cases h2 : v < -ln
      · simp only [h1, h2, ↓reduceIte]
        have hzneg : zstar ≤ 0 := by
          have h0 := Rat.neg_le_neg (rat_div_nonneg (t2_neg_nn (by
            have hle := t2_ar (c := ln) (Rat.le_of_lt h2); rwa [Rat.neg_add_cancel] at hle)) hρ)
          rw [Rat.neg_zero, Rat.div_def, ← Rat.neg_mul, Rat.neg_neg, ← Rat.div_def] at h0
          rw [hz]; unfold ratSoftAsym; simp only [h1, h2, ↓reduceIte]; exact h0
        rw [t2_posPart_np hzneg, t2_negPart_np hzneg, Rat.mul_zero, Rat.zero_add,
          show v - (v + ln) = -ln by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add]
            rw [show v + (-v + -ln) = (v + -v) + -ln by ac_rfl, Rat.add_neg_cancel, Rat.zero_add],
          t2_mul_sub, Rat.mul_neg, Rat.neg_mul, Rat.neg_mul]
        refine t2_sub_le ?_ Rat.le_refl
        have hnn := t2_mn (t2_an hlp hln) (rat_posPart_nonneg z)
        have hid : lp * ratPosPart z + ln * ratNegPart z - -(ln * z) =
            (lp + ln) * ratPosPart z := by
          conv => lhs; rhs; rw [← t2_pos_sub_neg z]
          rw [t2_mul_sub, Rat.add_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show lp * ratPosPart z + ln * ratNegPart z +
                (ln * ratPosPart z + -(ln * ratNegPart z)) =
              (ln * ratNegPart z + -(ln * ratNegPart z)) +
              (lp * ratPosPart z + ln * ratPosPart z) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
        rw [← hid] at hnn; exact t2_le_of_sub_nn hnn
      · simp only [h1, h2, ↓reduceIte]
        have hz0 : zstar = 0 := by
          rw [hz]; unfold ratSoftAsym; simp only [h1, h2, ↓reduceIte]
          rw [Rat.div_def, Rat.zero_mul]
        rw [hz0, t2_posPart_nn Rat.le_refl, t2_negPart_nn Rat.le_refl, Rat.mul_zero, Rat.mul_zero,
          Rat.add_zero, t2_sub_zero, t2_sub_zero, t2_sub_zero]
        conv => lhs; rw [← t2_pos_sub_neg z]
        rw [t2_mul_sub, Rat.sub_eq_add_neg, ← Rat.neg_mul]
        have hvlp : v ≤ lp := t2_le_of_not_lt h1
        have hnvln : -v ≤ ln := by
          have h := Rat.neg_le_neg (t2_le_of_not_lt h2); rwa [Rat.neg_neg] at h
        exact t2_add_le (t2_mr hvlp (rat_posPart_nonneg z)) (t2_mr hnvln (rat_negPart_nonneg z))
  have h1 := t2_sub_le hsub (Rat.le_refl (a := (ρ / 2) * ratSq (z - zstar)))
  rw [← hdiff] at h1
  have h2 := t2_le_of_sub_nn (by
    have hnn := t2_sub_nn h1
    rwa [show (lp * ratPosPart z + ln * ratNegPart z) -
          (lp * ratPosPart zstar + ln * ratNegPart zstar) - (ρ / 2) * ratSq (z - zstar) -
          ((v * z - (ρ / 2) * ratSq z) - (v * zstar - (ρ / 2) * ratSq zstar)) =
        (v * zstar - (lp * ratPosPart zstar + ln * ratNegPart zstar + (ρ / 2) * ratSq zstar) -
          (ρ / 2) * ratSq (z - zstar)) -
        (v * z - (lp * ratPosPart z + ln * ratNegPart z + (ρ / 2) * ratSq z)) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hnn)
  exact h2

private theorem optConjCoord_convex_step (P : UnifiedProb) (j : Fin P.p) (v : Rat)
    (hρ : 0 < P.rho j) {z zstar t : Rat} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hzs : zstar = (1 - t) * (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j) + t * z) :
    v * z - P.penCoord j z ≤
      v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
  let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j
  have h1mt : 0 ≤ 1 - t := t2_sub_nn ht1
  have htNN : 0 ≤ t := Rat.le_of_lt ht0
  have hpen_conv : P.penCoord j zstar ≤ (1 - t) * P.penCoord j u + t * P.penCoord j z -
      (P.rho j / 2) * t * (1 - t) * ratSq (z - u) := by
    rw [hzs]; unfold UnifiedProb.penCoord
    have hsq : ratSq ((1 - t) * u + t * z) =
        (1 - t) * ratSq u + t * ratSq z - t * (1 - t) * ratSq (z - u) := by
      have hL : ∀ s : Rat, s + t = 1 →
          ratSq (s * u + t * z) + t * s * ratSq (z - u) = s * ratSq u + t * ratSq z := by
        intro s hst
        have hs : ratSq s + t * s = s := by
          unfold ratSq; rw [← Rat.add_mul, Rat.add_comm s t, Rat.add_comm t s, hst, Rat.one_mul]
        have ht' : ratSq t + t * s = t := by
          unfold ratSq; rw [← Rat.mul_add, Rat.add_comm t s, hst, Rat.mul_one]
        rw [t2_sq_add, t2_sq_sub, Rat.mul_add, t2_mul_sub,
          show ratSq (s * u) = ratSq s * ratSq u by unfold ratSq; ac_rfl,
          show ratSq (t * z) = ratSq t * ratSq z by unfold ratSq; ac_rfl,
          show 2 * (s * u) * (t * z) = t * s * (2 * z * u) by ac_rfl]
        simp only [Rat.sub_eq_add_neg]
        rw [show ratSq s * ratSq u + t * s * (2 * z * u) + ratSq t * ratSq z +
              (t * s * ratSq z + -(t * s * (2 * z * u)) + t * s * ratSq u) =
            (t * s * (2 * z * u) + -(t * s * (2 * z * u))) +
            (ratSq s * ratSq u + t * s * ratSq u) +
            (ratSq t * ratSq z + t * s * ratSq z) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add, ← Rat.add_mul, ← Rat.add_mul, hs, ht']
      rw [← hL (1 - t) (t2_sub_add_cancel 1 t), t2_add_sub_cancel]
    have hcomb := t2_add_le
      (t2_ml (t2_posPart_conv (u := u) (z := z) htNN ht1) (P.hlamPos j))
      (t2_ml (t2_negPart_conv (u := u) (z := z) htNN ht1) (P.hlamNeg j))
    have hq := t2_ar (c := (P.rho j / 2) * ratSq ((1 - t) * u + t * z)) hcomb
    rw [hsq] at hq ⊢
    rwa [show P.lamPos j * ((1 - t) * ratPosPart u + t * ratPosPart z) +
          P.lamNeg j * ((1 - t) * ratNegPart u + t * ratNegPart z) +
          (P.rho j / 2) * ((1 - t) * ratSq u + t * ratSq z - t * (1 - t) * ratSq (z - u)) =
        (1 - t) * (P.lamPos j * ratPosPart u + P.lamNeg j * ratNegPart u +
            (P.rho j / 2) * ratSq u) +
          t * (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z + (P.rho j / 2) * ratSq z) -
          (P.rho j / 2) * t * (1 - t) * ratSq (z - u) by
      rw [t2_mul_sub, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add,
        Rat.mul_add, Rat.mul_add]
      simp only [Rat.sub_eq_add_neg]; ac_rfl] at hq
  have hfu := ratSoftAsym_opt_quad (P.hlamPos j) (P.hlamNeg j) hρ (v := v) (z := zstar) rfl
  have hfz : t * (v * z - P.penCoord j z) ≤
      t * (v * zstar - P.penCoord j zstar) -
        (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u)) := by
    let f := fun x : Rat => v * x - P.penCoord j x
    have hm : (1 - t) * f zstar + (1 - t) * ((P.rho j / 2) * ratSq (zstar - u)) ≤
        (1 - t) * f u := by
      have h1 := t2_ar (c := (1 - t) * ((P.rho j / 2) * ratSq (zstar - u))) (t2_ml hfu h1mt)
      rwa [t2_mul_sub (1 - t) (v * u - _), t2_sub_add_cancel] at h1
    have hconc : (1 - t) * f u + t * f z + (P.rho j / 2) * t * (1 - t) * ratSq (z - u) ≤
        f zstar := by
      have h1 := t2_al (c := v * zstar) (Rat.neg_le_neg hpen_conv)
      have hlin : v * zstar = (1 - t) * (v * u) + t * (v * z) := by rw [hzs, Rat.mul_add]; ac_rfl
      dsimp only [f]
      rw [show v * zstar + -P.penCoord j zstar = v * zstar - P.penCoord j zstar from
          (Rat.sub_eq_add_neg _ _).symm,
        hlin, show (1 - t) * (v * u) + t * (v * z) +
            -((1 - t) * P.penCoord j u + t * P.penCoord j z -
              (P.rho j / 2) * t * (1 - t) * ratSq (z - u)) =
          (1 - t) * (v * u - P.penCoord j u) + t * (v * z - P.penCoord j z) +
            (P.rho j / 2) * t * (1 - t) * ratSq (z - u) by
        rw [t2_mul_sub (1 - t), t2_mul_sub t]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl, ← hlin] at h1
      exact h1
    have hcomb := t2_tr (t2_ar (c := (P.rho j / 2) * t * (1 - t) * ratSq (z - u))
      (t2_ar (c := t * f z) hm)) hconc
    have hsub := t2_sub_le hcomb
      (Rat.le_refl (a := (1 - t) * f zstar +
        (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u))))
    have hL : (1 - t) * f zstar + (1 - t) * ((P.rho j / 2) * ratSq (zstar - u)) + t * f z +
          (P.rho j / 2) * t * (1 - t) * ratSq (z - u) -
        ((1 - t) * f zstar +
          (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u))) =
        t * f z := by
      rw [Rat.mul_add (P.rho j / 2),
        show (1 - t) * ((P.rho j / 2) * ratSq (zstar - u)) =
          (P.rho j / 2) * ((1 - t) * ratSq (zstar - u)) by ac_rfl,
        show (P.rho j / 2) * t * (1 - t) * ratSq (z - u) =
          (P.rho j / 2) * (t * (1 - t) * ratSq (z - u)) by ac_rfl]
      let A := (1 - t) * f zstar
      let B := (P.rho j / 2) * ((1 - t) * ratSq (zstar - u))
      let C := (P.rho j / 2) * (t * (1 - t) * ratSq (z - u))
      change A + B + t * f z + C - (A + (B + C)) = t * f z
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show A + B + t * f z + C + (-A + (-B + -C)) =
          (A + -A) + (B + -B) + (C + -C) + t * f z by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel,
        Rat.zero_add, Rat.zero_add, Rat.zero_add]
    have hR : f zstar - ((1 - t) * f zstar +
          (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u))) =
        t * f zstar -
          (P.rho j / 2) * ((1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u)) := by
      have h1mt_s : f zstar - (1 - t) * f zstar = t * f zstar := by
        rw [t2_sub_mul, Rat.one_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show f zstar + (-f zstar + t * f zstar) = (f zstar + -f zstar) + t * f zstar by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [← h1mt_s]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rwa [hL, hR] at hsub
  have hquad_ge : t * ratSq (z - zstar) ≤
      (1 - t) * ratSq (zstar - u) + t * (1 - t) * ratSq (z - u) := by
    have hzz : z - zstar = (1 - t) * (z - u) := by
      rw [hzs, t2_sub_mul 1 t u, t2_sub_mul 1 t (z - u), Rat.one_mul, Rat.one_mul, t2_mul_sub t z u]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hzz, show ratSq ((1 - t) * (z - u)) = ratSq (1 - t) * ratSq (z - u) by unfold ratSq; ac_rfl]
    have h1t : ratSq (1 - t) ≤ 1 - t := by
      unfold ratSq
      have h := t2_ml (t2_sub_le (Rat.le_refl (a := (1 : Rat))) htNN |> fun hh => by
        rwa [t2_sub_zero] at hh) h1mt
      rwa [Rat.mul_one] at h
    exact t2_tr (t2_ml (t2_mr h1t (ratSq_nonneg (z - u))) htNN)
      (by rw [Rat.mul_assoc]; exact t2_le_add_l (t2_mn h1mt (ratSq_nonneg _)))
  have hmul := t2_ml hquad_ge (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
  have hlt : t * (v * z - P.penCoord j z) ≤
      t * (v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) := by
    rw [t2_mul_sub t (v * zstar - P.penCoord j zstar),
      show t * ((P.rho j / 2) * ratSq (z - zstar)) = (P.rho j / 2) * (t * ratSq (z - zstar))
        by ac_rfl]
    exact t2_tr hfz (t2_sub_le Rat.le_refl hmul)
  have hdiv := rat_div_le_div_of_nonneg_right hlt ht0
  rwa [Rat.mul_comm t, Rat.mul_comm t, rat_mul_div_cancel_t2 (t2_ne_gt ht0),
    rat_mul_div_cancel_t2 (t2_ne_gt ht0)] at hdiv

/-- Exact strong concavity of `v * z - penCoord j z` around its box-clamped maximizer
`z* = optClamp (P.lo j) (P.hi j) (ratSoftAsym / P.rho j)`. -/
public theorem UnifiedProb.optConjCoord_strong_max (P : UnifiedProb) (j : Fin P.p) (v : Rat)
    (hρ : 0 < P.rho j) {z : Rat} (hlo : loSat (P.lo j) z) (hhi : hiSat (P.hi j) z) :
    let zstar := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    v * z - P.penCoord j z ≤
      v * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
  intro zstar
  let u := ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j
  have hu := ratSoftAsym_opt_quad (P.hlamPos j) (P.hlamNeg j) hρ (v := v) (z := z) rfl
  have hcases : zstar = u ∨ (u < zstar ∧ zstar ≤ z) ∨ (z ≤ zstar ∧ zstar < u) := by
    dsimp only [zstar, u]; unfold optClamp
    cases hloE : P.lo j with
    | none =>
      cases hhiE : P.hi j with
      | none => exact Or.inl rfl
      | some h =>
        rw [hhiE] at hhi; dsimp only [hiSat] at hhi ⊢
        by_cases hh : h < u
        · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨hhi, hh⟩)
        · rw [ite_eq_right hh]; exact Or.inl rfl
    | some l =>
      rw [hloE] at hlo; dsimp only [loSat] at hlo
      cases hhiE : P.hi j with
      | none =>
        dsimp only
        by_cases hl : u < l
        · rw [ite_eq_left hl]; exact Or.inr (Or.inl ⟨hl, hlo⟩)
        · rw [ite_eq_right hl]; exact Or.inl rfl
      | some h =>
        rw [hhiE] at hhi; dsimp only [hiSat] at hhi ⊢
        have hboxLH : l ≤ h := by
          have hb := P.hbox j; rw [hloE, hhiE] at hb; exact of_decide_eq_true hb
        by_cases hl : u < l
        · rw [ite_eq_left hl, ite_eq_right (fun hh => t2_not_le hh hboxLH)]
          exact Or.inr (Or.inl ⟨hl, hlo⟩)
        · rw [ite_eq_right hl]
          by_cases hh : h < u
          · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨hhi, hh⟩)
          · rw [ite_eq_right hh]; exact Or.inl rfl
  rcases hcases with heq | ⟨hult, hle⟩ | ⟨hle, hgt⟩
  · rw [heq]; exact hu
  · by_cases hzeq : z = zstar
    · rw [hzeq, Rat.sub_self, t2_sq_zero, Rat.mul_zero, t2_sub_zero]; exact Rat.le_refl
    · have hdz : 0 < z - u := t2_sub_pos (t2_lt_le hult hle)
      have ht0 : 0 < (zstar - u) / (z - u) := rat_div_pos (t2_sub_pos hult) hdz
      have ht1 : (zstar - u) / (z - u) ≤ 1 :=
        (rat_div_le_iff hdz).mpr (by rw [Rat.one_mul]; exact t2_sub_le hle Rat.le_refl)
      have hzs : zstar = (1 - (zstar - u) / (z - u)) * u + ((zstar - u) / (z - u)) * z := by
        rw [t2_sub_mul, Rat.one_mul,
          show u - (zstar - u) / (z - u) * u + (zstar - u) / (z - u) * z =
              u + (zstar - u) / (z - u) * (z - u) by
            rw [t2_mul_sub]; simp only [Rat.sub_eq_add_neg]; ac_rfl,
          rat_div_mul_cancel_t2 (t2_ne_gt hdz), Rat.add_comm, t2_sub_add_cancel]
      exact optConjCoord_convex_step P j v hρ ht0 ht1 hzs
  · by_cases hzeq : z = zstar
    · rw [hzeq, Rat.sub_self, t2_sq_zero, Rat.mul_zero, t2_sub_zero]; exact Rat.le_refl
    · have hdz : 0 < u - z := t2_sub_pos (t2_le_lt hle hgt)
      have ht0 : 0 < (u - zstar) / (u - z) := rat_div_pos (t2_sub_pos hgt) hdz
      have ht1 : (u - zstar) / (u - z) ≤ 1 :=
        (rat_div_le_iff hdz).mpr (by rw [Rat.one_mul]; exact t2_sub_le Rat.le_refl hle)
      have hzs : zstar = (1 - (u - zstar) / (u - z)) * u + ((u - zstar) / (u - z)) * z := by
        rw [t2_sub_mul, Rat.one_mul,
          show u - (u - zstar) / (u - z) * u + (u - zstar) / (u - z) * z =
              u - (u - zstar) / (u - z) * (u - z) by
            rw [t2_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl,
          rat_div_mul_cancel_t2 (t2_ne_gt hdz)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show u + (-u + zstar) = (u + -u) + zstar by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
      exact optConjCoord_convex_step P j v hρ ht0 ht1 hzs

/-- **3-Line Strong-Concavity Conjugate Perturbation Identity (`<= std3`):**
If `z*` maximizes `w* * z - penCoord j z` over `[lo j, hi j]`, then for EVERY `w : Rat`:
`P.optConjCoord j w - (w* * z* - P.penCoord j z*) - z* * (w - w*) ≤ (w - w*)² / (2 * P.rho j)`! -/
public theorem UnifiedProb.optConjCoord_quad_perturb (P : UnifiedProb) (j : Fin P.p)
    (hρ : 0 < P.rho j) {zstar wstar w : Rat}
    (hmax : ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) :
    P.optConjCoord j w - (wstar * zstar - P.penCoord j zstar) - zstar * (w - wstar) ≤
      ratSq (w - wstar) / (2 * P.rho j) := by
  unfold UnifiedProb.optConjCoord
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hz : loSat (P.lo j) z ∧ hiSat (P.hi j) z := optClamp_boxFeas (P.hbox j) _
  have h1 := hmax z hz.1 hz.2
  have h2ρ : 0 < 2 * P.rho j := rat_mul_pos (by decide) hρ
  have hcsq : (w - wstar) * (z - zstar) - (P.rho j / 2) * ratSq (z - zstar) ≤
      ratSq (w - wstar) / (2 * P.rho j) := by
    have hdiv := rat_div_nonneg (ratSq_nonneg ((w - wstar) - P.rho j * (z - zstar))) h2ρ
    have hid : ratSq ((w - wstar) - P.rho j * (z - zstar)) / (2 * P.rho j) =
        ratSq (w - wstar) / (2 * P.rho j) -
          ((w - wstar) * (z - zstar) - (P.rho j / 2) * ratSq (z - zstar)) := by
      rw [t2_sq_sub, t2_div_add, t2_div_sub,
        show 2 * (w - wstar) * (P.rho j * (z - zstar)) / (2 * P.rho j) =
          (w - wstar) * (z - zstar) by
          rw [show 2 * (w - wstar) * (P.rho j * (z - zstar)) =
            ((w - wstar) * (z - zstar)) * (2 * P.rho j) by ac_rfl,
            rat_mul_div_cancel_t2 (t2_ne_gt h2ρ)],
        show ratSq (P.rho j * (z - zstar)) / (2 * P.rho j) = (P.rho j / 2) * ratSq (z - zstar) by
          refine (t2_div_eq_of_mul (t2_ne_gt h2ρ) ?_).symm
          unfold ratSq
          rw [show P.rho j / 2 * ((z - zstar) * (z - zstar)) * (2 * P.rho j) =
            (P.rho j / 2 * 2) * (P.rho j * (z - zstar) * (z - zstar)) by ac_rfl,
            t2_div_two_mul_two]; ac_rfl]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rw [hid] at hdiv; exact t2_le_of_sub_nn hdiv
  change (w * z - P.penCoord j z) - (wstar * zstar - P.penCoord j zstar) - zstar * (w - wstar) ≤ _
  have hcomb := t2_add_le h1 (Rat.le_refl (a := (w - wstar) * z))
  have hfin := t2_tr
    (t2_sub_le (t2_sub_le hcomb (Rat.le_refl (a := wstar * zstar - P.penCoord j zstar)))
      (Rat.le_refl (a := zstar * (w - wstar))))
    (by
      have hK : ∀ K a b c : Rat, (K - a + b) - K - c = b - c - a := fun K a b c => by
        simp only [Rat.sub_eq_add_neg]
        rw [show K + -a + b + -K + -c = (K + -K) + (b + -c + -a) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [hK, show (w - wstar) * z - zstar * (w - wstar) = (w - wstar) * (z - zstar) by
        rw [t2_mul_sub (w - wstar), Rat.mul_comm zstar (w - wstar)]]
      exact hcsq)
  rwa [show wstar * z - P.penCoord j z + (w - wstar) * z = w * z - P.penCoord j z by
    rw [t2_sub_mul]; simp only [Rat.sub_eq_add_neg]
    rw [show wstar * z + -P.penCoord j z + (w * z + -(wstar * z)) =
        (wstar * z + -(wstar * z)) + (w * z + -P.penCoord j z) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]] at hfin

/-- **Exact Fit First-Order Cancellation Identity (`<= std3`):** -/
public theorem tier2_fit_cancellation (P : UnifiedProb) (βstar : RVec P.p) (θ : RVec P.n) :
    let θstar := P.res βstar
    (1 / 2) * normSq θstar - (dot P.y θ - (1 / 2) * normSq θ) +
      finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) =
      (1 / 2) * normSq (vecSub θ θstar) := by
  intro θstar
  have hadj : finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) =
      dot (P.matVec βstar) θ := by
    unfold UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col dot
    have h1 : finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * βstar j) * θ i) =
        finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * βstar j * θ i)) :=
      finSum_congr fun i => by
        rw [Rat.mul_comm, ← finSum_mul_left]; exact finSum_congr fun j => by ac_rfl
    rw [h1, finSum_swap]
    refine finSum_congr fun j => ?_
    rw [← finSum_mul_left]; exact finSum_congr fun i => by ac_rfl
  rw [hadj]
  unfold dot normSq vecSub
  have hres : ∀ i : Fin P.n, P.matVec βstar i = P.y i - θstar i := fun i => by
    dsimp only [θstar]; unfold UnifiedProb.res vecSub
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show P.y i + (-P.y i + P.matVec βstar i) = (P.y i + -P.y i) + P.matVec βstar i by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  have hc : finSum (fun i : Fin P.n => P.matVec βstar i * θ i) =
      finSum (fun i : Fin P.n => (P.y i - θstar i) * θ i) :=
    finSum_congr fun i => by rw [hres i]
  rw [hc, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left,
    ← finSum_sub, ← finSum_sub, ← finSum_add]
  refine finSum_congr fun i => ?_
  rw [t2_sq_sub, Rat.mul_add, t2_mul_sub, t2_sub_mul,
    show (1 / 2) * (2 * θ i * θstar i) = θstar i * θ i by
      rw [show (1 / 2) * (2 * θ i * θstar i) = ((1 / 2) * 2) * (θstar i * θ i) by ac_rfl,
        t2_half_mul_two, Rat.one_mul]]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show 1 / 2 * ratSq (θstar i) + (-(P.y i * θ i) + 1 / 2 * ratSq (θ i)) +
        (P.y i * θ i + -(θstar i * θ i)) =
      (-(P.y i * θ i) + P.y i * θ i) +
      (1 / 2 * ratSq (θ i) + -(θstar i * θ i) + 1 / 2 * ratSq (θstar i)) by ac_rfl,
    Rat.neg_add_cancel, Rat.zero_add]

/-- **Exact Elitist Block First-Order Cancellation Identity (`<= std3`):** -/
public theorem tier2_elitist_cancellation {gw cap capStar l1Star : Rat}
    (hgw : 0 < gw) (hcapS : capStar = gw * l1Star) :
    (gw / 2) * ratSq l1Star + ratSq cap / (2 * gw) - cap * l1Star =
      ratSq (cap - capStar) / (2 * gw) := by
  have h2gw : 0 < 2 * gw := rat_mul_pos (by decide) hgw
  rw [hcapS]
  refine t2_div_eq_of_mul (t2_ne_gt h2gw) ?_
  rw [t2_sub_mul, Rat.add_mul, rat_div_mul_cancel_t2 (t2_ne_gt h2gw), t2_sq_sub]
  unfold ratSq
  rw [show gw / 2 * (l1Star * l1Star) * (2 * gw) = (gw / 2 * 2) * (gw * l1Star * l1Star) by ac_rfl,
    t2_div_two_mul_two]
  simp only [Rat.sub_eq_add_neg]; ac_rfl

/-- **Exact Group-SGL Active Block First-Order Cancellation Inequality (`<= std3`):**
For `u_g = (gw / s) * β_g` with `‖β_g‖₂ = s > 0`, `‖β*_g‖₂ = s*`:
`gw * s* - (gw / s) * ⟨β*_g, β_g⟩ ≤ (gw / (2 * s)) * ‖β_g - β*_g‖₂²`! -/
public theorem tier2_sgl_active_cancellation {p g0 g1 : Nat} {gw s sStar : Rat}
    {β βstar : RVec p} (hgw : 0 ≤ gw) (hsPos : 0 < s)
    (hβSq : rangeSum g0 g1 (fun j => ratSq (β j)) = ratSq s)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    gw * sStar - (gw / s) * rangeSum g0 g1 (fun j => βstar j * β j) ≤
      (gw / (2 * s)) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
  have h2s : 0 < 2 * s := rat_mul_pos (by decide) hsPos
  have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
      ratSq s + ratSq sStar - 2 * rangeSum g0 g1 (fun j => βstar j * β j) := by
    rw [← hβSq, ← hstarSq, ← rangeSum_mul_left_t2, ← rangeSum_add, ← rangeSum_sub_t2]
    refine rangeSum_congr fun j _ _ => ?_
    rw [t2_sq_sub]; simp only [Rat.sub_eq_add_neg]; ac_rfl
  rw [hexp]
  have hamgm : 2 * s * sStar ≤ ratSq s + ratSq sStar := by
    have hnn := ratSq_nonneg (s - sStar)
    rw [t2_sq_sub] at hnn
    have hid : ratSq s + ratSq sStar - 2 * s * sStar = ratSq s - 2 * s * sStar + ratSq sStar := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [← hid] at hnn; exact t2_le_of_sub_nn hnn
  have hmul := t2_ml
    (t2_sub_le hamgm (Rat.le_refl (a := 2 * rangeSum g0 g1 (fun j => βstar j * β j))))
    (rat_div_nonneg hgw h2s)
  have hc1 : (gw / (2 * s)) * (2 * s * sStar) = gw * sStar := by
    rw [show gw / (2 * s) * (2 * s * sStar) = (gw / (2 * s) * (2 * s)) * sStar by ac_rfl,
      rat_div_mul_cancel_t2 (t2_ne_gt h2s)]
  have hc2 : (gw / (2 * s)) * (2 * rangeSum g0 g1 (fun j => βstar j * β j)) =
      (gw / s) * rangeSum g0 g1 (fun j => βstar j * β j) := by
    have h2 : gw / (2 * s) * 2 = gw / s := t2_div_eq_of_mul (t2_ne_gt hsPos) (by
      rw [show gw / (2 * s) * 2 * s = gw / (2 * s) * (2 * s) by ac_rfl,
        rat_div_mul_cancel_t2 (t2_ne_gt h2s)])
    rw [← Rat.mul_assoc, h2]
  rwa [t2_mul_sub, hc1, hc2] at hmul

/-- **Active Group-SGL Unit-Direction Lipschitz Bound (`<= std3`):**
For `‖β_g‖₂ = s ≥ δ_sc / 2 > 0` and `‖β*_g‖₂ = s* ≥ δ_sc`:
`‖(gw / s) β_g - (gw / s*) β*_g‖₂² ≤ (4 * gw² / (δ_sc / 2)²) * ‖β_g - β*_g‖₂²`! -/
public theorem tier2_sgl_unit_dir_lipschitz {p g0 g1 : Nat} {gw s sStar m : Rat}
    {β βstar : RVec p} (_hgw : 0 ≤ gw) (hm : 0 < m) (hs : m ≤ s) (hsStar : m ≤ sStar)
    (hβSq : rangeSum g0 g1 (fun j => ratSq (β j)) = ratSq s)
    (hstarSq : rangeSum g0 g1 (fun j => ratSq (βstar j)) = ratSq sStar) :
    rangeSum g0 g1 (fun j => ratSq ((gw / s) * β j - (gw / sStar) * βstar j)) ≤
      (4 * ratSq gw / ratSq m) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
  have hsPos : 0 < s := t2_lt_le hm hs
  have hsSPos : 0 < sStar := t2_lt_le hm hsStar
  have hssPos : 0 < s * sStar := rat_mul_pos hsPos hsSPos
  have hdiff : ∀ j : Fin p,
      (gw / s) * β j - (gw / sStar) * βstar j =
        (gw / s) * (β j - βstar j) + (gw * (sStar - s) / (s * sStar)) * βstar j := fun j => by
    have hcoeff : gw / s - gw / sStar = gw * (sStar - s) / (s * sStar) :=
      t2_div_eq_of_mul (t2_ne_gt hssPos) (by
        rw [t2_sub_mul,
          show gw / s * (s * sStar) = (gw / s * s) * sStar by ac_rfl,
          rat_div_mul_cancel_t2 (t2_ne_gt hsPos),
          show gw / sStar * (s * sStar) = (gw / sStar * sStar) * s by ac_rfl,
          rat_div_mul_cancel_t2 (t2_ne_gt hsSPos), t2_mul_sub])
    rw [← hcoeff, t2_mul_sub, t2_sub_mul]
    simp only [Rat.sub_eq_add_neg]
    rw [show gw / s * β j + -(gw / s * βstar j) + (gw / s * βstar j + -(gw / sStar * βstar j)) =
        (-(gw / s * βstar j) + gw / s * βstar j) + (gw / s * β j + -(gw / sStar * βstar j))
      by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
  have hsq2 : rangeSum g0 g1 (fun j => ratSq ((gw / s) * β j - (gw / sStar) * βstar j)) ≤
      2 * ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) +
      2 * ratSq (gw * (sStar - s) / (s * sStar)) * rangeSum g0 g1 (fun j => ratSq (βstar j)) := by
    rw [← rangeSum_mul_left_t2, ← rangeSum_mul_left_t2, ← rangeSum_add]
    refine rangeSum_le fun j _ _ => ?_
    rw [hdiff j]
    have h := rat_sq_add_le_two_mul ((gw / s) * (β j - βstar j))
      ((gw * (sStar - s) / (s * sStar)) * βstar j)
    rwa [show ratSq ((gw / s) * (β j - βstar j)) = ratSq (gw / s) * ratSq (β j - βstar j) by
        unfold ratSq; ac_rfl,
      show ratSq ((gw * (sStar - s) / (s * sStar)) * βstar j) =
        ratSq (gw * (sStar - s) / (s * sStar)) * ratSq (βstar j) by unfold ratSq; ac_rfl,
      ← Rat.mul_assoc, ← Rat.mul_assoc] at h
  rw [hstarSq] at hsq2
  have htri : ratSq (sStar - s) ≤ rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) := by
    have hcs := rangeSum_cs_t2 g0 g1 β βstar
    rw [hβSq, hstarSq] at hcs
    have hdot_le : rangeSum g0 g1 (fun j => β j * βstar j) ≤ s * sStar := by
      have hsq : ratSq (rangeSum g0 g1 (fun j => β j * βstar j)) ≤ ratSq (s * sStar) := by
        rwa [show ratSq s * ratSq sStar = ratSq (s * sStar) by unfold ratSq; ac_rfl] at hcs
      exact Rat.le_trans (rat_le_abs _)
        (rat_le_of_sq_le_nn (rat_abs_nonneg _)
          (t2_mn (Rat.le_of_lt hsPos) (Rat.le_of_lt hsSPos))
          (by rw [rat_abs_sq]; exact hsq))
    have hexp : rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) =
        ratSq s + ratSq sStar - 2 * rangeSum g0 g1 (fun j => β j * βstar j) := by
      rw [← hβSq, ← hstarSq, ← rangeSum_mul_left_t2, ← rangeSum_add, ← rangeSum_sub_t2]
      refine rangeSum_congr fun j _ _ => ?_
      rw [t2_sq_sub]; simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [hexp, t2_sq_sub]
    have h1 := t2_sub_le (Rat.le_refl (a := ratSq s + ratSq sStar))
      (t2_ml hdot_le (by decide : (0 : Rat) ≤ 2))
    rwa [show ratSq s + ratSq sStar - 2 * (s * sStar) =
        ratSq sStar - 2 * sStar * s + ratSq s by simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
  have hterm2 : ratSq (gw * (sStar - s) / (s * sStar)) * ratSq sStar =
      ratSq (gw / s) * ratSq (sStar - s) := by
    have h1 : (gw * (sStar - s) / (s * sStar)) * sStar = (gw / s) * (sStar - s) :=
      t2_div_eq_of_mul (t2_ne_gt hsPos) (by
        rw [show gw * (sStar - s) / (s * sStar) * sStar * s =
            gw * (sStar - s) / (s * sStar) * (s * sStar) by ac_rfl,
          rat_div_mul_cancel_t2 (t2_ne_gt hssPos)]) |>.trans (by
        rw [Rat.div_def (gw * _), Rat.div_def gw]; ac_rfl)
    calc ratSq (gw * (sStar - s) / (s * sStar)) * ratSq sStar
        = ratSq ((gw * (sStar - s) / (s * sStar)) * sStar) := by unfold ratSq; ac_rfl
      _ = ratSq ((gw / s) * (sStar - s)) := by rw [h1]
      _ = ratSq (gw / s) * ratSq (sStar - s) := by unfold ratSq; ac_rfl
  have hle_s : ratSq (gw / s) ≤ ratSq gw / ratSq m := by
    have hmsq : 0 < ratSq m := rat_mul_pos hm hm
    have hssq : ratSq m ≤ ratSq s :=
      rat_mul_le_mul_t2 hs hs (Rat.le_of_lt hm) (Rat.le_of_lt hsPos)
    have h1 : ratSq (gw / s) * ratSq s = ratSq gw := by
      unfold ratSq
      rw [show gw / s * (gw / s) * (s * s) = (gw / s * s) * (gw / s * s) by ac_rfl,
        rat_div_mul_cancel_t2 (t2_ne_gt hsPos)]
    rw [rat_le_div_iff hmsq, ← h1]
    exact t2_ml hssq (ratSq_nonneg (gw / s))
  rw [Rat.mul_assoc 2 (ratSq (gw * (sStar - s) / (s * sStar))), hterm2,
    ← Rat.mul_assoc 2 (ratSq (gw / s))] at hsq2
  have h2 := t2_ml htri (t2_mn (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (gw / s)))
  have hcomb := t2_tr hsq2 (t2_al h2)
  rw [← t2_two_mul,
    show 2 * (2 * ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j))) =
      4 * (ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j))) by
    rw [show 2 * (2 * ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j))) =
      (2 * 2) * (ratSq (gw / s) * rangeSum g0 g1 (fun j => ratSq (β j - βstar j))) by ac_rfl,
      t2_four_eq]] at hcomb
  have h3 := t2_ml (t2_mr hle_s
    (rangeSum_nonneg (p := p) (g0 := g0) (g1 := g1) (f := fun j => ratSq (β j - βstar j))
      fun _ _ _ => ratSq_nonneg _)) (by decide : (0 : Rat) ≤ 4)
  rw [show 4 * (ratSq gw / ratSq m * rangeSum g0 g1 (fun j => ratSq (β j - βstar j))) =
      4 * ratSq gw / ratSq m * rangeSum g0 g1 (fun j => ratSq (β j - βstar j)) by
    rw [Rat.div_def (ratSq gw), Rat.div_def (4 * ratSq gw)]; ac_rfl] at h3
  exact t2_tr hcomb h3

/-! ## 3. Exact Tier-2 KKT Stationarity & Infimal-Convolution Dual-Gap Bound (`<= std3`) -/

private theorem rat_quad_nonneg_implies_lin_nonneg {A B Δ : Rat} (hA : 0 ≤ A) (hΔ : 0 < Δ)
    (h : ∀ ε : Rat, 0 < ε → ε ≤ Δ → 0 ≤ A * ratSq ε + B * ε) : 0 ≤ B := by
  by_cases hB : 0 ≤ B
  · exact hB
  · exfalso
    have hBneg : 0 < -B := t2_neg_pos (t2_lt_of_not_le hB)
    have hA1 : 0 < A + 1 := t2_lt_le (by decide : (0 : Rat) < 1) (t2_le_add_l hA)
    have hden : 0 < 2 * (A + 1) := rat_mul_pos (by decide) hA1
    let ε : Rat := min Δ ((-B) / (2 * (A + 1)))
    have hε0 : 0 < ε := rat_lt_min_t2 hΔ (rat_div_pos hBneg hden)
    have hq := h ε hε0 (rat_min_le_left_t2 _ _)
    have hAε : A * ε ≤ (-B) / 2 := by
      have hm1 := t2_ml (rat_min_le_right_t2 Δ ((-B) / (2 * (A + 1)))) hA
      have hm2 := t2_mr (t2_le_add_r (by decide : (0 : Rat) ≤ 1) : A ≤ A + 1)
        (rat_div_nonneg (Rat.le_of_lt hBneg) hden)
      have hc : (A + 1) * ((-B) / (2 * (A + 1))) = (-B) / 2 :=
        t2_div_eq_of_mul (by decide : (2 : Rat) ≠ 0) (by
          rw [show (A + 1) * ((-B) / (2 * (A + 1))) * 2 =
            (-B) / (2 * (A + 1)) * (2 * (A + 1)) by ac_rfl,
            rat_div_mul_cancel_t2 (t2_ne_gt hden)])
      exact t2_tr hm1 (hc ▸ hm2)
    have hlt : A * ε + B < 0 := by
      have h1 := t2_ar (c := B) hAε
      have hB2 : (-B) / 2 + B = -((-B) / 2) := by
        have hm : ((-B) / 2 + B + (-B) / 2) = 0 := by
          rw [show (-B) / 2 + B + (-B) / 2 = ((-B) / 2 + (-B) / 2) + B by ac_rfl,
            ← t2_two_mul, Rat.mul_comm 2, t2_div_two_mul_two, Rat.neg_add_cancel]
        have h := congrArg (· + -((-B) / 2)) hm
        rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at h
      rw [hB2] at h1
      exact t2_le_lt h1 (t2_neg_lt_zero (rat_div_pos hBneg (by decide)))
    have hprod : (A * ε + B) * ε < 0 := by
      have hp := rat_mul_pos (t2_neg_pos hlt) hε0
      have hn := t2_neg_lt_zero hp
      rwa [Rat.neg_mul, Rat.neg_neg] at hn
    have hq' : 0 ≤ (A * ε + B) * ε := by
      rwa [show A * ratSq ε + B * ε = (A * ε + B) * ε by
        unfold ratSq; rw [Rat.add_mul, Rat.mul_assoc]] at hq
    exact t2_not_le hprod hq'

private theorem coord_pen_sub_of_lin_bounds (P : UnifiedProb) (j : Fin P.p)
    (_hρ : 0 < P.rho j) {zstar wstar : Rat}
    (_hlo : loSat (P.lo j) zstar) (_hhi : hiSat (P.hi j) zstar)
    (hRight : ∀ z : Rat, zstar < z → hiSat (P.hi j) z →
      0 ≤ (if 0 ≤ zstar then P.lamPos j else -P.lamNeg j) + P.rho j * zstar - wstar)
    (hLeft : ∀ z : Rat, z < zstar → loSat (P.lo j) z →
      0 ≤ wstar - ((if zstar ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * zstar)) :
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
  intro z hloz hhiz
  by_cases heq : z = zstar
  · rw [heq, Rat.sub_self, t2_sq_zero, Rat.mul_zero, t2_sub_zero]; exact Rat.le_refl
  · have hquad := t2_half_sq_diff (P.rho j) z zstar
    have hlp := P.hlamPos j; have hln := P.hlamNeg j
    have hfinish : ∀ s : Rat,
        s * (z - zstar) ≤ (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart zstar + P.lamNeg j * ratNegPart zstar) →
        0 ≤ (s + P.rho j * zstar - wstar) * (z - zstar) →
        wstar * z - P.penCoord j z ≤
          wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar) := by
      intro s hl1 hlin
      have h1 := t2_add_le hlin (t2_sub_nn hl1)
      have hid : (s + P.rho j * zstar - wstar) * (z - zstar) +
            ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
             (P.lamPos j * ratPosPart zstar + P.lamNeg j * ratNegPart zstar) -
             s * (z - zstar)) =
          (wstar * zstar - P.penCoord j zstar - (P.rho j / 2) * ratSq (z - zstar)) -
            (wstar * z - P.penCoord j z) := by
        unfold UnifiedProb.penCoord
        rw [t2_sub_mul, Rat.add_mul,
          show P.rho j * zstar * (z - zstar) =
            (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq zstar -
              (P.rho j / 2) * ratSq (z - zstar) by rw [hquad, t2_add_sub_cancel],
          t2_mul_sub wstar]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show s * (z + -zstar) +
              (P.rho j / 2 * ratSq z + -(P.rho j / 2 * ratSq zstar) +
                -(P.rho j / 2 * ratSq (z + -zstar))) +
              (-(wstar * z) + wstar * zstar) +
              (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
                (-(P.lamPos j * ratPosPart zstar) + -(P.lamNeg j * ratNegPart zstar)) +
                -(s * (z + -zstar))) =
            (s * (z + -zstar) + -(s * (z + -zstar))) +
            (wstar * zstar + (-(P.lamPos j * ratPosPart zstar) + -(P.lamNeg j * ratNegPart zstar) +
                -(P.rho j / 2 * ratSq zstar)) + -(P.rho j / 2 * ratSq (z + -zstar)) +
              (-(wstar * z) + (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
                P.rho j / 2 * ratSq z))) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [hid, Rat.add_zero] at h1; exact t2_le_of_sub_nn h1
    by_cases hgt : zstar < z
    · refine hfinish (if 0 ≤ zstar then P.lamPos j else -P.lamNeg j) ?_
        (t2_mn (hRight z hgt hhiz) (Rat.le_of_lt (t2_sub_pos hgt)))
      by_cases hs : 0 ≤ zstar
      · rw [ite_eq_left hs, t2_posPart_nn hs, t2_negPart_nn hs,
          t2_posPart_nn (t2_tr hs (Rat.le_of_lt hgt)), t2_negPart_nn (t2_tr hs (Rat.le_of_lt hgt)),
          Rat.mul_zero, Rat.add_zero, Rat.add_zero, t2_mul_sub]; exact Rat.le_refl
      · have hs0 : zstar ≤ 0 := Rat.le_of_lt (t2_lt_of_not_le hs)
        rw [ite_eq_right hs, t2_posPart_np hs0, t2_negPart_np hs0, Rat.mul_zero, Rat.zero_add,
          t2_mul_sub, Rat.mul_neg, Rat.neg_mul, Rat.neg_mul]
        refine t2_sub_le ?_ Rat.le_refl
        have hnn := t2_mn (t2_an hlp hln) (rat_posPart_nonneg z)
        have hid : P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z - -(P.lamNeg j * z) =
            (P.lamPos j + P.lamNeg j) * ratPosPart z := by
          conv => lhs; rhs; rw [← t2_pos_sub_neg z]
          rw [t2_mul_sub, Rat.add_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
                (P.lamNeg j * ratPosPart z + -(P.lamNeg j * ratNegPart z)) =
              (P.lamNeg j * ratNegPart z + -(P.lamNeg j * ratNegPart z)) +
              (P.lamPos j * ratPosPart z + P.lamNeg j * ratPosPart z) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]
        rw [← hid] at hnn; exact t2_le_of_sub_nn hnn
    · have hlt : z < zstar :=
        t2_lt_of_not_le fun hle => heq (Rat.le_antisymm (t2_le_of_not_lt hgt) hle)
      refine hfinish (if zstar ≤ 0 then -P.lamNeg j else P.lamPos j) ?_ ?_
      · by_cases hs : zstar ≤ 0
        · rw [ite_eq_left hs, t2_posPart_np hs, t2_negPart_np hs,
            t2_posPart_np (t2_tr (Rat.le_of_lt hlt) hs),
            t2_negPart_np (t2_tr (Rat.le_of_lt hlt) hs),
            Rat.mul_zero, Rat.zero_add, Rat.zero_add, t2_mul_sub, Rat.mul_neg, Rat.mul_neg,
            Rat.neg_mul, Rat.neg_mul]; exact Rat.le_refl
        · have hs0 : 0 ≤ zstar := Rat.le_of_lt (t2_lt_of_not_le hs)
          rw [ite_eq_right hs, t2_posPart_nn hs0, t2_negPart_nn hs0, Rat.mul_zero, Rat.add_zero,
            t2_mul_sub]
          refine t2_sub_le ?_ Rat.le_refl
          have hnn := t2_mn (t2_an hlp hln) (rat_negPart_nonneg z)
          have hid : P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z - P.lamPos j * z =
              (P.lamPos j + P.lamNeg j) * ratNegPart z := by
            conv => lhs; rhs; rw [← t2_pos_sub_neg z]
            rw [t2_mul_sub, Rat.add_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
                  (-(P.lamPos j * ratPosPart z) + P.lamPos j * ratNegPart z) =
                (P.lamPos j * ratPosPart z + -(P.lamPos j * ratPosPart z)) +
                (P.lamPos j * ratNegPart z + P.lamNeg j * ratNegPart z) by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]
          rw [← hid] at hnn; exact t2_le_of_sub_nn hnn
      · have hm := t2_mn (hLeft z hlt hloz) (Rat.le_of_lt (t2_sub_pos hlt))
        rwa [show (wstar - ((if zstar ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * zstar)) *
              (zstar - z) =
            ((if zstar ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * zstar - wstar) *
              (z - zstar) by
          rw [t2_sub_mul, t2_sub_mul, t2_mul_sub, t2_mul_sub, t2_mul_sub, t2_mul_sub]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hm

private theorem setCoord_res_rat (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) (z : Rat)
    (i : Fin P.n) :
    P.res (setCoord β j z) i = P.res β i - (z - β j) * P.X i j := by
  unfold UnifiedProb.res UnifiedProb.matVec vecSub
  have hd : finSum (fun k => P.X i k * setCoord β j z k) - finSum (fun k => P.X i k * β k) =
      P.X i j * z - P.X i j * β j := by
    rw [← finSum_sub, finSum_congr (g := fun k => if k = j then P.X i j * z - P.X i j * β j else 0)
      (fun k => by
        unfold setCoord; by_cases h : k = j
        · subst h; simp
        · simp [h, Rat.sub_self]), finSum_ite_eq]
  rw [t2_sub_mul, Rat.mul_comm z, Rat.mul_comm (β j), ← hd]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show P.y i + -finSum (fun k => P.X i k * β k) +
        (-finSum (fun k => P.X i k * setCoord β j z k) + finSum (fun k => P.X i k * β k)) =
      (-finSum (fun k => P.X i k * β k) + finSum (fun k => P.X i k * β k)) +
      (P.y i + -finSum (fun k => P.X i k * setCoord β j z k)) by ac_rfl,
    Rat.neg_add_cancel, Rat.zero_add]

private theorem setCoord_fit_diff (P : UnifiedProb) (β : RVec P.p) (j : Fin P.p) (z : Rat) :
    (1 / 2) * normSq (P.res (setCoord β j z)) - (1 / 2) * normSq (P.res β) =
      (1 / 2) * normSq (P.col j) * ratSq (z - β j) - P.xtVec (P.res β) j * (z - β j) := by
  have hns : normSq (P.res (setCoord β j z)) - normSq (P.res β) =
      normSq (P.col j) * ratSq (z - β j) - 2 * P.xtVec (P.res β) j * (z - β j) := by
    unfold normSq UnifiedProb.xtVec UnifiedProb.col dot
    rw [← finSum_sub, Rat.mul_comm _ (ratSq (z - β j)), ← finSum_mul_left,
      Rat.mul_assoc 2, Rat.mul_comm (finSum _), ← Rat.mul_assoc, ← finSum_mul_left, ← finSum_sub]
    refine finSum_congr fun i => ?_
    rw [setCoord_res_rat P β j z i, t2_sq_sub]
    unfold ratSq
    simp only [Rat.sub_eq_add_neg]
    rw [show P.res β i * P.res β i + -(2 * P.res β i * ((z + -β j) * P.X i j)) +
          (z + -β j) * P.X i j * ((z + -β j) * P.X i j) + -(P.res β i * P.res β i) =
        (P.res β i * P.res β i + -(P.res β i * P.res β i)) +
        ((z + -β j) * (z + -β j) * (P.X i j * P.X i j) +
          -(2 * (z + -β j) * (P.X i j * P.res β i))) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  rw [← t2_mul_sub, hns, t2_mul_sub, ← Rat.mul_assoc,
    show (1 / 2) * (2 * P.xtVec (P.res β) j * (z - β j)) = P.xtVec (P.res β) j * (z - β j) by
      rw [show (1 / 2) * (2 * P.xtVec (P.res β) j * (z - β j)) =
        ((1 / 2) * 2) * (P.xtVec (P.res β) j * (z - β j)) by ac_rfl,
        t2_half_mul_two, Rat.one_mul]]

private theorem penCoord_step_up_rat (P : UnifiedProb) (j : Fin P.p) {x ε : Rat} (hε : 0 < ε) :
    (0 ≤ x → P.penCoord j (x + ε) - P.penCoord j x =
      ε * (P.lamPos j + P.rho j * x) + (P.rho j / 2) * ratSq ε) ∧
    (x < 0 → ε ≤ -x → P.penCoord j (x + ε) - P.penCoord j x =
      ε * (-P.lamNeg j + P.rho j * x) + (P.rho j / 2) * ratSq ε) := by
  have hq : (P.rho j / 2) * ratSq (x + ε) - (P.rho j / 2) * ratSq x =
      P.rho j * x * ε + (P.rho j / 2) * ratSq ε := by
    have h := t2_half_sq_diff (P.rho j) (x + ε) x
    rwa [show x + ε - x = ε by rw [Rat.add_comm x ε, t2_add_sub_cancel]] at h
  refine ⟨fun hx => ?_, fun hx hεx => ?_⟩
  · have hxe : 0 ≤ x + ε := t2_an hx (Rat.le_of_lt hε)
    unfold UnifiedProb.penCoord
    rw [t2_posPart_nn hxe, t2_negPart_nn hxe, t2_posPart_nn hx, t2_negPart_nn hx,
      Rat.mul_zero, Rat.add_zero, Rat.add_zero,
      show (P.lamPos j * (x + ε) + (P.rho j / 2) * ratSq (x + ε)) -
          (P.lamPos j * x + (P.rho j / 2) * ratSq x) =
        P.lamPos j * ε + ((P.rho j / 2) * ratSq (x + ε) - (P.rho j / 2) * ratSq x) by
        rw [Rat.mul_add]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show P.lamPos j * x + P.lamPos j * ε + (P.rho j / 2) * ratSq (x + ε) +
              (-(P.lamPos j * x) + -((P.rho j / 2) * ratSq x)) =
            (P.lamPos j * x + -(P.lamPos j * x)) +
            (P.lamPos j * ε + ((P.rho j / 2) * ratSq (x + ε) + -((P.rho j / 2) * ratSq x)))
          by ac_rfl, Rat.add_neg_cancel, Rat.zero_add],
      hq, Rat.mul_add]
    ac_rfl
  · have hxl : x ≤ 0 := Rat.le_of_lt hx
    have hxel : x + ε ≤ 0 := by
      have h := t2_al (c := x) hεx; rwa [Rat.add_neg_cancel] at h
    unfold UnifiedProb.penCoord
    rw [t2_posPart_np hxel, t2_negPart_np hxel, t2_posPart_np hxl, t2_negPart_np hxl,
      Rat.mul_zero, Rat.zero_add, Rat.zero_add,
      show (P.lamNeg j * -(x + ε) + (P.rho j / 2) * ratSq (x + ε)) -
          (P.lamNeg j * -x + (P.rho j / 2) * ratSq x) =
        -(P.lamNeg j * ε) + ((P.rho j / 2) * ratSq (x + ε) - (P.rho j / 2) * ratSq x) by
        rw [Rat.neg_add, Rat.mul_add, Rat.mul_neg, Rat.mul_neg]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show -(P.lamNeg j * x) + -(P.lamNeg j * ε) + (P.rho j / 2) * ratSq (x + ε) +
              (P.lamNeg j * x + -((P.rho j / 2) * ratSq x)) =
            (-(P.lamNeg j * x) + P.lamNeg j * x) +
            (-(P.lamNeg j * ε) + ((P.rho j / 2) * ratSq (x + ε) + -((P.rho j / 2) * ratSq x)))
          by ac_rfl, Rat.neg_add_cancel, Rat.zero_add],
      hq, Rat.mul_add, Rat.mul_neg]
    ac_rfl

private theorem penCoord_step_dn_rat (P : UnifiedProb) (j : Fin P.p) {x ε : Rat} (hε : 0 < ε) :
    (0 < x → ε ≤ x → P.penCoord j (x - ε) - P.penCoord j x =
      -ε * (P.lamPos j + P.rho j * x) + (P.rho j / 2) * ratSq ε) ∧
    (x ≤ 0 → P.penCoord j (x - ε) - P.penCoord j x =
      -ε * (-P.lamNeg j + P.rho j * x) + (P.rho j / 2) * ratSq ε) := by
  have hq : (P.rho j / 2) * ratSq (x - ε) - (P.rho j / 2) * ratSq x =
      -(P.rho j * x * ε) + (P.rho j / 2) * ratSq ε := by
    have h := t2_half_sq_diff (P.rho j) (x - ε) x
    rw [show x - ε - x = -ε by
        simp only [Rat.sub_eq_add_neg]
        rw [show x + -ε + -x = (x + -x) + -ε by ac_rfl, Rat.add_neg_cancel, Rat.zero_add],
      t2_sq_neg, Rat.mul_neg] at h
    exact h
  refine ⟨fun hx hεx => ?_, fun hx => ?_⟩
  · have hxp : 0 ≤ x := Rat.le_of_lt hx
    have hxe : 0 ≤ x - ε := t2_sub_nn hεx
    unfold UnifiedProb.penCoord
    rw [t2_posPart_nn hxe, t2_negPart_nn hxe, t2_posPart_nn hxp, t2_negPart_nn hxp,
      Rat.mul_zero, Rat.add_zero, Rat.add_zero,
      show ∀ a1 a2 b1 b2 : Rat, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) by
        intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      show P.lamPos j * (x - ε) - P.lamPos j * x = -(P.lamPos j * ε) by
        rw [t2_mul_sub]; simp only [Rat.sub_eq_add_neg]
        rw [show P.lamPos j * x + -(P.lamPos j * ε) + -(P.lamPos j * x) =
            (P.lamPos j * x + -(P.lamPos j * x)) + -(P.lamPos j * ε) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add],
      hq, Rat.neg_mul, Rat.mul_add, Rat.neg_add]
    ac_rfl
  · have hxe : x - ε ≤ 0 := by
      have h := t2_sub_le hx (Rat.le_of_lt hε); rwa [t2_sub_zero] at h
    unfold UnifiedProb.penCoord
    rw [t2_posPart_np hxe, t2_negPart_np hxe, t2_posPart_np hx, t2_negPart_np hx,
      Rat.mul_zero, Rat.zero_add, Rat.zero_add,
      show ∀ a1 a2 b1 b2 : Rat, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) by
        intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      show P.lamNeg j * -(x - ε) - P.lamNeg j * -x = P.lamNeg j * ε by
        rw [Rat.sub_eq_add_neg x ε, Rat.neg_add, Rat.neg_neg, Rat.mul_add, Rat.mul_neg]
        simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
        rw [show -(P.lamNeg j * x) + P.lamNeg j * ε + P.lamNeg j * x =
            (-(P.lamNeg j * x) + P.lamNeg j * x) + P.lamNeg j * ε by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add],
      hq, Rat.neg_mul, Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.neg_neg]
    ac_rfl

private theorem tier2_kkt_quad_perturbation (P : UnifiedProb)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {δ_sc : Rat}
    (hsc : Tier2StrictComp P βstar sStar δ_sc)
    (g : Fin P.effNg) (j : Fin P.p) (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g)
    (hEZ : ¬(P.gKind g = .elitist ∧ 0 < P.gWeight g ∧ βstar j = 0))
    (hSZ : ¬(P.gKind g = .groupSgl ∧ 0 < P.gWeight g ∧ sStar g = 0)) :
    let vstar := P.xtVec (P.res βstar)
    ∃ A_blk Δ_blk : Rat, 0 ≤ A_blk ∧ 0 < Δ_blk ∧
      ∀ ε : Rat, ε.abs ≤ Δ_blk →
        loSat (P.lo j) (βstar j + ε) → hiSat (P.hi j) (βstar j + ε) →
        0 ≤ (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * ε +
            (P.penCoord j (βstar j + ε) - P.penCoord j (βstar j)) +
            tier2KktSplit P βstar sStar g j * ε + A_blk * ratSq ε := by
  intro vstar
  obtain ⟨_, hbox, hnorm, hmin, hgrp⟩ := hsc
  have huniq : ∀ g' : Fin P.effNg, P.g0 g' ≤ j.val → j.val < P.g1 g' → g' = g := by
    intro g' h0' h1'
    obtain ⟨_, _, _, hu⟩ := partition_unique_block_t2 P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
    exact (hu g' ⟨h0', h1'⟩).trans (hu g ⟨hj0, hj1⟩).symm
  have hstep_base : ∀ (ε sNew : Rat),
      loSat (P.lo j) (βstar j + ε) → hiSat (P.hi j) (βstar j + ε) →
      0 ≤ sNew →
      rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤
        ratSq sNew →
      0 ≤ (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * ε +
          (P.blockPen g (setCoord βstar j (βstar j + ε)) sNew -
            P.blockPen g βstar (sStar g)) := by
    intro ε sNew hloE hhiE hsNN hsSq
    let β' := setCoord βstar j (βstar j + ε)
    let s' : Fin P.effNg → Rat := fun g' => if g' = g then sNew else sStar g'
    have hβ' : P.BoxFeas β' := fun k => by
      unfold β' setCoord; by_cases hkj : k = j
      · subst hkj; simp [hloE, hhiE]
      · simp [hkj, hbox k]
    have hs' : P.NormBounds β' s' := fun g' => by
      dsimp only [s']; by_cases hgg : g' = g
      · subst hgg; simp only [↓reduceIte]; exact ⟨hsNN, hsSq⟩
      · simp only [hgg, ↓reduceIte]
        have heq : rangeSum (P.g0 g') (P.g1 g') (fun k => ratSq (β' k)) =
            rangeSum (P.g0 g') (P.g1 g') (fun k => ratSq (βstar k)) :=
          rangeSum_congr fun k h0 h1 => by
            have hne : k ≠ j := fun h => hgg (huniq g' (h ▸ h0) (h ▸ h1))
            simp [β', setCoord, hne]
        rw [heq]; exact hnorm g'
    have hopt := hmin β' s' hβ' hs'
    have hfit := setCoord_fit_diff P βstar j (βstar j + ε)
    rw [show βstar j + ε - βstar j = ε by rw [Rat.add_comm, t2_add_sub_cancel]] at hfit
    have hpen : finSum (fun g' => P.blockPen g' β' (s' g')) -
        finSum (fun g' => P.blockPen g' βstar (sStar g')) =
        P.blockPen g β' sNew - P.blockPen g βstar (sStar g) := by
      rw [← finSum_sub, finSum_congr (g := fun g' => if g' = g then
          P.blockPen g β' sNew - P.blockPen g βstar (sStar g) else 0)
        (fun g' => by
          by_cases hgg : g' = g
          · subst hgg; simp [s']
          · simp only [hgg, ↓reduceIte]
            have hβeq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' →
                β' k = βstar k := fun k h0 h1 => by
              have hne : k ≠ j := fun h => hgg (huniq g' (h ▸ h0) (h ▸ h1))
              simp [β', setCoord, hne]
            unfold UnifiedProb.blockPen
            have hb : rangeSum (P.g0 g') (P.g1 g') (fun k => P.penCoord k (β' k)) =
                rangeSum (P.g0 g') (P.g1 g') (fun k => P.penCoord k (βstar k)) :=
              rangeSum_congr fun k h0 h1 => by rw [hβeq k h0 h1]
            have ha : rangeSum (P.g0 g') (P.g1 g') (fun k => (β' k).abs) =
                rangeSum (P.g0 g') (P.g1 g') (fun k => (βstar k).abs) :=
              rangeSum_congr fun k h0 h1 => by rw [hβeq k h0 h1]
            cases P.gKind g' <;> simp only [hb, ha, s', hgg, ↓reduceIte, Rat.sub_self]),
        finSum_ite_eq]
    have hdiff := t2_sub_nn hopt
    unfold UnifiedProb.unifiedObj at hdiff
    rwa [show ∀ a1 a2 b1 b2 : Rat, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) by
        intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      hfit, hpen] at hdiff
  have hbase_pen_diff : ∀ ε : Rat,
      rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (setCoord βstar j (βstar j + ε) k)) -
      rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (βstar k)) =
      P.penCoord j (βstar j + ε) - P.penCoord j (βstar j) := fun ε => by
    rw [← rangeSum_sub_t2]; unfold rangeSum
    rw [finSum_congr (g := fun k => if k = j then
        P.penCoord j (βstar j + ε) - P.penCoord j (βstar j) else 0) (fun k => by
      by_cases hkj : k = j
      · subst hkj; simp [setCoord, hj0, hj1]
      · simp [setCoord, hkj, Rat.sub_self]), finSum_ite_eq]
  have hsq_diff : ∀ ε : Rat,
      rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) -
      rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k)) =
      2 * βstar j * ε + ratSq ε := fun ε => by
    rw [← rangeSum_sub_t2]; unfold rangeSum
    rw [finSum_congr (g := fun k => if k = j then 2 * βstar j * ε + ratSq ε else 0)
      (fun k => by
        by_cases hkj : k = j
        · subst hkj; simp only [setCoord, hj0, hj1, and_self, ↓reduceIte]
          rw [t2_sq_add, Rat.add_assoc (ratSq (βstar k)), Rat.add_comm (ratSq (βstar k)),
            t2_add_sub_cancel]
        · simp [setCoord, hkj, Rat.sub_self]), finSum_ite_eq]
  have hnorm_add : ∀ ε : Rat,
      rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤
        ratSq (sStar g + ε.abs) := fun ε => by
    have habs : (βstar j).abs ≤ sStar g :=
      rat_le_of_sq_le_nn (rat_abs_nonneg _) (hnorm g).1 (by
        rw [rat_abs_sq]
        exact t2_tr (rangeSum_le_single_t2 (fun _ _ _ => ratSq_nonneg _) hj0 hj1) (hnorm g).2)
    have h2 : 2 * βstar j * ε ≤ 2 * sStar g * ε.abs := by
      have h1 := t2_tr (rat_le_abs (βstar j * ε))
        (by rw [rat_abs_mul]; exact t2_mr habs (rat_abs_nonneg ε))
      have h2' := t2_ml h1 (by decide : (0 : Rat) ≤ 2)
      rwa [← Rat.mul_assoc, ← Rat.mul_assoc] at h2'
    have hsum := t2_add_le (t2_add_le (hnorm g).2 h2) (Rat.le_refl (a := ratSq ε))
    rw [← rat_abs_sq ε, ← t2_sq_add, rat_abs_sq ε] at hsum
    rwa [← t2_sub_add_cancel
      (rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)))
      (rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k))),
      hsq_diff ε, Rat.add_comm (_ + _), ← Rat.add_assoc]
  cases hk : P.gKind g with
  | bwen =>
    refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
    have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
      (t2_an (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
    unfold UnifiedProb.blockPen at h; rw [hk, hbase_pen_diff ε] at h
    dsimp only [tier2KktSplit]
    rw [hk, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
    exact h
  | elitist =>
    by_cases hgw : 0 < P.gWeight g
    · have hne0 : βstar j ≠ 0 := fun h0 => hEZ ⟨hk, hgw, h0⟩
      have hΔ : 0 < (βstar j).abs := by
        rw [rat_abs_eq]; by_cases h0 : 0 ≤ βstar j
        · rw [ite_eq_left h0]
          exact t2_lt_of_not_le fun hle => hne0 (Rat.le_antisymm hle h0)
        · rw [ite_eq_right h0]; exact t2_neg_pos (t2_lt_of_not_le h0)
      refine ⟨P.gWeight g / 2, (βstar j).abs,
        rat_div_nonneg (P.hgWeight g) (by decide), hΔ, fun ε hε hloE hhiE => ?_⟩
      have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
        (t2_an (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
      unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
      let l1 := rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs)
      have hl1_diff : rangeSum (P.g0 g) (P.g1 g)
            (fun k => (setCoord βstar j (βstar j + ε) k).abs) - l1 =
          (βstar j + ε).abs - (βstar j).abs := by
        dsimp only [l1]; rw [← rangeSum_sub_t2]; unfold rangeSum
        rw [finSum_congr (g := fun k => if k = j then
            (βstar j + ε).abs - (βstar j).abs else 0) (fun k => by
          by_cases hkj : k = j
          · subst hkj; simp [setCoord, hj0, hj1]
          · simp [setCoord, hkj, Rat.sub_self]), finSum_ite_eq]
      dsimp only [tier2KktSplit]; rw [hk, ite_eq_left hgw]
      rw [show ∀ a1 a2 b1 b2 : Rat, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) by
          intro _ _ _ _; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        hbase_pen_diff ε, t2_half_sq_diff, hl1_diff] at h
      by_cases hpos : 0 < βstar j
      · rw [ite_eq_left hpos]
        have habs_eq : (βstar j + ε).abs - (βstar j).abs = ε := by
          have h1 : (βstar j).abs = βstar j := by
            rw [rat_abs_eq, ite_eq_left (Rat.le_of_lt hpos)]
          have h2 : 0 ≤ βstar j + ε := by
            rw [h1] at hε
            have h' := t2_al (c := βstar j) (Rat.neg_le_neg (t2_tr (rat_neg_le_abs ε) hε))
            rwa [Rat.neg_neg, Rat.add_neg_cancel] at h'
          rw [h1, rat_abs_eq (βstar j + ε), ite_eq_left h2, Rat.add_comm, t2_add_sub_cancel]
        rw [habs_eq, ← Rat.add_assoc, ← Rat.add_assoc] at h; exact h
      · have hneg : βstar j < 0 := t2_lt_of_not_le fun hle =>
          hpos (t2_lt_of_not_le fun hle2 => hne0 (Rat.le_antisymm hle2 hle))
        rw [ite_eq_right hpos, ite_eq_left hneg]
        have habs_eq : (βstar j + ε).abs - (βstar j).abs = -ε := by
          have h1 : (βstar j).abs = -βstar j := by
            rw [rat_abs_eq, ite_eq_right (t2_not_le hneg)]
          have h2 : βstar j + ε ≤ 0 := by
            rw [h1] at hε
            have h' := t2_al (c := βstar j) (t2_tr (rat_le_abs ε) hε)
            rwa [Rat.add_neg_cancel] at h'
          rw [h1, rat_abs_eq (βstar j + ε)]
          by_cases hz : 0 ≤ βstar j + ε
          · rw [ite_eq_left hz, Rat.le_antisymm h2 hz, t2_zero_sub, Rat.neg_neg]
            have h0 := congrArg (· + -ε) (Rat.le_antisymm h2 hz)
            rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at h0
          · rw [ite_eq_right hz, Rat.neg_add, Rat.sub_eq_add_neg, Rat.neg_neg]
            rw [show -βstar j + -ε + βstar j = (-βstar j + βstar j) + -ε by ac_rfl,
              Rat.neg_add_cancel, Rat.zero_add]
        rw [habs_eq, t2_sq_neg, Rat.mul_neg, ← Rat.neg_mul, ← Rat.add_assoc,
          ← Rat.add_assoc] at h
        exact h
    · have hgw0 : P.gWeight g = 0 := Rat.le_antisymm (t2_le_of_not_lt hgw) (P.hgWeight g)
      refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
      have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
        (t2_an (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
      unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
      rw [hgw0, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul],
        Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero, hbase_pen_diff ε] at h
      dsimp only [tier2KktSplit]
      rw [hk, ite_eq_right hgw, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
      exact h
  | groupSgl =>
    by_cases hgw : 0 < P.gWeight g
    · have hsne0 : sStar g ≠ 0 := fun h0 => hSZ ⟨hk, hgw, h0⟩
      have hsPos : 0 < sStar g :=
        t2_lt_of_not_le fun hle => hsne0 (Rat.le_antisymm hle (hnorm g).1)
      have h2sPos : 0 < 2 * sStar g := rat_mul_pos (by decide) hsPos
      have hsqEq := ((hgrp g).2 hk hgw).1
      refine ⟨P.gWeight g / (2 * sStar g), sStar g,
        rat_div_nonneg (P.hgWeight g) h2sPos, hsPos, fun ε hε hloE hhiE => ?_⟩
      let sNew : Rat := sStar g + (βstar j / sStar g) * ε + (1 / (2 * sStar g)) * ratSq ε
      have hβ_le_s : (βstar j).abs ≤ sStar g :=
        rat_le_of_sq_le_nn (rat_abs_nonneg _) (Rat.le_of_lt hsPos) (by
          rw [rat_abs_sq, ← hsqEq]
          exact rangeSum_le_single_t2 (fun _ _ _ => ratSq_nonneg _) hj0 hj1)
      have hsNew_nn : 0 ≤ sNew := by
        have h1 : ((βstar j / sStar g) * ε).abs ≤ sStar g := by
          rw [rat_abs_mul, rat_abs_div_pos_t2 hsPos]
          have hdiv : (βstar j).abs / sStar g ≤ 1 :=
            (rat_div_le_iff hsPos).mpr (by rw [Rat.one_mul]; exact hβ_le_s)
          have hm := t2_mr hdiv (rat_abs_nonneg ε); rw [Rat.one_mul] at hm
          exact t2_tr hm hε
        have h2 : 0 ≤ (1 / (2 * sStar g)) * ratSq ε :=
          t2_mn (rat_div_nonneg (by decide) h2sPos) (ratSq_nonneg ε)
        have h3 : 0 ≤ sStar g + (βstar j / sStar g) * ε := by
          have h' := t2_al (c := sStar g)
            (Rat.neg_le_neg (t2_tr (rat_neg_le_abs ((βstar j / sStar g) * ε)) h1))
          rwa [Rat.neg_neg, Rat.add_neg_cancel] at h'
        exact t2_an h3 h2
      have hsNew_sq : rangeSum (P.g0 g) (P.g1 g)
            (fun k => ratSq (setCoord βstar j (βstar j + ε) k)) ≤ ratSq sNew := by
        have hdiff := hsq_diff ε
        have hterm : 2 * sStar g * ((βstar j / sStar g) * ε +
            (1 / (2 * sStar g)) * ratSq ε) = 2 * βstar j * ε + ratSq ε := by
          rw [Rat.mul_add,
            show 2 * sStar g * (βstar j / sStar g * ε) =
              2 * (βstar j / sStar g * sStar g) * ε by ac_rfl,
            rat_div_mul_cancel_t2 (t2_ne_gt hsPos),
            show 2 * sStar g * (1 / (2 * sStar g) * ratSq ε) =
              (1 / (2 * sStar g) * (2 * sStar g)) * ratSq ε by ac_rfl,
            rat_div_mul_cancel_t2 (t2_ne_gt h2sPos), Rat.one_mul]
        have hexp : ratSq sNew = ratSq (sStar g) + (2 * βstar j * ε + ratSq ε) +
            ratSq ((βstar j / sStar g) * ε + (1 / (2 * sStar g)) * ratSq ε) := by
          dsimp only [sNew]; rw [Rat.add_assoc (sStar g), t2_sq_add, hterm]
        rw [hexp, ← hsqEq, ← t2_sub_add_cancel
          (rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (setCoord βstar j (βstar j + ε) k)))
          (rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k))),
          hdiff, Rat.add_comm (2 * βstar j * ε + ratSq ε)]
        exact t2_le_add_r (ratSq_nonneg _)
      have h := hstep_base ε sNew hloE hhiE hsNew_nn hsNew_sq
      unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
      dsimp only [tier2KktSplit]; rw [hk]; dsimp only
      rw [ite_eq_left hgw, ite_eq_left hsPos]
      have hmul1 : P.gWeight g * (sNew - sStar g) =
          (P.gWeight g / sStar g) * βstar j * ε +
          (P.gWeight g / (2 * sStar g)) * ratSq ε := by
        dsimp only [sNew]
        rw [Rat.add_assoc (sStar g), Rat.add_comm (sStar g), t2_add_sub_cancel, Rat.mul_add,
          show P.gWeight g * (βstar j / sStar g * ε) =
            (P.gWeight g / sStar g) * βstar j * ε by
            rw [Rat.div_def (βstar j), Rat.div_def (P.gWeight g)]; ac_rfl,
          show P.gWeight g * (1 / (2 * sStar g) * ratSq ε) =
            (P.gWeight g / (2 * sStar g)) * ratSq ε by
            rw [Rat.div_def 1, Rat.one_mul, Rat.div_def (P.gWeight g)]; ac_rfl]
      rw [show ∀ a1 a2 w s1 s2 : Rat, (a1 + w * s1) - (a2 + w * s2) =
            (a1 - a2) + w * (s1 - s2) by
          intro _ _ _ _ _; rw [t2_mul_sub]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        hbase_pen_diff ε, hmul1, ← Rat.add_assoc, ← Rat.add_assoc] at h
      exact h
    · have hgw0 : P.gWeight g = 0 := Rat.le_antisymm (t2_le_of_not_lt hgw) (P.hgWeight g)
      refine ⟨0, 1, Rat.le_refl, by decide, fun ε _ hloE hhiE => ?_⟩
      have h := hstep_base ε (sStar g + ε.abs) hloE hhiE
        (t2_an (hnorm g).1 (rat_abs_nonneg ε)) (hnorm_add ε)
      unfold UnifiedProb.blockPen at h; rw [hk] at h; dsimp only at h
      rw [hgw0, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero,
        hbase_pen_diff ε] at h
      dsimp only [tier2KktSplit]; rw [hk]; dsimp only
      rw [ite_eq_right hgw, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
      exact h

/-- **Exact Tier-2 KKT Stationarity (`<= std3`):**
For ANY `UnifiedProb` with `∀ j, 0 < P.rho j` and `Tier2StrictComp P β* s* δ_sc`, EVERY
coordinate `j` in block `g` is the unique strongly-concave maximizer of
`(v* j - u* j) * z - P.penCoord j z` over `[lo j, hi j]` where `u* = tier2KktSplit P β* s* g`! -/
public theorem tier2_kkt_stationarity (P : UnifiedProb)
    (hρPos : ∀ j : Fin P.p, 0 < P.rho j)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat} {δ_sc : Rat}
    (hsc : Tier2StrictComp P βstar sStar δ_sc)
    (g : Fin P.effNg) (j : Fin P.p) (hj0 : P.g0 g ≤ j.val) (hj1 : j.val < P.g1 g) :
    let vstar := P.xtVec (P.res βstar)
    let wstar := vstar j - tier2KktSplit P βstar sStar g j
    ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      wstar * z - P.penCoord j z ≤
        wstar * βstar j - P.penCoord j (βstar j) - (P.rho j / 2) * ratSq (z - βstar j) := by
  intro vstar wstar
  obtain ⟨hδPos, hbox, hnorm, hmin, hgrp⟩ := hsc
  have hzeroCase : (βstar j = 0 → -P.lamNeg j ≤ wstar → wstar ≤ P.lamPos j →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
        wstar * z - P.penCoord j z ≤
          wstar * βstar j - P.penCoord j (βstar j) - (P.rho j / 2) * ratSq (z - βstar j)) := by
    intro h0 hloW hhiW z hloz hhiz
    have hsoft0 : ratSoftAsym (P.lamPos j) (P.lamNeg j) wstar = 0 := by
      unfold ratSoftAsym
      rw [ite_eq_right (Rat.not_lt.mpr hhiW), ite_eq_right (Rat.not_lt.mpr hloW)]
    have hcl0 : optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) wstar / P.rho j) = 0 := by
      rw [hsoft0, show (0 : Rat) / P.rho j = 0 by rw [Rat.div_def, Rat.zero_mul]]
      have ⟨hlo0, hhi0⟩ := hbox j; rw [h0] at hlo0 hhi0
      cases hL : P.lo j with
      | none =>
        cases hH : P.hi j with
        | none => rfl
        | some h =>
          rw [hH] at hhi0; dsimp only [hiSat] at hhi0
          unfold optClamp; dsimp only; rw [ite_eq_right (Rat.not_lt.mpr hhi0)]
      | some l =>
        rw [hL] at hlo0; dsimp only [loSat] at hlo0
        cases hH : P.hi j with
        | none =>
          unfold optClamp; dsimp only; rw [ite_eq_right (Rat.not_lt.mpr hlo0)]
        | some h =>
          rw [hH] at hhi0; dsimp only [hiSat] at hhi0
          unfold optClamp; dsimp only
          rw [ite_eq_right (Rat.not_lt.mpr hlo0), ite_eq_right (Rat.not_lt.mpr hhi0)]
    have hmax := P.optConjCoord_strong_max j wstar (hρPos j) hloz hhiz
    rw [hcl0, ← h0] at hmax; exact hmax
  by_cases hEZ : P.gKind g = .elitist ∧ 0 < P.gWeight g ∧ βstar j = 0
  · obtain ⟨hk, hgw, h0⟩ := hEZ
    have hscj := (hgrp g).1 hk hgw j hj0 hj1
    rcases hscj with hge | ⟨_, hloV, hhiV⟩
    · rw [h0, show (0 : Rat).abs = 0 by decide] at hge; exact absurd hge (t2_not_le hδPos)
    · let cap := P.gWeight g * rangeSum (P.g0 g) (P.g1 g) (fun k => (βstar k).abs)
      have hcapNN : 0 ≤ cap :=
        t2_mn (Rat.le_of_lt hgw) (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _)
      have hwEq : wstar = vstar j - ratClamp (-cap) cap (vstar j) := by
        dsimp only [wstar, tier2KktSplit]; rw [hk, ite_eq_left hgw, h0]
        simp only [show ¬((0 : Rat) < 0) by decide, ↓reduceIte]; rfl
      have hloV' : -(P.lamNeg j + cap) ≤ vstar j :=
        t2_tr (t2_le_add_r (Rat.le_of_lt hδPos)) hloV
      have hhiV' : vstar j ≤ P.lamPos j + cap :=
        t2_tr hhiV (by
          have h := t2_sub_le (Rat.le_refl (a := P.lamPos j + cap)) (Rat.le_of_lt hδPos)
          rwa [t2_sub_zero] at h)
      apply hzeroCase h0
      · rw [hwEq]; unfold ratClamp
        by_cases h1 : vstar j < -cap
        · rw [ite_eq_left h1]
          have h := t2_ar (c := cap) hloV'
          rw [Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h
          rwa [Rat.sub_eq_add_neg, Rat.neg_neg]
        · rw [ite_eq_right h1]
          by_cases h2 : cap < vstar j
          · rw [ite_eq_left h2]
            have hln0 : -P.lamNeg j ≤ 0 := by
              have h := Rat.neg_le_neg (P.hlamNeg j); rwa [Rat.neg_zero] at h
            exact t2_tr hln0 (Rat.le_of_lt (t2_sub_pos h2))
          · rw [ite_eq_right h2, Rat.sub_self]
            have h := Rat.neg_le_neg (P.hlamNeg j); rwa [Rat.neg_zero] at h
      · rw [hwEq]; unfold ratClamp
        by_cases h1 : vstar j < -cap
        · rw [ite_eq_left h1, Rat.sub_eq_add_neg, Rat.neg_neg]
          have h := t2_ar (c := cap) (Rat.le_of_lt h1); rw [Rat.neg_add_cancel] at h
          exact t2_tr h (P.hlamPos j)
        · rw [ite_eq_right h1]
          by_cases h2 : cap < vstar j
          · rw [ite_eq_left h2]
            have h := t2_ar (c := -cap) hhiV'
            rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
          · rw [ite_eq_right h2, Rat.sub_self]; exact P.hlamPos j
  · by_cases hSZ : P.gKind g = .groupSgl ∧ 0 < P.gWeight g ∧ sStar g = 0
    · obtain ⟨hk, hgw, hs0⟩ := hSZ
      have hsq := ((hgrp g).2 hk hgw).1
      rw [hs0, t2_sq_zero] at hsq
      have h0 : βstar j = 0 := by
        have hle := rangeSum_le_single_t2 (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
          (f := fun k => ratSq (βstar k)) (fun _ _ _ => ratSq_nonneg _) hj0 hj1
        rw [hsq] at hle
        exact (ratSq_eq_zero_iff _).mp (Rat.le_antisymm hle (ratSq_nonneg _))
      have hwEq : wstar = vstar j - ratSoftAsym (P.lamPos j) (P.lamNeg j) (vstar j) := by
        dsimp only [wstar, tier2KktSplit]; rw [hk]; dsimp only
        rw [ite_eq_left hgw, hs0, ite_eq_right (by decide : ¬((0 : Rat) < 0))]
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hneg_ln : -P.lamNeg j ≤ P.lamPos j := by
        have h := Rat.neg_le_neg hln; rw [Rat.neg_zero] at h; exact t2_tr h hlp
      apply hzeroCase h0
      · rw [hwEq]; unfold ratSoftAsym
        by_cases h1 : P.lamPos j < vstar j
        · rw [ite_eq_left h1, show vstar j - (vstar j - P.lamPos j) = P.lamPos j by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show vstar j + (-vstar j + P.lamPos j) = (vstar j + -vstar j) + P.lamPos j
              by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]]
          exact hneg_ln
        · rw [ite_eq_right h1]; by_cases h2 : vstar j < -P.lamNeg j
          · rw [ite_eq_left h2, show vstar j - (vstar j + P.lamNeg j) = -P.lamNeg j by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]
              rw [show vstar j + (-vstar j + -P.lamNeg j) = (vstar j + -vstar j) + -P.lamNeg j
                by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]]
            exact Rat.le_refl
          · rw [ite_eq_right h2, t2_sub_zero]; exact t2_le_of_not_lt h2
      · rw [hwEq]; unfold ratSoftAsym
        by_cases h1 : P.lamPos j < vstar j
        · rw [ite_eq_left h1, show vstar j - (vstar j - P.lamPos j) = P.lamPos j by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show vstar j + (-vstar j + P.lamPos j) = (vstar j + -vstar j) + P.lamPos j
              by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]]
          exact Rat.le_refl
        · rw [ite_eq_right h1]; by_cases h2 : vstar j < -P.lamNeg j
          · rw [ite_eq_left h2, show vstar j - (vstar j + P.lamNeg j) = -P.lamNeg j by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]
              rw [show vstar j + (-vstar j + -P.lamNeg j) = (vstar j + -vstar j) + -P.lamNeg j
                by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]]
            exact hneg_ln
          · rw [ite_eq_right h2, t2_sub_zero]; exact t2_le_of_not_lt h1
    · obtain ⟨A_blk, Δ_blk, hAblk, hΔblk, hquad⟩ :=
        tier2_kkt_quad_perturbation P ⟨hδPos, hbox, hnorm, hmin, hgrp⟩ g j hj0 hj1 hEZ hSZ
      have hA_nn : 0 ≤ (1 / 2) * normSq (P.col j) + P.rho j / 2 + A_blk :=
        t2_an (t2_an (t2_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _))
          (rat_div_nonneg (P.hrho j) (by decide))) hAblk
      apply coord_pen_sub_of_lin_bounds P j (hρPos j) (hbox j).1 (hbox j).2
      · intro z hgt hhiz
        let Δ : Rat := min Δ_blk (if βstar j < 0 then min (z - βstar j) (-βstar j) else z - βstar j)
        have hΔpos : 0 < Δ := by
          dsimp only [Δ]; refine rat_lt_min_t2 hΔblk ?_
          by_cases hneg : βstar j < 0
          · rw [ite_eq_left hneg]; exact rat_lt_min_t2 (t2_sub_pos hgt) (t2_neg_pos hneg)
          · rw [ite_eq_right hneg]; exact t2_sub_pos hgt
        apply rat_quad_nonneg_implies_lin_nonneg hA_nn hΔpos
        intro ε hε0 hεle
        have hεblk : ε.abs ≤ Δ_blk := by
          rw [rat_abs_eq ε, ite_eq_left (Rat.le_of_lt hε0)]
          exact t2_tr hεle (rat_min_le_left_t2 _ _)
        have hεz : ε ≤ z - βstar j := by
          have h1 := t2_tr hεle (rat_min_le_right_t2 _ _)
          by_cases hneg : βstar j < 0
          · rw [ite_eq_left hneg] at h1; exact t2_tr h1 (rat_min_le_left_t2 _ _)
          · rwa [ite_eq_right hneg] at h1
        have hloE : loSat (P.lo j) (βstar j + ε) := by
          have h := (hbox j).1; cases hL : P.lo j <;> rw [hL] at h
          · trivial
          · dsimp only [loSat] at h ⊢; exact t2_tr h (t2_le_add_r (Rat.le_of_lt hε0))
        have hhiE : hiSat (P.hi j) (βstar j + ε) := by
          cases hH : P.hi j <;> rw [hH] at hhiz
          · trivial
          · dsimp only [hiSat] at hhiz ⊢
            have h1 := t2_al (c := βstar j) hεz
            rw [Rat.add_comm (βstar j) (z - βstar j), t2_sub_add_cancel] at h1
            exact t2_tr h1 hhiz
        have hq := hquad ε hεblk hloE hhiE
        have hrew : ∀ s : Rat,
            (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * ε +
              (ε * (s + P.rho j * βstar j) + (P.rho j / 2) * ratSq ε) +
              tier2KktSplit P βstar sStar g j * ε + A_blk * ratSq ε =
            ((1 / 2) * normSq (P.col j) + P.rho j / 2 + A_blk) * ratSq ε +
              (s + P.rho j * βstar j - wstar) * ε := fun s => by
          dsimp only [wstar]
          rw [Rat.add_mul, Rat.add_mul, t2_sub_mul, t2_sub_mul, Rat.add_mul, Rat.mul_add]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
        by_cases hge0 : 0 ≤ βstar j
        · rw [ite_eq_left hge0]
          rw [(penCoord_step_up_rat P j hε0).1 hge0, hrew] at hq; exact hq
        · have hneg : βstar j < 0 := t2_lt_of_not_le hge0
          rw [ite_eq_right hge0]
          have hεneg : ε ≤ -βstar j := by
            have h1 := t2_tr hεle (rat_min_le_right_t2 _ _)
            rw [ite_eq_left hneg] at h1; exact t2_tr h1 (rat_min_le_right_t2 _ _)
          rw [(penCoord_step_up_rat P j hε0).2 hneg hεneg, hrew] at hq; exact hq
      · intro z hlt hloz
        let Δ : Rat := min Δ_blk (if 0 < βstar j then min (βstar j - z) (βstar j) else βstar j - z)
        have hΔpos : 0 < Δ := by
          dsimp only [Δ]; refine rat_lt_min_t2 hΔblk ?_
          by_cases hpos : 0 < βstar j
          · rw [ite_eq_left hpos]; exact rat_lt_min_t2 (t2_sub_pos hlt) hpos
          · rw [ite_eq_right hpos]; exact t2_sub_pos hlt
        apply rat_quad_nonneg_implies_lin_nonneg hA_nn hΔpos
        intro ε hε0 hεle
        have hεblk : (-ε).abs ≤ Δ_blk := by
          rw [rat_abs_neg, rat_abs_eq ε, ite_eq_left (Rat.le_of_lt hε0)]
          exact t2_tr hεle (rat_min_le_left_t2 _ _)
        have hεz : ε ≤ βstar j - z := by
          have h1 := t2_tr hεle (rat_min_le_right_t2 _ _)
          by_cases hpos : 0 < βstar j
          · rw [ite_eq_left hpos] at h1; exact t2_tr h1 (rat_min_le_left_t2 _ _)
          · rwa [ite_eq_right hpos] at h1
        have hloE : loSat (P.lo j) (βstar j + (-ε)) := by
          cases hL : P.lo j <;> rw [hL] at hloz
          · trivial
          · dsimp only [loSat] at hloz ⊢
            have h1 := t2_sub_le (Rat.le_refl (a := βstar j)) hεz
            rw [Rat.sub_eq_add_neg (βstar j), Rat.sub_eq_add_neg (βstar j),
              Rat.neg_add, Rat.neg_neg,
              show βstar j + (-βstar j + z) = (βstar j + -βstar j) + z by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add] at h1
            rw [← Rat.sub_eq_add_neg]; exact t2_tr hloz h1
        have hhiE : hiSat (P.hi j) (βstar j + (-ε)) := by
          have h := (hbox j).2; cases hH : P.hi j <;> rw [hH] at h
          · trivial
          · dsimp only [hiSat] at h ⊢
            have h1 := t2_al (c := βstar j) (Rat.le_of_lt (t2_neg_lt_zero hε0))
            rw [Rat.add_zero] at h1; exact t2_tr h1 h
        have hq := hquad (-ε) hεblk hloE hhiE
        rw [← Rat.sub_eq_add_neg (βstar j), t2_sq_neg] at hq
        have hrew : ∀ s : Rat,
            (1 / 2) * normSq (P.col j) * ratSq ε - vstar j * (-ε) +
              (-ε * (s + P.rho j * βstar j) + (P.rho j / 2) * ratSq ε) +
              tier2KktSplit P βstar sStar g j * (-ε) + A_blk * ratSq ε =
            ((1 / 2) * normSq (P.col j) + P.rho j / 2 + A_blk) * ratSq ε +
              (wstar - (s + P.rho j * βstar j)) * ε := fun s => by
          dsimp only [wstar]
          rw [Rat.add_mul, Rat.add_mul, t2_sub_mul, t2_sub_mul, Rat.add_mul, Rat.neg_mul,
            Rat.mul_add, Rat.mul_neg, Rat.mul_neg]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
        by_cases hle0 : βstar j ≤ 0
        · rw [ite_eq_left hle0]
          rw [(penCoord_step_dn_rat P j hε0).2 hle0, hrew] at hq; exact hq
        · have hpos : 0 < βstar j := t2_lt_of_not_le hle0
          rw [ite_eq_right hle0]
          have hεpos : ε ≤ βstar j := by
            have h1 := t2_tr hεle (rat_min_le_right_t2 _ _)
            rw [ite_eq_left hpos] at h1; exact t2_tr h1 (rat_min_le_right_t2 _ _)
          rw [(penCoord_step_dn_rat P j hε0).1 hpos hεpos, hrew] at hq; exact hq

/-- **Exact Tier-2 Block Strong Duality Sum Identity (`<= std3`):**
Combines `tier2_kkt_stationarity` + `optConjCoord_quad_perturb` + the 3 exact first-order
cancellations (`tier2_fit_cancellation`, `tier2_elitist_cancellation`,
`tier2_sgl_active_cancellation`) into a single linear-in-`ε` infimal-convolution dual gap bound! -/
public theorem tier2_infconv_dual_gap_le (P : UnifiedProb)
    (hρPos : ∀ j : Fin P.p, 0 < P.rho j)
    {ρMin : Rat} (hρMin : 0 < ρMin) (hρLo : ∀ j : Fin P.p, ρMin ≤ P.rho j)
    {β βstar : RVec P.p} {s sStar : Fin P.effNg → Rat} {δ_sc ε : Rat}
    (hsc : Tier2StrictComp P βstar sStar δ_sc)
    (_hβ : P.BoxFeas β) (_hs : P.NormBounds β s)
    (hobj : P.unifiedObj β s - P.unifiedObj βstar sStar ≤ ε)
    {θ : RVec P.n} {u : RVec P.p} {uMax : Fin P.effNg → Rat}
    (hUbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 →
      ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → u j = 0) :
    let θstar := P.res βstar
    let D_ic : Rat :=
      dot P.y θ - (1 / 2) * normSq θ -
        finSum (fun g : Fin P.effNg =>
          tier2BlockH1 P g (uMax g) +
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)))
    P.unifiedObj β s - D_ic ≤
      ε + (1 / 2) * normSq (vecSub θ θstar) +
      finSum (fun g : Fin P.effNg =>
        (match P.gKind g with
         | .bwen => 0
         | .elitist =>
           if 0 < P.gWeight g then
             let l1Star := rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
             (P.gWeight g / 2) * ratSq l1Star + ratSq (uMax g) / (2 * P.gWeight g) -
               rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
           else 0
         | .groupSgl =>
           if 0 < P.gWeight g then
             P.gWeight g * sStar g - rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
           else 0) +
        rangeSum (P.g0 g) (P.g1 g) (fun j =>
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin))) := by
  intro θstar D_ic
  have hfit := tier2_fit_cancellation P βstar θ
  have hblk_le : ∀ g : Fin P.effNg,
      P.blockPen g βstar (sStar g) + tier2BlockH1 P g (uMax g) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j) ≤
      (match P.gKind g with
       | .bwen => 0
       | .elitist =>
         if 0 < P.gWeight g then
           let l1Star := rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)
           (P.gWeight g / 2) * ratSq l1Star + ratSq (uMax g) / (2 * P.gWeight g) -
             rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
         else 0
       | .groupSgl =>
         if 0 < P.gWeight g then
           P.gWeight g * sStar g - rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j)
         else 0) +
      rangeSum (P.g0 g) (P.g1 g) (fun j =>
        ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
          (2 * ρMin)) := by
    intro g
    have hcoord : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
        P.penCoord j (βstar j) + P.optConjCoord j (P.xtVec θ j - u j) -
          βstar j * P.xtVec θ j ≤
        -u j * βstar j +
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin) := by
      intro j hj0 hj1
      have hkkt := tier2_kkt_stationarity P hρPos hsc g j hj0 hj1
      have hp := P.optConjCoord_quad_perturb j (hρPos j) (w := P.xtVec θ j - u j) hkkt
      have hdiv_le : ratSq ((P.xtVec θ j - u j) -
            (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) / (2 * P.rho j) ≤
          ratSq ((P.xtVec θ j - u j) -
            (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) / (2 * ρMin) := by
        have hsq := ratSq_nonneg ((P.xtVec θ j - u j) -
          (P.xtVec θstar j - tier2KktSplit P βstar sStar g j))
        have h1 : 0 < 2 * ρMin := rat_mul_pos (by decide) hρMin
        have h2 : 2 * ρMin ≤ 2 * P.rho j := t2_ml (hρLo j) (by decide : (0 : Rat) ≤ 2)
        rw [rat_div_le_iff (rat_mul_pos (by decide) (hρPos j))]
        have hm := t2_ml h2 (rat_div_nonneg hsq h1)
        rwa [rat_div_mul_cancel_t2 (t2_ne_gt h1)] at hm
      have h1 := t2_al (c := -(u j * βstar j)) (t2_tr hp hdiv_le)
      rw [show -(u j * βstar j) +
            (P.optConjCoord j (P.xtVec θ j - u j) -
              ((P.xtVec θstar j - tier2KktSplit P βstar sStar g j) * βstar j -
                P.penCoord j (βstar j)) -
              βstar j * ((P.xtVec θ j - u j) -
                (P.xtVec θstar j - tier2KktSplit P βstar sStar g j))) =
          P.penCoord j (βstar j) + P.optConjCoord j (P.xtVec θ j - u j) -
            βstar j * P.xtVec θ j by
        let w := P.xtVec θstar j - tier2KktSplit P βstar sStar g j
        change -(u j * βstar j) + (P.optConjCoord j (P.xtVec θ j - u j) -
          (w * βstar j - P.penCoord j (βstar j)) - βstar j * (P.xtVec θ j - u j - w)) = _
        rw [t2_mul_sub (βstar j), t2_mul_sub (βstar j), Rat.mul_comm (βstar j) w,
          Rat.mul_comm (βstar j) (u j)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show -(u j * βstar j) +
              (P.optConjCoord j (P.xtVec θ j + -u j) + (-(w * βstar j) + P.penCoord j (βstar j)) +
                (-(βstar j * P.xtVec θ j) + u j * βstar j + w * βstar j)) =
            (-(w * βstar j) + w * βstar j) + (-(u j * βstar j) + u j * βstar j) +
            (P.penCoord j (βstar j) + P.optConjCoord j (P.xtVec θ j + -u j) +
              -(βstar j * P.xtVec θ j)) by ac_rfl,
          Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add],
        ← Rat.neg_mul] at h1
      exact h1
    have hnegSum : -rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => -u j * βstar j) := by
      have h1 := rangeSum_mul_left_t2 (P.g0 g) (P.g1 g) (-1 : Rat) (fun j => u j * βstar j)
      have h2 : rangeSum (P.g0 g) (P.g1 g) (fun j => (-1 : Rat) * (u j * βstar j)) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => -u j * βstar j) :=
        rangeSum_congr fun _ _ _ => by rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
      rw [h2, Rat.neg_mul, Rat.one_mul] at h1; exact h1.symm
    have hsum : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (βstar j)) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.optConjCoord j (P.xtVec θ j - u j)) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j) ≤
        -rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) +
        rangeSum (P.g0 g) (P.g1 g) (fun j =>
          ratSq ((P.xtVec θ j - u j) - (P.xtVec θstar j - tier2KktSplit P βstar sStar g j)) /
            (2 * ρMin)) := by
      rw [← rangeSum_add, ← rangeSum_sub_t2, hnegSum, ← rangeSum_add]
      exact rangeSum_le hcoord
    have huZeroSum : (P.gKind g = .bwen ∨ P.gWeight g = 0) →
        rangeSum (P.g0 g) (P.g1 g) (fun j => u j * βstar j) = 0 := fun hcond => by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
        rw [hUbwen g hcond j h0 h1, Rat.zero_mul])]
      unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl),
        finSum_zero]
    unfold UnifiedProb.blockPen tier2BlockH1
    cases hk : P.gKind g with
    | bwen =>
      dsimp only; rw [huZeroSum (Or.inl hk), Rat.neg_zero] at hsum
      rwa [Rat.add_zero]
    | elitist =>
      dsimp only
      by_cases hgw : 0 < P.gWeight g
      · rw [ite_eq_left hgw, ite_eq_left hgw]
        have h1 := t2_al
          (c := (P.gWeight g / 2) * ratSq (rangeSum (P.g0 g) (P.g1 g) (fun j => (βstar j).abs)) +
            ratSq (uMax g) / (2 * P.gWeight g)) hsum
        rwa [show ∀ a b c d e f : Rat,
              (a + b) + (c + d - e) = (c + a) + b + d - e by
            intro _ _ _ _ _ _; simp only [Rat.sub_eq_add_neg]; ac_rfl,
          show ∀ a b c : Rat, a + (-b + c) = (a - b) + c by
            intro _ _ _; simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
      · have hgw0 : P.gWeight g = 0 := Rat.le_antisymm (t2_le_of_not_lt hgw) (P.hgWeight g)
        rw [ite_eq_right hgw, ite_eq_right hgw, hgw0,
          show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul],
          Rat.zero_mul, Rat.add_zero, Rat.add_zero]
        rwa [huZeroSum (Or.inr hgw0), Rat.neg_zero] at hsum
    | groupSgl =>
      dsimp only
      by_cases hgw : 0 < P.gWeight g
      · rw [ite_eq_left hgw, Rat.add_zero]
        have h1 := t2_al (c := P.gWeight g * sStar g) hsum
        rwa [show ∀ a c d e : Rat, a + (c + d - e) = (c + a) + d - e by
            intro _ _ _ _; simp only [Rat.sub_eq_add_neg]; ac_rfl,
          show ∀ a b c : Rat, a + (-b + c) = (a - b) + c by
            intro _ _ _; simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
      · have hgw0 : P.gWeight g = 0 := Rat.le_antisymm (t2_le_of_not_lt hgw) (P.hgWeight g)
        rw [ite_eq_right hgw, hgw0, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
        rwa [huZeroSum (Or.inr hgw0), Rat.neg_zero] at hsum
  have hpart : finSum (fun g : Fin P.effNg =>
        rangeSum (P.g0 g) (P.g1 g) (fun j => βstar j * P.xtVec θ j)) =
      finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) :=
    finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono _
  have hsum_blk := finSum_le hblk_le
  rw [finSum_sub, finSum_add, finSum_add, hpart] at hsum_blk
  dsimp only [D_ic]
  unfold UnifiedProb.unifiedObj at hobj ⊢
  rw [finSum_add]
  have hfit_le : (1 / 2) * normSq θstar - (dot P.y θ - (1 / 2) * normSq θ) +
      finSum (fun j : Fin P.p => βstar j * P.xtVec θ j) ≤
      (1 / 2) * normSq (vecSub θ θstar) := hfit ▸ Rat.le_refl
  have hcomb := t2_add_le (t2_add_le hobj hfit_le) hsum_blk
  have heq :
      ((1 / 2) * normSq (P.res β) + finSum (fun g => P.blockPen g β (s g))) -
        (dot P.y θ - (1 / 2) * normSq θ -
          (finSum (fun g => tier2BlockH1 P g (uMax g)) +
            finSum (fun g => rangeSum (P.g0 g) (P.g1 g)
              (fun j => P.optConjCoord j (P.xtVec θ j - u j))))) =
      ((1 / 2) * normSq (P.res β) + finSum (fun g => P.blockPen g β (s g))) -
        ((1 / 2) * normSq θstar + finSum (fun g => P.blockPen g βstar (sStar g))) +
      ((1 / 2) * normSq θstar - (dot P.y θ - (1 / 2) * normSq θ) +
        finSum (fun j : Fin P.p => βstar j * P.xtVec θ j)) +
      (finSum (fun g => P.blockPen g βstar (sStar g)) +
        finSum (fun g => tier2BlockH1 P g (uMax g)) +
        finSum (fun g => rangeSum (P.g0 g) (P.g1 g)
          (fun j => P.optConjCoord j (P.xtVec θ j - u j))) -
        finSum (fun j : Fin P.p => βstar j * P.xtVec θ j)) := by
    let F := (1 / 2) * normSq θstar
    let B := finSum (fun g => P.blockPen g βstar (sStar g))
    let D1 := dot P.y θ - (1 / 2) * normSq θ
    let H1 := finSum (fun g => tier2BlockH1 P g (uMax g))
    let C := finSum (fun g => rangeSum (P.g0 g) (P.g1 g)
      (fun j => P.optConjCoord j (P.xtVec θ j - u j)))
    let X := finSum (fun j : Fin P.p => βstar j * P.xtVec θ j)
    let O := (1 / 2) * normSq (P.res β) + finSum (fun g => P.blockPen g β (s g))
    change O - (D1 - (H1 + C)) = O - (F + B) + (F - D1 + X) + (B + H1 + C - X)
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show O + (-F + -B) + (F + -D1 + X) + (B + H1 + C + -X) =
        (-F + F) + (-B + B) + (X + -X) + (O + (-D1 + (H1 + C))) by ac_rfl,
      Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_neg_cancel,
      Rat.zero_add, Rat.zero_add, Rat.zero_add]
  rwa [← heq] at hcomb

end

end LeanQbe.T.Examples.NumOpt.Spec
