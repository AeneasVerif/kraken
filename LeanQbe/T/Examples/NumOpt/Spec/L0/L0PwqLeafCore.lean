/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqPointwise
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0PwqLeafCore`: Fixed-Support PWQ Leaf Calculus, Curvature, & Proximal 3-Point Core

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) fixed-support leaf smoothness, strong convexity,
variational optimality, quadratic growth, natural-dual co-coercivity, and exact proximal-gradient
3-point inequalities for generalized piecewise-quadratic `ℓ₀` leaves (re-exporting all pointwise
`C¹` theory from `L0PwqPointwise`):

1. **Leaf Objective, Smoothness, & Strong Convexity:**
   - `pwqLeafObj`, `pwqLeafSmooth`, `pwqLeafNonSmooth`, `PwqLeafBoxFeas`, `pwqNatDual`,
     `pwqDataFitGrad`, `pwqLeafSmoothGrad`, `pwqLeafLipExact`, `pwqLeafLipBound`,
     `PwqLeafUnclippedRsc`.
   - Exact trace smoothness (`pwqLeafSmooth_smooth_exact_le`), explicit `(K, W_max, L_col, ρ_max)`
     smoothness (`pwqLeafSmooth_smooth_le`), and unified `μ_eff = ρ_min + μ_quad` strong convexity
     (`pwqLeafSmooth_strong_convex`).
2. **Variational Optimality, Quadratic Growth, & Dual Co-Coercivity:**
   - `pwq_leaf_opt_vi`, `pwq_leaf_opt_coord_vi`, `pwq_leaf_quadratic_growth`, and
     `pwq_leaf_cocoercive_natDual` (`‖θ(β) - θ(β*)‖₂² ≤ 2 W_max h(β)` unconditionally!).
3. **Closed-Form Proximal-Gradient Step & 3-Point Inequality:**
   - `pwqOptClamp`, `pwqOptClamp_sat`, `prox1d_subgrad_opt`, `pwqProxStep`, `pwqProxStep_feas`,
     `pwq_prox_model_le`, `pwq_prox_three_point`, and `pwq_prox_descent`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 0. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

section RatMicroKit
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  r_lt_of_not_le fun h => r_not_le h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  r_lt_of_not_le fun h => r_not_le h1 (r_tr h2 h)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun heq => r_not_le h (heq ▸ Rat.le_refl)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  r_lt_of_not_le fun hle => r_not_le h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
private theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by
    have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1,
   fun h => by
    have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_eq_of_mul_right {a b d : Rat} (hd : d ≠ 0) (h : a * d = b * d) : a = b := by
  rw [← Rat.mul_div_cancel (a := a) hd, h, Rat.mul_div_cancel hd]
private theorem r_one_add_one : (1 : Rat) + 1 = 2 := by
  change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat); rw [← Rat.natCast_add]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_one_add_one, Rat.add_mul, Rat.one_mul]
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
private theorem r_sq_sub_comm (a b : Rat) : ratSq (a - b) = ratSq (b - a) := by
  rw [← r_neg_sub a b, r_sq_neg]
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq; rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_quad_taylor (w u u' : Rat) :
    (w / 2) * ratSq u' = (w / 2) * ratSq u + w * u * (u' - u) + (w / 2) * ratSq (u' - u) := by
  rw [r_sq_sub, Rat.mul_add, r_mul_sub (w / 2), r_mul_sub (w * u)]
  have h2 : (w / 2) * (2 * u' * u) = w * u * u' := by
    rw [show (w / 2) * (2 * u' * u) = (w / 2 * 2) * (u * u') by ac_rfl, r_div_two_mul_two]; ac_rfl
  have hsum : (w / 2) * ratSq u + (w / 2) * ratSq u = w * u * u := by
    rw [← r_two_mul, show 2 * (w / 2 * ratSq u) = (w / 2 * 2) * ratSq u by ac_rfl,
      r_div_two_mul_two]; unfold ratSq; ac_rfl
  rw [h2]; simp only [Rat.sub_eq_add_neg]
  rw [show w / 2 * ratSq u + (w * u * u' + -(w * u * u)) +
        (w / 2 * ratSq u' + -(w * u * u') + w / 2 * ratSq u) =
      w / 2 * ratSq u' + ((w / 2 * ratSq u + w / 2 * ratSq u) + -(w * u * u)) +
        (w * u * u' + -(w * u * u')) by ac_rfl,
    hsum, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero]
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_max_ge_l (a b : Rat) : a ≤ max a b := L0BwenProb.rat_max_ge_left a b
private theorem r_min_le_l (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a; split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
private theorem r_min_le_r (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b; split
  · assumption
  · exact Rat.le_refl
private theorem r_posPart_sub_negPart (x : Rat) : ratPosPart x - ratNegPart x = x := by
  unfold ratPosPart ratNegPart
  by_cases h1 : (0 : Rat) ≤ x <;> by_cases h2 : x ≤ 0
  · rw [Rat.le_antisymm h2 h1]; simp [Rat.neg_zero, r_sub_zero]
  · simp [h1, h2, r_sub_zero]
  · simp [h1, h2, Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_neg]
  · exact False.elim ((Rat.le_total (a := 0) (b := x)).elim h1 h2)
private theorem r_posPart_nn (x : Rat) : 0 ≤ ratPosPart x := by
  unfold ratPosPart; split
  · assumption
  · exact Rat.le_refl
private theorem r_negPart_nn (x : Rat) : 0 ≤ ratNegPart x := by
  unfold ratNegPart; split
  · exact r_neg_nn ‹_›
  · exact Rat.le_refl
end RatMicroKit

/-! ## 1. Fixed-Support PWQ Leaf Smoothness, Strong Convexity, & Quadratic Growth -/

@[expose] public section

/-- Natural dual witness `θ_i(β) = f_i'(r_i(β))` for `UnifiedProb` + `PwqChannels`. -/
def pwqNatDual (P : UnifiedProb) (ch : PwqChannels P.n) (β : RVec P.p) : RVec P.n :=
  fun i => pwqPointDeriv (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i)

/-- Gradient of `pwqDataFit ch (P.res β)` with respect to `β`: `-Xᵀ θ(β)`. -/
def pwqDataFitGrad (P : UnifiedProb) (ch : PwqChannels P.n) (β : RVec P.p) : RVec P.p :=
  fun j => -P.xtVec (pwqNatDual P ch β) j

/-- Smooth part of the fixed-support PWQ leaf objective: data-fit + active quadratic penalty. -/
def pwqLeafSmooth (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (β : RVec P.p) : Rat :=
  pwqDataFit ch (P.res β) +
    finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j) else 0)

/-- Nonsmooth asymmetric `ℓ₁` part of the fixed-support PWQ leaf objective on `S`. -/
def pwqLeafNonSmooth (P : UnifiedProb) (S : Fin P.p → Bool) (β : RVec P.p) : Rat :=
  finSum (fun j : Fin P.p =>
    if S j then P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) else 0)

/-- Fixed-support PWQ leaf objective `pwqDataFit ch (P.res β) + ∑_{j ∈ S} P.penCoord j (β j)`. -/
def pwqLeafObj (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (β : RVec P.p) : Rat :=
  pwqDataFit ch (P.res β) + finSum (fun j : Fin P.p => if S j then P.penCoord j (β j) else 0)

/-- Active-coordinate gradient of `pwqLeafSmooth P ch S`. -/
def pwqLeafSmoothGrad (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (β : RVec P.p) : RVec P.p :=
  fun j => if S j then P.rho j * β j - P.xtVec (pwqNatDual P ch β) j else 0

/-- Leaf feasibility on support mask `S`: box-feasible on `S` and `0` off `S`. -/
def PwqLeafBoxFeas (P : UnifiedProb) (S : Fin P.p → Bool) (β : RVec P.p) : Prop :=
  (∀ j : Fin P.p, S j = true → loSat (P.lo j) (β j) ∧ hiSat (P.hi j) (β j)) ∧
  SupportedOn S β

/-- Exact trace smoothness constant on support `S`: `∑_i wMax_i (∑_{j ∈ S} X_{ij}²) + ρ_max`. -/
def pwqLeafLipExact (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (ρ_max : Rat) : Rat :=
  finSum (fun i : Fin P.n =>
    max (ch.wPos i) (ch.wNeg i) * finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0)) +
    ρ_max

/-- Explicit `(K, W_max, L_col, ρ_max)` smoothness upper bound: `K * W_max * L_col + ρ_max`. -/
def pwqLeafLipBound (K : Nat) (W_max L_col ρ_max : Rat) : Rat :=
  (K : Rat) * W_max * L_col + ρ_max

/-- Unclipped-channel restricted strong convexity for a pair `(β, β')` on support `S`. -/
def PwqLeafUnclippedRsc (P : UnifiedProb) (ch : PwqChannels P.n) (β β' : RVec P.p)
    (μ_quad : Rat) : Prop :=
  0 ≤ μ_quad ∧ μ_quad * normSq (vecSub β' β) ≤
    finSum (fun i : Fin P.n =>
      pwqPairCurv (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i) (P.res β' i) *
        ratSq (P.matVec (vecSub β' β) i))

/-- Clamp `x : Rat` into an extended rational interval `[lo, hi]`. -/
def pwqOptClamp (lo hi : Option Rat) (x : Rat) : Rat :=
  let x1 := match lo with | none => x | some l => if x < l then l else x
  match hi with | none => x1 | some h => if h < x1 then h else x1

/-- Exact closed-form proximal-gradient step on fixed-support PWQ leaf `(P, ch, S)` with
step-size `1 / L`. -/
def pwqProxStep (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool) (L : Rat)
    (β : RVec P.p) : RVec P.p :=
  fun j =>
    if S j then
      let u := L * β j - pwqLeafSmoothGrad P ch S β j
      pwqOptClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) u / L)
    else 0

end

section LeafCalculus

public theorem pwqLeafBoxFeas_of_boxFeas (P : UnifiedProb) (S : Fin P.p → Bool) {β : RVec P.p}
    (hβ : P.BoxFeas β) (hS : SupportedOn S β) : PwqLeafBoxFeas P S β :=
  ⟨fun j _ => hβ j, hS⟩

public theorem pwqLeafObj_eq_smooth_add_nonSmooth (P : UnifiedProb) (ch : PwqChannels P.n)
    (S : Fin P.p → Bool) (β : RVec P.p) :
    pwqLeafObj P ch S β = pwqLeafSmooth P ch S β + pwqLeafNonSmooth P S β := by
  unfold pwqLeafObj pwqLeafSmooth pwqLeafNonSmooth
  rw [Rat.add_assoc, ← finSum_add]; congr 1
  refine finSum_congr fun j => ?_
  cases S j with
  | false => simp [Rat.add_zero]
  | true => unfold UnifiedProb.penCoord; simp only [↓reduceIte]; ac_rfl

public theorem unified_dot_matVec (P : UnifiedProb) (d : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec d) θ = dot d (P.xtVec θ) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i => finSum (fun j => P.X i j * d j) * θ i) =
      finSum (fun i => finSum (fun j => d j * (P.X i j * θ i))) :=
    finSum_congr fun i => by
      rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]
      exact finSum_congr fun j => by ac_rfl
  rw [h1, finSum_swap]
  exact finSum_congr fun j => by rw [finSum_mul_left]; rfl

private theorem unified_res_sub (P : UnifiedProb) (β β' : RVec P.p) (i : Fin P.n) :
    P.res β' i - P.res β i = -P.matVec (vecSub β' β) i := by
  unfold UnifiedProb.res vecSub UnifiedProb.matVec
  have hmv : finSum (fun j => P.X i j * β' j) - finSum (fun j => P.X i j * β j) =
      finSum (fun j => P.X i j * (β' j - β j)) := by
    rw [← finSum_sub]; exact finSum_congr fun j => (r_mul_sub _ _ _).symm
  rw [← hmv]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show P.y i + -finSum (fun j => P.X i j * β' j) + (-P.y i + finSum (fun j => P.X i j * β j)) =
      (P.y i + -P.y i) + (-finSum (fun j => P.X i j * β' j) + finSum (fun j => P.X i j * β j)) by
        ac_rfl, Rat.add_neg_cancel, Rat.zero_add]

private theorem pwqDataFit_grad_dot_eq (P : UnifiedProb) (ch : PwqChannels P.n) (β β' : RVec P.p) :
    finSum (fun i : Fin P.n => pwqNatDual P ch β i * (P.res β' i - P.res β i)) =
      dot (pwqDataFitGrad P ch β) (vecSub β' β) := by
  have h1 : finSum (fun i : Fin P.n => pwqNatDual P ch β i * (P.res β' i - P.res β i)) =
      -dot (P.matVec (vecSub β' β)) (pwqNatDual P ch β) := by
    unfold dot
    have h2 : finSum (fun i => pwqNatDual P ch β i * (P.res β' i - P.res β i)) =
        finSum (fun i => (-1 : Rat) * (P.matVec (vecSub β' β) i * pwqNatDual P ch β i)) :=
      finSum_congr fun i => by
        rw [unified_res_sub, Rat.mul_neg, Rat.neg_mul, Rat.one_mul, Rat.mul_comm]
    rw [h2, finSum_mul_left, Rat.neg_mul, Rat.one_mul]
  rw [h1, unified_dot_matVec]
  unfold dot pwqDataFitGrad
  have h3 : finSum (fun j => -P.xtVec (pwqNatDual P ch β) j * vecSub β' β j) =
      finSum (fun j => (-1 : Rat) * (vecSub β' β j * P.xtVec (pwqNatDual P ch β) j)) :=
    finSum_congr fun j => by rw [Rat.neg_mul, Rat.neg_mul, Rat.one_mul, Rat.mul_comm]
  rw [h3, finSum_mul_left, Rat.neg_mul, Rat.one_mul]

private theorem pwqLeafSmoothGrad_dot_split (P : UnifiedProb) (ch : PwqChannels P.n)
    (S : Fin P.p → Bool) {β β' : RVec P.p} (hsupp : SupportedOn S (vecSub β' β)) :
    dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) =
      finSum (fun j : Fin P.p => if S j then P.rho j * β j * (β' j - β j) else 0) +
      dot (pwqDataFitGrad P ch β) (vecSub β' β) := by
  unfold dot pwqLeafSmoothGrad pwqDataFitGrad; rw [← finSum_add]
  refine finSum_congr fun j => ?_
  cases hSj : S j with
  | false =>
    have hz : vecSub β' β j = 0 := hsupp j hSj
    rw [hz]; simp [Rat.mul_zero, Rat.add_zero]
  | true =>
    simp only [↓reduceIte]; unfold vecSub
    rw [r_sub_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

public theorem pwqDataFit_subgrad_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β β' : RVec P.p) :
    pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) ≤
      pwqDataFit ch (P.res β') := by
  rw [← pwqDataFit_grad_dot_eq]; unfold pwqDataFit; rw [← finSum_add]
  exact finSum_le fun i => pwqPointLoss_subgrad_le (hValid i) (P.res β i) (P.res β' i)

public theorem pwqDataFit_smooth_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β β' : RVec P.p) :
    pwqDataFit ch (P.res β') ≤
      pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) +
        (1 / 2) * finSum (fun i : Fin P.n =>
          max (ch.wPos i) (ch.wNeg i) * ratSq (P.matVec (vecSub β' β) i)) := by
  rw [← pwqDataFit_grad_dot_eq]; unfold pwqDataFit
  rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
  refine finSum_le fun i => ?_
  have hs := pwqPointLoss_smooth_le (hValid i) (P.res β i) (P.res β' i)
  have hsq : ratSq (P.res β' i - P.res β i) = ratSq (P.matVec (vecSub β' β) i) := by
    rw [unified_res_sub, r_sq_neg]
  rwa [hsq, Rat.mul_assoc] at hs

public theorem pwqLeafLipExact_le_bound (P : UnifiedProb) (ch : PwqChannels P.n)
    (S : Fin P.p → Bool) {K : Nat} (hK : finCount S ≤ K)
    {W_max L_col ρ_max : Rat} (hWnn : 0 ≤ W_max) (hLnn : 0 ≤ L_col)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (hCol : ∀ j : Fin P.p, S j = true → normSq (P.col j) ≤ L_col) :
    pwqLeafLipExact P ch S ρ_max ≤ pwqLeafLipBound K W_max L_col ρ_max := by
  unfold pwqLeafLipExact pwqLeafLipBound
  refine r_ar ?_
  have h1 : finSum (fun i : Fin P.n => max (ch.wPos i) (ch.wNeg i) *
      finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0)) ≤
      W_max * finSum (fun i : Fin P.n =>
        finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0)) := by
    rw [← finSum_mul_left]
    exact finSum_le fun i => r_mr (hW i) (finSum_nonneg fun j => by
      cases S j <;> simp [ratSq_nonneg])
  have hswap : finSum (fun i : Fin P.n =>
        finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0)) =
      finSum (fun j : Fin P.p => if S j then normSq (P.col j) else 0) := by
    rw [finSum_swap]; refine finSum_congr fun j => ?_
    cases S j with
    | true => rfl
    | false => simp [finSum_zero]
  have hcolSum : finSum (fun j : Fin P.p => if S j then normSq (P.col j) else 0) ≤
      (K : Rat) * L_col := by
    have h2 := finSum_le (f := fun j => if S j then normSq (P.col j) else 0)
      (g := fun j => if S j then L_col else 0) fun j => by
        cases hSj : S j with | true => simp [hCol j hSj] | false => simp
    rw [finSum_ite_bool_const] at h2
    exact r_tr h2 (r_mr (Rat.natCast_le_natCast.mpr hK) hLnn)
  rw [hswap] at h1
  exact r_tr h1 (by rw [show (K : Rat) * W_max * L_col = W_max * ((K : Rat) * L_col) by ac_rfl]
                    exact r_ml hcolSum hWnn)

/-- **Exact Trace Smoothness of `pwqLeafSmooth` on Support `S`:** -/
public theorem pwqLeafSmooth_smooth_exact_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {ρ_max : Rat}
    (hρMax : ∀ j : Fin P.p, S j = true → P.rho j ≤ ρ_max)
    {β β' : RVec P.p} (hβ : SupportedOn S β) (hβ' : SupportedOn S β') :
    pwqLeafSmooth P ch S β' ≤
      pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
        (1 / 2) * pwqLeafLipExact P ch S ρ_max * normSq (vecSub β' β) := by
  have hsupp := supportedOn_vecSub hβ' hβ
  have hfit := pwqDataFit_smooth_le P ch hValid β β'
  have hrow_cs : finSum (fun i : Fin P.n =>
      max (ch.wPos i) (ch.wNeg i) * ratSq (P.matVec (vecSub β' β) i)) ≤
      finSum (fun i : Fin P.n => max (ch.wPos i) (ch.wNeg i) *
        finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0)) * normSq (vecSub β' β) := by
    rw [Rat.mul_comm, ← finSum_mul_left]
    refine finSum_le fun i => ?_
    let rowS : RVec P.p := fun j => if S j then P.X i j else 0
    have hmv : P.matVec (vecSub β' β) i = dot rowS (vecSub β' β) := by
      unfold UnifiedProb.matVec dot; refine finSum_congr fun j => ?_
      dsimp only [rowS]; cases hSj : S j with | true => simp | false => simp [hsupp j hSj]
    have hns : normSq rowS = finSum (fun j : Fin P.p => if S j then ratSq (P.X i j) else 0) :=
      finSum_congr fun j => by dsimp only [rowS]; cases S j <;> simp [ratSq]
    have hcs := cauchy_schwarz_sq rowS (vecSub β' β)
    rw [← hmv, hns] at hcs
    have hwNN : 0 ≤ max (ch.wPos i) (ch.wNeg i) := r_tr (hValid i).1 (r_max_ge_l _ _)
    have hm := r_ml hcs hwNN
    rwa [show max (ch.wPos i) (ch.wNeg i) *
        ((finSum fun j => if S j then ratSq (P.X i j) else 0) * normSq (vecSub β' β)) =
      normSq (vecSub β' β) * (max (ch.wPos i) (ch.wNeg i) *
        finSum fun j => if S j then ratSq (P.X i j) else 0) by ac_rfl] at hm
  have hquad_id : finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β' j) else 0) =
      finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j) else 0) +
      finSum (fun j : Fin P.p => if S j then P.rho j * β j * (β' j - β j) else 0) +
      finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β' j - β j) else 0) := by
    rw [← finSum_add, ← finSum_add]; refine finSum_congr fun j => ?_
    cases S j with
    | false => simp [Rat.add_zero]
    | true => simp only [↓reduceIte]; exact r_quad_taylor (P.rho j) (β j) (β' j)
  have hquad_bd : finSum (fun j : Fin P.p =>
      if S j then (P.rho j / 2) * ratSq (β' j - β j) else 0) ≤
      (1 / 2) * ρ_max * normSq (vecSub β' β) := by
    unfold normSq vecSub; rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    cases hSj : S j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hβ' j hSj, hβ j hSj, Rat.sub_self]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]
      exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]
      rw [show P.rho j / 2 = (1 / 2) * P.rho j by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
      exact r_mr (r_ml (hρMax j hSj) r_half_nn) (ratSq_nonneg _)
  have hdot_split := pwqLeafSmoothGrad_dot_split P ch S hsupp
  unfold pwqLeafSmooth pwqLeafLipExact
  rw [hquad_id, hdot_split]
  have hfit2 := r_tr hfit (r_al (r_ml hrow_cs r_half_nn))
  let qBase := finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j) else 0) +
    finSum (fun j : Fin P.p => if S j then P.rho j * β j * (β' j - β j) else 0)
  have hcomb := r_add_le hfit2 (r_al (c := qBase) hquad_bd)
  rw [Rat.mul_add (1 / 2), Rat.add_mul]
  rwa [show pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) +
          (1 / 2) * (finSum (fun i => max (ch.wPos i) (ch.wNeg i) *
            finSum (fun j => if S j then ratSq (P.X i j) else 0)) * normSq (vecSub β' β)) +
          (qBase + (1 / 2) * ρ_max * normSq (vecSub β' β)) =
        pwqDataFit ch (P.res β) +
          finSum (fun j => if S j then P.rho j / 2 * ratSq (β j) else 0) +
          (finSum (fun j => if S j then P.rho j * β j * (β' j - β j) else 0) +
            dot (pwqDataFitGrad P ch β) (vecSub β' β)) +
          ((1 / 2) * finSum (fun i => max (ch.wPos i) (ch.wNeg i) *
            finSum (fun j => if S j then ratSq (P.X i j) else 0)) * normSq (vecSub β' β) +
            (1 / 2) * ρ_max * normSq (vecSub β' β)) by dsimp only [qBase]; ac_rfl] at hcomb

/-- **Explicit `(K, W_max, L_col, ρ_max)` Smoothness of `pwqLeafSmooth` on Support `S`:** -/
public theorem pwqLeafSmooth_smooth_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {K : Nat} (hK : finCount S ≤ K)
    {W_max L_col ρ_max : Rat} (hWnn : 0 ≤ W_max) (hLnn : 0 ≤ L_col)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (hCol : ∀ j : Fin P.p, S j = true → normSq (P.col j) ≤ L_col)
    (hρMax : ∀ j : Fin P.p, S j = true → P.rho j ≤ ρ_max)
    {β β' : RVec P.p} (hβ : SupportedOn S β) (hβ' : SupportedOn S β') :
    pwqLeafSmooth P ch S β' ≤
      pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
        (1 / 2) * pwqLeafLipBound K W_max L_col ρ_max * normSq (vecSub β' β) := by
  have hex := pwqLeafSmooth_smooth_exact_le P ch hValid S hρMax hβ hβ'
  have hlip := pwqLeafLipExact_le_bound P ch S hK (ρ_max := ρ_max) hWnn hLnn hW hCol
  exact r_tr hex (r_al (r_mr (r_ml hlip r_half_nn) (normSq_nonneg _)))

/-- **Unified Strong Convexity of `pwqLeafSmooth` (`μ_eff = ρ_min + μ_quad`):** -/
public theorem pwqLeafSmooth_strong_convex (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {ρ_min μ_quad : Rat}
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    {β β' : RVec P.p} (hβ : SupportedOn S β) (hβ' : SupportedOn S β')
    (hRsc : PwqLeafUnclippedRsc P ch β β' μ_quad) :
    pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
        ((ρ_min + μ_quad) / 2) * normSq (vecSub β' β) ≤
      pwqLeafSmooth P ch S β' := by
  have hsupp := supportedOn_vecSub hβ' hβ
  have hfit_sc : pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) +
      (μ_quad / 2) * normSq (vecSub β' β) ≤ pwqDataFit ch (P.res β') := by
    have hsum : pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) +
        (1 / 2) * finSum (fun i : Fin P.n =>
          pwqPairCurv (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i) (P.res β' i) *
            ratSq (P.matVec (vecSub β' β) i)) ≤ pwqDataFit ch (P.res β') := by
      rw [← pwqDataFit_grad_dot_eq]; unfold pwqDataFit
      rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
      refine finSum_le fun i => ?_
      have hc := pwqPointLoss_pairCurv_le (hValid i) (P.res β i) (P.res β' i)
      have hsq : ratSq (P.res β' i - P.res β i) = ratSq (P.matVec (vecSub β' β) i) := by
        rw [unified_res_sub, r_sq_neg]
      rwa [hsq, Rat.mul_assoc] at hc
    have hm := r_ml hRsc.2 r_half_nn
    rw [show (1 / 2) * (μ_quad * normSq (vecSub β' β)) = (μ_quad / 2) * normSq (vecSub β' β) by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl] at hm
    exact r_tr (r_al hm) hsum
  have hquad_id : finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β' j) else 0) =
      finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j) else 0) +
      finSum (fun j : Fin P.p => if S j then P.rho j * β j * (β' j - β j) else 0) +
      finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β' j - β j) else 0) := by
    rw [← finSum_add, ← finSum_add]; refine finSum_congr fun j => ?_
    cases S j with
    | false => simp [Rat.add_zero]
    | true => simp only [↓reduceIte]; exact r_quad_taylor (P.rho j) (β j) (β' j)
  have hquad_ge : (ρ_min / 2) * normSq (vecSub β' β) ≤
      finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β' j - β j) else 0) := by
    unfold normSq vecSub; rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    cases hSj : S j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hβ' j hSj, hβ j hSj, Rat.sub_self]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero]
      exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]
      exact r_mr (rat_div_le_div_of_nonneg_right (hρMin j hSj) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg _)
  have hdot_split := pwqLeafSmoothGrad_dot_split P ch S hsupp
  unfold pwqLeafSmooth; rw [hquad_id, hdot_split]
  let qBase := finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j) else 0) +
    finSum (fun j : Fin P.p => if S j then P.rho j * β j * (β' j - β j) else 0)
  have hcomb := r_add_le hfit_sc (r_al (c := qBase) hquad_ge)
  rwa [show pwqDataFit ch (P.res β) + dot (pwqDataFitGrad P ch β) (vecSub β' β) +
          μ_quad / 2 * normSq (vecSub β' β) + (qBase + ρ_min / 2 * normSq (vecSub β' β)) =
        pwqDataFit ch (P.res β) +
          finSum (fun j => if S j then P.rho j / 2 * ratSq (β j) else 0) +
          (finSum (fun j => if S j then P.rho j * β j * (β' j - β j) else 0) +
            dot (pwqDataFitGrad P ch β) (vecSub β' β)) +
          ((ρ_min + μ_quad) / 2) * normSq (vecSub β' β) by
        dsimp only [qBase]
        rw [Rat.div_def (ρ_min + μ_quad), Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
          Rat.add_mul]; ac_rfl] at hcomb

public theorem ratPosPart_convex {a b t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ratPosPart ((1 - t) * a + t * b) ≤ (1 - t) * ratPosPart a + t * ratPosPart b := by
  have h1t := r_sub_nn ht1
  have hpa : a ≤ ratPosPart a := by
    unfold ratPosPart; split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
  have hpb : b ≤ ratPosPart b := by
    unfold ratPosPart; split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
  unfold ratPosPart; split
  · exact r_add_le (r_ml hpa h1t) (r_ml hpb ht0)
  · exact r_an (r_mn h1t (r_posPart_nn a)) (r_mn ht0 (r_posPart_nn b))

public theorem ratNegPart_convex {a b t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ratNegPart ((1 - t) * a + t * b) ≤ (1 - t) * ratNegPart a + t * ratNegPart b := by
  have heq : ∀ x : Rat, ratNegPart x = ratPosPart (-x) := fun x => by
    unfold ratNegPart ratPosPart; by_cases hx : x ≤ 0
    · simp [hx, r_neg_nn hx]
    · have hn : ¬((0 : Rat) ≤ -x) := fun h0 =>
        hx (by have h := Rat.neg_le_neg h0; rwa [Rat.neg_neg, Rat.neg_zero] at h)
      simp [hx, hn]
  rw [heq, heq, heq, Rat.neg_add, ← Rat.mul_neg, ← Rat.mul_neg]
  exact ratPosPart_convex ht0 ht1

public theorem pwqLeafNonSmooth_convex (P : UnifiedProb) (S : Fin P.p → Bool)
    (β₁ β₂ : RVec P.p) {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pwqLeafNonSmooth P S (fun j => (1 - t) * β₁ j + t * β₂ j) ≤
      (1 - t) * pwqLeafNonSmooth P S β₁ + t * pwqLeafNonSmooth P S β₂ := by
  unfold pwqLeafNonSmooth; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  refine finSum_le fun j => ?_
  cases S j with
  | false => simp [Rat.mul_zero, Rat.add_zero]
  | true =>
    simp only [↓reduceIte]
    have hp := r_ml (ratPosPart_convex (a := β₁ j) (b := β₂ j) ht0 ht1) (P.hlamPos j)
    have hn := r_ml (ratNegPart_convex (a := β₁ j) (b := β₂ j) ht0 ht1) (P.hlamNeg j)
    have hsum := r_add_le hp hn
    rw [Rat.mul_add, Rat.mul_add] at hsum
    rw [Rat.mul_add, Rat.mul_add]
    rwa [show P.lamPos j * ((1 - t) * ratPosPart (β₁ j)) + P.lamPos j * (t * ratPosPart (β₂ j)) +
          (P.lamNeg j * ((1 - t) * ratNegPart (β₁ j)) + P.lamNeg j * (t * ratNegPart (β₂ j))) =
        (1 - t) * (P.lamPos j * ratPosPart (β₁ j)) + (1 - t) * (P.lamNeg j * ratNegPart (β₁ j)) +
          (t * (P.lamPos j * ratPosPart (β₂ j)) + t * (P.lamNeg j * ratNegPart (β₂ j))) by
      ac_rfl] at hsum

public theorem pwqLeafBoxFeas_convex (P : UnifiedProb) (S : Fin P.p → Bool)
    {β₁ β₂ : RVec P.p} (h₁ : PwqLeafBoxFeas P S β₁) (h₂ : PwqLeafBoxFeas P S β₂)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    PwqLeafBoxFeas P S (fun j => (1 - t) * β₁ j + t * β₂ j) := by
  have h1t := r_sub_nn ht1
  refine ⟨fun j hSj => ⟨?_, ?_⟩, supportedOn_convex_comb h₁.2 h₂.2 t⟩
  · cases hlo : P.lo j with
    | none => trivial
    | some l =>
      have hl1 : l ≤ β₁ j := by have := (h₁.1 j hSj).1; rwa [hlo] at this
      have hl2 : l ≤ β₂ j := by have := (h₂.1 j hSj).1; rwa [hlo] at this
      change l ≤ (1 - t) * β₁ j + t * β₂ j
      have h := r_add_le (r_ml hl1 h1t) (r_ml hl2 ht0)
      rwa [← Rat.add_mul, r_sub_add_cancel, Rat.one_mul] at h
  · cases hhi : P.hi j with
    | none => trivial
    | some h =>
      have hh1 : β₁ j ≤ h := by have := (h₁.1 j hSj).2; rwa [hhi] at this
      have hh2 : β₂ j ≤ h := by have := (h₂.1 j hSj).2; rwa [hhi] at this
      change (1 - t) * β₁ j + t * β₂ j ≤ h
      have hsum := r_add_le (r_ml hh1 h1t) (r_ml hh2 ht0)
      rwa [← Rat.add_mul, r_sub_add_cancel, Rat.one_mul] at hsum

/-- **First-Order Variational Optimality at a Leaf Minimizer `β*` (`ℚ`-pure, zero calculus):** -/
public theorem pwq_leaf_opt_vi (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {βstar β : RVec P.p}
    (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) :
    0 ≤ dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
      (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) := by
  let ρ_max : Rat := finSum (fun j : Fin P.p => P.rho j)
  have hρMax : ∀ j : Fin P.p, S j = true → P.rho j ≤ ρ_max := fun j _ =>
    finSum_le_of_nonneg_single P.hrho j
  let L := pwqLeafLipExact P ch S ρ_max
  have hLnn : 0 ≤ L := r_an
    (finSum_nonneg fun i => r_mn (r_tr (hValid i).1 (r_max_ge_l _ _))
      (finSum_nonneg fun j => by cases S j <;> simp [ratSq_nonneg]))
    (finSum_nonneg P.hrho)
  let A := dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
    (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar)
  let B := (1 / 2) * L * normSq (vecSub β βstar)
  have hBnn : 0 ≤ B := r_mn (r_mn r_half_nn hLnn) (normSq_nonneg _)
  have hineq : ∀ t : Rat, 0 < t → t ≤ 1 → 0 ≤ A + t * B := fun t ht0 ht1 => by
    let βt : RVec P.p := fun j => (1 - t) * βstar j + t * β j
    have hfeas : PwqLeafBoxFeas P S βt := pwqLeafBoxFeas_convex P S hstar hβ (Rat.le_of_lt ht0) ht1
    have hdiff_eq : vecSub βt βstar = vecScale t (vecSub β βstar) := funext fun j => by
      unfold vecSub vecScale; dsimp only [βt]; rw [r_sub_mul, Rat.one_mul, r_mul_sub]
      simp only [Rat.sub_eq_add_neg]
      rw [show βstar j + -(t * βstar j) + t * β j + -βstar j =
          (βstar j + -βstar j) + (t * β j + -(t * βstar j)) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    have hdot_t : dot (pwqLeafSmoothGrad P ch S βstar) (vecSub βt βstar) =
        t * dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) := by
      rw [hdiff_eq]; unfold dot vecScale; rw [← finSum_mul_left]
      exact finSum_congr fun j => by ac_rfl
    have hns_t : normSq (vecSub βt βstar) = ratSq t * normSq (vecSub β βstar) := by
      rw [hdiff_eq]; unfold normSq vecScale; rw [← finSum_mul_left]
      exact finSum_congr fun j => by unfold ratSq; ac_rfl
    have hsm := pwqLeafSmooth_smooth_exact_le P ch hValid S hρMax hstar.2 hfeas.2
    rw [hdot_t, hns_t] at hsm
    have hcvx := pwqLeafNonSmooth_convex P S βstar β (Rat.le_of_lt ht0) ht1
    have hopt := hmin βt hfeas
    rw [pwqLeafObj_eq_smooth_add_nonSmooth, pwqLeafObj_eq_smooth_add_nonSmooth] at hopt
    have hsub := r_sub_nn (r_tr hopt (r_add_le hsm hcvx))
    have hrew : pwqLeafSmooth P ch S βstar +
          t * dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
          (1 / 2) * L * (ratSq t * normSq (vecSub β βstar)) +
          ((1 - t) * pwqLeafNonSmooth P S βstar + t * pwqLeafNonSmooth P S β) -
          (pwqLeafSmooth P ch S βstar + pwqLeafNonSmooth P S βstar) = t * (A + t * B) := by
      dsimp only [A, B]; unfold ratSq
      rw [r_sub_mul, Rat.one_mul, Rat.mul_add t, Rat.mul_add t, r_mul_sub t]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show pwqLeafSmooth P ch S βstar +
            t * dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
            (1 / 2) * L * (t * t * normSq (vecSub β βstar)) +
            (pwqLeafNonSmooth P S βstar + -(t * pwqLeafNonSmooth P S βstar) +
              t * pwqLeafNonSmooth P S β) +
            (-pwqLeafSmooth P ch S βstar + -pwqLeafNonSmooth P S βstar) =
          (pwqLeafSmooth P ch S βstar + -pwqLeafSmooth P ch S βstar) +
            (pwqLeafNonSmooth P S βstar + -pwqLeafNonSmooth P S βstar) +
            (t * dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
              (t * pwqLeafNonSmooth P S β + -(t * pwqLeafNonSmooth P S βstar)) +
              t * (t * ((1 / 2) * L * normSq (vecSub β βstar)))) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
    rw [hrew] at hsub
    by_cases hA : 0 ≤ A + t * B
    · exact hA
    · exfalso
      have hneg : 0 < -(A + t * B) := by
        have hlt := Rat.neg_lt_neg (r_lt_of_not_le hA); rwa [Rat.neg_zero] at hlt
      have hm := rat_mul_pos ht0 hneg; rw [Rat.mul_neg] at hm
      exact r_not_le hm (by have h := Rat.neg_le_neg hsub; rwa [Rat.neg_zero] at h)
  by_cases hA : 0 ≤ A
  · exact hA
  · exfalso
    have hnegA : 0 < -A := by
      have hlt := Rat.neg_lt_neg (r_lt_of_not_le hA); rwa [Rat.neg_zero] at hlt
    by_cases hB0 : B = 0
    · have h1 := hineq 1 (by decide) Rat.le_refl
      rw [hB0, Rat.mul_zero, Rat.add_zero] at h1; exact hA h1
    · have hBpos : 0 < B := r_lt_of_not_le fun hle => hB0 (Rat.le_antisymm hle hBnn)
      have h2Bpos : 0 < 2 * B := rat_mul_pos (by decide) hBpos
      let t := min 1 ((-A) / (2 * B))
      have ht0 : 0 < t := by
        dsimp only [t]; change 0 < if (1 : Rat) ≤ (-A) / (2 * B) then 1 else (-A) / (2 * B)
        split
        · decide
        · exact rat_div_pos hnegA h2Bpos
      have htB : t * B ≤ (-A) / 2 := by
        have hm := r_mr (r_min_le_r (1 : Rat) ((-A) / (2 * B))) (Rat.le_of_lt hBpos)
        rwa [show (-A) / (2 * B) * B = (-A) / 2 by
          refine r_eq_of_mul_right (by decide : (2 : Rat) ≠ 0) ?_
          rw [r_div_two_mul_two, show (-A) / (2 * B) * B * 2 = (-A) / (2 * B) * (2 * B) by ac_rfl,
            r_div_mul_cancel (r_ne_gt h2Bpos)]] at hm
      have h2 := r_tr (hineq t ht0 (r_min_le_l 1 _)) (r_al htB)
      have hhalf : A + (-A) / 2 = A / 2 := by
        refine r_eq_of_mul_right (by decide : (2 : Rat) ≠ 0) ?_
        rw [Rat.add_mul, r_div_two_mul_two, r_div_two_mul_two, Rat.mul_comm A 2, r_two_mul,
          Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hhalf] at h2
      have hm2 := r_mr h2 (by decide : (0 : Rat) ≤ 2)
      rw [Rat.zero_mul, r_div_two_mul_two] at hm2; exact hA hm2

/-- **Coordinate-Wise Optimality Inequality at a Leaf Minimizer `β*`:** -/
public theorem pwq_leaf_opt_coord_vi (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {βstar : RVec P.p}
    (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    {j : Fin P.p} (hj : S j = true) {z : Rat} (hlo : loSat (P.lo j) z) (hhi : hiSat (P.hi j) z) :
    P.xtVec (pwqNatDual P ch βstar) j * (z - βstar j) + (P.rho j / 2) * ratSq (z - βstar j) ≤
      P.penCoord j z - P.penCoord j (βstar j) := by
  let γ := setCoord βstar j z
  have hγ : PwqLeafBoxFeas P S γ := by
    refine ⟨fun k hSk => ?_, fun k hk => ?_⟩
    · dsimp only [γ]; unfold setCoord
      by_cases hkj : k = j
      · subst hkj; simp [hlo, hhi]
      · simp [hkj, hstar.1 k hSk]
    · dsimp only [γ]; unfold setCoord
      have hkj : k ≠ j := fun heq => by subst heq; rw [hj] at hk; cases hk
      simp [hkj, hstar.2 k hk]
  have hvi := pwq_leaf_opt_vi P ch hValid S hstar hmin hγ
  have hdot : dot (pwqLeafSmoothGrad P ch S βstar) (vecSub γ βstar) =
      (P.rho j * βstar j - P.xtVec (pwqNatDual P ch βstar) j) * (z - βstar j) := by
    unfold dot vecSub
    rw [finSum_congr (g := fun k => if k = j then
          (P.rho j * βstar j - P.xtVec (pwqNatDual P ch βstar) j) * (z - βstar j) else 0)
        fun k => by
          by_cases hkj : k = j
          · subst hkj; dsimp only [γ]; unfold setCoord pwqLeafSmoothGrad; simp [hj]
          · dsimp only [γ]; unfold setCoord; simp [hkj, Rat.sub_self, Rat.mul_zero],
      finSum_ite_eq]
  have hns : pwqLeafNonSmooth P S γ - pwqLeafNonSmooth P S βstar =
      (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
      (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j)) := by
    unfold pwqLeafNonSmooth; rw [← finSum_sub]
    rw [finSum_congr (g := fun k => if k = j then
          (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j)) else 0)
        fun k => by
          by_cases hkj : k = j
          · subst hkj; dsimp only [γ]; unfold setCoord; simp [hj]
          · dsimp only [γ]; unfold setCoord; simp [hkj, Rat.sub_self],
      finSum_ite_eq]
  rw [hdot, hns] at hvi
  have hq : (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq (βstar j) =
      P.rho j * βstar j * (z - βstar j) + (P.rho j / 2) * ratSq (z - βstar j) := by
    rw [r_quad_taylor (P.rho j) (βstar j) z]; simp only [Rat.sub_eq_add_neg]
    rw [show (P.rho j / 2) * ratSq (βstar j) + P.rho j * βstar j * (z + -βstar j) +
          (P.rho j / 2) * ratSq (z + -βstar j) + -((P.rho j / 2) * ratSq (βstar j)) =
        ((P.rho j / 2) * ratSq (βstar j) + -((P.rho j / 2) * ratSq (βstar j))) +
          (P.rho j * βstar j * (z + -βstar j) + (P.rho j / 2) * ratSq (z + -βstar j)) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  apply r_le_of_sub_nn
  unfold UnifiedProb.penCoord
  have hid : (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z + (P.rho j / 2) * ratSq z) -
        (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j) +
          (P.rho j / 2) * ratSq (βstar j)) -
        (P.xtVec (pwqNatDual P ch βstar) j * (z - βstar j) +
          (P.rho j / 2) * ratSq (z - βstar j)) =
      (P.rho j * βstar j - P.xtVec (pwqNatDual P ch βstar) j) * (z - βstar j) +
        ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j))) := by
    have hsplit : (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
          (P.rho j / 2) * ratSq z) -
          (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j) +
            (P.rho j / 2) * ratSq (βstar j)) =
        ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart (βstar j) + P.lamNeg j * ratNegPart (βstar j))) +
        ((P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq (βstar j)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [hsplit, hq, r_sub_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
          (-(P.lamPos j * ratPosPart (βstar j)) + -(P.lamNeg j * ratNegPart (βstar j))) +
          (P.rho j * βstar j * (z + -βstar j) + (P.rho j / 2) * ratSq (z + -βstar j)) +
          (-(P.xtVec (pwqNatDual P ch βstar) j * (z + -βstar j)) +
            -((P.rho j / 2) * ratSq (z + -βstar j))) =
        ((P.rho j / 2) * ratSq (z + -βstar j) + -((P.rho j / 2) * ratSq (z + -βstar j))) +
          (P.rho j * βstar j * (z + -βstar j) +
            -(P.xtVec (pwqNatDual P ch βstar) j * (z + -βstar j)) +
            (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z +
              (-(P.lamPos j * ratPosPart (βstar j)) + -(P.lamNeg j * ratNegPart (βstar j))))) by
          ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  rw [hid]; exact hvi

/-- **Headline Theorem — Unified PWQ Leaf Quadratic Growth (`pwq_leaf_quadratic_growth`):** -/
public theorem pwq_leaf_quadratic_growth (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {ρ_min μ_quad : Rat}
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    {βstar β : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) (hRsc : PwqLeafUnclippedRsc P ch βstar β μ_quad) :
    ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) ≤
      pwqLeafObj P ch S β - pwqLeafObj P ch S βstar := by
  have hsc := pwqLeafSmooth_strong_convex P ch hValid S hρMin hstar.2 hβ.2 hRsc
  have hvi := pwq_leaf_opt_vi P ch hValid S hstar hmin hβ
  rw [pwqLeafObj_eq_smooth_add_nonSmooth, pwqLeafObj_eq_smooth_add_nonSmooth]
  have hsm_sub : dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
      ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) ≤
      pwqLeafSmooth P ch S β - pwqLeafSmooth P ch S βstar := by
    apply r_le_sub_iff.mpr
    rwa [show dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
          ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) + pwqLeafSmooth P ch S βstar =
        pwqLeafSmooth P ch S βstar + dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
          ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) by ac_rfl]
  have hsum := r_add_le hsm_sub
    (Rat.le_refl (a := pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar))
  have hrew : dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
        ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) +
        (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) =
      (dot (pwqLeafSmoothGrad P ch S βstar) (vecSub β βstar) +
        (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar)) +
        ((ρ_min + μ_quad) / 2) * normSq (vecSub β βstar) := by ac_rfl
  have hobj_sub : (pwqLeafSmooth P ch S β - pwqLeafSmooth P ch S βstar) +
      (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) =
      (pwqLeafSmooth P ch S β + pwqLeafNonSmooth P S β) -
        (pwqLeafSmooth P ch S βstar + pwqLeafNonSmooth P S βstar) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rw [hrew, hobj_sub] at hsum
  exact r_tr (r_le_add_l hvi) hsum

/-- **Global Dual-Witness Co-Coercivity at Leaf Minimizer (`‖θ(β) - θ(β*)‖₂² ≤ 2 W_max h(β)`):** -/
public theorem pwq_leaf_cocoercive_natDual (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {W_max : Rat}
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    {βstar β : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) :
    normSq (vecSub (pwqNatDual P ch β) (pwqNatDual P ch βstar)) ≤
      2 * W_max * (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
  have hbreg : normSq (vecSub (pwqNatDual P ch β) (pwqNatDual P ch βstar)) ≤
      2 * W_max * (pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar) -
        dot (pwqDataFitGrad P ch βstar) (vecSub β βstar)) := by
    rw [← pwqDataFit_grad_dot_eq]; unfold normSq vecSub pwqDataFit
    rw [← finSum_sub, ← finSum_sub, ← finSum_mul_left]
    refine finSum_le fun i => ?_
    have hc := pwqPointLoss_cocoercive (hValid i) (P.res βstar i) (P.res β i)
    have hnn : 0 ≤ pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i) -
        pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res βstar i) -
        pwqNatDual P ch βstar i * (P.res β i - P.res βstar i) := by
      have hs := pwqPointLoss_subgrad_le (hValid i) (P.res βstar i) (P.res β i)
      have h1 := r_sub_nn hs
      rwa [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg] at h1
    exact r_tr hc (r_mr (r_ml (hW i) (by decide : (0 : Rat) ≤ 2)) hnn)
  have hvi := pwq_leaf_opt_vi P ch hValid S hstar hmin hβ
  have hpen_ge : -dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) ≤
      finSum (fun j : Fin P.p => if S j then P.penCoord j (β j) else 0) -
      finSum (fun j : Fin P.p => if S j then P.penCoord j (βstar j) else 0) := by
    have hq_nn : 0 ≤ finSum (fun j : Fin P.p =>
        if S j then (P.rho j / 2) * ratSq (β j - βstar j) else 0) :=
      finSum_nonneg fun j => by
        cases S j with
        | false => exact Rat.le_refl
        | true => exact r_mn (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
    have hdot_sp := pwqLeafSmoothGrad_dot_split P ch S (supportedOn_vecSub hβ.2 hstar.2)
    have hpen_id : finSum (fun j : Fin P.p => if S j then P.penCoord j (β j) else 0) -
        finSum (fun j : Fin P.p => if S j then P.penCoord j (βstar j) else 0) =
        (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) +
        finSum (fun j : Fin P.p => if S j then P.rho j * βstar j * (β j - βstar j) else 0) +
        finSum (fun j : Fin P.p => if S j then (P.rho j / 2) * ratSq (β j - βstar j) else 0) := by
      unfold pwqLeafNonSmooth UnifiedProb.penCoord
      rw [← finSum_sub, ← finSum_sub, ← finSum_add, ← finSum_add]
      refine finSum_congr fun j => ?_
      cases S j with
      | false => simp [Rat.sub_self, Rat.add_zero]
      | true =>
        simp only [↓reduceIte]; rw [r_quad_taylor (P.rho j) (βstar j) (β j)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
              ((P.rho j / 2) * ratSq (βstar j) + P.rho j * βstar j * (β j + -βstar j) +
                (P.rho j / 2) * ratSq (β j + -βstar j)) +
              (-(P.lamPos j * ratPosPart (βstar j)) + -(P.lamNeg j * ratNegPart (βstar j)) +
                -((P.rho j / 2) * ratSq (βstar j))) =
            ((P.rho j / 2) * ratSq (βstar j) + -((P.rho j / 2) * ratSq (βstar j))) +
              (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
                (-(P.lamPos j * ratPosPart (βstar j)) + -(P.lamNeg j * ratNegPart (βstar j))) +
                P.rho j * βstar j * (β j + -βstar j) +
                (P.rho j / 2) * ratSq (β j + -βstar j)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
    rw [hdot_sp] at hvi; rw [hpen_id]
    have h1 := r_add_le hvi hq_nn; rw [Rat.zero_add] at h1
    have h2 := r_ar (c := -dot (pwqDataFitGrad P ch βstar) (vecSub β βstar)) h1
    rwa [Rat.zero_add,
      show finSum (fun j => if S j then P.rho j * βstar j * (β j - βstar j) else 0) +
            dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) +
            (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) +
            finSum (fun j => if S j then P.rho j / 2 * ratSq (β j - βstar j) else 0) +
            -dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) =
          (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) +
            finSum (fun j => if S j then P.rho j * βstar j * (β j - βstar j) else 0) +
            finSum (fun j => if S j then P.rho j / 2 * ratSq (β j - βstar j) else 0) by
        rw [show finSum (fun j => if S j then P.rho j * βstar j * (β j - βstar j) else 0) +
              dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) +
              (pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) +
              finSum (fun j => if S j then P.rho j / 2 * ratSq (β j - βstar j) else 0) +
              -dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) =
            (dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) +
              -dot (pwqDataFitGrad P ch βstar) (vecSub β βstar)) +
            ((pwqLeafNonSmooth P S β - pwqLeafNonSmooth P S βstar) +
              finSum (fun j => if S j then P.rho j * βstar j * (β j - βstar j) else 0) +
              finSum (fun j => if S j then P.rho j / 2 * ratSq (β j - βstar j) else 0)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at h2
  have hWnn : 0 ≤ W_max := by
    have h0 : Fin P.n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.hn.1⟩
    exact r_tr (r_tr (hValid h0).1 (r_max_ge_l _ _)) (hW h0)
  have hobj_ge : pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar) -
      dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) ≤
      pwqLeafObj P ch S β - pwqLeafObj P ch S βstar := by
    unfold pwqLeafObj
    rw [show pwqDataFit ch (P.res β) + finSum (fun j => if S j then P.penCoord j (β j) else 0) -
          (pwqDataFit ch (P.res βstar) +
            finSum (fun j => if S j then P.penCoord j (βstar j) else 0)) =
        (pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar)) +
          (finSum (fun j => if S j then P.penCoord j (β j) else 0) -
            finSum (fun j => if S j then P.penCoord j (βstar j) else 0)) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
      Rat.sub_eq_add_neg (pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar))]
    exact r_al hpen_ge
  exact r_tr hbreg (r_ml hobj_ge (r_mn (by decide) hWnn))

end LeafCalculus

/-! ## 2. Closed-Form Proximal-Gradient Step & Exact 3-Point Inequality -/

section ProxCore

public theorem pwqOptClamp_sat {lo hi : Option Rat} (hb : optBoundLe lo hi = true) (x : Rat) :
    loSat lo (pwqOptClamp lo hi x) ∧ hiSat hi (pwqOptClamp lo hi x) := by
  unfold pwqOptClamp
  cases lo with
  | none =>
    dsimp only; cases hi with
    | none => exact ⟨trivial, trivial⟩
    | some h =>
      refine ⟨trivial, ?_⟩; dsimp only; unfold hiSat
      by_cases hx : h < x
      · simp [hx]
      · simp [hx, r_le_of_not_lt hx]
  | some l =>
    dsimp only; cases hi with
    | none =>
      refine ⟨?_, trivial⟩; unfold loSat
      by_cases hx : x < l
      · simp [hx]
      · simp [hx, r_le_of_not_lt hx]
    | some h =>
      have hlh : l ≤ h := of_decide_eq_true (by simpa [optBoundLe] using hb)
      dsimp only; unfold loSat hiSat
      by_cases hxl : x < l
      · have hnot : ¬(h < l) := fun hlt => r_not_le hlt hlh
        simp [hxl, hnot, hlh]
      · have hlx : l ≤ x := r_le_of_not_lt hxl
        by_cases hhx : h < x
        · simp [hxl, hhx, hlh]
        · simp [hxl, hhx, hlx, r_le_of_not_lt hhx]

public theorem pwqProxStep_feas (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (L : Rat) (β : RVec P.p) : PwqLeafBoxFeas P S (pwqProxStep P ch S L β) := by
  refine ⟨fun j hSj => ?_, fun j hSj => by unfold pwqProxStep; simp [hSj]⟩
  unfold pwqProxStep; simp only [hSj, ↓reduceIte]; exact pwqOptClamp_sat (P.hbox j) _

/-- **1D Box-Constrained Asymmetric Elastic-Net Proximal Optimality Inequality:**
Reused both for `pwqProxStep` 3-point inequality and exact finite-box coordinate conjugate! -/
public theorem prox1d_subgrad_opt {L lamPos lamNeg : Rat} {lo hi : Option Rat}
    (hL : 0 < L) (hlp : 0 ≤ lamPos) (hln : 0 ≤ lamNeg) (hb : optBoundLe lo hi = true)
    (u z : Rat) (hlo : loSat lo z) (hhi : hiSat hi z) :
    let zStar := pwqOptClamp lo hi (ratSoftAsym lamPos lamNeg u / L)
    0 ≤ (L * zStar - u) * (z - zStar) +
      ((lamPos * ratPosPart z + lamNeg * ratNegPart z) -
        (lamPos * ratPosPart zStar + lamNeg * ratNegPart zStar)) := by
  intro zStar
  let z0 := ratSoftAsym lamPos lamNeg u / L
  have hLne := r_ne_gt hL
  have hbase : ∀ x : Rat, 0 ≤ (L * z0 - u) * (x - z0) +
      ((lamPos * ratPosPart x + lamNeg * ratNegPart x) -
        (lamPos * ratPosPart z0 + lamNeg * ratNegPart z0)) := fun x => by
    dsimp only [z0]; unfold ratSoftAsym
    by_cases hp : lamPos < u
    · simp only [hp, ↓reduceIte]
      have hzPos : 0 ≤ (u - lamPos) / L := rat_div_nonneg (Rat.le_of_lt (r_sub_pos hp)) hL
      have hpz : ratPosPart ((u - lamPos) / L) = (u - lamPos) / L := by
        unfold ratPosPart; simp [hzPos]
      have hnz : ratNegPart ((u - lamPos) / L) = 0 := by
        unfold ratNegPart; by_cases h0 : (u - lamPos) / L ≤ 0
        · simp [Rat.le_antisymm h0 hzPos]
        · simp [h0]
      have hLz : L * ((u - lamPos) / L) - u = -lamPos := by
        rw [r_mul_div_cancel hLne]; simp only [Rat.sub_eq_add_neg]
        rw [show u + -lamPos + -u = (u + -u) + -lamPos by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
      rw [hLz, hpz, hnz, Rat.mul_zero, Rat.add_zero]
      have hpx : ratPosPart x - x = ratNegPart x := by
        have hx := r_posPart_sub_negPart x
        calc ratPosPart x - x = ratPosPart x - (ratPosPart x - ratNegPart x) := by rw [hx]
          _ = ratNegPart x := by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show ratPosPart x + (-ratPosPart x + ratNegPart x) =
                (ratPosPart x + -ratPosPart x) + ratNegPart x by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]
      have hid : -lamPos * (x - (u - lamPos) / L) +
            (lamPos * ratPosPart x + lamNeg * ratNegPart x - lamPos * ((u - lamPos) / L)) =
          (lamPos + lamNeg) * ratNegPart x := by
        rw [Rat.add_mul, ← hpx, r_mul_sub lamPos, r_mul_sub (-lamPos), Rat.neg_mul, Rat.neg_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
        rw [show -(lamPos * x) + lamPos * ((u + -lamPos) / L) +
              (lamPos * ratPosPart x + lamNeg * (ratPosPart x + -x) +
                -(lamPos * ((u + -lamPos) / L))) =
            (lamPos * ((u + -lamPos) / L) + -(lamPos * ((u + -lamPos) / L))) +
              (lamPos * ratPosPart x + -(lamPos * x) + lamNeg * (ratPosPart x + -x)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [hid]; exact r_mn (r_an hlp hln) (r_negPart_nn x)
    · simp only [hp, ↓reduceIte]
      by_cases hn : u < -lamNeg
      · simp only [hn, ↓reduceIte]
        have huNeg : u + lamNeg ≤ 0 := by
          have h := r_ar (c := lamNeg) (Rat.le_of_lt hn); rwa [Rat.neg_add_cancel] at h
        have hzNeg : (u + lamNeg) / L ≤ 0 := by
          have h := rat_div_le_div_of_nonneg_right huNeg hL
          rwa [show (0 : Rat) / L = 0 by rw [Rat.div_def, Rat.zero_mul]] at h
        have hpz : ratPosPart ((u + lamNeg) / L) = 0 := by
          unfold ratPosPart; by_cases h0 : 0 ≤ (u + lamNeg) / L
          · simp [Rat.le_antisymm hzNeg h0]
          · simp [h0]
        have hnz : ratNegPart ((u + lamNeg) / L) = -((u + lamNeg) / L) := by
          unfold ratNegPart; simp [hzNeg]
        have hLz : L * ((u + lamNeg) / L) - u = lamNeg := by
          rw [r_mul_div_cancel hLne]; simp only [Rat.sub_eq_add_neg]
          rw [show u + lamNeg + -u = (u + -u) + lamNeg by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
        rw [hLz, hpz, hnz, Rat.mul_zero, Rat.zero_add, Rat.mul_neg]
        have hnx : x + ratNegPart x = ratPosPart x := by
          calc x + ratNegPart x = (ratPosPart x - ratNegPart x) + ratNegPart x := by
                rw [r_posPart_sub_negPart]
            _ = ratPosPart x := r_sub_add_cancel _ _
        have hid : lamNeg * (x - (u + lamNeg) / L) +
              (lamPos * ratPosPart x + lamNeg * ratNegPart x - -(lamNeg * ((u + lamNeg) / L))) =
            (lamPos + lamNeg) * ratPosPart x := by
          rw [Rat.add_mul, r_mul_sub lamNeg,
            show lamNeg * ratPosPart x = lamNeg * (x + ratNegPart x) by rw [hnx], Rat.mul_add]
          simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
          rw [show lamNeg * x + -(lamNeg * ((u + lamNeg) / L)) +
                (lamPos * ratPosPart x + lamNeg * ratNegPart x + lamNeg * ((u + lamNeg) / L)) =
              (-(lamNeg * ((u + lamNeg) / L)) + lamNeg * ((u + lamNeg) / L)) +
                (lamPos * ratPosPart x + (lamNeg * x + lamNeg * ratNegPart x)) by ac_rfl,
            Rat.neg_add_cancel, Rat.zero_add]
        rw [hid]; exact r_mn (r_an hlp hln) (r_posPart_nn x)
      · simp only [hn, ↓reduceIte]
        have h0div : (0 : Rat) / L = 0 := by rw [Rat.div_def, Rat.zero_mul]
        have hp0 : ratPosPart 0 = 0 := by unfold ratPosPart; simp
        have hn0 : ratNegPart 0 = 0 := by unfold ratNegPart; simp [Rat.neg_zero]
        rw [h0div, Rat.mul_zero, r_sub_zero, hp0, hn0, Rat.mul_zero, Rat.mul_zero, Rat.add_zero,
          r_sub_zero, Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.neg_mul]
        have hid : -(u * x) + (lamPos * ratPosPart x + lamNeg * ratNegPart x) =
            (lamPos - u) * ratPosPart x + (lamNeg + u) * ratNegPart x := by
          have hux : u * x = u * ratPosPart x - u * ratNegPart x := by
            rw [← r_mul_sub, r_posPart_sub_negPart]
          rw [hux, r_sub_mul, Rat.add_mul]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
        rw [hid]
        have h1 : 0 ≤ lamPos - u := r_sub_nn (r_le_of_not_lt hp)
        have h2 : 0 ≤ lamNeg + u := by
          have h := r_al (c := lamNeg) (r_le_of_not_lt hn); rwa [Rat.add_neg_cancel] at h
        exact r_an (r_mn h1 (r_posPart_nn x)) (r_mn h2 (r_negPart_nn x))
  have hcase : zStar = z0 ∨ (z0 < zStar ∧ zStar ≤ z) ∨ (z ≤ zStar ∧ zStar < z0) := by
    dsimp only [zStar, z0]; unfold pwqOptClamp
    cases hloE : lo with
    | none =>
      dsimp only; cases hhiE : hi with
      | none => exact Or.inl rfl
      | some h =>
        dsimp only; by_cases hh : h < z0
        · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨by rw [hhiE] at hhi; exact hhi, hh⟩)
        · rw [ite_eq_right hh]; exact Or.inl rfl
    | some l =>
      dsimp only; cases hhiE : hi with
      | none =>
        dsimp only; by_cases hl : z0 < l
        · rw [ite_eq_left hl]; exact Or.inr (Or.inl ⟨hl, by rw [hloE] at hlo; exact hlo⟩)
        · rw [ite_eq_right hl]; exact Or.inl rfl
      | some h =>
        have hlh : l ≤ h := of_decide_eq_true
          (by rw [hloE, hhiE] at hb; simpa [optBoundLe] using hb)
        dsimp only; by_cases hl : z0 < l
        · have hnh : ¬(h < l) := fun hlt => r_not_le hlt hlh
          rw [ite_eq_left hl, ite_eq_right hnh]
          exact Or.inr (Or.inl ⟨hl, by rw [hloE] at hlo; exact hlo⟩)
        · rw [ite_eq_right hl]; by_cases hh : h < z0
          · rw [ite_eq_left hh]; exact Or.inr (Or.inr ⟨by rw [hhiE] at hhi; exact hhi, hh⟩)
          · rw [ite_eq_right hh]; exact Or.inl rfl
  rcases hcase with heq | ⟨hlt, hle⟩ | ⟨hle, hlt⟩
  · rw [heq]; exact hbase z
  · by_cases hzz : z = zStar
    · subst hzz; rw [Rat.sub_self, Rat.mul_zero, Rat.sub_self, Rat.add_zero]; exact Rat.le_refl
    · have hdzPos : 0 < z - zStar :=
        r_sub_pos (r_lt_of_not_le fun h => hzz (Rat.le_antisymm h hle))
      have hd0Pos : 0 < zStar - z0 := r_sub_pos hlt
      have htotPos : 0 < z - z0 := r_sub_pos (r_lt_le hlt hle)
      let t := (zStar - z0) / (z - z0)
      have ht0 : 0 ≤ t := rat_div_nonneg (Rat.le_of_lt hd0Pos) htotPos
      have ht1 : t ≤ 1 := (rat_div_le_iff htotPos).mpr (by
        rw [Rat.one_mul]; exact r_sub_le hle Rat.le_refl)
      have h1mt : 1 - t = (z - zStar) / (z - z0) := by
        refine r_eq_of_mul_right (r_ne_gt htotPos) ?_
        rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel (r_ne_gt htotPos),
          r_div_mul_cancel (r_ne_gt htotPos)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show z + -z0 + (-zStar + z0) = (-z0 + z0) + (z + -zStar) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]
      have hcomb_z : (1 - t) * z0 + t * z = zStar := by
        refine r_eq_of_mul_right (r_ne_gt htotPos) ?_
        rw [Rat.add_mul, h1mt, show (z - zStar) / (z - z0) * z0 * (z - z0) =
            ((z - zStar) / (z - z0) * (z - z0)) * z0 by ac_rfl,
          show (zStar - z0) / (z - z0) * z * (z - z0) =
            ((zStar - z0) / (z - z0) * (z - z0)) * z by ac_rfl,
          r_div_mul_cancel (r_ne_gt htotPos), r_div_mul_cancel (r_ne_gt htotPos),
          r_sub_mul, r_sub_mul, r_mul_sub]
        simp only [Rat.sub_eq_add_neg]
        rw [show z * z0 + -(zStar * z0) + (zStar * z + -(z0 * z)) =
            (z * z0 + -(z0 * z)) + (zStar * z + -(zStar * z0)) by ac_rfl,
          Rat.mul_comm z0 z, Rat.add_neg_cancel, Rat.zero_add]
      let s : Rat → Rat := fun x => lamPos * ratPosPart x + lamNeg * ratNegPart x
      have hs_cvx : s zStar ≤ (1 - t) * s z0 + t * s z := by
        rw [← hcomb_z]
        have hp := r_ml (ratPosPart_convex (a := z0) (b := z) ht0 ht1) hlp
        have hn := r_ml (ratNegPart_convex (a := z0) (b := z) ht0 ht1) hln
        have hsum := r_add_le hp hn
        rw [Rat.mul_add, Rat.mul_add] at hsum; dsimp only [s]; rw [Rat.mul_add, Rat.mul_add]
        rwa [show lamPos * ((1 - t) * ratPosPart z0) + lamPos * (t * ratPosPart z) +
              (lamNeg * ((1 - t) * ratNegPart z0) + lamNeg * (t * ratNegPart z)) =
            (1 - t) * (lamPos * ratPosPart z0) + (1 - t) * (lamNeg * ratNegPart z0) +
              (t * (lamPos * ratPosPart z) + t * (lamNeg * ratNegPart z)) by ac_rfl] at hsum
      have hsec : (z - z0) * (s z - s zStar) ≥ (z - zStar) * (s z - s z0) := by
        have h1 := r_sub_le (Rat.le_refl (a := s z)) hs_cvx
        have h2 : s z - ((1 - t) * s z0 + t * s z) = (1 - t) * (s z - s z0) := by
          rw [r_mul_sub (1 - t), r_sub_mul 1 t (s z), Rat.one_mul]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
        rw [h2, h1mt] at h1
        have hm := r_ml h1 (Rat.le_of_lt htotPos)
        rwa [← Rat.mul_assoc, r_mul_div_cancel (r_ne_gt htotPos)] at hm
      have hslope : (L * z0 - u) * (z - zStar) + (s z - s zStar) ≥ 0 := by
        have hm1 := r_ml (hbase z) (Rat.le_of_lt hdzPos)
        rw [Rat.mul_zero, Rat.mul_add] at hm1
        have hcomb := r_tr hm1 (r_al hsec)
        have hfac : (z - zStar) * ((L * z0 - u) * (z - z0)) + (z - z0) * (s z - s zStar) =
            (z - z0) * ((L * z0 - u) * (z - zStar) + (s z - s zStar)) := by
          rw [Rat.mul_add]; ac_rfl
        rw [hfac] at hcomb
        have hd := rat_div_le_div_of_nonneg_right hcomb htotPos
        rwa [Rat.div_def 0, Rat.zero_mul, Rat.mul_comm (z - z0),
          Rat.mul_div_cancel (r_ne_gt htotPos)] at hd
      have hextra : 0 ≤ (L * (zStar - z0)) * (z - zStar) :=
        r_mn (r_mn (Rat.le_of_lt hL) (Rat.le_of_lt hd0Pos)) (Rat.le_of_lt hdzPos)
      have htot := r_an hslope hextra
      rwa [show (L * z0 - u) * (z - zStar) + (s z - s zStar) + L * (zStar - z0) * (z - zStar) =
          (L * zStar - u) * (z - zStar) + (s z - s zStar) by
        rw [r_mul_sub L, r_sub_mul, r_sub_mul, r_sub_mul]
        simp only [Rat.sub_eq_add_neg]
        rw [show L * z0 * (z + -zStar) + -(u * (z + -zStar)) + (s z + -s zStar) +
              (L * zStar * (z + -zStar) + -(L * z0 * (z + -zStar))) =
            (L * z0 * (z + -zStar) + -(L * z0 * (z + -zStar))) +
              (L * zStar * (z + -zStar) + -(u * (z + -zStar)) + (s z + -s zStar)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at htot
  · by_cases hzz : z = zStar
    · subst hzz; rw [Rat.sub_self, Rat.mul_zero, Rat.sub_self, Rat.add_zero]; exact Rat.le_refl
    · have hdzPos : 0 < zStar - z :=
        r_sub_pos (r_lt_of_not_le fun h => hzz (Rat.le_antisymm hle h))
      have hd0Pos : 0 < z0 - zStar := r_sub_pos hlt
      have htotPos : 0 < z0 - z := r_sub_pos (r_le_lt hle hlt)
      let t := (z0 - zStar) / (z0 - z)
      have ht0 : 0 ≤ t := rat_div_nonneg (Rat.le_of_lt hd0Pos) htotPos
      have ht1 : t ≤ 1 := (rat_div_le_iff htotPos).mpr (by
        rw [Rat.one_mul]; exact r_sub_le Rat.le_refl hle)
      have h1mt : 1 - t = (zStar - z) / (z0 - z) := by
        refine r_eq_of_mul_right (r_ne_gt htotPos) ?_
        rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel (r_ne_gt htotPos),
          r_div_mul_cancel (r_ne_gt htotPos)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show z0 + -z + (-z0 + zStar) = (z0 + -z0) + (zStar + -z) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      have hcomb_z : (1 - t) * z0 + t * z = zStar := by
        refine r_eq_of_mul_right (r_ne_gt htotPos) ?_
        rw [Rat.add_mul, h1mt, show (zStar - z) / (z0 - z) * z0 * (z0 - z) =
            ((zStar - z) / (z0 - z) * (z0 - z)) * z0 by ac_rfl,
          show (z0 - zStar) / (z0 - z) * z * (z0 - z) =
            ((z0 - zStar) / (z0 - z) * (z0 - z)) * z by ac_rfl,
          r_div_mul_cancel (r_ne_gt htotPos), r_div_mul_cancel (r_ne_gt htotPos),
          r_sub_mul, r_sub_mul, r_mul_sub]
        simp only [Rat.sub_eq_add_neg]
        rw [show zStar * z0 + -(z * z0) + (z0 * z + -(zStar * z)) =
            (-(z * z0) + z0 * z) + (zStar * z0 + -(zStar * z)) by ac_rfl,
          Rat.mul_comm z0 z, Rat.neg_add_cancel, Rat.zero_add]
      let s : Rat → Rat := fun x => lamPos * ratPosPart x + lamNeg * ratNegPart x
      have hs_cvx : s zStar ≤ (1 - t) * s z0 + t * s z := by
        rw [← hcomb_z]
        have hp := r_ml (ratPosPart_convex (a := z0) (b := z) ht0 ht1) hlp
        have hn := r_ml (ratNegPart_convex (a := z0) (b := z) ht0 ht1) hln
        have hsum := r_add_le hp hn
        rw [Rat.mul_add, Rat.mul_add] at hsum; dsimp only [s]; rw [Rat.mul_add, Rat.mul_add]
        rwa [show lamPos * ((1 - t) * ratPosPart z0) + lamPos * (t * ratPosPart z) +
              (lamNeg * ((1 - t) * ratNegPart z0) + lamNeg * (t * ratNegPart z)) =
            (1 - t) * (lamPos * ratPosPart z0) + (1 - t) * (lamNeg * ratNegPart z0) +
              (t * (lamPos * ratPosPart z) + t * (lamNeg * ratNegPart z)) by ac_rfl] at hsum
      have hsec : (z0 - z) * (s z - s zStar) ≥ (zStar - z) * (s z - s z0) := by
        have h1 := r_sub_le (Rat.le_refl (a := s z)) hs_cvx
        have h2 : s z - ((1 - t) * s z0 + t * s z) = (1 - t) * (s z - s z0) := by
          rw [r_mul_sub (1 - t), r_sub_mul 1 t (s z), Rat.one_mul]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
        rw [h2, h1mt] at h1
        have hm := r_ml h1 (Rat.le_of_lt htotPos)
        rwa [← Rat.mul_assoc, r_mul_div_cancel (r_ne_gt htotPos)] at hm
      have hslope : (L * z0 - u) * (z - zStar) + (s z - s zStar) ≥ 0 := by
        have hm1 := r_ml (hbase z) (Rat.le_of_lt hdzPos)
        rw [Rat.mul_zero, Rat.mul_add] at hm1
        have hcomb := r_tr hm1 (r_al hsec)
        have hfac : (zStar - z) * ((L * z0 - u) * (z - z0)) + (z0 - z) * (s z - s zStar) =
            (z0 - z) * ((L * z0 - u) * (z - zStar) + (s z - s zStar)) := by
          rw [Rat.mul_add, show z - z0 = -(z0 - z) by rw [r_neg_sub],
            show z - zStar = -(zStar - z) by rw [r_neg_sub], Rat.mul_neg, Rat.mul_neg,
            Rat.mul_neg, Rat.mul_neg]; ac_rfl
        rw [hfac] at hcomb
        have hd := rat_div_le_div_of_nonneg_right hcomb htotPos
        rwa [Rat.div_def 0, Rat.zero_mul, Rat.mul_comm (z0 - z),
          Rat.mul_div_cancel (r_ne_gt htotPos)] at hd
      have hextra : 0 ≤ (L * (z0 - zStar)) * (zStar - z) :=
        r_mn (r_mn (Rat.le_of_lt hL) (Rat.le_of_lt hd0Pos)) (Rat.le_of_lt hdzPos)
      have htot := r_an hslope hextra
      rwa [show (L * z0 - u) * (z - zStar) + (s z - s zStar) + L * (z0 - zStar) * (zStar - z) =
          (L * zStar - u) * (z - zStar) + (s z - s zStar) by
        rw [show zStar - z = -(z - zStar) by rw [r_neg_sub], Rat.mul_neg,
          r_mul_sub L, r_sub_mul, r_sub_mul, r_sub_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show L * z0 * (z + -zStar) + -(u * (z + -zStar)) + (s z + -s zStar) +
              (-(L * z0 * (z + -zStar)) + L * zStar * (z + -zStar)) =
            (L * z0 * (z + -zStar) + -(L * z0 * (z + -zStar))) +
              (L * zStar * (z + -zStar) + -(u * (z + -zStar)) + (s z + -s zStar)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at htot

/-- **Exact Proximal-Model Optimality Bound on Fixed-Support PWQ Leaves:** -/
public theorem pwq_prox_model_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (S : Fin P.p → Bool) {L : Rat} (hL : 0 < L)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β γ : RVec P.p} (hβ : SupportedOn S β) (hγ : PwqLeafBoxFeas P S γ) :
    let βp := pwqProxStep P ch S L β
    pwqLeafObj P ch S βp ≤
      pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) +
        (L / 2) * normSq (vecSub γ β) - (L / 2) * normSq (vecSub βp γ) +
        pwqLeafNonSmooth P S γ := by
  intro βp
  have hβpF := pwqProxStep_feas P ch S L β
  have hsm := hSmooth β βp hβ hβpF.2
  have hopt : 0 ≤ finSum (fun j : Fin P.p =>
      if S j then
        (L * (βp j - β j) + pwqLeafSmoothGrad P ch S β j) * (γ j - βp j) +
          ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
            (P.lamPos j * ratPosPart (βp j) + P.lamNeg j * ratNegPart (βp j)))
      else 0) := by
    refine finSum_nonneg fun j => ?_
    cases hSj : S j with
    | false => exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]
      have h1 := prox1d_subgrad_opt hL (P.hlamPos j) (P.hlamNeg j) (P.hbox j)
        (L * β j - pwqLeafSmoothGrad P ch S β j) (γ j) (hγ.1 j hSj).1 (hγ.1 j hSj).2
      dsimp only at h1
      have hβpj : βp j = pwqOptClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (L * β j - pwqLeafSmoothGrad P ch S β j) / L) := by
        dsimp only [βp]; unfold pwqProxStep; simp [hSj]
      rw [← hβpj] at h1
      rwa [show L * βp j - (L * β j - pwqLeafSmoothGrad P ch S β j) =
          L * (βp j - β j) + pwqLeafSmoothGrad P ch S β j by
        rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1
  have h3pt_id : ∀ j : Fin P.p,
      (L / 2) * (ratSq (γ j - β j) - ratSq (βp j - γ j) - ratSq (βp j - β j)) =
        L * (βp j - β j) * (γ j - βp j) := fun j => by
    rw [r_sq_sub (γ j) (β j), r_sq_sub (βp j) (γ j), r_sq_sub (βp j) (β j)]
    have hid1 : ratSq (γ j) - 2 * γ j * β j + ratSq (β j) -
          (ratSq (βp j) - 2 * βp j * γ j + ratSq (γ j)) -
          (ratSq (βp j) - 2 * βp j * β j + ratSq (β j)) =
        2 * ((βp j - β j) * (γ j - βp j)) := by
      unfold ratSq; rw [r_sub_mul, r_mul_sub (βp j), r_mul_sub (β j), r_mul_sub 2,
        r_mul_sub 2, r_mul_sub 2, r_two_mul (βp j * βp j)]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show γ j * γ j + -(2 * γ j * β j) + β j * β j +
            (-(βp j * βp j) + 2 * βp j * γ j + -(γ j * γ j)) +
            (-(βp j * βp j) + 2 * βp j * β j + -(β j * β j)) =
          (β j * β j + -(β j * β j)) + (γ j * γ j + -(γ j * γ j)) +
            (2 * (βp j * γ j) + (-(βp j * βp j) + -(βp j * βp j)) +
              (-(2 * (β j * γ j)) + 2 * (β j * βp j))) by
            rw [show 2 * γ j * β j = 2 * (β j * γ j) by ac_rfl,
              show 2 * βp j * γ j = 2 * (βp j * γ j) by ac_rfl,
              show 2 * βp j * β j = 2 * (β j * βp j) by ac_rfl]; ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
    rw [hid1, ← Rat.mul_assoc, r_div_two_mul_two, ← Rat.mul_assoc]
  have hsum_opt : (L / 2) * normSq (vecSub βp β) + dot (pwqLeafSmoothGrad P ch S β) (vecSub βp β) +
      pwqLeafNonSmooth P S βp ≤
      dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) + (L / 2) * normSq (vecSub γ β) -
        (L / 2) * normSq (vecSub βp γ) + pwqLeafNonSmooth P S γ := by
    apply r_le_of_sub_nn
    have hrew : (dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) + (L / 2) * normSq (vecSub γ β) -
          (L / 2) * normSq (vecSub βp γ) + pwqLeafNonSmooth P S γ) -
        ((L / 2) * normSq (vecSub βp β) + dot (pwqLeafSmoothGrad P ch S β) (vecSub βp β) +
          pwqLeafNonSmooth P S βp) =
        finSum (fun j : Fin P.p =>
          if S j then
            (L * (βp j - β j) + pwqLeafSmoothGrad P ch S β j) * (γ j - βp j) +
              ((P.lamPos j * ratPosPart (γ j) + P.lamNeg j * ratNegPart (γ j)) -
                (P.lamPos j * ratPosPart (βp j) + P.lamNeg j * ratNegPart (βp j)))
          else 0) := by
      unfold normSq dot vecSub pwqLeafNonSmooth
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left,
        ← finSum_add, ← finSum_sub, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
      refine finSum_congr fun j => ?_
      cases hSj : S j with
      | false =>
        have h1 : β j = 0 := hβ j hSj
        have h2 : βp j = 0 := hβpF.2 j hSj
        have h3 : γ j = 0 := hγ.2 j hSj
        have hg0 : pwqLeafSmoothGrad P ch S β j = 0 := by unfold pwqLeafSmoothGrad; simp [hSj]
        simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, hg0, Rat.sub_self,
          Rat.zero_mul, Rat.add_zero]
        unfold ratSq; simp [Rat.mul_zero]; rw [Rat.add_zero, Rat.sub_self, Rat.sub_self]
      | true =>
        simp only [↓reduceIte]
        have h3 := h3pt_id j
        rw [r_mul_sub (L / 2), r_mul_sub (L / 2)] at h3
        rw [Rat.add_mul, ← h3,
          show pwqLeafSmoothGrad P ch S β j * (γ j - βp j) =
            pwqLeafSmoothGrad P ch S β j * (γ j - β j) -
              pwqLeafSmoothGrad P ch S β j * (βp j - β j) by
            rw [← r_mul_sub]; congr 1; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show γ j + -β j + (-βp j + β j) = (-β j + β j) + (γ j + -βp j) by ac_rfl,
              Rat.neg_add_cancel, Rat.zero_add]]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [hrew]; exact hopt
  rw [pwqLeafObj_eq_smooth_add_nonSmooth]
  have hstep := r_add_le hsm (Rat.le_refl (a := pwqLeafNonSmooth P S βp))
  have hstep2 := r_al (c := pwqLeafSmooth P ch S β) hsum_opt
  rw [show pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub βp β) +
        (L / 2) * normSq (vecSub βp β) + pwqLeafNonSmooth P S βp =
      pwqLeafSmooth P ch S β +
        ((L / 2) * normSq (vecSub βp β) + dot (pwqLeafSmoothGrad P ch S β) (vecSub βp β) +
          pwqLeafNonSmooth P S βp) by ac_rfl] at hstep
  have hfin := r_tr hstep hstep2
  rwa [show pwqLeafSmooth P ch S β +
        (dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) + (L / 2) * normSq (vecSub γ β) -
          (L / 2) * normSq (vecSub βp γ) + pwqLeafNonSmooth P S γ) =
      pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) +
        (L / 2) * normSq (vecSub γ β) - (L / 2) * normSq (vecSub βp γ) +
        pwqLeafNonSmooth P S γ by simp only [Rat.sub_eq_add_neg]; ac_rfl] at hfin

/-- **Exact 3-Point Proximal-Gradient Inequality on Fixed-Support PWQ Leaves:** -/
public theorem pwq_prox_three_point (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L : Rat} (hL : 0 < L)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β γ : RVec P.p} (hβ : SupportedOn S β) (hγ : PwqLeafBoxFeas P S γ) :
    let βp := pwqProxStep P ch S L β
    pwqLeafObj P ch S βp - pwqLeafObj P ch S γ ≤
      (L / 2) * (normSq (vecSub β γ) - normSq (vecSub βp γ)) := by
  intro βp
  have hmod := pwq_prox_model_le P ch S hL hSmooth hβ hγ
  have hcvx : pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) ≤
      pwqLeafSmooth P ch S γ := by
    have h0 := pwqLeafSmooth_strong_convex P ch hValid S (ρ_min := 0) (μ_quad := 0)
      (fun j _ => P.hrho j) hβ hγ.2 ⟨Rat.le_refl, by
        rw [Rat.zero_mul]
        exact finSum_nonneg fun i => r_mn (pwqPairCurv_nonneg (hValid i) _ _) (ratSq_nonneg _)⟩
    rwa [Rat.add_zero, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul],
      Rat.zero_mul, Rat.add_zero] at h0
  have hsym : normSq (vecSub γ β) = normSq (vecSub β γ) := by
    unfold normSq vecSub; exact finSum_congr fun j => r_sq_sub_comm (γ j) (β j)
  have h1 := r_tr hmod (r_ar (r_sub_le (r_ar hcvx) Rat.le_refl))
  rw [hsym] at h1
  rw [pwqLeafObj_eq_smooth_add_nonSmooth P ch S γ]
  apply r_sub_le_iff.mpr
  rwa [r_mul_sub, show (L / 2) * normSq (vecSub β γ) - (L / 2) * normSq (vecSub βp γ) +
        (pwqLeafSmooth P ch S γ + pwqLeafNonSmooth P S γ) =
      pwqLeafSmooth P ch S γ + (L / 2) * normSq (vecSub β γ) -
        (L / 2) * normSq (vecSub βp γ) + pwqLeafNonSmooth P S γ by
      simp only [Rat.sub_eq_add_neg]; ac_rfl]

/-- **Exact Monotone Descent of `pwqProxStep`:** -/
public theorem pwq_prox_descent (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L : Rat} (hL : 0 < L)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β : RVec P.p} (hβ : PwqLeafBoxFeas P S β) :
    pwqLeafObj P ch S (pwqProxStep P ch S L β) ≤
      pwqLeafObj P ch S β - (L / 2) * normSq (vecSub (pwqProxStep P ch S L β) β) := by
  have h3 := pwq_prox_three_point P ch hValid S hL hSmooth hβ.2 hβ
  dsimp only at h3
  have hz : normSq (vecSub β β) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  rw [hz, Rat.sub_eq_add_neg 0, Rat.zero_add, Rat.mul_neg] at h3
  have h1 := r_sub_le_iff.mp h3
  rwa [Rat.add_comm, ← Rat.sub_eq_add_neg] at h1

end ProxCore

/-! ## 3. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 pwqLeafBoxFeas_of_boxFeas
#assert_std3 pwqLeafObj_eq_smooth_add_nonSmooth
#assert_std3 unified_dot_matVec
#assert_std3 pwqDataFit_subgrad_le
#assert_std3 pwqDataFit_smooth_le
#assert_std3 pwqLeafLipExact_le_bound
#assert_std3 pwqLeafSmooth_smooth_exact_le
#assert_std3 pwqLeafSmooth_smooth_le
#assert_std3 pwqLeafSmooth_strong_convex
#assert_std3 ratPosPart_convex
#assert_std3 ratNegPart_convex
#assert_std3 pwqLeafNonSmooth_convex
#assert_std3 pwqLeafBoxFeas_convex
#assert_std3 pwq_leaf_opt_vi
#assert_std3 pwq_leaf_opt_coord_vi
#assert_std3 pwq_leaf_quadratic_growth
#assert_std3 pwq_leaf_cocoercive_natDual
#assert_std3 pwqOptClamp_sat
#assert_std3 pwqProxStep_feas
#assert_std3 prox1d_subgrad_opt
#assert_std3 pwq_prox_model_le
#assert_std3 pwq_prox_three_point
#assert_std3 pwq_prox_descent

end LeanQbe.T.Examples.NumOpt.Spec
