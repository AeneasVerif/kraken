/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0PwqLeafCore
public import LeanQbe.T.Examples.NumOpt.Spec.RateGuard
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0PwqConvergence`: Leaf Convergence, Strong Duality, & Dual-Gap Closure for PWQ `ℓ₀`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) convergence and finite-precision dual-gap
closure theory for generalized piecewise-quadratic (asymmetric expectile, rail-clipped Tobit, and
Huber-capped) `ℓ₀` leaves (publicly re-exporting all pointwise `C¹` calculus from `L0PwqPointwise`
and all fixed-support leaf smoothness / quadratic-growth / 3-point theorems from `L0PwqLeafCore`):

1. **Regime A — Strongly Convex Linear Convergence (`μ_eff = ρ_min + μ_quad > 0`):**
   - Exact one-step contraction `pwq_prox_sc_contraction`, perturbed non-accumulating linear
     convergence `pwq_leaf_sc_linear_convergence` (via `RateGuard.contractive_floor_le`),
     computable `O((L / μ_eff) log₂(H₀ / ε))` hitting time `pwq_leaf_sc_log_iters_hit`, and
     safeguarded hybrid inheritance `pwq_leaf_safeguarded_sc_convergence`.
2. **Regime B — Degenerate / Non-Strongly-Convex Sublinear Convergence (`μ_eff = 0`):**
   - Finite-precision perturbed 3-point `(δ, L)`-oracle derivation `pwq_perturbed_prox_three_point`,
     Devolder–Glineur–Nesterov monotone proximal-gradient convergence
     `pwq_leaf_dgn_sublinear_convergence`, exact proximal corollary, and computable hitting time
     `pwq_leaf_dgn_iters_hit`.
3. **Exact Fenchel–Young Reduction, Strong Duality, & Dual-Gap Closure:**
   - Natural dual witness reduction `pwq_dataFitDual_sub_fit_natDual` &
     `pwq_dataFit_sub_dual_natDual`, leaf weak duality `pwq_leaf_weak_duality`, exact coordinate
     optimality reduction `pwq_leaf_gap_eq_coord_gap`, exact finite-box coordinate conjugate
     `unifiedCoordConj`, and exact strong duality `pwq_leaf_strong_duality`.
   - Linear `O(h(β))` dual-gap bound (`pwq_leaf_dual_gap_le`, `ρ_min > 0`), finite-box dual-gap
     bound (`pwq_leaf_dual_gap_le_box`, valid at `ρ = 0` and `μ_eff = 0`), dual perturbation
     Lipschitz (`pwqPointConj_lip`, `pwq_leaf_dualObj_lip`), computable floating-point gap floor
     `pwqLeafFpFloor` & iteration bound `pwqLeafIterBound`, and end-to-end certificate closure
     (`pwq_leaf_gap_closes`, `pwq_leaf_gap_closes_box`, `pwq_leaf_dgn_dual_gap_closes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open Float.Model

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
private theorem r_sub_np {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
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
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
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
private theorem r_sub_add_sub (a b c : Rat) : a - b + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -b + (b + -c) = (-b + b) + (a + -c) by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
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
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq; rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  unfold ratSq; rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a * a + a * b + (-(a * b) + -(b * b)) =
      a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_young_sub {d : Rat} (hd : 0 < d) (r x : Rat) :
    r * x - (d / 2) * ratSq x ≤ ratSq r / (2 * d) := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r - d * x)) h2d
  have halg : ratSq (r - d * x) / (2 * d) = ratSq r / (2 * d) - r * x + (d / 2) * ratSq x := by
    rw [r_sq_sub, Rat.div_def, Rat.add_mul, r_sub_mul, ← Rat.div_def, ← Rat.div_def, ← Rat.div_def]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x := by
      refine r_eq_of_mul_right (r_ne_gt h2d) ?_
      rw [r_div_mul_cancel (r_ne_gt h2d)]; unfold ratSq
      rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
        r_div_two_mul_two]; ac_rfl
    rw [h2, h3]
  rw [halg, show ratSq r / (2 * d) - r * x + (d / 2) * ratSq x =
      ratSq r / (2 * d) - (r * x - (d / 2) * ratSq x) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hdiv
  exact r_le_of_sub_nn hdiv
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_mul_le_mul_nn {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  r_tr (r_mr hab hc) (r_ml hcd (r_tr ha hab))
private theorem r_max_ge_l (a b : Rat) : a ≤ max a b := L0BwenProb.rat_max_ge_left a b
private theorem r_max_ge_r (a b : Rat) : b ≤ max a b := L0BwenProb.rat_max_ge_right a b
private theorem r_pow_add (q : Rat) (a b : Nat) : ratPow q (a + b) = ratPow q a * ratPow q b := by
  induction a with
  | zero => rw [Nat.zero_add, ratPow_zero, Rat.one_mul]
  | succ a ih => rw [Nat.succ_add, ratPow_succ, ratPow_succ, ih, Rat.mul_assoc]
private theorem r_pow_mul (q : Rat) (m b : Nat) : ratPow q (m * b) = ratPow (ratPow q m) b := by
  induction b with
  | zero => simp [ratPow]
  | succ b ih => rw [Nat.mul_succ, r_pow_add, ratPow_succ, ih, Rat.mul_comm]
private theorem r_pow_half (b : Nat) : ratPow (1 / 2 : Rat) b = 1 / ((2 ^ b : Nat) : Rat) := by
  induction b with
  | zero =>
    change (1 : Rat) = 1 / ((1 : Nat) : Rat)
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.div_def, Rat.mul_inv_cancel 1 (by decide)]
  | succ b ih =>
    rw [ratPow_succ, ih, Nat.pow_succ, Rat.natCast_mul]
    have h2 : ((2 : Nat) : Rat) = 2 := rfl
    have h2bPos : (0 : Rat) < ((2 ^ b : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos b)
    have hdenPos : (0 : Rat) < ((2 ^ b : Nat) : Rat) * 2 := rat_mul_pos h2bPos (by decide)
    rw [h2]; refine r_eq_of_mul_right (r_ne_gt hdenPos) ?_
    rw [show (1 / 2 : Rat) * (1 / ((2 ^ b : Nat) : Rat)) * (((2 ^ b : Nat) : Rat) * 2) =
        ((1 / 2) * 2) * ((1 / ((2 ^ b : Nat) : Rat)) * ((2 ^ b : Nat) : Rat)) by ac_rfl,
      r_half_mul_two, r_div_mul_cancel (r_ne_gt h2bPos), Rat.one_mul,
      r_div_mul_cancel (r_ne_gt hdenPos)]
private theorem r_pow_mono_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, ratPow a k ≤ ratPow b k
  | 0 => Rat.le_refl
  | k + 1 => by
    rw [ratPow_succ, ratPow_succ]
    exact r_tr (r_mr hab (ratPow_nonneg ha k)) (r_ml (r_pow_mono_base ha hab k) (r_tr ha hab))
private theorem r_pow_anti_exp {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : Nat} (hab : a ≤ b) :
    ratPow q b ≤ ratPow q a := by
  induction hab with
  | refl => exact Rat.le_refl
  | step _ ih => exact r_tr (ratPow_antitone hq0 hq1 _) ih
end RatMicroKit

/-! ## 1. Regime A — Strongly Convex Linear Convergence (`μ_eff = ρ_min + μ_quad > 0`) -/

/-- Computable `O((L / μ) log₂(H₀ / ε))` geometric hitting-time bound for `q = 1 - μ / L`. -/
@[expose] public def pwqScLogIterBound (L μ H0 eps : Rat) : Nat :=
  if eps ≤ 0 || H0 ≤ eps then 0
  else max 1 (ratCeilNat (L / μ)) * (Nat.log2 (ratCeilNat (H0 / eps)) + 1)

section RegimeAConvergence

/-- **One-Step Geometric Contraction of `pwqProxStep` under `μ_eff > 0`:**
`F(β⁺) - F(β*) ≤ (1 - μ_eff / L) * (F(β) - F(β*))`! -/
public theorem pwq_prox_sc_contraction (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L ρ_min μ_quad : Rat}
    (hL : 0 < L) (hμPos : 0 < ρ_min + μ_quad) (hμLe : ρ_min + μ_quad ≤ L)
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β βstar : RVec P.p} (hβ : PwqLeafBoxFeas P S β) (hstar : PwqLeafBoxFeas P S βstar)
    (hRsc : PwqLeafUnclippedRsc P ch β βstar μ_quad) :
    let μ_eff := ρ_min + μ_quad
    pwqLeafObj P ch S (pwqProxStep P ch S L β) - pwqLeafObj P ch S βstar ≤
      (1 - μ_eff / L) * (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
  intro μ_eff
  let t := μ_eff / L
  have ht0 : 0 ≤ t := rat_div_nonneg (Rat.le_of_lt hμPos) hL
  have ht1 : t ≤ 1 := (rat_div_le_iff hL).mpr (by rwa [Rat.one_mul])
  let γ : RVec P.p := fun j => (1 - t) * β j + t * βstar j
  have hγ : PwqLeafBoxFeas P S γ := pwqLeafBoxFeas_convex P S hβ hstar ht0 ht1
  have hmod := pwq_prox_model_le P ch S hL hSmooth hβ.2 hγ
  have hdrop : (L / 2) * normSq (vecSub (pwqProxStep P ch S L β) γ) ≥ 0 :=
    r_mn (rat_div_nonneg (Rat.le_of_lt hL) (by decide : (0 : Rat) < 2)) (normSq_nonneg _)
  have hmod' : pwqLeafObj P ch S (pwqProxStep P ch S L β) ≤
      pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) +
        (L / 2) * normSq (vecSub γ β) + pwqLeafNonSmooth P S γ := by
    have hsub := r_sub_le (Rat.le_refl (a := pwqLeafSmooth P ch S β +
      dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) + (L / 2) * normSq (vecSub γ β))) hdrop
    rw [r_sub_zero] at hsub; exact r_tr hmod (r_ar hsub)
  have hdiff_eq : vecSub γ β = vecScale t (vecSub βstar β) := funext fun j => by
    unfold vecSub vecScale; dsimp only [γ]; rw [r_sub_mul, Rat.one_mul, r_mul_sub]
    simp only [Rat.sub_eq_add_neg]
    rw [show β j + -(t * β j) + t * βstar j + -β j =
        (β j + -β j) + (t * βstar j + -(t * β j)) by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  have hdot_t : dot (pwqLeafSmoothGrad P ch S β) (vecSub γ β) =
      t * dot (pwqLeafSmoothGrad P ch S β) (vecSub βstar β) := by
    rw [hdiff_eq]; unfold dot vecScale; rw [← finSum_mul_left]
    exact finSum_congr fun j => by ac_rfl
  have hns_t : normSq (vecSub γ β) = ratSq t * normSq (vecSub βstar β) := by
    rw [hdiff_eq]; unfold normSq vecScale; rw [← finSum_mul_left]
    exact finSum_congr fun j => by unfold ratSq; ac_rfl
  have hsc := pwqLeafSmooth_strong_convex P ch hValid S hρMin hβ.2 hstar.2 hRsc
  have hgrad_le : dot (pwqLeafSmoothGrad P ch S β) (vecSub βstar β) ≤
      pwqLeafSmooth P ch S βstar - pwqLeafSmooth P ch S β -
        (μ_eff / 2) * normSq (vecSub βstar β) := by
    apply r_le_sub_iff.mpr; apply r_le_sub_iff.mpr
    rwa [show dot (pwqLeafSmoothGrad P ch S β) (vecSub βstar β) +
          (μ_eff / 2) * normSq (vecSub βstar β) + pwqLeafSmooth P ch S β =
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub βstar β) +
          (μ_eff / 2) * normSq (vecSub βstar β) by ac_rfl]
  have hcvx := pwqLeafNonSmooth_convex P S β βstar ht0 ht1
  have hcancel : (L / 2) * ratSq t = t * (μ_eff / 2) := by
    dsimp only [t]; unfold ratSq
    refine r_eq_of_mul_right (r_ne_gt hL) ?_
    rw [show L / 2 * (μ_eff / L * (μ_eff / L)) * L =
        (L / 2 * (μ_eff / L)) * (μ_eff / L * L) by ac_rfl,
      r_div_mul_cancel (r_ne_gt hL),
      show μ_eff / L * (μ_eff / 2) * L = (μ_eff / L * L) * (μ_eff / 2) by ac_rfl,
      r_div_mul_cancel (r_ne_gt hL)]
    refine r_eq_of_mul_right (r_ne_gt hL) ?_
    rw [show L / 2 * (μ_eff / L) * μ_eff * L = (μ_eff / L * L) * (L / 2 * μ_eff) by ac_rfl,
      r_div_mul_cancel (r_ne_gt hL)]
    refine r_eq_of_mul_right (by decide : (2 : Rat) ≠ 0) ?_
    rw [show μ_eff * (L / 2 * μ_eff) * 2 = (L / 2 * 2) * (μ_eff * μ_eff) by ac_rfl,
      r_div_two_mul_two,
      show μ_eff * (μ_eff / 2) * L * 2 = (μ_eff / 2 * 2) * (L * μ_eff) by ac_rfl,
      r_div_two_mul_two]; ac_rfl
  rw [hdot_t, hns_t] at hmod'
  have h1 := r_ml hgrad_le ht0
  have h2 : pwqLeafSmooth P ch S β + t * dot (pwqLeafSmoothGrad P ch S β) (vecSub βstar β) +
      (L / 2) * (ratSq t * normSq (vecSub βstar β)) ≤
      (1 - t) * pwqLeafSmooth P ch S β + t * pwqLeafSmooth P ch S βstar := by
    have ha := r_ar (c := (L / 2) * (ratSq t * normSq (vecSub βstar β)))
      (r_al (c := pwqLeafSmooth P ch S β) h1)
    have hrhs : pwqLeafSmooth P ch S β +
          t * (pwqLeafSmooth P ch S βstar - pwqLeafSmooth P ch S β -
            μ_eff / 2 * normSq (vecSub βstar β)) +
          L / 2 * (ratSq t * normSq (vecSub βstar β)) =
        (1 - t) * pwqLeafSmooth P ch S β + t * pwqLeafSmooth P ch S βstar := by
      rw [← Rat.mul_assoc (L / 2), hcancel, r_mul_sub t, r_mul_sub t, r_sub_mul 1 t, Rat.one_mul,
        ← Rat.mul_assoc t (μ_eff / 2)]
      simp only [Rat.sub_eq_add_neg]
      rw [show pwqLeafSmooth P ch S β +
            (t * pwqLeafSmooth P ch S βstar + -(t * pwqLeafSmooth P ch S β) +
              -(t * (μ_eff / 2) * normSq (vecSub βstar β))) +
            t * (μ_eff / 2) * normSq (vecSub βstar β) =
          (-(t * (μ_eff / 2) * normSq (vecSub βstar β)) +
              t * (μ_eff / 2) * normSq (vecSub βstar β)) +
            (pwqLeafSmooth P ch S β + -(t * pwqLeafSmooth P ch S β) +
              t * pwqLeafSmooth P ch S βstar) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add]
    rwa [hrhs] at ha
  have htot := r_tr hmod' (r_add_le h2 hcvx)
  have hrhs_eq : (1 - t) * pwqLeafSmooth P ch S β + t * pwqLeafSmooth P ch S βstar +
      ((1 - t) * pwqLeafNonSmooth P S β + t * pwqLeafNonSmooth P S βstar) -
      pwqLeafObj P ch S βstar =
      (1 - t) * (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
    rw [pwqLeafObj_eq_smooth_add_nonSmooth P ch S β,
      pwqLeafObj_eq_smooth_add_nonSmooth P ch S βstar, r_mul_sub (1 - t),
      Rat.mul_add (1 - t), Rat.mul_add (1 - t), r_sub_mul 1 t (pwqLeafSmooth P ch S βstar),
      r_sub_mul 1 t (pwqLeafNonSmooth P S βstar), Rat.one_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  have hsub := r_sub_le htot (Rat.le_refl (a := pwqLeafObj P ch S βstar))
  rwa [hrhs_eq] at hsub

/-- **Headline Theorem (Regime A) — Finite-Precision Perturbed Linear Convergence (`μ_eff > 0`):**
Reuses `RateGuard.contractive_floor_le` to prove non-accumulating geometric contraction with
finite-precision floor `(L / μ_eff) * δ`! -/
public theorem pwq_leaf_sc_linear_convergence (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L ρ_min μ_quad delta : Rat}
    (hL : 0 < L) (hμPos : 0 < ρ_min + μ_quad) (hμLe : ρ_min + μ_quad ≤ L) (hδ : 0 ≤ delta)
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    (β : Nat → RVec P.p) {βstar : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hFeas : ∀ k, PwqLeafBoxFeas P S (β k))
    (hRsc : ∀ k, PwqLeafUnclippedRsc P ch (β k) βstar μ_quad)
    (hStep : ∀ k, pwqLeafObj P ch S (β (k + 1)) ≤
      pwqLeafObj P ch S (pwqProxStep P ch S L (β k)) + delta) :
    let μ_eff := ρ_min + μ_quad
    let q := 1 - μ_eff / L
    ∀ T : Nat,
      pwqLeafObj P ch S (β T) - pwqLeafObj P ch S βstar ≤
        ratPow q T * (pwqLeafObj P ch S (β 0) - pwqLeafObj P ch S βstar) +
          (L / μ_eff) * delta := by
  intro μ_eff q T
  have hq0 : 0 ≤ q := r_sub_nn ((rat_div_le_iff hL).mpr (by rwa [Rat.one_mul]))
  have h1q : 1 - q = μ_eff / L := by
    dsimp only [q]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show 1 + (-1 + μ_eff / L) = (1 + -1) + μ_eff / L by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  have h1qPos : 0 < 1 - q := h1q ▸ rat_div_pos hμPos hL
  have hq1 : q < 1 := r_lt_of_not_le fun hle => r_not_le h1qPos (r_sub_np hle)
  have hcf := contractive_floor_le (fun k => pwqLeafObj P ch S (β k) - pwqLeafObj P ch S βstar)
    hq0 hq1 hδ (fun k => by
      have hc := pwq_prox_sc_contraction P ch hValid S hL hμPos hμLe hρMin hSmooth (hFeas k) hstar
        (hRsc k)
      have hs := r_sub_le (hStep k) (Rat.le_refl (a := pwqLeafObj P ch S βstar))
      rw [show pwqLeafObj P ch S (pwqProxStep P ch S L (β k)) + delta - pwqLeafObj P ch S βstar =
          (pwqLeafObj P ch S (pwqProxStep P ch S L (β k)) - pwqLeafObj P ch S βstar) + delta by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at hs
      exact r_tr hs (r_ar hc)) T
  have hdiv_eq : delta / (1 - q) = (L / μ_eff) * delta := by
    rw [h1q]
    refine r_eq_of_mul_right (r_ne_gt (rat_div_pos hμPos hL)) ?_
    rw [r_div_mul_cancel (r_ne_gt (rat_div_pos hμPos hL))]
    refine r_eq_of_mul_right (r_ne_gt hL) ?_
    rw [show L / μ_eff * delta * (μ_eff / L) * L =
        ((L / μ_eff) * (μ_eff / L * L)) * delta by ac_rfl,
      r_div_mul_cancel (r_ne_gt hL), r_div_mul_cancel (r_ne_gt hμPos), Rat.mul_comm]
  rwa [hdiv_eq] at hcf

/-- **Computable `O((L / μ) log₂(H₀ / ε))` Hitting-Time Theorem (`pwq_leaf_sc_log_iters_hit`):** -/
public theorem pwq_leaf_sc_log_iters_hit {L μ H0 eps : Rat} {T : Nat}
    (hL : 0 < L) (hμPos : 0 < μ) (hμLe : μ ≤ L) (hH0 : 0 ≤ H0) (heps : 0 < eps)
    (hT : pwqScLogIterBound L μ H0 eps ≤ T) :
    ratPow (1 - μ / L) T * H0 ≤ eps := by
  let q := 1 - μ / L
  have hq0 : 0 ≤ q := r_sub_nn ((rat_div_le_iff hL).mpr (by rwa [Rat.one_mul]))
  have h1q : 1 - q = μ / L := by
    dsimp only [q]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show 1 + (-1 + μ / L) = (1 + -1) + μ / L by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
  have h1qPos : 0 < 1 - q := h1q ▸ rat_div_pos hμPos hL
  have hq1 : q < 1 := r_lt_of_not_le fun hle => r_not_le h1qPos (r_sub_np hle)
  by_cases hSmall : H0 ≤ eps
  · have hm := r_mr (ratPow_le_one hq0 (Rat.le_of_lt hq1) T) hH0
    rw [Rat.one_mul] at hm; exact r_tr hm hSmall
  · have hT' : max 1 (ratCeilNat (L / μ)) * (Nat.log2 (ratCeilNat (H0 / eps)) + 1) ≤ T := by
      unfold pwqScLogIterBound at hT
      simp only [show ¬(eps ≤ 0) from r_not_le heps, hSmall, decide_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hT
      exact hT
    let m := max 1 (ratCeilNat (L / μ))
    let b := Nat.log2 (ratCeilNat (H0 / eps)) + 1
    have hqm : ratPow q m ≤ 1 / 2 := by
      by_cases hqZero : q = 0
      · have hm1 : 1 ≤ m := Nat.le_max_left 1 _
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
        rw [hm', ratPow_succ, hqZero, Rat.zero_mul]; exact r_half_nn
      · have hqPos : 0 < q := r_lt_of_not_le fun hle => hqZero (Rat.le_antisymm hle hq0)
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 m
        have hratio : μ / L ≤ (1 - q) / q := by
          rw [h1q, rat_le_div_iff hqPos]
          have hm := r_ml (Rat.le_of_lt hq1) (Rat.le_of_lt (rat_div_pos hμPos hL))
          rwa [Rat.mul_one] at hm
        have hmGe : L / μ ≤ (m : Rat) :=
          r_tr (rat_le_ratCeilNat (L / μ)) (Rat.natCast_le_natCast.mpr (Nat.le_max_right 1 _))
        have h1Le : (1 : Rat) ≤ (m : Rat) * ((1 - q) / q) := by
          have hm1 := r_mr hmGe (Rat.le_of_lt (rat_div_pos hμPos hL))
          have hcan : L / μ * (μ / L) = 1 := by
            refine r_eq_of_mul_right (r_ne_gt hL) ?_
            rw [Rat.mul_assoc, r_div_mul_cancel (r_ne_gt hL), r_div_mul_cancel (r_ne_gt hμPos),
              Rat.one_mul]
          rw [hcan] at hm1
          exact r_tr hm1 (r_ml hratio (Rat.natCast_nonneg (a := m)))
        have h2Le : (2 : Rat) ≤ 1 + (m : Rat) * ((1 - q) / q) := by
          rw [← r_one_add_one]; exact r_al h1Le
        exact r_tr hBern (rat_one_div_le_one_div (by decide : (0 : Rat) < 2) h2Le)
    have hqmb : ratPow q (m * b) ≤ 1 / ((2 ^ b : Nat) : Rat) := by
      rw [r_pow_mul, ← r_pow_half b]; exact r_pow_mono_base (ratPow_nonneg hq0 m) hqm b
    have hceil : H0 / eps ≤ ((2 ^ b : Nat) : Rat) :=
      r_tr (rat_le_ratCeilNat (H0 / eps))
        (Rat.le_of_lt (Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := ratCeilNat (H0 / eps)))))
    have h2bPos : (0 : Rat) < ((2 ^ b : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos b)
    have hdiv_b : (1 / ((2 ^ b : Nat) : Rat)) * H0 ≤ eps := by
      have h1 := rat_div_le_div_of_nonneg_right ((rat_div_le_iff heps).mp hceil) h2bPos
      rw [show ((2 ^ b : Nat) : Rat) * eps / ((2 ^ b : Nat) : Rat) = eps by
        rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt h2bPos)]] at h1
      rwa [show (1 / ((2 ^ b : Nat) : Rat)) * H0 = H0 / ((2 ^ b : Nat) : Rat) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
    exact r_tr (r_mr (r_tr (r_pow_anti_exp hq0 (Rat.le_of_lt hq1) hT') hqmb) hH0) hdiv_b

/-- **Safeguarded Hybrid PWQ Leaf Linear Convergence (`pwq_leaf_safeguarded_sc_convergence`):** -/
public theorem pwq_leaf_safeguarded_sc_convergence (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L ρ_min μ_quad : Rat}
    (hL : 0 < L) (hμPos : 0 < ρ_min + μ_quad) (hμLe : ρ_min + μ_quad ≤ L)
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    (P_lo P_hi : RVec P.p → Rat) (fast : RVec P.p → RVec P.p)
    (hLo : ∀ s, P_lo s ≤ pwqLeafObj P ch S s) (hHi : ∀ s, pwqLeafObj P ch S s ≤ P_hi s)
    (hFastFeas : ∀ s, PwqLeafBoxFeas P S s → PwqLeafBoxFeas P S (fast s))
    {βstar β0 : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar) (hβ0 : PwqLeafBoxFeas P S β0)
    (hRscAll : ∀ s, PwqLeafBoxFeas P S s → PwqLeafUnclippedRsc P ch s βstar μ_quad) :
    let base := pwqProxStep P ch S L
    let step := certifiedSafeguardedStep P_lo P_hi base fast
    let orbit : Nat → RVec P.p := fun k => Nat.rec β0 (fun _ s => step s) k
    ∀ T : Nat,
      pwqLeafObj P ch S (orbit T) - pwqLeafObj P ch S βstar ≤
        ratPow (1 - (ρ_min + μ_quad) / L) T *
          (pwqLeafObj P ch S β0 - pwqLeafObj P ch S βstar) := by
  intro base step orbit T
  have hOrbFeas : ∀ k, PwqLeafBoxFeas P S (orbit k) := by
    intro k; induction k with
    | zero => exact hβ0
    | succ k ih =>
      dsimp only [orbit, step]; unfold certifiedSafeguardedStep; split
      · exact hFastFeas (orbit k) ih
      · exact pwqProxStep_feas P ch S L (orbit k)
  have hlin := pwq_leaf_sc_linear_convergence P ch hValid S hL hμPos hμLe Rat.le_refl hρMin
    hSmooth orbit hstar hOrbFeas (fun k => hRscAll (orbit k) (hOrbFeas k))
    (fun k => by
      rw [Rat.add_zero]
      exact certifiedSafeguardedStep_le_base (pwqLeafObj P ch S) P_lo P_hi hLo hHi base fast
        (orbit k)) T
  rwa [Rat.mul_zero, Rat.add_zero] at hlin

end RegimeAConvergence

/-! ## 2. Regime B — Degenerate / Non-Strongly-Convex Sublinear Convergence (`μ_eff = 0`) -/

/-- Computable `O(L * R² / (2 * (eps - δ)))` sublinear hitting-time bound for DGN `(δ, L)`. -/
@[expose] public def pwqDgnIterBound (L R2 delta eps : Rat) : Nat :=
  if eps ≤ delta then 1 else max 1 (ratCeilNat ((L * R2) / (2 * (eps - delta))))

section RegimeBConvergence

/-- **Perturbed Finite-Precision 3-Point `(δ, L)`-Oracle Lemma:** -/
public theorem pwq_perturbed_prox_three_point (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {K : Nat} (hK : finCount S ≤ K)
    {L δ_obj e_c D_inf : Rat} (hL : 0 < L) (hec : 0 ≤ e_c) (hD : 0 ≤ D_inf)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β β_next βstar : RVec P.p} (hβ : SupportedOn S β) (hNext : SupportedOn S β_next)
    (hstar : PwqLeafBoxFeas P S βstar)
    (hObjErr : pwqLeafObj P ch S β_next ≤ pwqLeafObj P ch S (pwqProxStep P ch S L β) + δ_obj)
    (hCoordErr : ∀ j : Fin P.p, S j = true →
      (β_next j - pwqProxStep P ch S L β j).abs ≤ e_c)
    (hBoxRad : ∀ j : Fin P.p, S j = true → (β_next j - βstar j).abs ≤ D_inf) :
    pwqLeafObj P ch S β_next - pwqLeafObj P ch S βstar ≤
      (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β_next βstar)) +
        (δ_obj + (L / 2) * ((K : Rat) * e_c * (2 * D_inf + e_c))) := by
  let βp := pwqProxStep P ch S L β
  have hβpF := pwqProxStep_feas P ch S L β
  have h3 := pwq_prox_three_point P ch hValid S hL hSmooth hβ hstar
  dsimp only at h3
  have hdist : normSq (vecSub β_next βstar) - normSq (vecSub βp βstar) ≤
      (K : Rat) * e_c * (2 * D_inf + e_c) := by
    unfold normSq vecSub; rw [← finSum_sub]
    have h1 := finSum_le
      (f := fun j => ratSq (β_next j - βstar j) - ratSq (βp j - βstar j))
      (g := fun j => if S j then e_c * (2 * D_inf + e_c) else 0) fun j => by
        cases hSj : S j with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hp0 : βp j = 0 := hβpF.2 j hSj
          rw [hNext j hSj, hp0, hstar.2 j hSj, Rat.sub_self]; exact Rat.le_refl
        | true =>
          simp only [↓reduceIte]
          rw [r_sq_sub_sq, show β_next j - βstar j - (βp j - βstar j) = β_next j - βp j by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
              rw [show β_next j + -βstar j + (-βp j + βstar j) =
                  (-βstar j + βstar j) + (β_next j + -βp j) by ac_rfl,
                Rat.neg_add_cancel, Rat.zero_add],
            show β_next j - βstar j + (βp j - βstar j) =
              2 * (β_next j - βstar j) - (β_next j - βp j) by
              rw [r_two_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
              rw [show β_next j + -βstar j + (β_next j + -βstar j) + (-β_next j + βp j) =
                  (β_next j + -β_next j) + (β_next j + -βstar j + (βp j + -βstar j)) by ac_rfl,
                Rat.add_neg_cancel, Rat.zero_add]]
          have habs1 := rat_le_abs ((β_next j - βp j) *
            (2 * (β_next j - βstar j) - (β_next j - βp j)))
          rw [rat_abs_mul] at habs1
          have htri := rat_abs_add_le (2 * (β_next j - βstar j)) (-(β_next j - βp j))
          rw [← Rat.sub_eq_add_neg, rat_abs_neg, rat_abs_mul,
            show (2 : Rat).abs = 2 by decide] at htri
          have hsec : (2 * (β_next j - βstar j) - (β_next j - βp j)).abs ≤ 2 * D_inf + e_c :=
            r_tr htri (r_add_le (r_ml (hBoxRad j hSj) (by decide : (0 : Rat) ≤ 2))
              (hCoordErr j hSj))
          exact r_tr habs1 (r_tr (r_mr (hCoordErr j hSj) (rat_abs_nonneg _)) (r_ml hsec hec))
    rw [finSum_ite_bool_const] at h1
    have hnn := r_mn hec (r_an (r_mn (by decide : (0 : Rat) ≤ 2) hD) hec)
    have h2 := r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr hK) hnn)
    rwa [← Rat.mul_assoc] at h2
  have hsub := r_sub_le hObjErr (Rat.le_refl (a := pwqLeafObj P ch S βstar))
  rw [show pwqLeafObj P ch S βp + δ_obj - pwqLeafObj P ch S βstar =
      (pwqLeafObj P ch S βp - pwqLeafObj P ch S βstar) + δ_obj by
    simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
  have hstep := r_tr hsub (r_ar h3)
  have hmul := r_ml hdist (rat_div_nonneg (Rat.le_of_lt hL) (by decide : (0 : Rat) < 2))
  have hre : (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub βp βstar)) ≤
      (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β_next βstar)) +
        (L / 2) * ((K : Rat) * e_c * (2 * D_inf + e_c)) := by
    have h1 := r_al (c := (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β_next βstar))) hmul
    rwa [← Rat.mul_add, r_sub_add_sub] at h1
  have hfin := r_tr hstep (r_ar hre)
  rwa [show (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β_next βstar)) +
        (L / 2) * ((K : Rat) * e_c * (2 * D_inf + e_c)) + δ_obj =
      (L / 2) * (normSq (vecSub β βstar) - normSq (vecSub β_next βstar)) +
        (δ_obj + (L / 2) * ((K : Rat) * e_c * (2 * D_inf + e_c))) by ac_rfl] at hfin

/-- **Headline Theorem (Regime B) — Devolder–Glineur–Nesterov `(δ, L)`-Oracle Monotone Sublinear
Convergence (`μ_eff = 0`, flat-top Tobit / Huber linear tails):** -/
public theorem pwq_leaf_dgn_sublinear_convergence (P : UnifiedProb) (ch : PwqChannels P.n)
    (S : Fin P.p → Bool) {L R2 delta : Rat} (hL : 0 ≤ L)
    (β : Nat → RVec P.p) (βstar : RVec P.p)
    (hR0 : normSq (vecSub (β 0) βstar) ≤ R2)
    (hMono : ∀ k, pwqLeafObj P ch S (β (k + 1)) ≤ pwqLeafObj P ch S (β k))
    (h3pt : ∀ k, pwqLeafObj P ch S (β (k + 1)) - pwqLeafObj P ch S βstar ≤
      (L / 2) * (normSq (vecSub (β k) βstar) - normSq (vecSub (β (k + 1)) βstar)) + delta)
    (T : Nat) (hT : 0 < T) :
    pwqLeafObj P ch S (β T) - pwqLeafObj P ch S βstar ≤
      (L * R2) / (2 * (T : Rat)) + delta := by
  have hdgn := dgn_monotone_prox_grad_bound (pwqLeafObj P ch S) β βstar hL hMono h3pt T hT
  have h2T : 0 < 2 * (T : Rat) := rat_mul_pos (by decide) (Rat.natCast_pos.mpr hT)
  exact r_tr hdgn (r_ar (rat_div_le_div_of_nonneg_right (r_ml hR0 hL) h2T))

/-- **Exact Proximal-Gradient Sublinear Convergence (`μ_eff = 0`, `δ = 0`):** -/
public theorem pwq_leaf_exact_prox_sublinear_convergence (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {L R2 : Rat} (hL : 0 < L)
    (hSmooth : ∀ β β' : RVec P.p, SupportedOn S β → SupportedOn S β' →
      pwqLeafSmooth P ch S β' ≤
        pwqLeafSmooth P ch S β + dot (pwqLeafSmoothGrad P ch S β) (vecSub β' β) +
          (L / 2) * normSq (vecSub β' β))
    {β0 βstar : RVec P.p} (hβ0 : PwqLeafBoxFeas P S β0) (hstar : PwqLeafBoxFeas P S βstar)
    (hR0 : normSq (vecSub β0 βstar) ≤ R2) (T : Nat) (hT : 0 < T) :
    let orbit : Nat → RVec P.p := fun k => Nat.rec β0 (fun _ s => pwqProxStep P ch S L s) k
    pwqLeafObj P ch S (orbit T) - pwqLeafObj P ch S βstar ≤ (L * R2) / (2 * (T : Rat)) := by
  intro orbit
  have hOrbFeas : ∀ k, PwqLeafBoxFeas P S (orbit k) := by
    intro k; induction k with
    | zero => exact hβ0
    | succ k _ => exact pwqProxStep_feas P ch S L (orbit k)
  have h := pwq_leaf_dgn_sublinear_convergence P ch S (Rat.le_of_lt hL) orbit βstar hR0
    (fun k => by
      have hd := pwq_prox_descent P ch hValid S hL hSmooth (hOrbFeas k)
      have hnn := r_mn (rat_div_nonneg (Rat.le_of_lt hL) (by decide : (0 : Rat) < 2))
        (normSq_nonneg (vecSub (pwqProxStep P ch S L (orbit k)) (orbit k)))
      exact r_tr hd (by have h1 := r_sub_le (Rat.le_refl (a := pwqLeafObj P ch S (orbit k))) hnn
                        rwa [r_sub_zero] at h1))
    (fun k => by
      rw [Rat.add_zero]
      exact pwq_prox_three_point P ch hValid S hL hSmooth (hOrbFeas k).2 hstar) T hT
  rwa [Rat.add_zero] at h

/-- **Computable DGN Sublinear Hitting-Time Theorem (`pwq_leaf_dgn_iters_hit`):** -/
public theorem pwq_leaf_dgn_iters_hit {L R2 delta eps : Rat} {T : Nat}
    (heps : delta < eps) (hT : pwqDgnIterBound L R2 delta eps ≤ T) :
    0 < T ∧ (L * R2) / (2 * (T : Rat)) + delta ≤ eps := by
  have hnot : ¬(eps ≤ delta) := r_not_le heps
  have hT' : max 1 (ratCeilNat ((L * R2) / (2 * (eps - delta)))) ≤ T := by
    unfold pwqDgnIterBound at hT; simp only [hnot, ↓reduceIte] at hT; exact hT
  have hTpos : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_left 1 _) hT')
  refine ⟨hTpos, ?_⟩
  have h2e : 0 < 2 * (eps - delta) := rat_mul_pos (by decide) (r_sub_pos heps)
  have h2T : 0 < 2 * (T : Rat) := rat_mul_pos (by decide) (Rat.natCast_pos.mpr hTpos)
  have hTge : (L * R2) / (2 * (eps - delta)) ≤ (T : Rat) :=
    r_tr (rat_le_ratCeilNat _)
      (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right 1 _) hT'))
  have hmul := (rat_div_le_iff h2e).mp hTge
  apply r_le_sub_iff.mp
  rw [rat_div_le_iff h2T]
  rwa [show (eps - delta) * (2 * (T : Rat)) = (T : Rat) * (2 * (eps - delta)) by ac_rfl]

end RegimeBConvergence

/-! ## 3. Exact Fenchel–Young Reduction, Strong Duality, & Dual-Gap Bounds -/

@[expose] public section

/-- Fixed-support PWQ leaf dual objective `pwqDataFitDual P.y ch θ - ∑_{j ∈ S} C j`. -/
def pwqLeafDualObj (P : UnifiedProb) (ch : PwqChannels P.n) (S : Fin P.p → Bool)
    (C : Fin P.p → Rat) (θ : RVec P.n) : Rat :=
  pwqDataFitDual P.y ch θ - finSum (fun j : Fin P.p => if S j then C j else 0)

/-- Support-restricted squared Frobenius norm `F_S = ∑_{j ∈ S} ‖X_j‖₂²`. -/
def pwqLeafFrobSq (P : UnifiedProb) (S : Fin P.p → Bool) : Rat :=
  finSum (fun j : Fin P.p => if S j then normSq (P.col j) else 0)

/-- Support-restricted squared box diameter `D_S² = ∑_{j ∈ S} (hiB j - loB j)²`. -/
def pwqLeafBoxDiamSq {p : Nat} (S : Fin p → Bool) (loB hiB : Fin p → Rat) : Rat :=
  finSum (fun j : Fin p => if S j then ratSq (hiB j - loB j) else 0)

/-- Exact finite-box per-coordinate Fenchel conjugate `sup_{z ∈ [loB j, hiB j]} (v z - pen j z)`. -/
def unifiedCoordConj (P : UnifiedProb) (loB hiB : Fin P.p → Rat) (j : Fin P.p) (v : Rat) : Rat :=
  if 0 < P.rho j then
    let z := ratClamp (loB j) (hiB j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    v * z - P.penCoord j z
  else
    let vlo := v * loB j - P.penCoord j (loB j)
    let vhi := v * hiB j - P.penCoord j (hiB j)
    if loB j ≤ 0 ∧ 0 ≤ hiB j then max 0 (max vlo vhi) else max vlo vhi

/-- Dual witness perturbation Lipschitz error bound for `pwqLeafDualObj`. -/
def pwqLeafDualThetaErr (n K : Nat) (M_X M_y M_β M_θ w_min_pos δ_θ : Rat) : Rat :=
  (n : Rat) * (M_y + M_θ / w_min_pos + (K : Rat) * M_X * M_β) * δ_θ

/-- **Computable Floating-Point Dual-Gap Floor (`pwqLeafFpFloor`, Regime A `ρ_min > 0`):** -/
def pwqLeafFpFloor
    (L_leaf μ_eff W_max F_S ρ_min δ_step E_dual_theta E_primal_fp E_dual_fp : Rat) : Rat :=
  let C_gap := 2 + 2 * W_max * F_S / ρ_min
  let E_prim := (L_leaf / μ_eff) * δ_step
  (1 + 4 * u64) * (C_gap * E_prim + E_dual_theta + E_primal_fp + E_dual_fp) + 4 * eta64

/-- **Computable Iteration Bound (`pwqLeafIterBound`, Regime A `ρ_min > 0`):** -/
def pwqLeafIterBound
    (L_leaf μ_eff W_max F_S ρ_min H0 δ_step E_dual_theta E_primal_fp E_dual_fp tol : Rat) : Nat :=
  let fl := pwqLeafFpFloor L_leaf μ_eff W_max F_S ρ_min δ_step E_dual_theta E_primal_fp E_dual_fp
  let scale := (1 + 4 * u64) * (2 + 2 * W_max * F_S / ρ_min)
  pwqScLogIterBound L_leaf μ_eff H0 ((tol - fl) / scale)

/-- **Computable Base Floating-Point Gap Floor (`pwqLeafFpFloorBox`, `ρ = 0` finite box):** -/
def pwqLeafFpFloorBox (E_dual_theta E_primal_fp E_dual_fp : Rat) : Rat :=
  (1 + 4 * u64) * (E_dual_theta + E_primal_fp + E_dual_fp) + 4 * eta64

/-- **Computable Iteration Bound (`pwqLeafIterBoundBox`, `ρ = 0` unclipped-RSC finite box):** -/
def pwqLeafIterBoundBox
    (L_leaf μ_eff W_max D_S2 F_S H0 E_dual_theta E_primal_fp E_dual_fp tol : Rat) : Nat :=
  let fl := pwqLeafFpFloorBox E_dual_theta E_primal_fp E_dual_fp
  let η := (tol - fl) / (1 + 4 * u64)
  let eps := (η / 2) / (1 + W_max * D_S2 * F_S / η)
  pwqScLogIterBound L_leaf μ_eff H0 eps

end

section DualGapClosure

/-- **Exact Natural-Dual Fenchel–Young Data-Fit Identity (Dual Minus Primal):**
`pwqDataFitDual P.y ch (pwqNatDual P ch β) - pwqDataFit ch (P.res β) = ⟨X β, θ(β)⟩`! -/
public theorem pwq_dataFitDual_sub_fit_natDual (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β : RVec P.p) :
    pwqDataFitDual P.y ch (pwqNatDual P ch β) - pwqDataFit ch (P.res β) =
      dot (P.matVec β) (pwqNatDual P ch β) := by
  unfold pwqDataFitDual pwqDataFit dot
  have hfy : finSum (fun i : Fin P.n =>
      pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i) +
        pwqPointConj (ch.wPos i) (ch.wNeg i) (pwqNatDual P ch β i)) =
      finSum (fun i : Fin P.n => P.res β i * pwqNatDual P ch β i) :=
    finSum_congr fun i => pwq_fenchel_young_eq_deriv (hValid i) (P.res β i)
  rw [finSum_add] at hfy
  have hres : finSum (fun i : Fin P.n => P.res β i * pwqNatDual P ch β i) =
      finSum (fun i : Fin P.n => P.y i * pwqNatDual P ch β i) -
      finSum (fun i : Fin P.n => P.matVec β i * pwqNatDual P ch β i) := by
    rw [← finSum_sub]; exact finSum_congr fun i => r_sub_mul (P.y i) (P.matVec β i) _
  have hre : finSum (fun i : Fin P.n => P.y i * pwqNatDual P ch β i) -
        finSum (fun i : Fin P.n => pwqPointConj (ch.wPos i) (ch.wNeg i) (pwqNatDual P ch β i)) -
        finSum (fun i : Fin P.n =>
          pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i)) =
      finSum (fun i : Fin P.n => P.y i * pwqNatDual P ch β i) -
        (finSum (fun i : Fin P.n =>
            pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res β i)) +
          finSum (fun i : Fin P.n =>
            pwqPointConj (ch.wPos i) (ch.wNeg i) (pwqNatDual P ch β i))) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rw [hre, hfy, hres]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show finSum (fun i => P.y i * pwqNatDual P ch β i) +
        (-finSum (fun i => P.y i * pwqNatDual P ch β i) +
          finSum (fun i => P.matVec β i * pwqNatDual P ch β i)) =
      (finSum (fun i => P.y i * pwqNatDual P ch β i) +
        -finSum (fun i => P.y i * pwqNatDual P ch β i)) +
      finSum (fun i => P.matVec β i * pwqNatDual P ch β i) by ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add]

/-- **Exact Natural-Dual Fenchel–Young Data-Fit Identity (Primal Minus Dual):**
`pwqDataFit ch (P.res β) - pwqDataFitDual P.y ch (pwqNatDual P ch β) = -⟨X β, θ(β)⟩`. -/
public theorem pwq_dataFit_sub_dual_natDual (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (β : RVec P.p) :
    pwqDataFit ch (P.res β) - pwqDataFitDual P.y ch (pwqNatDual P ch β) =
      -dot (P.matVec β) (pwqNatDual P ch β) := by
  rw [← r_neg_sub, pwq_dataFitDual_sub_fit_natDual P ch hValid β]

/-- **Fixed-Support PWQ Leaf Weak Duality (`pwq_leaf_weak_duality`):** -/
public theorem pwq_leaf_weak_duality (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (C : Fin P.p → Rat) (θ : RVec P.n)
    (hDual : ∀ i : Fin P.n, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ i))
    (hC : ∀ j : Fin P.p, S j = true → ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z →
      P.xtVec θ j * z ≤ P.penCoord j z + C j)
    {β : RVec P.p} (hβ : PwqLeafBoxFeas P S β) :
    pwqLeafDualObj P ch S C θ ≤ pwqLeafObj P ch S β := by
  have hfit := pwq_dataFit_fenchel P ch hValid β θ hDual
  rw [unified_dot_matVec] at hfit
  have hcoord : dot β (P.xtVec θ) ≤
      finSum (fun j : Fin P.p => if S j then P.penCoord j (β j) else 0) +
      finSum (fun j : Fin P.p => if S j then C j else 0) := by
    unfold dot; rw [← finSum_add]; refine finSum_le fun j => ?_
    cases hSj : S j with
    | false => rw [hβ.2 j hSj]; simp [Rat.zero_mul, Rat.add_zero]
    | true =>
      simp only [↓reduceIte]; rw [Rat.mul_comm]
      exact hC j hSj (β j) (hβ.1 j hSj).1 (hβ.1 j hSj).2
  unfold pwqLeafDualObj pwqLeafObj
  apply r_sub_le_iff.mpr
  have h1 := r_tr hfit (r_al hcoord)
  rwa [show pwqDataFit ch (P.res β) +
      (finSum (fun j => if S j then P.penCoord j (β j) else 0) +
        finSum (fun j => if S j then C j else 0)) =
    pwqDataFit ch (P.res β) + finSum (fun j => if S j then P.penCoord j (β j) else 0) +
      finSum (fun j => if S j then C j else 0) by ac_rfl] at h1

/-- **Pure Coordinate-Optimality Reduction of the Leaf Primal-Dual Gap at `θ(β)`:** -/
public theorem pwq_leaf_gap_eq_coord_gap (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (C : Fin P.p → Rat)
    {β : RVec P.p} (hS : SupportedOn S β) :
    let θ := pwqNatDual P ch β
    pwqLeafObj P ch S β - pwqLeafDualObj P ch S C θ =
      finSum (fun j : Fin P.p =>
        if S j then P.penCoord j (β j) + C j - P.xtVec θ j * β j else 0) := by
  intro θ
  have hdot : dot (P.matVec β) θ =
      finSum (fun j : Fin P.p => if S j then P.xtVec θ j * β j else 0) := by
    rw [unified_dot_matVec]; unfold dot; refine finSum_congr fun j => ?_
    cases hSj : S j with
    | false => rw [hS j hSj]; simp [Rat.zero_mul]
    | true => simp [Rat.mul_comm]
  unfold pwqLeafObj pwqLeafDualObj
  have hre : pwqDataFit ch (P.res β) +
        finSum (fun j => if S j then P.penCoord j (β j) else 0) -
        (pwqDataFitDual P.y ch θ - finSum (fun j => if S j then C j else 0)) =
      (pwqDataFit ch (P.res β) - pwqDataFitDual P.y ch θ) +
        finSum (fun j => if S j then P.penCoord j (β j) else 0) +
        finSum (fun j => if S j then C j else 0) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hre, pwq_dataFit_sub_dual_natDual P ch hValid β, hdot]
  have hfin : -finSum (fun j => if S j then P.xtVec θ j * β j else 0) +
        finSum (fun j => if S j then P.penCoord j (β j) else 0) +
        finSum (fun j => if S j then C j else 0) =
      finSum (fun j => if S j then P.penCoord j (β j) else 0) +
        finSum (fun j => if S j then C j else 0) -
        finSum (fun j => if S j then P.xtVec θ j * β j else 0) := by
    simp only [Rat.sub_eq_add_neg]; ac_rfl
  rw [hfin, ← finSum_add, ← finSum_sub]
  refine finSum_congr fun j => ?_
  cases S j <;> simp [Rat.add_zero, r_sub_zero]

/-! ### Exact Finite-Box Coordinate Conjugate (`unifiedCoordConj`) -/

private theorem ratClamp_eq_pwqOptClamp {l h x : Rat} (hlh : l ≤ h) :
    ratClamp l h x = pwqOptClamp (some l) (some h) x := by
  unfold ratClamp pwqOptClamp; dsimp only
  by_cases hxl : x < l
  · have hnh : ¬(h < l) := fun hlt => r_not_le hlt hlh
    simp [hxl, hnh]
  · simp [hxl]

public theorem unifiedCoordConj_attained (P : UnifiedProb) (loB hiB : Fin P.p → Rat)
    (j : Fin P.p) (hlh : loB j ≤ hiB j) (v : Rat) :
    ∃ z : Rat, (loB j ≤ z ∧ z ≤ hiB j) ∧
      unifiedCoordConj P loB hiB j v = v * z - P.penCoord j z := by
  unfold unifiedCoordConj
  by_cases hρ : 0 < P.rho j
  · simp only [hρ, ↓reduceIte]
    exact ⟨_, ratClamp_mem hlh, rfl⟩
  · simp only [hρ, ↓reduceIte]
    have hρ0 : P.rho j = 0 := Rat.le_antisymm (r_le_of_not_lt hρ) (P.hrho j)
    have hpen0 : v * 0 - P.penCoord j 0 = 0 := by
      unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
      simp [Rat.mul_zero, Rat.add_zero, r_sub_zero]
    let vlo := v * loB j - P.penCoord j (loB j)
    let vhi := v * hiB j - P.penCoord j (hiB j)
    by_cases h0in : loB j ≤ 0 ∧ 0 ≤ hiB j
    · simp only [h0in, and_self, ↓reduceIte]
      change ∃ z, (loB j ≤ z ∧ z ≤ hiB j) ∧ max 0 (max vlo vhi) = v * z - P.penCoord j z
      change ∃ z, (loB j ≤ z ∧ z ≤ hiB j) ∧
        (if (0 : Rat) ≤ max vlo vhi then max vlo vhi else 0) = v * z - P.penCoord j z
      split
      · change ∃ z, (loB j ≤ z ∧ z ≤ hiB j) ∧
          (if vlo ≤ vhi then vhi else vlo) = v * z - P.penCoord j z
        split
        · exact ⟨hiB j, ⟨hlh, Rat.le_refl⟩, rfl⟩
        · exact ⟨loB j, ⟨Rat.le_refl, hlh⟩, rfl⟩
      · exact ⟨0, h0in, hpen0.symm⟩
    · simp only [h0in, ↓reduceIte]
      change ∃ z, (loB j ≤ z ∧ z ≤ hiB j) ∧
        (if vlo ≤ vhi then vhi else vlo) = v * z - P.penCoord j z
      split
      · exact ⟨hiB j, ⟨hlh, Rat.le_refl⟩, rfl⟩
      · exact ⟨loB j, ⟨Rat.le_refl, hlh⟩, rfl⟩

private theorem linear_le_max_endpoints {c a b z : Rat} (ha : a ≤ z) (hb : z ≤ b) :
    c * z ≤ max (c * a) (c * b) := by
  by_cases hc : 0 ≤ c
  · exact r_tr (r_ml hb hc) (r_max_ge_r _ _)
  · have hcn : 0 ≤ -c := r_neg_nn (Rat.le_of_lt (r_lt_of_not_le hc))
    have hm := r_ml ha hcn
    rw [Rat.neg_mul, Rat.neg_mul] at hm
    have hle := Rat.neg_le_neg hm
    rw [Rat.neg_neg, Rat.neg_neg] at hle
    exact r_tr hle (r_max_ge_l _ _)

private theorem lin_minus_l1_nonneg {lp ln v x : Rat} (hx : 0 ≤ x) :
    v * x - (lp * ratPosPart x + ln * ratNegPart x) = (v - lp) * x := by
  have hp : ratPosPart x = x := by unfold ratPosPart; simp [hx]
  have hn : ratNegPart x = 0 := by
    unfold ratNegPart; by_cases h0 : x ≤ 0
    · simp [Rat.le_antisymm h0 hx]
    · simp [h0]
  rw [hp, hn, Rat.mul_zero, Rat.add_zero, r_sub_mul]

private theorem lin_minus_l1_nonpos {lp ln v x : Rat} (hx : x ≤ 0) :
    v * x - (lp * ratPosPart x + ln * ratNegPart x) = (v + ln) * x := by
  have hp : ratPosPart x = 0 := by
    unfold ratPosPart; by_cases h0 : 0 ≤ x
    · simp [Rat.le_antisymm hx h0]
    · simp [h0]
  have hn : ratNegPart x = -x := by unfold ratNegPart; simp [hx]
  rw [hp, hn, Rat.mul_zero, Rat.zero_add, Rat.mul_neg, Rat.add_mul,
    Rat.sub_eq_add_neg, Rat.neg_neg]

public theorem unifiedCoordConj_fenchel (P : UnifiedProb) (loB hiB : Fin P.p → Rat)
    (j : Fin P.p) (hlh : loB j ≤ hiB j) (v : Rat) {z : Rat} (hlo : loB j ≤ z) (hhi : z ≤ hiB j) :
    v * z ≤ P.penCoord j z + unifiedCoordConj P loB hiB j v := by
  unfold unifiedCoordConj
  by_cases hρ : 0 < P.rho j
  · simp only [hρ, ↓reduceIte]
    have hopt := prox1d_subgrad_opt (lo := some (loB j)) (hi := some (hiB j))
      hρ (P.hlamPos j) (P.hlamNeg j) (by simp [optBoundLe, hlh]) v z hlo hhi
    dsimp only at hopt
    rw [← ratClamp_eq_pwqOptClamp hlh] at hopt
    let zStar := ratClamp (loB j) (hiB j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) v / P.rho j)
    have hq_ge : P.rho j * zStar * (z - zStar) ≤
        (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq zStar := by
      have hsq_nn : 0 ≤ (P.rho j / 2) * ratSq (z - zStar) :=
        r_mn (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      have h1 := r_le_add_r (a := P.rho j * zStar * (z - zStar)) hsq_nn
      have hid : (P.rho j / 2) * ratSq z - (P.rho j / 2) * ratSq zStar =
          P.rho j * zStar * (z - zStar) + (P.rho j / 2) * ratSq (z - zStar) := by
        rw [r_sq_sub z zStar]
        have h2 : (P.rho j / 2) * (2 * z * zStar) = P.rho j * zStar * z := by
          rw [show (P.rho j / 2) * (2 * z * zStar) = (P.rho j / 2 * 2) * (zStar * z) by ac_rfl,
            r_div_two_mul_two]; ac_rfl
        have hsum : (P.rho j / 2) * ratSq zStar + (P.rho j / 2) * ratSq zStar =
            P.rho j * zStar * zStar := by
          rw [← r_two_mul, show 2 * (P.rho j / 2 * ratSq zStar) =
            (P.rho j / 2 * 2) * ratSq zStar by ac_rfl, r_div_two_mul_two]; unfold ratSq; ac_rfl
        rw [Rat.mul_add, r_mul_sub (P.rho j / 2), r_mul_sub (P.rho j * zStar), h2]
        simp only [Rat.sub_eq_add_neg]
        rw [show P.rho j * zStar * z + -(P.rho j * zStar * zStar) +
              (P.rho j / 2 * ratSq z + -(P.rho j * zStar * z) + P.rho j / 2 * ratSq zStar) =
            (P.rho j * zStar * z + -(P.rho j * zStar * z)) +
              (P.rho j / 2 * ratSq z + (-(P.rho j * zStar * zStar) + P.rho j / 2 * ratSq zStar)) by
              ac_rfl, Rat.add_neg_cancel, Rat.zero_add, ← hsum, Rat.neg_add,
          show -((P.rho j / 2) * ratSq zStar) + -((P.rho j / 2) * ratSq zStar) +
              (P.rho j / 2) * ratSq zStar =
            (-((P.rho j / 2) * ratSq zStar) + (P.rho j / 2) * ratSq zStar) +
              -((P.rho j / 2) * ratSq zStar) by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
      rwa [hid]
    have hdiff : 0 ≤ P.penCoord j z - P.penCoord j zStar - v * (z - zStar) := by
      unfold UnifiedProb.penCoord
      rw [r_sub_mul] at hopt
      have h1 := r_tr hopt (r_ar (c := (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
          (P.lamPos j * ratPosPart zStar + P.lamNeg j * ratNegPart zStar))
        (r_sub_le hq_ge (Rat.le_refl (a := v * (z - zStar)))))
      rwa [show (P.rho j / 2 * ratSq z - P.rho j / 2 * ratSq zStar) - v * (z - zStar) +
            ((P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) -
              (P.lamPos j * ratPosPart zStar + P.lamNeg j * ratNegPart zStar)) =
          P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z + P.rho j / 2 * ratSq z -
            (P.lamPos j * ratPosPart zStar + P.lamNeg j * ratNegPart zStar +
              P.rho j / 2 * ratSq zStar) - v * (z - zStar) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
    apply r_le_of_sub_nn
    rwa [show P.penCoord j z + (v * zStar - P.penCoord j zStar) - v * z =
        P.penCoord j z - P.penCoord j zStar - v * (z - zStar) by
      rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl]
  · simp only [hρ, ↓reduceIte]
    have hρ0 : P.rho j = 0 := Rat.le_antisymm (r_le_of_not_lt hρ) (P.hrho j)
    have hpen_eq : ∀ x, P.penCoord j x = P.lamPos j * ratPosPart x + P.lamNeg j * ratNegPart x := by
      intro x; unfold UnifiedProb.penCoord
      rw [hρ0, show (0 : Rat) / 2 = 0 by rw [Rat.div_def, Rat.zero_mul], Rat.zero_mul, Rat.add_zero]
    have hgoal : v * z - P.penCoord j z ≤
        (if loB j ≤ 0 ∧ 0 ≤ hiB j then
          max 0 (max (v * loB j - P.penCoord j (loB j)) (v * hiB j - P.penCoord j (hiB j)))
        else max (v * loB j - P.penCoord j (loB j)) (v * hiB j - P.penCoord j (hiB j))) := by
      by_cases h0in : loB j ≤ 0 ∧ 0 ≤ hiB j
      · simp only [h0in, and_self, ↓reduceIte]
        by_cases hz : 0 ≤ z
        · rw [hpen_eq z, hpen_eq (hiB j), lin_minus_l1_nonneg hz, lin_minus_l1_nonneg h0in.2]
          have h1 := linear_le_max_endpoints (c := v - P.lamPos j) hz hhi
          rw [Rat.mul_zero] at h1
          change _ ≤ max 0 (max (v * loB j - P.penCoord j (loB j)) ((v - P.lamPos j) * hiB j))
          have h2 : max 0 ((v - P.lamPos j) * hiB j) ≤
              max 0 (max (v * loB j - P.penCoord j (loB j)) ((v - P.lamPos j) * hiB j)) := by
            change (if (0 : Rat) ≤ (v - P.lamPos j) * hiB j
              then (v - P.lamPos j) * hiB j else 0) ≤ _
            split
            · exact r_tr (r_max_ge_r _ _) (r_max_ge_r 0 _)
            · exact r_max_ge_l 0 _
          exact r_tr h1 h2
        · have hzn : z ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hz)
          rw [hpen_eq z, hpen_eq (loB j), lin_minus_l1_nonpos hzn, lin_minus_l1_nonpos h0in.1]
          have h1 := linear_le_max_endpoints (c := v + P.lamNeg j) hlo hzn
          rw [Rat.mul_zero] at h1
          have h2 : max ((v + P.lamNeg j) * loB j) 0 ≤
              max 0 (max ((v + P.lamNeg j) * loB j) (v * hiB j - P.penCoord j (hiB j))) := by
            change (if (v + P.lamNeg j) * loB j ≤ 0 then 0 else (v + P.lamNeg j) * loB j) ≤ _
            split
            · exact r_max_ge_l 0 _
            · exact r_tr (r_max_ge_l _ _) (r_max_ge_r 0 _)
          exact r_tr h1 h2
      · simp only [h0in, ↓reduceIte]
        by_cases hposL : 0 ≤ loB j
        · have hz : 0 ≤ z := r_tr hposL hlo
          have hh : 0 ≤ hiB j := r_tr hz hhi
          rw [hpen_eq z, hpen_eq (loB j), hpen_eq (hiB j),
            lin_minus_l1_nonneg hz, lin_minus_l1_nonneg hposL, lin_minus_l1_nonneg hh]
          exact linear_le_max_endpoints hlo hhi
        · have hloN : loB j ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hposL)
          have hhiN : hiB j ≤ 0 :=
            Rat.le_of_lt (r_lt_of_not_le fun hhiP => h0in ⟨hloN, hhiP⟩)
          have hzN : z ≤ 0 := r_tr hhi hhiN
          rw [hpen_eq z, hpen_eq (loB j), hpen_eq (hiB j),
            lin_minus_l1_nonpos hzN, lin_minus_l1_nonpos hloN, lin_minus_l1_nonpos hhiN]
          exact linear_le_max_endpoints hlo hhi
    have h1 := r_sub_le_iff.mp hgoal
    rwa [Rat.add_comm] at h1

public theorem unifiedCoordConj_lipschitz (P : UnifiedProb) (loB hiB : Fin P.p → Rat)
    (j : Fin P.p) (hlh : loB j ≤ hiB j) {M_j : Rat}
    (hlo : (loB j).abs ≤ M_j) (hhi : (hiB j).abs ≤ M_j) (v₁ v₂ : Rat) :
    (unifiedCoordConj P loB hiB j v₁ - unifiedCoordConj P loB hiB j v₂).abs ≤
      M_j * (v₁ - v₂).abs := by
  have hone : ∀ a b : Rat,
      unifiedCoordConj P loB hiB j a - unifiedCoordConj P loB hiB j b ≤ M_j * (a - b).abs := by
    intro a b
    obtain ⟨z, ⟨hz1, hz2⟩, hval⟩ := unifiedCoordConj_attained P loB hiB j hlh a
    have hfen := unifiedCoordConj_fenchel P loB hiB j hlh b hz1 hz2
    have hzAbs : z.abs ≤ M_j := by
      rw [rat_abs_le_iff] at hlo hhi ⊢; exact ⟨r_tr hlo.1 hz1, r_tr hz2 hhi.2⟩
    have hlin : (a - b) * z ≤ M_j * (a - b).abs := by
      have h1 := rat_le_abs ((a - b) * z); rw [rat_abs_mul] at h1
      have h2 := r_ml hzAbs (rat_abs_nonneg (a - b))
      rw [Rat.mul_comm (a - b).abs M_j] at h2; exact r_tr h1 h2
    have hbc : b * z - P.penCoord j z ≤ unifiedCoordConj P loB hiB j b :=
      r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hfen)
    have hsub : unifiedCoordConj P loB hiB j a - unifiedCoordConj P loB hiB j b ≤
        (a * z - P.penCoord j z) - (b * z - P.penCoord j z) := by
      rw [hval]; exact r_sub_le Rat.le_refl hbc
    rw [show a * z - P.penCoord j z - (b * z - P.penCoord j z) = (a - b) * z by
      rw [r_sub_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show a * z + -P.penCoord j z + (-(b * z) + P.penCoord j z) =
          (-P.penCoord j z + P.penCoord j z) + (a * z + -(b * z)) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add]] at hsub
    exact r_tr hsub hlin
  have h1 := hone v₁ v₂
  have h2 := hone v₂ v₁; rw [← r_neg_sub v₁ v₂, rat_abs_neg] at h2
  rw [rat_abs_le_iff]
  exact ⟨by have hn := Rat.neg_le_neg h2; rwa [r_neg_sub] at hn, h1⟩

/-! ### Exact Strong Duality & Dual-Gap Bounds in Terms of Primal Error `h(β)` -/

/-- **Exact Strong Duality on Fixed-Support Finite-Box PWQ Leaves (`pwq_leaf_strong_duality`):** -/
public theorem pwq_leaf_strong_duality (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {βstar : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ) :
    let θstar := pwqNatDual P ch βstar
    let Cstar := fun j => unifiedCoordConj P loB hiB j (P.xtVec θstar j)
    pwqLeafDualObj P ch S Cstar θstar = pwqLeafObj P ch S βstar := by
  intro θstar Cstar
  have hweak : pwqLeafDualObj P ch S Cstar θstar ≤ pwqLeafObj P ch S βstar :=
    pwq_leaf_weak_duality P ch hValid S Cstar θstar
      (fun i => pwqPointDeriv_dualFeas (hValid i) _)
      (fun j hSj z hlo hhi => by
        obtain ⟨hL, hH, hLH⟩ := hBox j hSj
        rw [hL] at hlo; rw [hH] at hhi
        exact unifiedCoordConj_fenchel P loB hiB j hLH _ hlo hhi) hstar
  have hgap_le0 : pwqLeafObj P ch S βstar - pwqLeafDualObj P ch S Cstar θstar ≤ 0 := by
    rw [pwq_leaf_gap_eq_coord_gap P ch hValid S Cstar hstar.2]
    conv => rhs; rw [← finSum_zero (n := P.p)]
    refine finSum_le fun j => ?_
    cases hSj : S j with
    | false => exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hL, hH, hLH⟩ := hBox j hSj
      obtain ⟨z, ⟨hz1, hz2⟩, hval⟩ := unifiedCoordConj_attained P loB hiB j hLH (P.xtVec θstar j)
      have hvi := pwq_leaf_opt_coord_vi P ch hValid S hstar hmin hSj
        (by rw [hL]; exact hz1) (by rw [hH]; exact hz2)
      have hρnn : 0 ≤ (P.rho j / 2) * ratSq (z - βstar j) :=
        r_mn (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      have h1 := r_tr (r_le_add_r hρnn) hvi
      change P.penCoord j (βstar j) + unifiedCoordConj P loB hiB j (P.xtVec θstar j) -
          P.xtVec θstar j * βstar j ≤ 0
      rw [hval]
      have hrew : P.penCoord j (βstar j) + (P.xtVec θstar j * z - P.penCoord j z) -
          P.xtVec θstar j * βstar j =
          -(P.penCoord j z - P.penCoord j (βstar j) - P.xtVec θstar j * (z - βstar j)) := by
        rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      have hnp := Rat.neg_le_neg (r_sub_nn h1)
      rw [Rat.neg_zero] at hnp
      rwa [← hrew] at hnp
  exact Rat.le_antisymm hweak (r_le_of_sub_nn (by
    have h := Rat.neg_le_neg hgap_le0; rwa [Rat.neg_zero, r_neg_sub] at h))

private theorem normSq_xtVec_S_le (P : UnifiedProb) (S : Fin P.p → Bool) (v : RVec P.n) :
    finSum (fun j : Fin P.p => if S j then ratSq (P.xtVec v j) else 0) ≤
      pwqLeafFrobSq P S * normSq v := by
  unfold pwqLeafFrobSq
  rw [Rat.mul_comm, ← finSum_mul_left]
  refine finSum_le fun j => ?_
  cases S j with
  | false => simp [Rat.mul_zero]
  | true => simp only [↓reduceIte]; rw [Rat.mul_comm]; exact cauchy_schwarz_sq (P.col j) v

private theorem pwq_leaf_dual_gap_decomp (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {βstar β : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) :
    let θ := pwqNatDual P ch β
    let θstar := pwqNatDual P ch βstar
    let C := fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)
    ∃ z : Fin P.p → Rat,
      (∀ j : Fin P.p, S j = true → loB j ≤ z j ∧ z j ≤ hiB j) ∧
      pwqLeafObj P ch S β - pwqLeafDualObj P ch S C θ ≤
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) +
        finSum (fun j : Fin P.p =>
          if S j then
            (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) -
              (P.rho j / 2) * ratSq (z j - βstar j)
          else 0) := by
  intro θ θstar C
  have hzEx : ∀ j : Fin P.p, ∃ zj : Rat,
      (S j = true → (loB j ≤ zj ∧ zj ≤ hiB j) ∧ C j = P.xtVec θ j * zj - P.penCoord j zj) := by
    intro j; by_cases hSj : S j = true
    · obtain ⟨_, _, hLH⟩ := hBox j hSj
      obtain ⟨zj, hboxj, hval⟩ := unifiedCoordConj_attained P loB hiB j hLH (P.xtVec θ j)
      exact ⟨zj, fun _ => ⟨hboxj, hval⟩⟩
    · exact ⟨0, fun h => absurd h hSj⟩
  classical
  let z : Fin P.p → Rat := fun j => Classical.choose (hzEx j)
  have hzSpec : ∀ j : Fin P.p, S j = true →
      (loB j ≤ z j ∧ z j ≤ hiB j) ∧ C j = P.xtVec θ j * z j - P.penCoord j (z j) :=
    fun j hSj => Classical.choose_spec (hzEx j) hSj
  refine ⟨z, fun j hSj => (hzSpec j hSj).1, ?_⟩
  rw [pwq_leaf_gap_eq_coord_gap P ch hValid S C hβ.2]
  have hterm3 : finSum (fun j : Fin P.p =>
      if S j then P.penCoord j (β j) - P.penCoord j (βstar j) -
        P.xtVec θstar j * (β j - βstar j) else 0) ≤
      pwqLeafObj P ch S β - pwqLeafObj P ch S βstar := by
    have hsubg := pwqDataFit_subgrad_le P ch hValid βstar β
    have hdot_eq : dot (pwqDataFitGrad P ch βstar) (vecSub β βstar) =
        -finSum (fun j : Fin P.p => if S j then P.xtVec θstar j * (β j - βstar j) else 0) := by
      unfold dot pwqDataFitGrad vecSub
      have h1 : finSum (fun j => -P.xtVec θstar j * (β j - βstar j)) =
          finSum (fun j => (-1 : Rat) * (if S j then P.xtVec θstar j * (β j - βstar j) else 0)) :=
        finSum_congr fun j => by
          cases hSj : S j with
          | false => rw [hβ.2 j hSj, hstar.2 j hSj]; simp [Rat.sub_self, Rat.mul_zero]
          | true => simp only [↓reduceIte, Rat.neg_mul, Rat.one_mul]
      rw [h1, finSum_mul_left, Rat.neg_mul, Rat.one_mul]
    have hfit_ge : -finSum (fun j => if S j then P.xtVec θstar j * (β j - βstar j) else 0) ≤
        pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar) := by
      rw [← hdot_eq]; apply r_le_sub_iff.mpr; rwa [Rat.add_comm]
    have hsplit : finSum (fun j : Fin P.p =>
          if S j then P.penCoord j (β j) - P.penCoord j (βstar j) -
            P.xtVec θstar j * (β j - βstar j) else 0) =
        (finSum (fun j => if S j then P.penCoord j (β j) else 0) -
          finSum (fun j => if S j then P.penCoord j (βstar j) else 0)) +
        (-finSum (fun j => if S j then P.xtVec θstar j * (β j - βstar j) else 0)) := by
      rw [← finSum_sub, ← Rat.sub_eq_add_neg, ← finSum_sub]
      refine finSum_congr fun j => ?_
      cases S j <;> simp [r_sub_zero]
    rw [hsplit]; unfold pwqLeafObj
    have h1 := r_al (c := finSum (fun j => if S j then P.penCoord j (β j) else 0) -
        finSum (fun j => if S j then P.penCoord j (βstar j) else 0)) hfit_ge
    rwa [show finSum (fun j => if S j then P.penCoord j (β j) else 0) -
          finSum (fun j => if S j then P.penCoord j (βstar j) else 0) +
          (pwqDataFit ch (P.res β) - pwqDataFit ch (P.res βstar)) =
        pwqDataFit ch (P.res β) + finSum (fun j => if S j then P.penCoord j (β j) else 0) -
          (pwqDataFit ch (P.res βstar) +
            finSum (fun j => if S j then P.penCoord j (βstar j) else 0)) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
  have hpoint : finSum (fun j : Fin P.p =>
        if S j then P.penCoord j (β j) + C j - P.xtVec θ j * β j else 0) ≤
      finSum (fun j : Fin P.p =>
        if S j then P.penCoord j (β j) - P.penCoord j (βstar j) -
          P.xtVec θstar j * (β j - βstar j) else 0) +
      finSum (fun j : Fin P.p =>
        if S j then
          (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) -
            (P.rho j / 2) * ratSq (z j - βstar j)
        else 0) := by
    rw [← finSum_add]; refine finSum_le fun j => ?_
    cases hSj : S j with
    | false => simp [Rat.add_zero]
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hL, hH, _⟩ := hBox j hSj
      have ⟨⟨hz1, hz2⟩, hval⟩ := hzSpec j hSj
      have hvi := pwq_leaf_opt_coord_vi P ch hValid S hstar hmin hSj
        (by rw [hL]; exact hz1) (by rw [hH]; exact hz2)
      have hvi' : P.xtVec θstar j * (z j - βstar j) -
          (P.penCoord j (z j) - P.penCoord j (βstar j)) ≤
          -((P.rho j / 2) * ratSq (z j - βstar j)) := by
        have h1 := Rat.neg_le_neg (r_sub_nn hvi); rw [Rat.neg_zero] at h1
        have h2 := r_ar (c := -((P.rho j / 2) * ratSq (z j - βstar j))) h1
        rw [Rat.zero_add] at h2
        rwa [show -(P.penCoord j (z j) - P.penCoord j (βstar j) -
              (P.xtVec θstar j * (z j - βstar j) + P.rho j / 2 * ratSq (z j - βstar j))) +
            -(P.rho j / 2 * ratSq (z j - βstar j)) =
          P.xtVec θstar j * (z j - βstar j) - (P.penCoord j (z j) - P.penCoord j (βstar j)) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show -P.penCoord j (z j) + P.penCoord j (βstar j) +
                (P.xtVec θstar j * (z j + -βstar j) + P.rho j / 2 * ratSq (z j + -βstar j)) +
                -(P.rho j / 2 * ratSq (z j + -βstar j)) =
              (P.rho j / 2 * ratSq (z j + -βstar j) + -(P.rho j / 2 * ratSq (z j + -βstar j))) +
                (P.xtVec θstar j * (z j + -βstar j) +
                  (-P.penCoord j (z j) + P.penCoord j (βstar j))) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at h2
      have hsplit : P.penCoord j (β j) + C j - P.xtVec θ j * β j =
          (P.penCoord j (β j) - P.penCoord j (βstar j) - P.xtVec θstar j * (β j - βstar j)) +
          (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) +
          (P.xtVec θstar j * (z j - βstar j) - (P.penCoord j (z j) - P.penCoord j (βstar j))) := by
        rw [hval, r_sub_mul, r_mul_sub, r_mul_sub, r_mul_sub, r_mul_sub]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show P.penCoord j (β j) + -P.penCoord j (βstar j) +
              (-(P.xtVec θstar j * β j) + P.xtVec θstar j * βstar j) +
              (P.xtVec θ j * z j + -(P.xtVec θ j * β j) +
                (-(P.xtVec θstar j * z j) + P.xtVec θstar j * β j)) +
              (P.xtVec θstar j * z j + -(P.xtVec θstar j * βstar j) +
                (-P.penCoord j (z j) + P.penCoord j (βstar j))) =
            (-P.penCoord j (βstar j) + P.penCoord j (βstar j)) +
              (-(P.xtVec θstar j * β j) + P.xtVec θstar j * β j) +
              (P.xtVec θstar j * βstar j + -(P.xtVec θstar j * βstar j)) +
              (-(P.xtVec θstar j * z j) + P.xtVec θstar j * z j) +
              (P.penCoord j (β j) + (P.xtVec θ j * z j + -P.penCoord j (z j)) +
                -(P.xtVec θ j * β j)) by ac_rfl,
          Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.neg_add_cancel,
          Rat.zero_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
      rw [hsplit]
      have h2 := r_al (c := (P.penCoord j (β j) - P.penCoord j (βstar j) -
        P.xtVec θstar j * (β j - βstar j)) + (P.xtVec θ j - P.xtVec θstar j) * (z j - β j)) hvi'
      rwa [show (P.penCoord j (β j) - P.penCoord j (βstar j) -
            P.xtVec θstar j * (β j - βstar j)) +
            (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) +
            -(P.rho j / 2 * ratSq (z j - βstar j)) =
          (P.penCoord j (β j) - P.penCoord j (βstar j) - P.xtVec θstar j * (β j - βstar j)) +
            ((P.xtVec θ j - P.xtVec θstar j) * (z j - β j) -
              P.rho j / 2 * ratSq (z j - βstar j)) by simp only [Rat.sub_eq_add_neg]; ac_rfl] at h2
  exact r_tr hpoint (r_ar hterm3)

/-- **Headline Dual-Gap Theorem A (`pwq_leaf_dual_gap_le`, Linear `O(h(β))` when `ρ_min > 0`):** -/
public theorem pwq_leaf_dual_gap_le (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {W_max ρ_min : Rat} (hρPos : 0 < ρ_min)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    {βstar β : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) :
    let θ := pwqNatDual P ch β
    let C := fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)
    pwqLeafObj P ch S β - pwqLeafDualObj P ch S C θ ≤
      (2 + 2 * W_max * pwqLeafFrobSq P S / ρ_min) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
  intro θ C
  let θstar := pwqNatDual P ch βstar
  obtain ⟨z, _, hdec⟩ := pwq_leaf_dual_gap_decomp P ch hValid S loB hiB hBox hstar hmin hβ
  have h2ρ : 0 < 2 * ρ_min := rat_mul_pos (by decide) hρPos
  have hsum_bd : finSum (fun j : Fin P.p =>
      if S j then
        (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) -
          (P.rho j / 2) * ratSq (z j - βstar j)
      else 0) ≤
      (1 / ρ_min) * finSum (fun j => if S j then ratSq (P.xtVec (vecSub θ θstar) j) else 0) +
        (ρ_min / 2) * normSq (vecSub β βstar) := by
    unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    refine finSum_le fun j => ?_
    cases hSj : S j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
      exact r_mn (rat_div_nonneg (Rat.le_of_lt hρPos) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
    | true =>
      simp only [↓reduceIte]
      have hxt : P.xtVec θ j - P.xtVec θstar j = P.xtVec (vecSub θ θstar) j := by
        unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]
        exact finSum_congr fun i => (r_mul_sub _ _ _).symm
      rw [hxt]
      let dv := P.xtVec (vecSub θ θstar) j
      have hρj : (ρ_min / 2) * ratSq (z j - βstar j) ≤ (P.rho j / 2) * ratSq (z j - βstar j) :=
        r_mr (rat_div_le_div_of_nonneg_right (hρMin j hSj) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg _)
      have hy1 := r_young_sub hρPos dv (z j - βstar j)
      have hy2 := r_young_sub hρPos dv (βstar j - β j)
      have hsq_eq : ratSq (βstar j - β j) = ratSq (β j - βstar j) := by
        rw [← r_neg_sub (βstar j) (β j)]; unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [hsq_eq] at hy2
      have h1 : dv * (z j - β j) - (P.rho j / 2) * ratSq (z j - βstar j) ≤
          (dv * (z j - βstar j) - (ρ_min / 2) * ratSq (z j - βstar j)) +
            dv * (βstar j - β j) := by
        rw [show dv * (z j - β j) = dv * (z j - βstar j) + dv * (βstar j - β j) by
          rw [← Rat.mul_add, r_sub_add_sub]]
        have hs := r_sub_le (Rat.le_refl (a := dv * (z j - βstar j) + dv * (βstar j - β j))) hρj
        rwa [show dv * (z j - βstar j) + dv * (βstar j - β j) -
            (ρ_min / 2) * ratSq (z j - βstar j) =
          (dv * (z j - βstar j) - (ρ_min / 2) * ratSq (z j - βstar j)) +
            dv * (βstar j - β j) by simp only [Rat.sub_eq_add_neg]; ac_rfl] at hs
      have h2 := r_add_le hy1 (r_sub_le_iff.mp hy2)
      have hsum2 : ratSq dv / (2 * ρ_min) + ratSq dv / (2 * ρ_min) = (1 / ρ_min) * ratSq dv := by
        refine r_eq_of_mul_right (r_ne_gt h2ρ) ?_
        rw [Rat.add_mul, r_div_mul_cancel (r_ne_gt h2ρ), ← r_two_mul,
          show 1 / ρ_min * ratSq dv * (2 * ρ_min) = (1 / ρ_min * ρ_min) * (2 * ratSq dv) by ac_rfl,
          r_div_mul_cancel (r_ne_gt hρPos), Rat.one_mul]
      have h3 := r_tr h1 h2
      rwa [show ratSq dv / (2 * ρ_min) + (ratSq dv / (2 * ρ_min) +
            ρ_min / 2 * ratSq (β j - βstar j)) =
          (ratSq dv / (2 * ρ_min) + ratSq dv / (2 * ρ_min)) +
            ρ_min / 2 * ratSq (β j - βstar j) by ac_rfl, hsum2] at h3
  have hqg := pwq_leaf_quadratic_growth P ch hValid S (μ_quad := 0) hρMin hstar hmin hβ
    ⟨Rat.le_refl, by
      rw [Rat.zero_mul]
      exact finSum_nonneg fun i => r_mn (pwqPairCurv_nonneg (hValid i) _ _) (ratSq_nonneg _)⟩
  rw [Rat.add_zero] at hqg
  have hcoco := pwq_leaf_cocoercive_natDual P ch hValid S hW hstar hmin hβ
  have hfrob := normSq_xtVec_S_le P S (vecSub θ θstar)
  have hfrob_nn : 0 ≤ pwqLeafFrobSq P S :=
    finSum_nonneg fun j => by cases S j <;> simp [normSq_nonneg]
  have hxt_bd : (1 / ρ_min) *
        finSum (fun j => if S j then ratSq (P.xtVec (vecSub θ θstar) j) else 0) ≤
      (2 * W_max * pwqLeafFrobSq P S / ρ_min) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
    have h1 := r_ml (r_tr hfrob (r_ml hcoco hfrob_nn))
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρPos)
    rwa [show 1 / ρ_min * (pwqLeafFrobSq P S * (2 * W_max *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar))) =
        (2 * W_max * pwqLeafFrobSq P S / ρ_min) *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) by
      rw [Rat.div_def (1 : Rat), Rat.one_mul, Rat.div_def]; ac_rfl] at h1
  have htot := r_tr hdec (r_al (r_tr hsum_bd (r_add_le hxt_bd hqg)))
  rwa [show (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) +
        ((2 * W_max * pwqLeafFrobSq P S / ρ_min) * (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) +
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar)) =
      (2 + 2 * W_max * pwqLeafFrobSq P S / ρ_min) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) by
    rw [Rat.add_mul, r_two_mul (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar)]; ac_rfl] at htot

/-- **Headline Dual-Gap Theorem B (`pwq_leaf_dual_gap_le_box`, Valid at `ρ = 0` and `μ_eff = 0`):**
For ANY finite-box PWQ leaf and ANY AM-GM scale `η > 0`:
`G(β) ≤ (1 + W_max * D_S² * F_S / η) * (F(β) - F(β*)) + η / 2`! -/
public theorem pwq_leaf_dual_gap_le_box (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {W_max η : Rat} (hη : 0 < η)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    {βstar β : RVec P.p} (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β) :
    let θ := pwqNatDual P ch β
    let C := fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)
    pwqLeafObj P ch S β - pwqLeafDualObj P ch S C θ ≤
      (1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) + η / 2 := by
  intro θ C
  let θstar := pwqNatDual P ch βstar
  obtain ⟨z, hzBox, hdec⟩ := pwq_leaf_dual_gap_decomp P ch hValid S loB hiB hBox hstar hmin hβ
  let u : RVec P.p := fun j => if S j then hiB j - loB j else 0
  let w : RVec P.p := fun j => if S j then (P.xtVec (vecSub θ θstar) j).abs else 0
  have hsum_le : finSum (fun j : Fin P.p =>
      if S j then
        (P.xtVec θ j - P.xtVec θstar j) * (z j - β j) - (P.rho j / 2) * ratSq (z j - βstar j)
      else 0) ≤ dot u w := by
    unfold dot; refine finSum_le fun j => ?_
    cases hSj : S j with
    | false => dsimp only [u, w]; simp [hSj]
    | true =>
      dsimp only [u, w]; simp only [hSj, ↓reduceIte]
      have hρnn : 0 ≤ (P.rho j / 2) * ratSq (z j - βstar j) :=
        r_mn (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      have hdrop := r_sub_le (Rat.le_refl (a := (P.xtVec θ j - P.xtVec θstar j) * (z j - β j))) hρnn
      rw [r_sub_zero] at hdrop
      have hxt : P.xtVec θ j - P.xtVec θstar j = P.xtVec (vecSub θ θstar) j := by
        unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]
        exact finSum_congr fun i => (r_mul_sub _ _ _).symm
      rw [hxt] at hdrop ⊢
      obtain ⟨hL, hH, _⟩ := hBox j hSj
      have hβ1 : loB j ≤ β j := by have := (hβ.1 j hSj).1; rwa [hL] at this
      have hβ2 : β j ≤ hiB j := by have := (hβ.1 j hSj).2; rwa [hH] at this
      have ⟨hz1, hz2⟩ := hzBox j hSj
      have hdiam : (z j - β j).abs ≤ hiB j - loB j := by
        rw [rat_abs_le_iff]
        exact ⟨by have h := r_sub_le hz1 hβ2; rwa [r_neg_sub], r_sub_le hz2 hβ1⟩
      have habs := rat_le_abs (P.xtVec (vecSub θ θstar) j * (z j - β j))
      rw [rat_abs_mul] at habs
      have hmul := r_ml hdiam (rat_abs_nonneg (P.xtVec (vecSub θ θstar) j))
      rw [Rat.mul_comm (P.xtVec (vecSub θ θstar) j).abs (hiB j - loB j)] at hmul
      exact r_tr hdrop (r_tr habs hmul)
  have hcs := cauchy_schwarz_sq u w
  have hu_ns : normSq u = pwqLeafBoxDiamSq S loB hiB := by
    unfold normSq pwqLeafBoxDiamSq; refine finSum_congr fun j => ?_
    dsimp only [u]; cases S j <;> simp [ratSq]
  have hw_ns : normSq w =
      finSum (fun j => if S j then ratSq (P.xtVec (vecSub θ θstar) j) else 0) := by
    unfold normSq; refine finSum_congr fun j => ?_
    dsimp only [w]; cases S j with
    | false => simp [ratSq]
    | true => simp only [↓reduceIte, rat_abs_sq]
  have hD_nn : 0 ≤ pwqLeafBoxDiamSq S loB hiB :=
    finSum_nonneg fun j => by cases S j <;> simp [ratSq_nonneg]
  have hF_nn : 0 ≤ pwqLeafFrobSq P S :=
    finSum_nonneg fun j => by cases S j <;> simp [normSq_nonneg]
  have hcoco := pwq_leaf_cocoercive_natDual P ch hValid S hW hstar hmin hβ
  have hsq_bd : ratSq (dot u w) ≤
      2 * W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
    rw [hu_ns, hw_ns] at hcs
    have h1 := r_tr (normSq_xtVec_S_le P S (vecSub θ θstar)) (r_ml hcoco hF_nn)
    have h2 := r_tr hcs (r_ml h1 hD_nn)
    rwa [show pwqLeafBoxDiamSq S loB hiB *
          (pwqLeafFrobSq P S * (2 * W_max * (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar))) =
        2 * W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) by ac_rfl] at h2
  have h2η : 0 < 2 * η := rat_mul_pos (by decide) hη
  have hamgm : dot u w ≤ η / 2 + ratSq (dot u w) / (2 * η) := by
    have hy := r_young_sub hη (dot u w) 1
    rw [Rat.mul_one, show ratSq (1 : Rat) = 1 from Rat.mul_one 1, Rat.mul_one] at hy
    have h1 := r_sub_le_iff.mp hy; rwa [Rat.add_comm] at h1
  have hdiv := rat_div_le_div_of_nonneg_right hsq_bd h2η
  have hcancel : 2 * W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S *
      (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) / (2 * η) =
      (W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) := by
    refine r_eq_of_mul_right (r_ne_gt h2η) ?_
    rw [r_div_mul_cancel (r_ne_gt h2η),
      show W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) * (2 * η) =
        2 * (W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η * η) *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) by ac_rfl,
      r_div_mul_cancel (r_ne_gt hη)]; ac_rfl
  rw [hcancel] at hdiv
  have htot := r_tr hdec (r_al (r_tr hsum_le (r_tr hamgm (r_al hdiv))))
  rwa [show (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) +
        (η / 2 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η *
          (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar)) =
      (1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) + η / 2 by
    rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at htot

/-! ### Dual Witness Perturbation Lipschitz Bound (`pwqPointConj_lip`, `pwq_leaf_dualObj_lip`) -/

/-- **Pointwise Dual Conjugate Lipschitz Bound on Dual-Feasible Bounded Inputs:** -/
public theorem pwqPointConj_lip {wp wn w_min M_θ : Rat} {dLo dHi : Option Rat}
    (hv : PwqChannelValid wp wn dLo dHi) (hwPos : 0 < w_min) (hM : 0 ≤ M_θ)
    (hwpMin : wp ≠ 0 → w_min ≤ wp) (hwnMin : wn ≠ 0 → w_min ≤ wn)
    {a b : Rat} (hfa : pwqDualFeas dLo dHi a) (_hfb : pwqDualFeas dLo dHi b)
    (haM : a.abs ≤ M_θ) (hbM : b.abs ≤ M_θ) :
    pwqPointConj wp wn a - pwqPointConj wp wn b ≤ (M_θ / w_min) * (a - b).abs := by
  have h2w : 0 < 2 * w_min := rat_mul_pos (by decide) hwPos
  have hcoefNN : 0 ≤ M_θ / w_min := rat_div_nonneg hM hwPos
  have hpos_le : ∀ x w : Rat, 0 < x → w ≠ 0 → w_min ≤ w → x.abs ≤ M_θ →
      ratSq x / (2 * w) ≤ (M_θ / w_min) * x := fun x w hx _ hw hxM => by
    have h2w' : 0 < 2 * w := rat_mul_pos (by decide) (r_lt_le hwPos hw)
    have h1 : ratSq x / (2 * w) ≤ ratSq x / (2 * w_min) := by
      have hm := r_ml (rat_one_div_le_one_div h2w (r_ml hw (by decide : (0 : Rat) ≤ 2)))
        (ratSq_nonneg x)
      rwa [show ratSq x * (1 / (2 * w)) = ratSq x / (2 * w) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul],
           show ratSq x * (1 / (2 * w_min)) = ratSq x / (2 * w_min) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at hm
    have h2 : ratSq x / (2 * w_min) ≤ (M_θ / w_min) * x := by
      rw [rat_div_le_iff h2w]
      have hxx : ratSq x ≤ M_θ * x := by
        unfold ratSq; exact r_mr (r_tr (rat_le_abs x) hxM) (Rat.le_of_lt hx)
      have h2m : M_θ * x ≤ 2 * (M_θ * x) := by
        rw [r_two_mul]; exact r_le_add_r (r_mn hM (Rat.le_of_lt hx))
      have heq : M_θ / w_min * x * (2 * w_min) = 2 * (M_θ * x) := by
        rw [show M_θ / w_min * x * (2 * w_min) = (M_θ / w_min * w_min) * (2 * x) by ac_rfl,
          r_div_mul_cancel (r_ne_gt hwPos)]; ac_rfl
      rw [heq]; exact r_tr hxx h2m
    exact r_tr h1 h2
  have hsame : ∀ x y w : Rat, w ≠ 0 → w_min ≤ w → x.abs ≤ M_θ → y.abs ≤ M_θ →
      ratSq x / (2 * w) - ratSq y / (2 * w) ≤ (M_θ / w_min) * (x - y).abs :=
    fun x y w _ hw hxM hyM => by
      have h2w' : 0 < 2 * w := rat_mul_pos (by decide) (r_lt_le hwPos hw)
      have hsub : ratSq x / (2 * w) - ratSq y / (2 * w) = (x - y) * (x + y) / (2 * w) := by
        rw [Rat.div_def, Rat.div_def, ← r_sub_mul, ← Rat.div_def, r_sq_sub_sq]
      rw [hsub]
      have hnum : (x - y) * (x + y) ≤ (x - y).abs * (2 * M_θ) := by
        have h1 := rat_le_abs ((x - y) * (x + y)); rw [rat_abs_mul] at h1
        have hsum : (x + y).abs ≤ 2 * M_θ := by
          rw [r_two_mul]; exact r_tr (rat_abs_add_le x y) (r_add_le hxM hyM)
        exact r_tr h1 (r_ml hsum (rat_abs_nonneg _))
      have hdiv := rat_div_le_div_of_nonneg_right hnum h2w'
      have h1 : (x - y).abs * (2 * M_θ) / (2 * w) ≤ (x - y).abs * (2 * M_θ) / (2 * w_min) := by
        have hm := r_ml (rat_one_div_le_one_div h2w (r_ml hw (by decide : (0 : Rat) ≤ 2)))
          (r_mn (rat_abs_nonneg (x - y)) (r_mn (by decide : (0 : Rat) ≤ 2) hM))
        rwa [show (x - y).abs * (2 * M_θ) * (1 / (2 * w)) =
              (x - y).abs * (2 * M_θ) / (2 * w) by rw [Rat.div_def, Rat.div_def, Rat.one_mul],
             show (x - y).abs * (2 * M_θ) * (1 / (2 * w_min)) =
              (x - y).abs * (2 * M_θ) / (2 * w_min) by rw [Rat.div_def, Rat.div_def, Rat.one_mul]]
          at hm
      have h2 : (x - y).abs * (2 * M_θ) / (2 * w_min) = (M_θ / w_min) * (x - y).abs := by
        refine r_eq_of_mul_right (r_ne_gt h2w) ?_
        rw [r_div_mul_cancel (r_ne_gt h2w),
          show M_θ / w_min * (x - y).abs * (2 * w_min) =
            (M_θ / w_min * w_min) * (2 * (x - y).abs) by ac_rfl,
          r_div_mul_cancel (r_ne_gt hwPos)]; ac_rfl
      exact r_tr hdiv (h2 ▸ h1)
  have hcb_nn := pwqPointConj_nonneg hv.1 hv.2.1 b
  by_cases haP : 0 < a
  · have hwp0 : wp ≠ 0 := fun h0 => by
      have hh := hfa.2; rw [hv.2.2.2.2.1 h0] at hh; exact r_not_le haP hh
    have hca : pwqPointConj wp wn a = ratSq a / (2 * wp) := by
      unfold pwqPointConj; simp [haP, hwp0]
    rw [hca]
    by_cases hbP : 0 < b
    · have hcb : pwqPointConj wp wn b = ratSq b / (2 * wp) := by
        unfold pwqPointConj; simp [hbP, hwp0]
      rw [hcb]; exact hsame a b wp hwp0 (hwpMin hwp0) haM hbM
    · have hble0 : b ≤ 0 := r_le_of_not_lt hbP
      have ha_le : a ≤ (a - b).abs :=
        r_tr (r_le_of_sub_nn (by
          rw [show a - b - a = -b by
            simp only [Rat.sub_eq_add_neg]; rw [show a + -b + -a = (a + -a) + -b by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]]; exact r_neg_nn hble0)) (rat_le_abs _)
      have hsub := r_sub_le (Rat.le_refl (a := ratSq a / (2 * wp))) hcb_nn
      rw [r_sub_zero] at hsub
      exact r_tr hsub (r_tr (hpos_le a wp haP hwp0 (hwpMin hwp0) haM) (r_ml ha_le hcoefNN))
  · by_cases haN : a < 0
    · have hwn0 : wn ≠ 0 := fun h0 => by
        have hl := hfa.1; rw [hv.2.2.2.2.2 h0] at hl; exact r_not_le haN hl
      have hca : pwqPointConj wp wn a = ratSq a / (2 * wn) := by
        unfold pwqPointConj; simp [haP, haN, hwn0]
      rw [hca]
      by_cases hbN : b < 0
      · have hnotbP : ¬(0 < b) := fun hp => r_not_le (r_lt_le hp (Rat.le_of_lt hbN)) Rat.le_refl
        have hcb : pwqPointConj wp wn b = ratSq b / (2 * wn) := by
          unfold pwqPointConj; simp [hnotbP, hbN, hwn0]
        rw [hcb]; exact hsame a b wn hwn0 (hwnMin hwn0) haM hbM
      · have hbge0 : 0 ≤ b := r_le_of_not_lt hbN
        have hna_pos : 0 < -a := by have h := Rat.neg_lt_neg haN; rwa [Rat.neg_zero] at h
        have hna_abs : (-a).abs ≤ M_θ := by rwa [rat_abs_neg]
        have hna_le : -a ≤ (a - b).abs := by
          have h1 := rat_neg_le_abs (a - b)
          rw [r_neg_sub] at h1
          exact r_tr (by
            have h := r_ar (c := -a) hbge0; rwa [Rat.zero_add, ← Rat.sub_eq_add_neg] at h) h1
        have hsub := r_sub_le (Rat.le_refl (a := ratSq a / (2 * wn))) hcb_nn
        rw [r_sub_zero] at hsub
        have hsqn : ratSq a = ratSq (-a) := by
          unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        exact r_tr hsub (by
          rw [hsqn]
          exact r_tr (hpos_le (-a) wn hna_pos hwn0 (hwnMin hwn0) hna_abs) (r_ml hna_le hcoefNN))
    · have hca : pwqPointConj wp wn a = 0 := by unfold pwqPointConj; simp [haP, haN]
      rw [hca]
      have hsub := r_sub_le (Rat.le_refl (a := (0 : Rat))) hcb_nn
      rw [r_sub_zero] at hsub
      exact r_tr hsub (r_mn hcoefNN (rat_abs_nonneg _))

/-- **Dual Objective Perturbation Lipschitz Bound (`pwq_leaf_dualObj_lip`):** -/
public theorem pwq_leaf_dualObj_lip (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) {K : Nat} (hK : finCount S ≤ K)
    (loB hiB : Fin P.p → Rat) (hLH : ∀ j : Fin P.p, S j = true → loB j ≤ hiB j)
    {M_X M_y M_β M_θ w_min δ_θ : Rat}
    (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) (hMθ : 0 ≤ M_θ) (hwPos : 0 < w_min) (hδθ : 0 ≤ δ_θ)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X) (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hboxB : ∀ j, S j = true → (loB j).abs ≤ M_β ∧ (hiB j).abs ≤ M_β)
    (hwpMin : ∀ i, ch.wPos i ≠ 0 → w_min ≤ ch.wPos i)
    (hwnMin : ∀ i, ch.wNeg i ≠ 0 → w_min ≤ ch.wNeg i)
    {θ₁ θ₂ : RVec P.n}
    (hf1 : ∀ i, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ₁ i))
    (hf2 : ∀ i, pwqDualFeas (ch.dLo i) (ch.dHi i) (θ₂ i))
    (hb1 : ∀ i, (θ₁ i).abs ≤ M_θ) (hb2 : ∀ i, (θ₂ i).abs ≤ M_θ)
    (herr : ∀ i, (θ₂ i - θ₁ i).abs ≤ δ_θ) :
    pwqLeafDualObj P ch S (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ₁ j)) θ₁ -
      pwqLeafDualObj P ch S (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ₂ j)) θ₂ ≤
      pwqLeafDualThetaErr P.n K M_X M_y M_β M_θ w_min δ_θ := by
  have hyt : dot P.y θ₁ - dot P.y θ₂ ≤ (P.n : Rat) * M_y * δ_θ := by
    unfold dot; rw [← finSum_sub, Rat.mul_assoc, ← finSum_const (n := P.n)]
    refine finSum_le fun i => ?_
    rw [← r_mul_sub]
    have h1 := rat_le_abs (P.y i * (θ₁ i - θ₂ i))
    rw [rat_abs_mul, show (θ₁ i - θ₂ i).abs = (θ₂ i - θ₁ i).abs by
      rw [← rat_abs_neg, r_neg_sub]] at h1
    exact r_tr h1 (r_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (hy i) (herr i))
  have hconjF : finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₂ i)) -
      finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₁ i)) ≤
      (P.n : Rat) * (M_θ / w_min) * δ_θ := by
    rw [← finSum_sub, Rat.mul_assoc, ← finSum_const (n := P.n)]
    refine finSum_le fun i => ?_
    exact r_tr (pwqPointConj_lip (hValid i) hwPos hMθ (hwpMin i) (hwnMin i)
      (hf2 i) (hf1 i) (hb2 i) (hb1 i)) (r_ml (herr i) (rat_div_nonneg hMθ hwPos))
  have hconjC : finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₂ j) else 0) -
      finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₁ j) else 0) ≤
      (K : Rat) * ((P.n : Rat) * M_X * M_β * δ_θ) := by
    rw [← finSum_sub]
    have h1 := finSum_le
      (f := fun j => (if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₂ j) else 0) -
        (if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₁ j) else 0))
      (g := fun j => if S j then (P.n : Rat) * M_X * M_β * δ_θ else 0) fun j => by
        cases hSj : S j with
        | false => simp [Rat.sub_self]
        | true =>
          simp only [↓reduceIte]
          have hlip := (rat_abs_le_iff.mp (unifiedCoordConj_lipschitz P loB hiB j (hLH j hSj)
            (hboxB j hSj).1 (hboxB j hSj).2 (P.xtVec θ₂ j) (P.xtVec θ₁ j))).2
          have hxt : (P.xtVec θ₂ j - P.xtVec θ₁ j).abs ≤ (P.n : Rat) * M_X * δ_θ := by
            unfold UnifiedProb.xtVec dot UnifiedProb.col
            rw [← finSum_sub, finSum_congr (g := fun i => P.X i j * (θ₂ i - θ₁ i))
              (fun _ => (r_mul_sub _ _ _).symm)]
            refine r_tr (finSum_abs_le_l1 _) ?_
            rw [Rat.mul_assoc, ← finSum_const (n := P.n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]
              exact r_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (hX i j) (herr i)
          have hm := r_ml hxt hMβ
          rw [show M_β * ((P.n : Rat) * M_X * δ_θ) = (P.n : Rat) * M_X * M_β * δ_θ by ac_rfl] at hm
          exact r_tr hlip hm
    rw [finSum_ite_bool_const] at h1
    exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr hK)
      (r_mn (r_mn (r_mn (Rat.natCast_nonneg (a := P.n)) hMX) hMβ) hδθ))
  unfold pwqLeafDualObj pwqDataFitDual pwqLeafDualThetaErr
  have hre : (dot P.y θ₁ - finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₁ i)) -
        finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₁ j) else 0)) -
      (dot P.y θ₂ - finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₂ i)) -
        finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₂ j) else 0)) =
      (dot P.y θ₁ - dot P.y θ₂) +
      (finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₂ i)) -
        finSum (fun i => pwqPointConj (ch.wPos i) (ch.wNeg i) (θ₁ i))) +
      (finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₂ j) else 0) -
        finSum (fun j => if S j then unifiedCoordConj P loB hiB j (P.xtVec θ₁ j) else 0)) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hre]
  have htot := r_add_le (r_add_le hyt hconjF) hconjC
  rwa [show (P.n : Rat) * M_y * δ_θ + (P.n : Rat) * (M_θ / w_min) * δ_θ +
        (K : Rat) * ((P.n : Rat) * M_X * M_β * δ_θ) =
      (P.n : Rat) * (M_y + M_θ / w_min + (K : Rat) * M_X * M_β) * δ_θ by
    rw [Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.add_mul]; ac_rfl] at htot

/-! ## 4. Computable Floating-Point Floor, Iteration Bounds, & Certificate Closure -/

public theorem pwqLeafIterBound_hit {L_leaf μ_eff W_max F_S ρ_min H0 δ_step
    E_dual_theta E_primal_fp E_dual_fp tol : Rat} {T : Nat}
    (hL : 0 < L_leaf) (hμPos : 0 < μ_eff) (hμLe : μ_eff ≤ L_leaf)
    (hW : 0 ≤ W_max) (hF : 0 ≤ F_S) (hρ : 0 < ρ_min) (hH0 : 0 ≤ H0)
    (hFloor : pwqLeafFpFloor L_leaf μ_eff W_max F_S ρ_min δ_step
      E_dual_theta E_primal_fp E_dual_fp < tol)
    (hT : pwqLeafIterBound L_leaf μ_eff W_max F_S ρ_min H0 δ_step
      E_dual_theta E_primal_fp E_dual_fp tol ≤ T) :
    let scale := (1 + 4 * u64) * (2 + 2 * W_max * F_S / ρ_min)
    scale * (ratPow (1 - μ_eff / L_leaf) T * H0) +
      pwqLeafFpFloor L_leaf μ_eff W_max F_S ρ_min δ_step
        E_dual_theta E_primal_fp E_dual_fp ≤ tol := by
  intro scale
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hCpos : 0 < 2 + 2 * W_max * F_S / ρ_min :=
    r_lt_le (by decide : (0 : Rat) < 2)
      (r_le_add_r (rat_div_nonneg (r_mn (r_mn (by decide) hW) hF) hρ))
  have hscalePos : 0 < scale := rat_mul_pos h1uPos hCpos
  let fl := pwqLeafFpFloor L_leaf μ_eff W_max F_S ρ_min δ_step E_dual_theta E_primal_fp E_dual_fp
  have hhit := pwq_leaf_sc_log_iters_hit hL hμPos hμLe hH0
    (rat_div_pos (r_sub_pos hFloor) hscalePos) hT
  have hm := r_ml hhit (Rat.le_of_lt hscalePos)
  rw [r_mul_div_cancel (r_ne_gt hscalePos)] at hm
  exact r_le_sub_iff.mp hm

/-- **Headline End-to-End Dual-Gap Closure (`pwq_leaf_gap_closes`, Regime A `ρ_min > 0`):**
For ANY `tol > pwqLeafFpFloor ...`, after `T ≥ pwqLeafIterBound ...` perturbed proximal-gradient
iterations on a PWQ leaf, the outward-rounded floating-point certificate gap satisfies
`gap_hi ≤ tol`! -/
public theorem pwq_leaf_gap_closes (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {L_leaf ρ_min μ_quad W_max F_S H0 δ_step E_dual_theta E_primal_fp E_dual_fp tol : Rat}
    {T : Nat}
    (hL : 0 < L_leaf) (hρPos : 0 < ρ_min) (hμqNN : 0 ≤ μ_quad)
    (hμLe : ρ_min + μ_quad ≤ L_leaf) (hWnn : 0 ≤ W_max) (hH0nn : 0 ≤ H0)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (hF : pwqLeafFrobSq P S ≤ F_S)
    (hρMin : ∀ j : Fin P.p, S j = true → ρ_min ≤ P.rho j)
    {βstar β : RVec P.p} {θ : RVec P.n} {P_hi D_lo gap_hi : Rat}
    (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β)
    (hPrimConv : pwqLeafObj P ch S β - pwqLeafObj P ch S βstar ≤
      ratPow (1 - (ρ_min + μ_quad) / L_leaf) T * H0 + (L_leaf / (ρ_min + μ_quad)) * δ_step)
    (hθLip : pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
        (pwqNatDual P ch β) -
      pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ ≤ E_dual_theta)
    (hPHi : P_hi ≤ pwqLeafObj P ch S β + E_primal_fp)
    (hDLo : pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ - E_dual_fp ≤ D_lo)
    (hGap : (P_hi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < P_hi → gap_hi ≤ (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64))
    (hFloor : pwqLeafFpFloor L_leaf (ρ_min + μ_quad) W_max F_S ρ_min δ_step
      E_dual_theta E_primal_fp E_dual_fp < tol)
    (hT : pwqLeafIterBound L_leaf (ρ_min + μ_quad) W_max F_S ρ_min H0 δ_step
      E_dual_theta E_primal_fp E_dual_fp tol ≤ T)
    (hBaseNN : 0 ≤ (2 + 2 * W_max * F_S / ρ_min) * ((L_leaf / (ρ_min + μ_quad)) * δ_step) +
      E_dual_theta + E_primal_fp + E_dual_fp) :
    gap_hi ≤ tol := by
  let μ_eff := ρ_min + μ_quad
  have hμPos : 0 < μ_eff := r_lt_le hρPos (r_le_add_r hμqNN)
  have hFS_nn : 0 ≤ F_S := r_tr (finSum_nonneg fun j => by cases S j <;> simp [normSq_nonneg]) hF
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  by_cases hle : P_hi ≤ D_lo
  · have hg := hGap.1 hle
    have hfl := hFloor; unfold pwqLeafFpFloor at hfl
    have hnn := r_mn (Rat.le_of_lt h1uPos) hBaseNN
    exact Rat.le_of_lt (r_le_lt (r_tr hg (r_le_add_l hnn)) hfl)
  · have hg := hGap.2 (r_lt_of_not_le hle)
    have hdg := pwq_leaf_dual_gap_le P ch hValid S loB hiB hBox hρPos hW hρMin hstar hmin hβ
    have hC_le : 2 + 2 * W_max * pwqLeafFrobSq P S / ρ_min ≤ 2 + 2 * W_max * F_S / ρ_min :=
      r_al (rat_div_le_div_of_nonneg_right (r_ml hF (r_mn (by decide) hWnn)) hρPos)
    have hC_nn : 0 ≤ 2 + 2 * W_max * F_S / ρ_min :=
      r_an (by decide) (rat_div_nonneg (r_mn (r_mn (by decide) hWnn) hFS_nn) hρPos)
    have hprimNN : 0 ≤ pwqLeafObj P ch S β - pwqLeafObj P ch S βstar := r_sub_nn (hmin β hβ)
    have hdg2 : pwqLeafObj P ch S β -
        pwqLeafDualObj P ch S
          (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
          (pwqNatDual P ch β) ≤
        (2 + 2 * W_max * F_S / ρ_min) *
          (ratPow (1 - μ_eff / L_leaf) T * H0 + (L_leaf / μ_eff) * δ_step) :=
      r_tr hdg (r_tr (r_mr hC_le hprimNN) (r_ml hPrimConv hC_nn))
    have hgap_θ : pwqLeafObj P ch S β -
        pwqLeafDualObj P ch S (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ ≤
        (2 + 2 * W_max * F_S / ρ_min) * (ratPow (1 - μ_eff / L_leaf) T * H0) +
          ((2 + 2 * W_max * F_S / ρ_min) * ((L_leaf / μ_eff) * δ_step) + E_dual_theta) := by
      rw [← r_sub_add_sub (pwqLeafObj P ch S β)
        (pwqLeafDualObj P ch S
          (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
          (pwqNatDual P ch β))]
      have h1 := r_add_le hdg2 hθLip
      rwa [Rat.mul_add, Rat.add_assoc] at h1
    have hdiff : P_hi - D_lo ≤
        (2 + 2 * W_max * F_S / ρ_min) * (ratPow (1 - μ_eff / L_leaf) T * H0) +
          ((2 + 2 * W_max * F_S / ρ_min) * ((L_leaf / μ_eff) * δ_step) + E_dual_theta +
            E_primal_fp + E_dual_fp) := by
      have h1 := r_sub_le hPHi hDLo
      rw [show pwqLeafObj P ch S β + E_primal_fp -
            (pwqLeafDualObj P ch S
              (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ - E_dual_fp) =
          (pwqLeafObj P ch S β -
            pwqLeafDualObj P ch S (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ) +
            (E_primal_fp + E_dual_fp) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1
      have h2 := r_tr h1 (r_ar hgap_θ)
      rwa [show (2 + 2 * W_max * F_S / ρ_min) * (ratPow (1 - μ_eff / L_leaf) T * H0) +
            ((2 + 2 * W_max * F_S / ρ_min) * (L_leaf / μ_eff * δ_step) + E_dual_theta) +
            (E_primal_fp + E_dual_fp) =
          (2 + 2 * W_max * F_S / ρ_min) * (ratPow (1 - μ_eff / L_leaf) T * H0) +
            ((2 + 2 * W_max * F_S / ρ_min) * (L_leaf / μ_eff * δ_step) + E_dual_theta +
              E_primal_fp + E_dual_fp) by ac_rfl] at h2
    have hhit := pwqLeafIterBound_hit hL hμPos hμLe hWnn hFS_nn hρPos hH0nn hFloor hT
    have hm := r_tr hg (r_ar (r_ml hdiff (Rat.le_of_lt h1uPos)))
    rw [Rat.mul_add, ← Rat.mul_assoc] at hm
    dsimp only at hhit; unfold pwqLeafFpFloor at hhit
    rw [show (1 + 4 * u64) * (2 + 2 * W_max * F_S / ρ_min) *
            (ratPow (1 - μ_eff / L_leaf) T * H0) +
          (1 + 4 * u64) *
            ((2 + 2 * W_max * F_S / ρ_min) * (L_leaf / μ_eff * δ_step) + E_dual_theta +
              E_primal_fp + E_dual_fp) + 4 * eta64 =
        (1 + 4 * u64) * (2 + 2 * W_max * F_S / ρ_min) *
            (ratPow (1 - μ_eff / L_leaf) T * H0) +
          ((1 + 4 * u64) *
            ((2 + 2 * W_max * F_S / ρ_min) * (L_leaf / μ_eff * δ_step) + E_dual_theta +
              E_primal_fp + E_dual_fp) + 4 * eta64) by ac_rfl] at hm
    exact r_tr hm hhit

/-- **End-to-End `O(log(1/tol))` Dual-Gap Closure at `ρ = 0` under Unclipped RSC:** -/
public theorem pwq_leaf_gap_closes_box (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {L_leaf μ_eff W_max D_S2 F_S H0 E_dual_theta E_primal_fp E_dual_fp tol : Rat} {T : Nat}
    (hL : 0 < L_leaf) (hμPos : 0 < μ_eff) (hμLe : μ_eff ≤ L_leaf)
    (hWnn : 0 ≤ W_max) (hH0nn : 0 ≤ H0)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (hD : pwqLeafBoxDiamSq S loB hiB ≤ D_S2) (hF : pwqLeafFrobSq P S ≤ F_S)
    {βstar β : RVec P.p} {θ : RVec P.n} {P_hi D_lo gap_hi : Rat}
    (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hβ : PwqLeafBoxFeas P S β)
    (hPrimConv : pwqLeafObj P ch S β - pwqLeafObj P ch S βstar ≤
      ratPow (1 - μ_eff / L_leaf) T * H0)
    (hθLip : pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
        (pwqNatDual P ch β) -
      pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ ≤ E_dual_theta)
    (hPHi : P_hi ≤ pwqLeafObj P ch S β + E_primal_fp)
    (hDLo : pwqLeafDualObj P ch S
        (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ - E_dual_fp ≤ D_lo)
    (hGap : (P_hi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < P_hi → gap_hi ≤ (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64))
    (hFloor : pwqLeafFpFloorBox E_dual_theta E_primal_fp E_dual_fp < tol)
    (hT : pwqLeafIterBoundBox L_leaf μ_eff W_max D_S2 F_S H0
      E_dual_theta E_primal_fp E_dual_fp tol ≤ T)
    (hBaseNN : 0 ≤ E_dual_theta + E_primal_fp + E_dual_fp) :
    gap_hi ≤ tol := by
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  by_cases hle : P_hi ≤ D_lo
  · have hg := hGap.1 hle
    have hfl := hFloor; unfold pwqLeafFpFloorBox at hfl
    exact Rat.le_of_lt (r_le_lt (r_tr hg (r_le_add_l (r_mn (Rat.le_of_lt h1uPos) hBaseNN))) hfl)
  · have hg := hGap.2 (r_lt_of_not_le hle)
    let fl := pwqLeafFpFloorBox E_dual_theta E_primal_fp E_dual_fp
    let η := (tol - fl) / (1 + 4 * u64)
    have hηPos : 0 < η := rat_div_pos (r_sub_pos hFloor) h1uPos
    have hD_nn : 0 ≤ pwqLeafBoxDiamSq S loB hiB :=
      finSum_nonneg fun j => by cases S j <;> simp [ratSq_nonneg]
    have hF_nn : 0 ≤ pwqLeafFrobSq P S :=
      finSum_nonneg fun j => by cases S j <;> simp [normSq_nonneg]
    have hDF : pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S ≤ D_S2 * F_S :=
      r_mul_le_mul_nn hD_nn hF_nn hD hF
    have hC_le : 1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η ≤
        1 + W_max * D_S2 * F_S / η := by
      refine r_al (rat_div_le_div_of_nonneg_right ?_ hηPos)
      rw [Rat.mul_assoc W_max, Rat.mul_assoc W_max]; exact r_ml hDF hWnn
    have hCpos : 0 < 1 + W_max * D_S2 * F_S / η :=
      r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (rat_div_nonneg
        (r_mn (r_mn hWnn (r_tr hD_nn hD)) (r_tr hF_nn hF)) hηPos))
    have hhit := pwq_leaf_sc_log_iters_hit hL hμPos hμLe hH0nn
      (rat_div_pos (rat_div_pos hηPos (by decide : (0 : Rat) < 2)) hCpos) hT
    have hdg := pwq_leaf_dual_gap_le_box P ch hValid S loB hiB hBox hηPos hW hstar hmin hβ
    have hprimNN : 0 ≤ pwqLeafObj P ch S β - pwqLeafObj P ch S βstar := r_sub_nn (hmin β hβ)
    have hterm1 : (1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / η) *
        (pwqLeafObj P ch S β - pwqLeafObj P ch S βstar) ≤ η / 2 := by
      have h1 := r_tr (r_mr hC_le hprimNN)
        (r_ml (r_tr hPrimConv hhit) (Rat.le_of_lt hCpos))
      rwa [r_mul_div_cancel (r_ne_gt hCpos)] at h1
    have hdg_η : pwqLeafObj P ch S β -
        pwqLeafDualObj P ch S
          (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
          (pwqNatDual P ch β) ≤ η := by
      have h1 := r_tr hdg (r_ar hterm1)
      rwa [show η / 2 + η / 2 = η by rw [← r_two_mul, Rat.mul_comm, r_div_two_mul_two]] at h1
    have hdiff : P_hi - D_lo ≤ η + (E_dual_theta + E_primal_fp + E_dual_fp) := by
      have h1 := r_sub_le hPHi hDLo
      rw [show pwqLeafObj P ch S β + E_primal_fp -
            (pwqLeafDualObj P ch S
              (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ - E_dual_fp) =
          (pwqLeafObj P ch S β -
            pwqLeafDualObj P ch S
              (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
              (pwqNatDual P ch β)) +
          (pwqLeafDualObj P ch S
              (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
              (pwqNatDual P ch β) -
            pwqLeafDualObj P ch S (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ) +
          (E_primal_fp + E_dual_fp) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        generalize pwqLeafDualObj P ch S
          (fun j => unifiedCoordConj P loB hiB j (P.xtVec (pwqNatDual P ch β) j))
          (pwqNatDual P ch β) = Dnat
        rw [show pwqLeafObj P ch S β + -Dnat +
              (Dnat + -pwqLeafDualObj P ch S
                (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ) +
              (E_primal_fp + E_dual_fp) =
            (-Dnat + Dnat) + (pwqLeafObj P ch S β + E_primal_fp +
              (-pwqLeafDualObj P ch S
                (fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)) θ + E_dual_fp)) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]] at h1
      have h2 := r_tr h1 (r_ar (r_add_le hdg_η hθLip))
      rwa [show η + E_dual_theta + (E_primal_fp + E_dual_fp) =
        η + (E_dual_theta + E_primal_fp + E_dual_fp) by ac_rfl] at h2
    have hm := r_tr hg (r_ar (r_ml hdiff (Rat.le_of_lt h1uPos)))
    rw [Rat.mul_add, r_mul_div_cancel (r_ne_gt h1uPos)] at hm
    rwa [show tol - fl + (1 + 4 * u64) * (E_dual_theta + E_primal_fp + E_dual_fp) + 4 * eta64 =
        tol by
      dsimp only [fl]; unfold pwqLeafFpFloorBox
      rw [Rat.add_assoc (tol - _), r_sub_add_cancel]] at hm

/-- **End-to-End Degenerate (`μ_eff = 0`) DGN Sublinear Dual-Gap Closure:**
Certifies exact dual-gap closure `≤ tol` even when `ρ = 0` and curvature vanishes on Tobit flat
tops or Huber linear tails! -/
public theorem pwq_leaf_dgn_dual_gap_closes (P : UnifiedProb) (ch : PwqChannels P.n)
    (hValid : PwqValidChannels ch) (S : Fin P.p → Bool) (loB hiB : Fin P.p → Rat)
    (hBox : ∀ j : Fin P.p, S j = true →
      P.lo j = some (loB j) ∧ P.hi j = some (hiB j) ∧ loB j ≤ hiB j)
    {L_leaf W_max R2 delta tol : Rat} {T : Nat}
    (hL : 0 ≤ L_leaf) (hWnn : 0 ≤ W_max) (htol : 0 < tol)
    (hW : ∀ i : Fin P.n, max (ch.wPos i) (ch.wNeg i) ≤ W_max)
    (β : Nat → RVec P.p) {βstar : RVec P.p}
    (hstar : PwqLeafBoxFeas P S βstar)
    (hmin : ∀ γ, PwqLeafBoxFeas P S γ → pwqLeafObj P ch S βstar ≤ pwqLeafObj P ch S γ)
    (hFeas : PwqLeafBoxFeas P S (β T))
    (hR0 : normSq (vecSub (β 0) βstar) ≤ R2)
    (hMono : ∀ k, pwqLeafObj P ch S (β (k + 1)) ≤ pwqLeafObj P ch S (β k))
    (h3pt : ∀ k, pwqLeafObj P ch S (β (k + 1)) - pwqLeafObj P ch S βstar ≤
      (L_leaf / 2) * (normSq (vecSub (β k) βstar) - normSq (vecSub (β (k + 1)) βstar)) + delta)
    (hDelta : let C := 1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / tol
      delta < (tol / 2) / C)
    (hT : let C := 1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / tol
      pwqDgnIterBound L_leaf R2 delta ((tol / 2) / C) ≤ T) :
    let θ := pwqNatDual P ch (β T)
    let Cj := fun j => unifiedCoordConj P loB hiB j (P.xtVec θ j)
    pwqLeafObj P ch S (β T) - pwqLeafDualObj P ch S Cj θ ≤ tol := by
  intro θ Cj
  let C := 1 + W_max * pwqLeafBoxDiamSq S loB hiB * pwqLeafFrobSq P S / tol
  have hD_nn : 0 ≤ pwqLeafBoxDiamSq S loB hiB :=
    finSum_nonneg fun j => by cases S j <;> simp [ratSq_nonneg]
  have hF_nn : 0 ≤ pwqLeafFrobSq P S :=
    finSum_nonneg fun j => by cases S j <;> simp [normSq_nonneg]
  have hCpos : 0 < C := r_lt_le (by decide : (0 : Rat) < 1)
    (r_le_add_r (rat_div_nonneg (r_mn (r_mn hWnn hD_nn) hF_nn) htol))
  have ⟨hTpos, hhit⟩ := pwq_leaf_dgn_iters_hit hDelta hT
  have hdgn := pwq_leaf_dgn_sublinear_convergence P ch S hL β βstar hR0 hMono h3pt T hTpos
  have hprim := r_tr hdgn hhit
  have hdg := pwq_leaf_dual_gap_le_box P ch hValid S loB hiB hBox htol hW hstar hmin hFeas
  have h1 := r_ml hprim (Rat.le_of_lt hCpos)
  rw [r_mul_div_cancel (r_ne_gt hCpos)] at h1
  have h2 := r_tr hdg (r_ar h1)
  rwa [show tol / 2 + tol / 2 = tol by rw [← r_two_mul, Rat.mul_comm, r_div_two_mul_two]] at h2

end DualGapClosure

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 pwq_prox_sc_contraction
#assert_std3 pwq_leaf_sc_linear_convergence
#assert_std3 pwq_leaf_sc_log_iters_hit
#assert_std3 pwq_leaf_safeguarded_sc_convergence
#assert_std3 pwq_perturbed_prox_three_point
#assert_std3 pwq_leaf_dgn_sublinear_convergence
#assert_std3 pwq_leaf_exact_prox_sublinear_convergence
#assert_std3 pwq_leaf_dgn_iters_hit
#assert_std3 pwq_dataFitDual_sub_fit_natDual
#assert_std3 pwq_dataFit_sub_dual_natDual
#assert_std3 pwq_leaf_weak_duality
#assert_std3 pwq_leaf_gap_eq_coord_gap
#assert_std3 unifiedCoordConj_attained
#assert_std3 unifiedCoordConj_fenchel
#assert_std3 unifiedCoordConj_lipschitz
#assert_std3 pwq_leaf_strong_duality
#assert_std3 pwq_leaf_dual_gap_le
#assert_std3 pwq_leaf_dual_gap_le_box
#assert_std3 pwqPointConj_lip
#assert_std3 pwq_leaf_dualObj_lip
#assert_std3 pwqLeafIterBound_hit
#assert_std3 pwq_leaf_gap_closes
#assert_std3 pwq_leaf_gap_closes_box
#assert_std3 pwq_leaf_dgn_dual_gap_closes

end LeanQbe.T.Examples.NumOpt.Spec
