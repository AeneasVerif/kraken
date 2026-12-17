/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge3
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.DualGapTermination`: Primal-to-Dual-Gap & Outward-Rounding Termination (`<= std3`)

Pure Tier-0 (`Init`/`Rat` only, `0` Mathlib, `<= std3`) mathematical theory bridging primal
suboptimality of `bwen_vsolv_solve_and_check_bytes` to guaranteed outward-rounded certificate
acceptance (`f64_sub_hi P_hi D_lo ≤ tol`):

1. **Exact Rational Primal-to-Dual-Gap Theory (Zero `Real`, Zero `sqrt`):**
   - `BwenProblem.stationary_of_global_min`: any box-feasible global minimizer `β*` is fixed by
     every coordinate target `B.coordTarget β* j = β* j`.
   - `BwenProblem.conjCoord_attained` & `BwenProblem.conjCoord_lipschitz`: every coordinate
     conjugate `conjCoord j` on a finite box `[lo j, hi j]` is attained and Lipschitz with constant
     `max (|lo j|, |hi j|)`.
   - `BwenProblem.dualGap_le_of_primal_err_rho` (**Regime A, `ρMin > 0` — Linear `O(ε)`!**):
     for any global minimizer `β*`, box-feasible `β`, and dual witness `θ` (exact residual `B.res β`
     or perturbed rounded residual `θ̂`):
     $$P(\beta) - D(\theta) \le \Big(3 + \frac{2 \|X\|_F^2}{\rho_{\min}}\Big)(P(\beta) - P(\beta^*))
       + \Big(1 + \frac{\|X\|_F^2}{\rho_{\min}}\Big) \|\theta - B.\mathrm{res}\;\beta\|_2^2.$$
   - `BwenProblem.dualGap_le_of_primal_err_box` (**Regime B, `ρ = 0` finite box — `O(√ε)`!**):
     exact rational AM-GM linearized form for any target `η > 0`:
     $$P(\beta) - D(\theta) \le \Big(3 + \frac{2 D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)
       (P(\beta) - P(\beta^*)) + \frac{\eta}{2}
       + \Big(1 + \frac{D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big) \|\theta -
       B.\mathrm{res}\;\beta\|_2^2.$$
2. **IEEE-754 Binary64 Outward-Rounding Error & No-Overflow Primitives:**
   - Tight finiteness and `2 * u64 * |x| + 2 * eta64` step bounds for `f64NextUp`/`f64NextDn` and
     `ivNextUp`/`ivNextDn` across `|x| ≤ 2^1000`.
   - Uniform `4 * u64 * |z| + 4 * eta64` accuracy & finiteness bounds for
   `f64_{add,sub,mul,div}_{lo,hi}`
     and `f64_sqrt_hi` across `|z| ≤ 2^900`.
3. **Computable Certification Error Floors & Dual-Gap Iteration Bounds:**
   - Explicit computable rational floors `E_primal_hi`, `E_dual_lo`, `E_cert_rho`,
     `primalTargetRho`, `primalTargetBox`, and iteration bounds `bwenDualGapIterBoundRho` /
     `bwenDualGapIterBoundBox` on `BwenBoxRegime B`.
   - Pure outward-rounded termination theorems `dual_gap_cert_of_primal_err_rho` and
     `dual_gap_cert_of_primal_err_box`: once primal suboptimality hits the computable primal target,
     `f64_sub_hi P_hi D_lo` is finite, nonnegative, and `≤ tol`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open Float.Model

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
private theorem r_sub_nonpos {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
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
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_young_sub {d : Rat} (hd : 0 < d) (r x : Rat) :
    r * x - (d / 2) * ratSq x ≤ ratSq r / (2 * d) := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r - d * x)) h2d
  have halg : ratSq (r - d * x) / (2 * d) = ratSq r / (2 * d) - r * x + (d / 2) * ratSq x := by
    rw [r_sq_sub, Rat.div_def, Rat.add_mul, r_sub_mul, ← Rat.div_def, ← Rat.div_def, ← Rat.div_def]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x := by
      have hm : (d / 2) * ratSq x * (2 * d) = ratSq (d * x) := by
        unfold ratSq
        rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl
      exact (Rat.mul_div_cancel (a := (d / 2) * ratSq x) (r_ne_gt h2d)).symm.trans
        (congrArg (· / (2 * d)) hm) |>.symm
    rw [h2, h3]
  rw [halg, show ratSq r / (2 * d) - r * x + (d / 2) * ratSq x =
      ratSq r / (2 * d) - (r * x - (d / 2) * ratSq x) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hdiv
  exact r_le_of_sub_nn hdiv
private theorem r_posPart_nn {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; simp [h]
private theorem r_negPart_nn {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · simp [Rat.le_antisymm h0 h]
  · simp [h0]
private theorem r_p2_mul4 (k : Int) : 4 * pow2Z k = pow2Z (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, pow2Z_add_one,
    ← Rat.mul_assoc,
    show (2 : Rat) * 2 = 4 by
      change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]]
private theorem r_p2_mul8 (k : Int) : 8 * pow2Z k = pow2Z (k + 3) := by
  rw [show k + 3 = (k + 2) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, ← r_p2_mul4,
    ← Rat.mul_assoc,
    show (2 : Rat) * 4 = 8 by
      change ((2 : Nat) : Rat) * ((4 : Nat) : Rat) = ((8 : Nat) : Rat); rw [← Rat.natCast_mul]]

/-! ## 1. Exact Rational Primal-to-Dual-Gap Theorems (`<= std3`) -/

namespace BwenProblem

variable {m n : Nat} (P : BwenProblem m n)

/-- Frobenius norm squared `‖X‖_F² = ∑_j ‖X_j‖₂²` of the design matrix `X`. -/
@[expose] public def frobSq : Rat :=
  finSum (fun j : Fin n => P.colSq j)

/-- Squared box diameter `D_box² = ∑_j (hi j - lo j)²`. -/
@[expose] public def boxDiamSq : Rat :=
  finSum (fun j : Fin n => ratSq (P.hi j - P.lo j))

public section

theorem frobSq_nonneg : 0 ≤ P.frobSq :=
  finSum_nonneg fun j => normSq_nonneg (P.col j)

theorem boxDiamSq_nonneg : 0 ≤ P.boxDiamSq :=
  finSum_nonneg fun j => ratSq_nonneg (P.hi j - P.lo j)

theorem frobSq_le_of_entry_bound {M_X : Rat} (hX : ∀ i j, (P.X i j).abs ≤ M_X) :
    P.frobSq ≤ (m : Rat) * (n : Rat) * ratSq M_X := by
  unfold frobSq
  have hcol : ∀ j : Fin n, P.colSq j ≤ (m : Rat) * ratSq M_X := fun j => by
    unfold colSq normSq col
    rw [← finSum_const (n := m)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    have hMX : 0 ≤ M_X := Rat.le_trans (rat_abs_nonneg (P.X i j)) (hX i j)
    rw [rat_abs_eq M_X]; simp [hMX, hX i j]
  have h1 : finSum (fun j : Fin n => P.colSq j) ≤ (n : Rat) * ((m : Rat) * ratSq M_X) := by
    rw [← finSum_const (n := n)]; exact finSum_le hcol
  rwa [show (n : Rat) * ((m : Rat) * ratSq M_X) = (m : Rat) * (n : Rat) * ratSq M_X by ac_rfl] at h1

/-- Every box-feasible global minimizer `β*` is coordinate-wise stationary
(`coordTarget β* j = β* j`). -/
public theorem stationary_of_global_min {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ) :
    ∀ j : Fin n, P.coordTarget βstar j = βstar j := by
  intro j
  have hgain0 : P.coordGain βstar j = 0 := by
    have h1 := P.coordGain_nonneg hstar j
    have h2 : P.obj βstar ≤ P.obj (setCoord βstar j (P.coordTarget βstar j)) :=
      hmin _ (P.setCoord_boxFeas hstar j (P.coordTarget_boxFeas βstar j))
    exact Rat.le_antisymm (by unfold coordGain; exact r_sub_nonpos h2) h1
  have hq := P.coordGain_ge_half_quad hstar j
  rw [hgain0] at hq
  have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
    by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
    · exact hz
    · exfalso
      have hpos : 0 < ratSq (P.coordTarget βstar j - βstar j) :=
        r_lt_of_not_le fun hle => hz (Rat.le_antisymm hle (ratSq_nonneg _))
      exact r_not_le (rat_mul_pos (rat_div_pos (P.curv_pos j) (by decide : (0 : Rat) < 2)) hpos) hq
  have hd0 := (ratSq_eq_zero_iff _).mp hsq0
  have h1 := congrArg (· + βstar j) hd0
  rwa [r_sub_add_cancel, Rat.zero_add] at h1

/-- Every coordinate Fenchel conjugate `P.conjCoord j v` on finite box `[lo j, hi j]` is attained
at some box-feasible `z ∈ [lo j, hi j]`. -/
public theorem conjCoord_attained (j : Fin n) (v : Rat) :
    ∃ z : Rat, (P.lo j ≤ z ∧ z ≤ P.hi j) ∧ P.conjCoord j v = v * z - P.penCoord j z := by
  unfold conjCoord
  by_cases hrho : 0 < P.rho j
  · simp only [hrho, ↓reduceIte]
    exact ⟨_, ratClamp_mem (P.hbox j), rfl⟩
  · simp only [hrho, ↓reduceIte]
    have hrho0 : P.rho j = 0 := Rat.le_antisymm (r_le_of_not_lt hrho) (P.hrho j)
    have hpen0 : v * 0 - P.penCoord j 0 = 0 := by
      unfold penCoord ratSq
      rw [hrho0, r_posPart_nn Rat.le_refl, r_negPart_nn Rat.le_refl,
        Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero,
        Rat.add_zero, Rat.add_zero, r_sub_zero]
    by_cases h0in : P.lo j ≤ 0 ∧ 0 ≤ P.hi j
    · simp only [h0in, and_self, ↓reduceIte]
      split
      · split
        · exact ⟨0, h0in, hpen0.symm⟩
        · exact ⟨P.hi j, ⟨P.hbox j, Rat.le_refl⟩, rfl⟩
      · split
        · exact ⟨0, h0in, hpen0.symm⟩
        · exact ⟨P.lo j, ⟨Rat.le_refl, P.hbox j⟩, rfl⟩
    · simp only [h0in, ↓reduceIte]
      split
      · exact ⟨P.hi j, ⟨P.hbox j, Rat.le_refl⟩, rfl⟩
      · exact ⟨P.lo j, ⟨Rat.le_refl, P.hbox j⟩, rfl⟩

/-- **Coordinate Conjugate Lipschitz Bound (`<= std3`):**
For finite box `[lo j, hi j]`, `P.conjCoord j` is Lipschitz with constant
`M_j := max (|lo j|, |hi j|)` (and hence bounded by any `M_β ≥ |lo j|, |hi j|`). -/
public theorem conjCoord_lipschitz (j : Fin n) {M_j : Rat}
    (hlo : (P.lo j).abs ≤ M_j) (hhi : (P.hi j).abs ≤ M_j) (v₁ v₂ : Rat) :
    (P.conjCoord j v₁ - P.conjCoord j v₂).abs ≤ M_j * (v₁ - v₂).abs := by
  have hone : ∀ a b : Rat, P.conjCoord j a - P.conjCoord j b ≤ M_j * (a - b).abs := by
    intro a b
    obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j a
    have hfen := P.penCoord_fenchel_ineq j b hz
    have hzAbs : z.abs ≤ M_j := by
      rw [rat_abs_le_iff] at hlo hhi ⊢; exact ⟨r_tr hlo.1 hz.1, r_tr hz.2 hhi.2⟩
    have hlin : (a - b) * z ≤ M_j * (a - b).abs := by
      have h1 := rat_le_abs ((a - b) * z)
      rw [rat_abs_mul] at h1
      have h2 := r_ml hzAbs (rat_abs_nonneg (a - b))
      rw [Rat.mul_comm (a - b).abs M_j] at h2; exact r_tr h1 h2
    have hbc : b * z - P.penCoord j z ≤ P.conjCoord j b :=
      r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hfen)
    have hsub : P.conjCoord j a - P.conjCoord j b ≤
        (a * z - P.penCoord j z) - (b * z - P.penCoord j z) := by
      rw [hval]; exact r_sub_le Rat.le_refl hbc
    rw [show a * z - P.penCoord j z - (b * z - P.penCoord j z) = (a - b) * z by
      rw [r_sub_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show a * z + -P.penCoord j z + (-(b * z) + P.penCoord j z) =
          (-P.penCoord j z + P.penCoord j z) + (a * z + -(b * z)) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add]] at hsub
    exact r_tr hsub hlin
  have h1 := hone v₁ v₂
  have h2 := hone v₂ v₁
  rw [← r_neg_sub v₁ v₂, rat_abs_neg] at h2
  rw [rat_abs_le_iff]
  refine ⟨?_, h1⟩
  have hn := Rat.neg_le_neg h2; rwa [r_neg_sub] at hn

/-- **Strongly-Convex Coordinate Conjugate Quadratic Expansion (`<= std3`):**
At any stationary minimizer `β*` (`v* = P.corr β*`) with `0 < P.rho j`, for ANY `v : Rat`:
`P.conjCoord j v - P.conjCoord j (v* j) ≤ (v - v* j) * β* j + (v - v* j)² / (2 * P.rho j)`. -/
public theorem conjCoord_sub_stationary_le_rho {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j)
    (j : Fin n) (hρj : 0 < P.rho j) (v : Rat) :
    P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v - P.corr βstar j) * βstar j + ratSq (v - P.corr βstar j) / (2 * P.rho j) := by
  obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j v
  have hpen := P.penCoord_ge_of_coordTarget βstar j hz
  dsimp only at hpen
  rw [hstat j] at hpen
  have hset : setCoord βstar j (βstar j) = βstar := by
    funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  rw [hset] at hpen
  have hfenStar := P.penCoord_fenchel_ineq j (P.corr βstar j) (hstar j)
  have hyoung := r_young_sub hρj (v - P.corr βstar j) (z - βstar j)
  have hsub1 : P.corr βstar j * βstar j - P.penCoord j (βstar j) ≤
      P.conjCoord j (P.corr βstar j) :=
    r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hfenStar)
  have hsub2 : P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v * z - P.penCoord j z) - (P.corr βstar j * βstar j - P.penCoord j (βstar j)) := by
    rw [hval]; exact r_sub_le Rat.le_refl hsub1
  rw [show v * z - P.penCoord j z - (P.corr βstar j * βstar j - P.penCoord j (βstar j)) =
      (v - P.corr βstar j) * βstar j + (v - P.corr βstar j) * (z - βstar j) +
      (P.corr βstar j * (z - βstar j) - (P.penCoord j z - P.penCoord j (βstar j))) by
      rw [r_sub_mul, r_sub_mul, r_mul_sub, r_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show v * βstar j + -(P.corr βstar j * βstar j) +
            (v * z + -(v * βstar j) + (-(P.corr βstar j * z) + P.corr βstar j * βstar j)) +
            (P.corr βstar j * z + -(P.corr βstar j * βstar j) +
              (-P.penCoord j z + P.penCoord j (βstar j))) =
          (v * βstar j + -(v * βstar j)) + (P.corr βstar j * z + -(P.corr βstar j * z)) +
          (P.corr βstar j * βstar j + -(P.corr βstar j * βstar j)) +
          (v * z + -P.penCoord j z + (-(P.corr βstar j * βstar j) + P.penCoord j (βstar j))) by
            ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add,
        Rat.zero_add]] at hsub2
  have hpen_le : P.corr βstar j * (z - βstar j) - (P.penCoord j z - P.penCoord j (βstar j)) ≤
      -((P.rho j / 2) * ratSq (z - βstar j)) := by
    have h1 := Rat.neg_le_neg (r_sub_nn hpen)
    rw [Rat.neg_zero] at h1
    have h2 := r_ar (c := -((P.rho j / 2) * ratSq (z - βstar j))) h1
    rw [Rat.zero_add,
      show -(P.penCoord j z - P.penCoord j (βstar j) -
            (P.corr βstar j * (z - βstar j) + (P.rho j / 2) * ratSq (z - βstar j))) +
          -((P.rho j / 2) * ratSq (z - βstar j)) =
        P.corr βstar j * (z - βstar j) - (P.penCoord j z - P.penCoord j (βstar j)) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show -P.penCoord j z + P.penCoord j (βstar j) +
              (P.corr βstar j * (z + -βstar j) + (P.rho j / 2) * ratSq (z + -βstar j)) +
              -((P.rho j / 2) * ratSq (z + -βstar j)) =
            ((P.rho j / 2) * ratSq (z + -βstar j) + -((P.rho j / 2) * ratSq (z + -βstar j))) +
            (P.corr βstar j * (z + -βstar j) + (-P.penCoord j z + P.penCoord j (βstar j))) by
              ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]] at h2
    exact h2
  have hstep := r_tr hsub2 (r_al hpen_le)
  rw [Rat.add_assoc, ← Rat.sub_eq_add_neg] at hstep
  exact r_tr hstep (r_al hyoung)

/-- **Finite-Box Coordinate Conjugate Linear Expansion (`<= std3`, valid at `ρ = 0`!):**
At any stationary minimizer `β*` (`v* = P.corr β*`), for ANY `v : Rat`:
`P.conjCoord j v - P.conjCoord j (v* j) ≤ (v - v* j) * β* j + (P.hi j - P.lo j) * |v - v* j|`. -/
public theorem conjCoord_sub_stationary_le_box {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j)
    (j : Fin n) (v : Rat) :
    P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v - P.corr βstar j) * βstar j + (P.hi j - P.lo j) * (v - P.corr βstar j).abs := by
  obtain ⟨z, hz, hval⟩ := P.conjCoord_attained j v
  have hpen := P.penCoord_ge_of_coordTarget βstar j hz
  dsimp only at hpen
  rw [hstat j] at hpen
  have hset : setCoord βstar j (βstar j) = βstar := by
    funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
  rw [hset] at hpen
  have hfenStar := P.penCoord_fenchel_ineq j (P.corr βstar j) (hstar j)
  have hρnn : 0 ≤ (P.rho j / 2) * ratSq (z - βstar j) :=
    r_mn (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg _)
  have hdiam : (z - βstar j).abs ≤ P.hi j - P.lo j := by
    have h1 := hstar j
    rw [rat_abs_le_iff]
    exact ⟨by have hlo := r_sub_le hz.1 h1.2; rwa [r_neg_sub], r_sub_le hz.2 h1.1⟩
  have hlin : (v - P.corr βstar j) * (z - βstar j) ≤
      (P.hi j - P.lo j) * (v - P.corr βstar j).abs := by
    have h1 := rat_le_abs ((v - P.corr βstar j) * (z - βstar j))
    rw [rat_abs_mul] at h1
    have h2 := r_ml hdiam (rat_abs_nonneg (v - P.corr βstar j))
    rw [Rat.mul_comm (v - P.corr βstar j).abs (P.hi j - P.lo j)] at h2; exact r_tr h1 h2
  have hsub1 : P.corr βstar j * βstar j - P.penCoord j (βstar j) ≤
      P.conjCoord j (P.corr βstar j) :=
    r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hfenStar)
  have hsub2 : P.conjCoord j v - P.conjCoord j (P.corr βstar j) ≤
      (v * z - P.penCoord j z) - (P.corr βstar j * βstar j - P.penCoord j (βstar j)) := by
    rw [hval]; exact r_sub_le Rat.le_refl hsub1
  rw [show v * z - P.penCoord j z - (P.corr βstar j * βstar j - P.penCoord j (βstar j)) =
      (v - P.corr βstar j) * βstar j + (v - P.corr βstar j) * (z - βstar j) +
      (P.corr βstar j * (z - βstar j) - (P.penCoord j z - P.penCoord j (βstar j))) by
      rw [r_sub_mul, r_sub_mul, r_mul_sub, r_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show v * βstar j + -(P.corr βstar j * βstar j) +
            (v * z + -(v * βstar j) + (-(P.corr βstar j * z) + P.corr βstar j * βstar j)) +
            (P.corr βstar j * z + -(P.corr βstar j * βstar j) +
              (-P.penCoord j z + P.penCoord j (βstar j))) =
          (v * βstar j + -(v * βstar j)) + (P.corr βstar j * z + -(P.corr βstar j * z)) +
          (P.corr βstar j * βstar j + -(P.corr βstar j * βstar j)) +
          (v * z + -P.penCoord j z + (-(P.corr βstar j * βstar j) + P.penCoord j (βstar j))) by
            ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add,
        Rat.zero_add]] at hsub2
  have hpen_le0 : P.corr βstar j * (z - βstar j) - (P.penCoord j z - P.penCoord j (βstar j)) ≤ 0 :=
    r_sub_nonpos (r_tr (r_le_add_r hρnn) hpen)
  have hstep := r_tr hsub2 (r_al hpen_le0)
  rw [Rat.add_zero] at hstep
  exact r_tr hstep (r_al hlin)

/-- Exact dual-suboptimality cancellation identity around `θ* = P.res β*`:
`D(θ*) - D(θ) = ½‖θ - θ*‖₂² + ∑_j (conjCoord j (X_jᵀ θ) - conjCoord j (X_jᵀ θ*) - β*_j (X_jᵀ(θ -
θ*)))`. -/
public theorem dualObj_sub_stationary_eq (βstar : RVec n) (θ : RVec m) :
    P.dualObj (P.res βstar) - P.dualObj θ =
      (1 / 2) * normSq (vecSub θ (P.res βstar)) +
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) := by
  unfold dualObj
  have hxtDiff : ∀ j : Fin n,
      P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
    intro j; unfold xtVec corr dot vecSub
    rw [← finSum_sub]; exact finSum_congr fun i => (r_mul_sub _ _ _).symm
  have hdotAdj : finSum (fun j => (P.xtVec θ j - P.corr βstar j) * βstar j) =
      dot (P.matVec βstar) (vecSub θ (P.res βstar)) := by
    rw [P.dot_matVec βstar (vecSub θ (P.res βstar))]
    exact finSum_congr fun j => by rw [hxtDiff j, Rat.mul_comm]
  have hquad :
      (dot P.y (P.res βstar) - (1 / 2) * normSq (P.res βstar)) -
      (dot P.y θ - (1 / 2) * normSq θ) +
      dot (P.matVec βstar) (vecSub θ (P.res βstar)) =
      (1 / 2) * normSq (vecSub θ (P.res βstar)) := by
    unfold dot normSq res vecSub
    have h1 : finSum (fun i => P.y i * (P.y i - P.matVec βstar i)) -
        finSum (fun i => P.y i * θ i) +
        finSum (fun i => P.matVec βstar i * (θ i - (P.y i - P.matVec βstar i))) =
        finSum (fun i => (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) := by
      rw [← finSum_sub, ← finSum_add]
      refine finSum_congr fun i => ?_
      simp only [r_mul_sub, r_sub_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have h2 : finSum (fun i => ratSq (θ i - (P.y i - P.matVec βstar i))) =
        finSum (fun i => ratSq (θ i)) -
        finSum (fun i => ratSq (P.y i - P.matVec βstar i)) +
        2 * finSum (fun i => (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) := by
      rw [← finSum_mul_left, ← finSum_sub, ← finSum_add]
      have hpt : ∀ a r : Rat, ratSq (a - r) = ratSq a - ratSq r + 2 * (r * (r - a)) := fun a r => by
        rw [r_sq_sub, r_mul_sub r, r_mul_sub 2, show 2 * (r * r) = ratSq r + ratSq r by
          unfold ratSq; exact r_two_mul _]
        simp only [Rat.sub_eq_add_neg]
        rw [show ratSq a + -ratSq r + (ratSq r + ratSq r + -(2 * (r * a))) =
              (-ratSq r + ratSq r) + (ratSq a + -(2 * a * r) + ratSq r) by
              rw [show 2 * (r * a) = 2 * a * r by ac_rfl]; ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]
      exact finSum_congr fun i => hpt (θ i) (P.y i - P.matVec βstar i)
    rw [h2, Rat.mul_add, r_mul_sub,
      show (1 / 2) * (2 * finSum fun i =>
        (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) =
      finSum (fun i => (P.y i - P.matVec βstar i) * ((P.y i - P.matVec βstar i) - θ i)) by
        rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
      ← h1]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  have hsum : finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
      (P.xtVec θ j - P.corr βstar j) * βstar j) =
      finSum (fun j => P.conjCoord j (P.xtVec θ j)) -
      finSum (fun j => P.conjCoord j (P.corr βstar j)) -
      finSum (fun j => (P.xtVec θ j - P.corr βstar j) * βstar j) := by
    rw [finSum_sub, finSum_sub]
  have hcorrEq : (fun j => P.conjCoord j (P.xtVec (P.res βstar) j)) =
      (fun j => P.conjCoord j (P.corr βstar j)) := rfl
  rw [hcorrEq, hsum, hdotAdj, ← hquad]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show (dot P.y (P.res βstar) + -((1 / 2) * normSq (P.res βstar)) +
          (-dot P.y θ + (1 / 2) * normSq θ) + dot (P.matVec βstar) (vecSub θ (P.res βstar))) +
        (finSum (fun j => P.conjCoord j (P.xtVec θ j)) +
          -finSum (fun j => P.conjCoord j (P.corr βstar j)) +
          -dot (P.matVec βstar) (vecSub θ (P.res βstar))) =
      (dot (P.matVec βstar) (vecSub θ (P.res βstar)) +
        -dot (P.matVec βstar) (vecSub θ (P.res βstar))) +
      (dot P.y (P.res βstar) + -((1 / 2) * normSq (P.res βstar)) +
        -finSum (fun j => P.conjCoord j (P.corr βstar j)) +
        (-dot P.y θ + (1 / 2) * normSq θ + finSum (fun j => P.conjCoord j (P.xtVec θ j)))) by
        ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add]

/-- **Primal Fit Error Bound (`<= std3`):**
For any global minimizer `β*` and box-feasible `β`, `‖P.res β - P.res β*‖₂² ≤ 2 (P(β) - P(β*))`. -/
public theorem primal_err_normSq_res_le {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    normSq (vecSub (P.res β) (P.res βstar)) ≤ 2 * (P.obj β - P.obj βstar) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hcer := P.certified_primal_error (θ := P.res βstar) hstar hstat hβ
  unfold dualGap at hcer
  rw [hstrong] at hcer
  have hm := r_ml hcer (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, Rat.mul_comm 2 (1 / 2), r_half_mul_two, Rat.one_mul] at hm

/-- **Strongly-Convex Parameter Error Bound (`<= std3`):**
If `0 < ρMin ≤ P.rho j` for all `j`, then `‖β - β*‖₂² ≤ 2 (P(β) - P(β*)) / ρMin`. -/
public theorem primal_err_normSq_beta_le {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    normSq (vecSub β βstar) ≤ 2 * (P.obj β - P.obj βstar) / ρMin := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hexp := P.obj_sub_expansion β βstar
  have hmatNN : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec βstar)) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hsumGe : (ρMin / 2) * normSq (vecSub β βstar) ≤
      finSum (fun j => P.penCoord j (β j) - P.penCoord j (βstar j)) -
      finSum (fun j => P.corr βstar j * (β j - βstar j)) := by
    rw [← finSum_sub]
    unfold normSq vecSub
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hpen := P.penCoord_ge_of_coordTarget βstar j (hβ j)
    dsimp only at hpen
    rw [hstat j] at hpen
    have hset : setCoord βstar j (βstar j) = βstar := by
      funext i; unfold setCoord; by_cases hij : i = j <;> simp [hij]
    rw [hset] at hpen
    have hρj := r_mr (rat_div_le_div_of_nonneg_right (hρLe j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j - βstar j))
    have h1 := r_sub_le (r_tr (r_al hρj) hpen) (Rat.le_refl (a := P.corr βstar j * (β j - βstar j)))
    rwa [show P.corr βstar j * (β j - βstar j) + (ρMin / 2) * ratSq (β j - βstar j) -
        P.corr βstar j * (β j - βstar j) = (ρMin / 2) * ratSq (β j - βstar j) by
      simp only [Rat.sub_eq_add_neg]
      rw [show P.corr βstar j * (β j + -βstar j) + (ρMin / 2) * ratSq (β j + -βstar j) +
            -(P.corr βstar j * (β j + -βstar j)) =
          (P.corr βstar j * (β j + -βstar j) + -(P.corr βstar j * (β j + -βstar j))) +
            (ρMin / 2) * ratSq (β j + -βstar j) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]] at h1
  have hle : (ρMin / 2) * normSq (vecSub β βstar) ≤ P.obj β - P.obj βstar := by
    rw [hexp, show (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec βstar)) -
        finSum (fun j => P.corr βstar j * (β j - βstar j)) +
        finSum (fun j => P.penCoord j (β j) - P.penCoord j (βstar j)) =
      (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec βstar)) +
        (finSum (fun j => P.penCoord j (β j) - P.penCoord j (βstar j)) -
          finSum (fun j => P.corr βstar j * (β j - βstar j))) by
      simp only [Rat.sub_eq_add_neg]; ac_rfl]
    exact r_tr hsumGe (r_le_add_l hmatNN)
  rw [rat_le_div_iff hρ]
  have hm := r_ml hle (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, Rat.mul_comm 2 (ρMin / 2), r_div_two_mul_two, Rat.mul_comm ρMin] at hm

/-- Frobenius operator norm bound `‖Xᵀ v‖₂² ≤ ‖X‖_F² · ‖v‖₂²`. -/
public theorem normSq_xtVec_le (v : RVec m) :
    normSq (P.xtVec v) ≤ P.frobSq * normSq v := by
  unfold normSq frobSq
  have hr : (finSum fun j : Fin n => P.colSq j) * (finSum fun i : Fin m => ratSq (v i)) =
      finSum fun j : Fin n => P.colSq j * finSum fun i : Fin m => ratSq (v i) := by
    rw [Rat.mul_comm, ← finSum_mul_left]
    exact finSum_congr fun j => Rat.mul_comm _ _
  rw [hr]
  refine finSum_le fun j => ?_
  exact cauchy_schwarz_sq (P.col j) v

private theorem normSq_vecSub_triangle (a b c : RVec m) :
    normSq (vecSub a c) ≤ 2 * normSq (vecSub a b) + 2 * normSq (vecSub b c) := by
  unfold normSq vecSub
  rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
  refine finSum_le fun i => ?_
  have h := rat_sq_add_le_two_mul (a i - b i) (b i - c i)
  have heq : a i - b i + (b i - c i) = a i - c i := by
    simp only [Rat.sub_eq_add_neg]
    rw [show a i + -b i + (b i + -c i) = (-b i + b i) + (a i + -c i) by ac_rfl,
      Rat.neg_add_cancel, Rat.zero_add]
  rwa [heq] at h

private theorem dualObj_sub_le_of_rho {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar : RVec n}
    (hstar : P.BoxFeas βstar) (hstat : ∀ j, P.coordTarget βstar j = βstar j) (θ : RVec m) :
    P.dualObj (P.res βstar) - P.dualObj θ ≤
      ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub θ (P.res βstar)) := by
  have hdeq := P.dualObj_sub_stationary_eq βstar θ
  have h2ρ : 0 < 2 * ρMin := rat_mul_pos (by decide) hρ
  have hsumLe :
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) ≤
      (1 / (2 * ρMin)) * normSq (P.xtVec (vecSub θ (P.res βstar))) := by
    unfold normSq; rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have hρj : 0 < P.rho j := r_lt_le hρ (hρLe j)
    have hc := P.conjCoord_sub_stationary_le_rho hstar hstat j hρj (P.xtVec θ j)
    have hxt : P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
      unfold xtVec corr dot vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => (r_mul_sub _ _ _).symm
    have hden := rat_one_div_le_one_div h2ρ (r_ml (hρLe j) (by decide : (0 : Rat) ≤ 2))
    have hm := r_mr hden (ratSq_nonneg (P.xtVec θ j - P.corr βstar j))
    rw [show 1 / (2 * P.rho j) * ratSq (P.xtVec θ j - P.corr βstar j) =
          ratSq (P.xtVec θ j - P.corr βstar j) / (2 * P.rho j) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm],
      hxt] at hm
    have hsub := r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hc)
    have hsub' : P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j ≤
        ratSq (P.xtVec (vecSub θ (P.res βstar)) j) / (2 * P.rho j) := by
      rw [← hxt]; exact hsub
    exact r_tr hsub' hm
  have hxtBd := r_ml (P.normSq_xtVec_le (vecSub θ (P.res βstar)))
    (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) h2ρ)
  have hcomb := r_tr (hdeq ▸ r_al (r_tr hsumLe hxtBd)) Rat.le_refl
  have halg : (1 / 2) * normSq (vecSub θ (P.res βstar)) +
      (1 / (2 * ρMin)) * (P.frobSq * normSq (vecSub θ (P.res βstar))) =
      ((1 + P.frobSq / ρMin) / 2) * normSq (vecSub θ (P.res βstar)) := by
    have hmul : (1 / 2 + (1 / (2 * ρMin)) * P.frobSq) * (2 * ρMin) =
        ((1 + P.frobSq / ρMin) / 2) * (2 * ρMin) := by
      rw [Rat.add_mul, show (1 / 2 : Rat) * (2 * ρMin) = ρMin by
          rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
        show 1 / (2 * ρMin) * P.frobSq * (2 * ρMin) =
          (1 / (2 * ρMin) * (2 * ρMin)) * P.frobSq by ac_rfl,
        r_div_mul_cancel (r_ne_gt h2ρ), Rat.one_mul,
        show (1 + P.frobSq / ρMin) / 2 * (2 * ρMin) =
          ((1 + P.frobSq / ρMin) / 2 * 2) * ρMin by ac_rfl,
        r_div_two_mul_two, Rat.add_mul, Rat.one_mul, r_div_mul_cancel (r_ne_gt hρ)]
    have heq : 1 / 2 + 1 / (2 * ρMin) * P.frobSq = (1 + P.frobSq / ρMin) / 2 := by
      rw [← Rat.mul_div_cancel (a := 1 / 2 + 1 / (2 * ρMin) * P.frobSq) (r_ne_gt h2ρ),
        hmul, Rat.mul_div_cancel (r_ne_gt h2ρ)]
    rw [← Rat.mul_assoc, ← Rat.add_mul, heq]
  rwa [halg] at hcomb

/-- **MAIN DUAL-GAP THEOREM A — Linear `O(ε)` Primal-to-Dual-Gap Bound (`ρMin > 0`, `<= std3`):**
For ANY strongly-convex finite-box `BWEN` instance (`0 < ρMin ≤ P.rho j`), ANY global minimizer
`β*`, ANY box-feasible `β`, and ANY dual witness `θ` (exact `P.res β` or rounded `θ̂`):
$$P.\mathrm{dualGap}\;\beta\;\theta \le
  \Big(3 + \frac{2\,\|X\|_F^2}{\rho_{\min}}\Big)(P(\beta) - P(\beta^*))
  + \Big(1 + \frac{\|X\|_F^2}{\rho_{\min}}\Big)\|\theta - P.\mathrm{res}\;\beta\|_2^2!$$ -/
public theorem dualGap_le_of_primal_err_rho {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (θ : RVec m) :
    P.dualGap β θ ≤
      (3 + 2 * P.frobSq / ρMin) * (P.obj β - P.obj βstar) +
      (1 + P.frobSq / ρMin) * normSq (vecSub θ (P.res β)) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdualBd := P.dualObj_sub_le_of_rho hρ hρLe hstar hstat θ
  have htri := normSq_vecSub_triangle θ (P.res β) (P.res βstar)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.frobSq / ρMin) / 2 :=
    rat_div_nonneg (r_an (by decide) (rat_div_nonneg P.frobSq_nonneg hρ)) (by decide)
  have hnsBd : normSq (vecSub θ (P.res βstar)) ≤
      2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar) := by
    have hm := r_ml hresBd (by decide : (0 : Rat) ≤ 2)
    rw [← Rat.mul_assoc,
      show (2 : Rat) * 2 = 4 by
        change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
        rw [← Rat.natCast_mul]] at hm
    exact r_tr htri (r_al hm)
  have hcomb := r_tr hdualBd (r_ml hnsBd hcoefNN)
  unfold dualGap
  have hsplit : P.obj β - P.dualObj θ =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj θ) := by
    rw [hstrong]; simp only [Rat.sub_eq_add_neg]
    rw [show P.obj β + -P.obj βstar + (P.obj βstar + -P.dualObj θ) =
        (-P.obj βstar + P.obj βstar) + (P.obj β + -P.dualObj θ) by ac_rfl,
      Rat.neg_add_cancel, Rat.zero_add]
  rw [hsplit]
  have hfin := r_al (c := P.obj β - P.obj βstar) hcomb
  rwa [show P.obj β - P.obj βstar +
        ((1 + P.frobSq / ρMin) / 2) *
          (2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar)) =
      (3 + 2 * P.frobSq / ρMin) * (P.obj β - P.obj βstar) +
        (1 + P.frobSq / ρMin) * normSq (vecSub θ (P.res β)) by
      have h4 : (1 + P.frobSq / ρMin) / 2 * 4 = 2 * (1 + P.frobSq / ρMin) := by
        rw [show (4 : Rat) = 2 * 2 by
            change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
            rw [← Rat.natCast_mul],
          ← Rat.mul_assoc, r_div_two_mul_two, Rat.mul_comm]
      rw [Rat.mul_add, ← Rat.mul_assoc, r_div_two_mul_two, ← Rat.mul_assoc, h4,
        Rat.mul_add 2 1, Rat.mul_one,
        show P.obj β - P.obj βstar +
            ((1 + P.frobSq / ρMin) * normSq (vecSub θ (P.res β)) +
              (2 + 2 * (P.frobSq / ρMin)) * (P.obj β - P.obj βstar)) =
          (1 + (2 + 2 * (P.frobSq / ρMin))) * (P.obj β - P.obj βstar) +
            (1 + P.frobSq / ρMin) * normSq (vecSub θ (P.res β)) by
          rw [Rat.add_mul 1 (2 + 2 * (P.frobSq / ρMin)), Rat.one_mul]; ac_rfl,
        ← Rat.add_assoc 1 2,
        show (1 : Rat) + 2 = 3 by
          change ((1 : Nat) : Rat) + ((2 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add],
        show 2 * (P.frobSq / ρMin) = 2 * P.frobSq / ρMin by
          rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]]] at hfin

/-- Exact residual specialization (`θ = P.res β`) of `dualGap_le_of_primal_err_rho` (`<= std3`):
`P.dualGap β (P.res β) ≤ (2 + P.frobSq / ρMin) * (P.obj β - P.obj β*)`. -/
public theorem dualGap_res_le_of_primal_err_rho {ρMin : Rat} (hρ : 0 < ρMin)
    (hρLe : ∀ j, ρMin ≤ P.rho j) {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) :
    P.dualGap β (P.res β) ≤ (2 + P.frobSq / ρMin) * (P.obj β - P.obj βstar) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdualBd := P.dualObj_sub_le_of_rho hρ hρLe hstar hstat (P.res β)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.frobSq / ρMin) / 2 :=
    rat_div_nonneg (r_an (by decide) (rat_div_nonneg P.frobSq_nonneg hρ)) (by decide)
  have hm2 := r_tr hdualBd (r_ml hresBd hcoefNN)
  unfold dualGap
  have hsplit : P.obj β - P.dualObj (P.res β) =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj (P.res β)) := by
    rw [hstrong]; simp only [Rat.sub_eq_add_neg]
    rw [show P.obj β + -P.obj βstar + (P.obj βstar + -P.dualObj (P.res β)) =
        (-P.obj βstar + P.obj βstar) + (P.obj β + -P.dualObj (P.res β)) by ac_rfl,
      Rat.neg_add_cancel, Rat.zero_add]
  rw [hsplit]
  have hfin := r_al (c := P.obj β - P.obj βstar) hm2
  rwa [show P.obj β - P.obj βstar +
        ((1 + P.frobSq / ρMin) / 2) * (2 * (P.obj β - P.obj βstar)) =
      (2 + P.frobSq / ρMin) * (P.obj β - P.obj βstar) by
      rw [← Rat.mul_assoc, r_div_two_mul_two,
        show P.obj β - P.obj βstar + (1 + P.frobSq / ρMin) * (P.obj β - P.obj βstar) =
          (1 + (1 + P.frobSq / ρMin)) * (P.obj β - P.obj βstar) by
          rw [Rat.add_mul 1 (1 + P.frobSq / ρMin), Rat.one_mul],
        ← Rat.add_assoc 1 1,
        show (1 : Rat) + 1 = 2 by
          change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
          rw [← Rat.natCast_add]]] at hfin

/-- **MAIN DUAL-GAP THEOREM B — Finite-Box `O(√ε)` Primal-to-Dual-Gap Bound (`ρ = 0`, `<= std3`):**
Valid with ZERO strong convexity (`ρ = 0` allowed!): for ANY global minimizer `β*`, ANY box-feasible
`β`, ANY dual witness `θ`, and ANY rational AM-GM scale `η > 0`:
$$P.\mathrm{dualGap}\;\beta\;\theta \le
  \Big(3 + \frac{2\,D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)(P(\beta) - P(\beta^*))
  + \frac{\eta}{2}
  + \Big(1 + \frac{D_{\mathrm{box}}^2 \|X\|_F^2}{\eta}\Big)\|\theta - P.\mathrm{res}\;\beta\|_2^2!$$
  -/
public theorem dualGap_le_of_primal_err_box {βstar β : RVec n}
    (hstar : P.BoxFeas βstar) (hmin : ∀ γ, P.BoxFeas γ → P.obj βstar ≤ P.obj γ)
    (hβ : P.BoxFeas β) (θ : RVec m) {η : Rat} (hη : 0 < η) :
    P.dualGap β θ ≤
      (3 + 2 * P.boxDiamSq * P.frobSq / η) * (P.obj β - P.obj βstar) +
      η / 2 +
      (1 + P.boxDiamSq * P.frobSq / η) * normSq (vecSub θ (P.res β)) := by
  have hstat := P.stationary_of_global_min hstar hmin
  have hstrong := P.residual_strong_duality_of_stationary hstar hstat
  have hdeq := P.dualObj_sub_stationary_eq βstar θ
  let S := finSum (fun j => (P.hi j - P.lo j) * (P.xtVec (vecSub θ (P.res βstar)) j).abs)
  have hsumLe :
      finSum (fun j => P.conjCoord j (P.xtVec θ j) - P.conjCoord j (P.corr βstar j) -
        (P.xtVec θ j - P.corr βstar j) * βstar j) ≤ S := by
    dsimp only [S]
    refine finSum_le fun j => ?_
    have hc := P.conjCoord_sub_stationary_le_box hstar hstat j (P.xtVec θ j)
    have hxt : P.xtVec θ j - P.corr βstar j = P.xtVec (vecSub θ (P.res βstar)) j := by
      unfold xtVec corr dot vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => (r_mul_sub _ _ _).symm
    rw [hxt] at hc
    have hsub := r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hc)
    rwa [hxt]
  have hcs : ratSq S ≤ P.boxDiamSq * P.frobSq * normSq (vecSub θ (P.res βstar)) := by
    have h1 := cauchy_schwarz_sq (fun j => P.hi j - P.lo j)
      (fun j => (P.xtVec (vecSub θ (P.res βstar)) j).abs)
    have hnsAbs : normSq (fun j => (P.xtVec (vecSub θ (P.res βstar)) j).abs) =
        normSq (P.xtVec (vecSub θ (P.res βstar))) := by
      unfold normSq; exact finSum_congr fun j => rat_abs_sq _
    rw [hnsAbs] at h1
    have h2 := r_ml (P.normSq_xtVec_le (vecSub θ (P.res βstar))) P.boxDiamSq_nonneg
    unfold dot at h1; unfold boxDiamSq at h2 ⊢
    rw [← Rat.mul_assoc] at h2
    exact r_tr h1 h2
  have h2η : 0 < 2 * η := rat_mul_pos (by decide) hη
  have hamgm : S ≤ η / 2 + ratSq S / (2 * η) := by
    have hy := r_young_sub hη S 1
    rw [Rat.mul_one, show ratSq (1 : Rat) = 1 from Rat.mul_one 1, Rat.mul_one] at hy
    have h1 := r_sub_le_iff.mp hy; rwa [Rat.add_comm] at h1
  have hSbd : S ≤ η / 2 + (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) := by
    have hdiv := rat_div_le_div_of_nonneg_right hcs h2η
    rw [show P.boxDiamSq * P.frobSq * normSq (vecSub θ (P.res βstar)) / (2 * η) =
        (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl] at hdiv
    exact r_tr hamgm (r_al hdiv)
  have htri := normSq_vecSub_triangle θ (P.res β) (P.res βstar)
  have hresBd := P.primal_err_normSq_res_le hstar hmin hβ
  have hcoefNN : 0 ≤ (1 + P.boxDiamSq * P.frobSq / η) / 2 :=
    rat_div_nonneg (r_an (by decide) (rat_div_nonneg (r_mn P.boxDiamSq_nonneg P.frobSq_nonneg) hη))
      (by decide)
  have halg : (1 / 2) * normSq (vecSub θ (P.res βstar)) +
      (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar)) =
      ((1 + P.boxDiamSq * P.frobSq / η) / 2) * normSq (vecSub θ (P.res βstar)) := by
    have hmul : (1 / 2 + P.boxDiamSq * P.frobSq / (2 * η)) * (2 * η) =
        ((1 + P.boxDiamSq * P.frobSq / η) / 2) * (2 * η) := by
      rw [Rat.add_mul, show (1 / 2 : Rat) * (2 * η) = η by
          rw [← Rat.mul_assoc, r_half_mul_two, Rat.one_mul],
        r_div_mul_cancel (r_ne_gt h2η),
        show (1 + P.boxDiamSq * P.frobSq / η) / 2 * (2 * η) =
          ((1 + P.boxDiamSq * P.frobSq / η) / 2 * 2) * η by ac_rfl,
        r_div_two_mul_two, Rat.add_mul, Rat.one_mul, r_div_mul_cancel (r_ne_gt hη)]
    have heq : 1 / 2 + P.boxDiamSq * P.frobSq / (2 * η) =
        (1 + P.boxDiamSq * P.frobSq / η) / 2 := by
      rw [← Rat.mul_div_cancel (a := 1 / 2 + P.boxDiamSq * P.frobSq / (2 * η)) (r_ne_gt h2η),
        hmul, Rat.mul_div_cancel (r_ne_gt h2η)]
    rw [← Rat.add_mul, heq]
  have hdualBd : P.dualObj (P.res βstar) - P.dualObj θ ≤
      η / 2 + ((1 + P.boxDiamSq * P.frobSq / η) / 2) * normSq (vecSub θ (P.res βstar)) := by
    have h1 := r_al (c := (1 / 2) * normSq (vecSub θ (P.res βstar))) (r_tr hsumLe hSbd)
    rw [← hdeq] at h1
    rwa [show (1 / 2) * normSq (vecSub θ (P.res βstar)) +
        (η / 2 + (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar))) =
      η / 2 + ((1 / 2) * normSq (vecSub θ (P.res βstar)) +
        (P.boxDiamSq * P.frobSq / (2 * η)) * normSq (vecSub θ (P.res βstar))) by ac_rfl,
      halg] at h1
  have hnsBd : normSq (vecSub θ (P.res βstar)) ≤
      2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar) := by
    have hm := r_ml hresBd (by decide : (0 : Rat) ≤ 2)
    rw [← Rat.mul_assoc,
      show (2 : Rat) * 2 = 4 by
        change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
        rw [← Rat.natCast_mul]] at hm
    exact r_tr htri (r_al hm)
  have hcomb := r_tr hdualBd (r_al (r_ml hnsBd hcoefNN))
  unfold dualGap
  have hsplit : P.obj β - P.dualObj θ =
      (P.obj β - P.obj βstar) + (P.dualObj (P.res βstar) - P.dualObj θ) := by
    rw [hstrong]; simp only [Rat.sub_eq_add_neg]
    rw [show P.obj β + -P.obj βstar + (P.obj βstar + -P.dualObj θ) =
        (-P.obj βstar + P.obj βstar) + (P.obj β + -P.dualObj θ) by ac_rfl,
      Rat.neg_add_cancel, Rat.zero_add]
  rw [hsplit]
  have hfin := r_al (c := P.obj β - P.obj βstar) hcomb
  rwa [show P.obj β - P.obj βstar +
        (η / 2 + ((1 + P.boxDiamSq * P.frobSq / η) / 2) *
          (2 * normSq (vecSub θ (P.res β)) + 4 * (P.obj β - P.obj βstar))) =
      (3 + 2 * P.boxDiamSq * P.frobSq / η) * (P.obj β - P.obj βstar) + η / 2 +
        (1 + P.boxDiamSq * P.frobSq / η) * normSq (vecSub θ (P.res β)) by
      have h4 : (1 + P.boxDiamSq * P.frobSq / η) / 2 * 4 =
          2 * (1 + P.boxDiamSq * P.frobSq / η) := by
        rw [show (4 : Rat) = 2 * 2 by
            change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
            rw [← Rat.natCast_mul],
          ← Rat.mul_assoc, r_div_two_mul_two, Rat.mul_comm]
      rw [Rat.mul_add, ← Rat.mul_assoc, r_div_two_mul_two, ← Rat.mul_assoc, h4,
        Rat.mul_add 2 1, Rat.mul_one,
        show P.obj β - P.obj βstar +
            (η / 2 + ((1 + P.boxDiamSq * P.frobSq / η) * normSq (vecSub θ (P.res β)) +
              (2 + 2 * (P.boxDiamSq * P.frobSq / η)) * (P.obj β - P.obj βstar))) =
          (1 + (2 + 2 * (P.boxDiamSq * P.frobSq / η))) * (P.obj β - P.obj βstar) + η / 2 +
            (1 + P.boxDiamSq * P.frobSq / η) * normSq (vecSub θ (P.res β)) by
          rw [Rat.add_mul 1 (2 + 2 * (P.boxDiamSq * P.frobSq / η)), Rat.one_mul]; ac_rfl,
        ← Rat.add_assoc 1 2,
        show (1 : Rat) + 2 = 3 by
          change ((1 : Nat) : Rat) + ((2 : Nat) : Rat) = ((3 : Nat) : Rat); rw [← Rat.natCast_add],
        show 2 * (P.boxDiamSq * P.frobSq / η) = 2 * P.boxDiamSq * P.frobSq / η by
          rw [Rat.div_def, Rat.div_def]; ac_rfl]] at hfin

end

end BwenProblem

/-! ## 2. IEEE-754 Binary64 Outward-Rounding Error & No-Overflow Primitives (`<= std3`) -/

public section

private theorem isFloatNaN_false_of_finite {b : BitVec 64} (hb : f64IsFinite b = true) :
    isFloatNaN .d b = false := by
  have hfin := f64IsFinite_iff_isFinite b
  rw [hb] at hfin; dsimp only [isFloatNaN]
  cases hu : unpackFloat .d b <;> rw [hu] at hfin <;> cases hfin <;> rfl

private theorem bv64_xor_sign_inv (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64) ^^^ 0x8000000000000000#64 = b := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv64_and_abs_xor_sign (b : BitVec 64) :
    (b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64 = b &&& 0x7FFFFFFFFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h63 : i = 63
  · subst h63; simp
  · have h0 : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      have heq : (0x8000000000000000 : Nat) = 2 ^ 63 := by decide
      rw [BitVec.getLsbD_ofNat, heq, Nat.testBit_two_pow]
      have hne : 63 ≠ i := Ne.symm h63
      simp [hne]
    simp [h0]

/-- Any finite `binary64` with `|val(b)| ≤ 2^1000` has exponent `< 2046`. -/
public theorem f64Exp_lt_2046_of_abs_le {b : BitVec 64}
    (_hb : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64Exp b < 2046 := by
  by_cases hlt : f64Exp b < 2046
  · exact hlt
  · exfalso
    have hge : 2046 ≤ f64Exp b := Nat.le_of_not_lt hlt
    have hmag : pow2Z 1023 ≤ f64MagRat b := by
      unfold f64MagRat
      have hne0 : (f64Exp b == 0) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have h52 : pow2Z ((52 : Nat) : Int) ≤ ((2 ^ 52 + f64Mant b : Nat) : Rat) := by
        rw [pow2Z_ofNat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
      have hgeI : (971 : Int) ≤ (f64Exp b : Int) - 1075 := by
        have h1 : (2046 : Int) ≤ (f64Exp b : Int) := Int.ofNat_le.mpr hge
        have h2 := Int.sub_le_sub_right h1 1075
        exact h2
      have hpow : pow2Z 971 ≤ pow2Z ((f64Exp b : Int) - 1075) := pow2Z_le_of_le hgeI
      have hm := r_mr h52 (Rat.le_of_lt (pow2Z_pos 971))
      have hm2 := r_ml hpow (r_nn (n := 2 ^ 52 + f64Mant b))
      have hadd : pow2Z ((52 : Nat) : Int) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
      rw [hadd] at hm; exact r_tr hm hm2
    rw [f64ValRat_abs] at habs
    have hlt2 : pow2Z 1000 < pow2Z 1023 := by
      have hle := pow2Z_le_of_le (show (1001 : Int) ≤ 1023 by decide)
      have h1 : pow2Z 1001 = 2 * pow2Z 1000 := by rw [← pow2Z_add_one]; rfl
      have hpos := pow2Z_pos 1000
      have hlt1 : pow2Z 1000 < 2 * pow2Z 1000 := by
        rw [r_two_mul]
        exact Rat.not_le.mp fun hle0 => r_not_le hpos (by
          have h2 := r_ar (c := -pow2Z 1000) hle0
          rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2)
      rw [← h1] at hlt1
      exact r_lt_le hlt1 hle
    exact r_not_le hlt2 (r_tr hmag habs)

private theorem nat_mul_lt_of_lt_mul_add {e m k c : Nat} (he : e * c + m < k * c) :
    e < k :=
  Nat.lt_of_not_ge fun hge =>
    Nat.not_le.mpr he (Nat.le_trans (Nat.mul_le_mul_right c hge) (Nat.le_add_right _ _))

private theorem bv64_sub1_toNat {b : BitVec 64} (hb : 1 ≤ b.toNat) :
    (b - 1#64).toNat = b.toNat - 1 := by
  rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have h64 : 1 ≤ 2 ^ 64 := by decide
  have h1 : 2 ^ 64 - 1 + b.toNat = (b.toNat - 1) + 2 ^ 64 := by
    calc 2 ^ 64 - 1 + b.toNat = 2 ^ 64 - 1 + (b.toNat - 1 + 1) := by rw [Nat.sub_add_cancel hb]
      _ = (2 ^ 64 - 1 + 1) + (b.toNat - 1) := by rw [Nat.add_comm (b.toNat - 1) 1, ← Nat.add_assoc]
      _ = (b.toNat - 1) + 2 ^ 64 := by rw [Nat.sub_add_cancel h64, Nat.add_comm]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)]

private theorem f64IsFinite_f64NextUp_of_exp_lt {b : BitVec 64}
    (hexp : f64Exp b < 2046) : f64IsFinite (f64NextUp b) = true := by
  have hbFin : f64IsFinite b = true :=
    (f64IsFinite_iff_exp_lt b).mpr (Nat.lt_trans hexp (by decide))
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    intro hlt
    have hnan := (f64IsNaN_iff b).mpr hlt
    have hfin := f64IsFinite_iff_isFinite b
    rw [hbFin] at hfin; dsimp only [isFloatNaN] at hnan
    cases hu : unpackFloat .d b <;> rw [hu] at hnan hfin <;> cases hnan <;> cases hfin
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq
    exact Nat.not_lt.mpr (by decide : 2046 ≤ 2047) hexp
  unfold f64NextUp
  simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte]; exact f64IsFinite_ivEta
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hmlt := f64Mant_lt b
    have hbeq := f64_toNat_decomp b
    have h2045 : f64Exp b ≤ 2045 := Nat.le_of_lt_succ hexp
    have hem_lt : f64Exp b * 2 ^ 52 + f64Mant b < 2046 * 2 ^ 52 := by
      have h1 := Nat.mul_le_mul_right (2 ^ 52) h2045
      have h2 := Nat.add_lt_add_of_le_of_lt h1 hmlt
      rwa [show 2045 * 2 ^ 52 + 2 ^ 52 = 2046 * 2 ^ 52 by decide] at h2
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
        by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
        · exact absurd (beq_iff_eq.mpr h0) hz
        · exact Nat.pos_of_ne_zero fun ht => h0 (BitVec.eq_of_toNat_eq ht)
      rw [f64AbsBits_toNat] at habsPos
      simp only [hs, ↓reduceIte] at hbeq
      have hbeq' : b.toNat = 2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b) := by
        rw [hbeq, Nat.add_assoc]
      have hem_pos : 0 < f64Exp b * 2 ^ 52 + f64Mant b := by
        rwa [hbeq', Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans hem_lt (by decide))] at habsPos
      have hb_ge1 : 1 ≤ b.toNat := by
        rw [hbeq']; exact Nat.le_trans hem_pos (Nat.le_add_left _ _)
      have hpred : (b - 1#64).toNat = b.toNat - 1 := bv64_sub1_toNat hb_ge1
      have hsign' : f64Sign (b - 1#64) = true := by
        rw [f64Sign_iff_ge, hpred, hbeq', Nat.add_sub_assoc hem_pos]; exact Nat.le_add_right _ _
      have hde' := f64_toNat_decomp (b - 1#64)
      simp only [hsign', ↓reduceIte, hpred] at hde'
      rw [f64IsFinite_iff_exp_lt]
      have hlt_sub : f64Exp (b - 1#64) * 2 ^ 52 + f64Mant (b - 1#64) < 2047 * 2 ^ 52 := by
        have heq : 2 ^ 63 + (f64Exp (b - 1#64) * 2 ^ 52 + f64Mant (b - 1#64)) =
            2 ^ 63 + ((f64Exp b * 2 ^ 52 + f64Mant b) - 1) := by
          rw [← Nat.add_sub_assoc hem_pos, ← hbeq', hde', Nat.add_assoc]
        rw [Nat.add_left_cancel heq]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hem_lt (by decide))
      exact nat_mul_lt_of_lt_mul_add hlt_sub
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbeq
      have hbmul : b.toNat < 2046 * 2 ^ 52 := hbeq ▸ hem_lt
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hbmul 1) (by decide))
      have hsign' : f64Sign (b + 1#64) = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [f64Sign_iff_ge, hsucc] at h
          exact Nat.not_lt.mpr h (Nat.lt_trans (Nat.add_lt_add_right hbmul 1) (by decide))
      have hde' := f64_toNat_decomp (b + 1#64)
      simp only [hsign', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsucc] at hde'
      rw [f64IsFinite_iff_exp_lt]
      have hlt_add : f64Exp (b + 1#64) * 2 ^ 52 + f64Mant (b + 1#64) < 2047 * 2 ^ 52 := by
        rw [← hde']
        exact Nat.lt_trans (Nat.add_lt_add_right hbmul 1) (by decide)
      exact nat_mul_lt_of_lt_mul_add hlt_add

/-- Exact ULP upper bound on `f64NextUp b - b` for EVERY finite `b` with finite `f64NextUp b`:
`0 < val(f64NextUp b) - val(b) ≤ 2 * u64 * |val(b)| + 2 * eta64`. -/
private theorem f64ValRat_nextUp_sub_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hnextFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hulp := half_ulp_le_mixed b
  have hulp2 : f64UlpRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
    have hm := r_ml hulp (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_comm 2 (f64UlpRat b / 2), r_div_two_mul_two, Rat.mul_add, ← Rat.mul_assoc] at hm
  by_cases hs : f64Sign b = false
  · rw [f64ValRat_nextUp_nonneg hs hbFin hnextFin,
      show f64ValRat b + f64UlpRat b - f64ValRat b = f64UlpRat b by
        simp only [Rat.sub_eq_add_neg]
        rw [show f64ValRat b + f64UlpRat b + -f64ValRat b =
            (f64ValRat b + -f64ValRat b) + f64UlpRat b by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]]
    exact hulp2
  · have hst : f64Sign b = true := by cases h : f64Sign b <;> simp_all
    let nb := b ^^^ 0x8000000000000000#64
    have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
    have hnbSign : f64Sign nb = false := by
      dsimp only [nb]; unfold f64Sign at hst ⊢; simp [hst]
    by_cases hnb0 : nb = 0#64
    · have hbNeg0 : b = 0x8000000000000000#64 := by
        have := congrArg (· ^^^ 0x8000000000000000#64) hnb0
        dsimp only [nb] at this
        simpa [bv64_xor_sign_inv] using this
      subst hbNeg0
      have h1 : f64NextUp 0x8000000000000000#64 = 1#64 := by decide
      rw [h1, f64ValRat_ivEta, f64ValRat_negZero, r_sub_zero]
      have h0 := r_mn (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt u64_pos)) (rat_abs_nonneg 0)
      exact r_le_add_l h0
    · have hdn := f64ValRat_nextDn_pos hnbSign hnbFin hnb0
      have hnuEq : f64NextUp b = (f64NextDn nb) ^^^ 0x8000000000000000#64 := by
        unfold f64NextDn; dsimp only [nb]
        rw [bv64_xor_sign_inv, bv64_xor_sign_inv]
      rw [hnuEq, f64ValRat_neg, hdn]
      have hnbVal : f64ValRat nb = -f64ValRat b := f64ValRat_neg b
      have hnbUlp : f64UlpRat nb = f64UlpRat b := by
        unfold f64UlpRat; dsimp only [nb]; rw [f64Exp_fneg]
      rw [hnbVal, hnbUlp]
      have hulpPos := f64UlpRat_pos b
      split
      · rw [r_neg_sub, show f64UlpRat b / 2 - -f64ValRat b - f64ValRat b = f64UlpRat b / 2 by
          simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
          rw [show f64UlpRat b / 2 + f64ValRat b + -f64ValRat b =
              f64UlpRat b / 2 + (f64ValRat b + -f64ValRat b) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]]
        have hhalf_le : f64UlpRat b / 2 ≤ f64UlpRat b := by
          rw [rat_div_le_iff (by decide : (0 : Rat) < 2), Rat.mul_comm, r_two_mul]
          exact r_le_add_r (Rat.le_of_lt hulpPos)
        exact r_tr hhalf_le hulp2
      · rw [r_neg_sub, show f64UlpRat b - -f64ValRat b - f64ValRat b = f64UlpRat b by
          simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
          rw [show f64UlpRat b + f64ValRat b + -f64ValRat b =
              f64UlpRat b + (f64ValRat b + -f64ValRat b) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]]
        exact hulp2

/-- Exact ULP upper bound on `b - f64NextDn b` for EVERY finite `b` with finite `f64NextDn b`:
`0 < val(b) - val(f64NextDn b) ≤ 2 * u64 * |val(b)| + 2 * eta64`. -/
public theorem f64ValRat_sub_nextDn_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hprevFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat b - f64ValRat (f64NextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hnuFin : f64IsFinite (f64NextUp nb) = true := by
    unfold f64NextDn at hprevFin; rwa [f64IsFinite_fneg] at hprevFin
  have h := f64ValRat_nextUp_sub_le hnbFin hnuFin
  unfold f64NextDn; dsimp only [nb] at h ⊢
  rw [f64ValRat_neg, rat_abs_neg] at h
  rw [f64ValRat_neg, show f64ValRat b - -f64ValRat (f64NextUp (b ^^^ 0x8000000000000000#64)) =
    f64ValRat (f64NextUp (b ^^^ 0x8000000000000000#64)) - -f64ValRat b by
    simp only [Rat.sub_eq_add_neg, Rat.neg_neg]; ac_rfl]
  exact h

/-- Combined finiteness + tight error bound for `ivNextUp` whenever `|val(b)| ≤ 2^1000`. -/
public theorem ivNextUp_finite_and_err {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64IsFinite (ivNextUp b) = true ∧
    f64ValRat b < f64ValRat (ivNextUp b) ∧
    f64ValRat (ivNextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hnan : isFloatNaN .d b = false := isFloatNaN_false_of_finite hbFin
  have hexp := f64Exp_lt_2046_of_abs_le hbFin habs
  have hupFin : f64IsFinite (f64NextUp b) = true := f64IsFinite_f64NextUp_of_exp_lt hexp
  rw [f64IsFinite_ivNextUp b hnan, ivNextUp_valRat_eq_f64NextUp b hnan]
  exact ⟨hupFin, f64ValRat_lt_nextUp hbFin hupFin, f64ValRat_nextUp_sub_le hbFin hupFin⟩

/-- Combined finiteness + tight error bound for `ivNextDn` whenever `|val(b)| ≤ 2^1000`. -/
public theorem ivNextDn_finite_and_err {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (habs : (f64ValRat b).abs ≤ pow2Z 1000) :
    f64IsFinite (ivNextDn b) = true ∧
    f64ValRat (ivNextDn b) < f64ValRat b ∧
    f64ValRat b - f64ValRat (ivNextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have hnan : isFloatNaN .d b = false := isFloatNaN_false_of_finite hbFin
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hnbAbs : (f64ValRat nb).abs ≤ pow2Z 1000 := by
    dsimp only [nb]; rwa [f64ValRat_neg, rat_abs_neg]
  have hexp := f64Exp_lt_2046_of_abs_le hnbFin hnbAbs
  have hdnFin : f64IsFinite (f64NextDn b) = true := by
    unfold f64NextDn; rw [f64IsFinite_fneg]
    exact f64IsFinite_f64NextUp_of_exp_lt hexp
  rw [f64IsFinite_ivNextDn b hnan, ivNextDn_valRat_eq_f64NextDn b hnan]
  exact ⟨hdnFin, f64NextDn_lt_valRat hbFin hdnFin, f64ValRat_sub_nextDn_le hbFin hdnFin⟩

private theorem nearest_abs_le_1000 {x : Rat} {z : BitVec 64}
    (hmix : MixedRnErr u64 eta64 x (f64ValRat z)) (hx : x.abs ≤ pow2Z 950) :
    (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 ∧
    (f64ValRat z).abs ≤ pow2Z 1000 ∧
    2 * u64 * u64 ≤ u64 ∧
    2 * u64 * eta64 ≤ eta64 := by
  have huHalf : u64 ≤ (1 : Rat) / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  have h2u1 : 2 * u64 ≤ 1 := by
    have hm := r_ml huHalf (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_comm 2 (1 / 2), r_half_mul_two] at hm
  have hu1 : u64 ≤ 1 := r_tr huHalf ((rat_div_le_iff (by decide : (0 : Rat) < 2)).mpr
    (by rw [Rat.one_mul]; decide))
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [r_sub_add_cancel] at htri
    unfold MixedRnErr at hmix
    have h1 := r_tr htri (r_ar hmix)
    rwa [show u64 * x.abs + eta64 + x.abs = (1 + u64) * x.abs + eta64 by
      rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h1
  have hz1000 : (f64ValRat z).abs ≤ pow2Z 1000 := by
    have h1 : (1 + u64) * x.abs ≤ 2 * pow2Z 950 := by
      have hm := r_ml hx (r_an (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt u64_pos))
      have h1u2 : 1 + u64 ≤ 2 := by
        rw [show (2 : Rat) = 1 + 1 by
          change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]]
        exact r_al hu1
      exact r_tr hm (r_mr h1u2 (Rat.le_of_lt (pow2Z_pos 950)))
    have h2 : eta64 ≤ pow2Z 950 := pow2Z_le_of_le (by decide)
    have h3 : pow2Z 952 ≤ pow2Z 1000 := pow2Z_le_of_le (by decide)
    have h4 : 2 * pow2Z 950 + pow2Z 950 ≤ pow2Z 952 := by
      rw [show (952 : Int) = 950 + 2 by decide, ← r_p2_mul4,
        show (4 : Rat) * pow2Z 950 = 2 * pow2Z 950 + pow2Z 950 + pow2Z 950 by
          rw [show (4 : Rat) = 2 + 1 + 1 by
            change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) + ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
            rw [← Rat.natCast_add, ← Rat.natCast_add], Rat.add_mul, Rat.add_mul, Rat.one_mul]]
      exact r_le_add_r (Rat.le_of_lt (pow2Z_pos 950))
    exact r_tr hzAbs (r_tr (r_add_le h1 h2) (r_tr h4 h3))
  have hu2 : 2 * u64 * u64 ≤ u64 := by
    have hm := r_mr h2u1 (Rat.le_of_lt u64_pos); rwa [Rat.one_mul] at hm
  have huEta : 2 * u64 * eta64 ≤ eta64 := by
    have hm := r_mr h2u1 (Rat.le_of_lt eta64_pos); rwa [Rat.one_mul] at hm
  exact ⟨hzAbs, hz1000, hu2, huEta⟩

/-- Universal outward-up rounding accuracy from `IsNearestF64` + `MixedRnErr`:
if `z` is a nearest finite `binary64` to exact `x` with `|x| ≤ 2^950`, then `ivNextUp z` is
finite and satisfies `x ≤ val(ivNextUp z) ≤ x + 4 * u64 * |x| + 4 * eta64`. -/
public theorem ivNextUp_of_nearest_bound {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  obtain ⟨hzAbs, hz1000, hu2, huEta⟩ := nearest_abs_le_1000 hmix hx
  obtain ⟨hupF, _, hstep⟩ := ivNextUp_finite_and_err hnear.1 hz1000
  have hnan : isFloatNaN .d z = false := isFloatNaN_false_of_finite hnear.1
  have hle : x ≤ f64ValRat (ivNextUp z) := by
    rw [ivNextUp_valRat_eq_f64NextUp z hnan]
    have hupF' : f64IsFinite (f64NextUp z) = true := by rwa [← f64IsFinite_ivNextUp z hnan]
    have hdnF' : f64IsFinite (f64NextDn z) = true := by
      have ⟨hf, _, _⟩ := ivNextDn_finite_and_err hnear.1 hz1000
      rwa [← f64IsFinite_ivNextDn z hnan]
    exact (nearest_bracketed_by_nextDn_nextUp hnear hdnF' hupF').2
  have hmZ := r_ml hzAbs (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt u64_pos))
  have hmSq := r_mr hu2 (rat_abs_nonneg x)
  unfold MixedRnErr at hmix
  have hdiff : f64ValRat z - x ≤ u64 * x.abs + eta64 := (rat_abs_le_iff.mp hmix).2
  have hstep2 : f64ValRat (ivNextUp z) - f64ValRat z ≤ 3 * u64 * x.abs + 3 * eta64 := by
    have h1 := r_tr hstep (r_ar hmZ)
    rw [Rat.mul_add (2 * u64), ← Rat.mul_assoc (2 * u64), Rat.mul_add (2 * u64) 1 u64,
      Rat.mul_one, Rat.add_mul (2 * u64)] at h1
    have h2 : 2 * u64 * x.abs + 2 * u64 * u64 * x.abs + 2 * u64 * eta64 + 2 * eta64 ≤
        3 * u64 * x.abs + 3 * eta64 := by
      rw [show 3 * u64 * x.abs + 3 * eta64 =
          2 * u64 * x.abs + u64 * x.abs + eta64 + 2 * eta64 by
        rw [show (3 : Rat) = 2 + 1 by
          change ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add],
          Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl]
      exact r_add_le (r_add_le (r_al hmSq) huEta) Rat.le_refl
    exact r_tr h1 h2
  have htot := r_add_le hstep2 hdiff
  rw [show f64ValRat (ivNextUp z) - f64ValRat z + (f64ValRat z - x) = f64ValRat (ivNextUp z) - x by
      simp only [Rat.sub_eq_add_neg]
      rw [show f64ValRat (ivNextUp z) + -f64ValRat z + (f64ValRat z + -x) =
          (-f64ValRat z + f64ValRat z) + (f64ValRat (ivNextUp z) + -x) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add],
    show 3 * u64 * x.abs + 3 * eta64 + (u64 * x.abs + eta64) = 4 * u64 * x.abs + 4 * eta64 by
      rw [show (4 : Rat) = 3 + 1 by
        change ((4 : Nat) : Rat) = ((3 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add],
        Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl] at htot
  have hfin := r_sub_le_iff.mp htot
  rw [Rat.add_comm, ← Rat.add_assoc] at hfin
  exact ⟨hupF, hle, hfin⟩

/-- Universal outward-down rounding accuracy from `IsNearestF64` + `MixedRnErr`:
if `z` is a nearest finite `binary64` to exact `x` with `|x| ≤ 2^950`, then `ivNextDn z` is
finite and satisfies `x - 4 * u64 * |x| - 4 * eta64 ≤ val(ivNextDn z) ≤ x`. -/
public theorem ivNextDn_of_nearest_bound {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextDn z) = true ∧
    x - 4 * u64 * x.abs - 4 * eta64 ≤ f64ValRat (ivNextDn z) ∧
    f64ValRat (ivNextDn z) ≤ x := by
  obtain ⟨hzAbs, hz1000, hu2, huEta⟩ := nearest_abs_le_1000 hmix hx
  obtain ⟨hdnF, _, hstep⟩ := ivNextDn_finite_and_err hnear.1 hz1000
  have hnan : isFloatNaN .d z = false := isFloatNaN_false_of_finite hnear.1
  have hle : f64ValRat (ivNextDn z) ≤ x := by
    rw [ivNextDn_valRat_eq_f64NextDn z hnan]
    have hdnF' : f64IsFinite (f64NextDn z) = true := by rwa [← f64IsFinite_ivNextDn z hnan]
    have hupF' : f64IsFinite (f64NextUp z) = true := by
      have ⟨hf, _, _⟩ := ivNextUp_finite_and_err hnear.1 hz1000
      rwa [← f64IsFinite_ivNextUp z hnan]
    exact (nearest_bracketed_by_nextDn_nextUp hnear hdnF' hupF').1
  have hmZ := r_ml hzAbs (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt u64_pos))
  have hmSq := r_mr hu2 (rat_abs_nonneg x)
  unfold MixedRnErr at hmix
  have hdiff : x - f64ValRat z ≤ u64 * x.abs + eta64 := by
    have h1 := Rat.neg_le_neg (rat_abs_le_iff.mp hmix).1
    rwa [Rat.neg_neg, r_neg_sub] at h1
  have hstep2 : f64ValRat z - f64ValRat (ivNextDn z) ≤ 3 * u64 * x.abs + 3 * eta64 := by
    have h1 := r_tr hstep (r_ar hmZ)
    rw [Rat.mul_add (2 * u64), ← Rat.mul_assoc (2 * u64), Rat.mul_add (2 * u64) 1 u64,
      Rat.mul_one, Rat.add_mul (2 * u64)] at h1
    have h2 : 2 * u64 * x.abs + 2 * u64 * u64 * x.abs + 2 * u64 * eta64 + 2 * eta64 ≤
        3 * u64 * x.abs + 3 * eta64 := by
      rw [show 3 * u64 * x.abs + 3 * eta64 =
          2 * u64 * x.abs + u64 * x.abs + eta64 + 2 * eta64 by
        rw [show (3 : Rat) = 2 + 1 by
          change ((3 : Nat) : Rat) = ((2 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add],
          Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl]
      exact r_add_le (r_add_le (r_al hmSq) huEta) Rat.le_refl
    exact r_tr h1 h2
  have htot := r_add_le hdiff hstep2
  rw [show x - f64ValRat z + (f64ValRat z - f64ValRat (ivNextDn z)) = x - f64ValRat (ivNextDn z) by
      simp only [Rat.sub_eq_add_neg]
      rw [show x + -f64ValRat z + (f64ValRat z + -f64ValRat (ivNextDn z)) =
          (-f64ValRat z + f64ValRat z) + (x + -f64ValRat (ivNextDn z)) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add],
    show u64 * x.abs + eta64 + (3 * u64 * x.abs + 3 * eta64) = 4 * u64 * x.abs + 4 * eta64 by
      rw [show (4 : Rat) = 3 + 1 by
        change ((4 : Nat) : Rat) = ((3 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add],
        Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]; ac_rfl] at htot
  have hfin := r_ar (c := f64ValRat (ivNextDn z) + -(4 * u64 * x.abs + 4 * eta64)) htot
  rw [show x - f64ValRat (ivNextDn z) +
          (f64ValRat (ivNextDn z) + -(4 * u64 * x.abs + 4 * eta64)) =
        x - 4 * u64 * x.abs - 4 * eta64 by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show x + -f64ValRat (ivNextDn z) +
            (f64ValRat (ivNextDn z) + (-(4 * u64 * x.abs) + -(4 * eta64))) =
          (-f64ValRat (ivNextDn z) + f64ValRat (ivNextDn z)) +
          (x + -(4 * u64 * x.abs) + -(4 * eta64)) by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add],
    show 4 * u64 * x.abs + 4 * eta64 +
          (f64ValRat (ivNextDn z) + -(4 * u64 * x.abs + 4 * eta64)) =
        f64ValRat (ivNextDn z) by
      rw [show 4 * u64 * x.abs + 4 * eta64 +
            (f64ValRat (ivNextDn z) + -(4 * u64 * x.abs + 4 * eta64)) =
          ((4 * u64 * x.abs + 4 * eta64) + -(4 * u64 * x.abs + 4 * eta64)) +
          f64ValRat (ivNextDn z) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]] at hfin
  exact ⟨hdnF, hfin, hle⟩

private theorem f64NextDn_finite_of_nonneg {b : BitVec 64}
    (hb : f64IsFinite b = true) (hnn : 0 ≤ f64ValRat b) :
    f64IsFinite (f64NextDn b) = true := by
  have hexp : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hb
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · have hnb : ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 := by
      rw [bv64_and_abs_xor_sign]; exact hz
    have hup : f64NextUp (b ^^^ 0x8000000000000000#64) = 1#64 := by
      have hnotNan : ¬(0x7FF0000000000000#64 <
          ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
        rw [eq_of_beq hnb]; decide
      have hnotInf : ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq
        have h0 := eq_of_beq hnb; rw [heq] at h0; revert h0; decide
      unfold f64NextUp; simp [hnotNan, hnotInf, hnb]
    unfold f64NextDn; rw [hup, f64IsFinite_fneg]; exact f64IsFinite_ivEta
  · have hpos : f64Sign b = false := by
      by_cases hs : f64Sign b = true
      · exfalso
        have hval : f64ValRat b = -f64MagRat b := by unfold f64ValRat; simp [hs]
        have hmag0 : f64MagRat b = 0 := by
          rw [hval] at hnn
          have hle := Rat.neg_le_neg hnn; rw [Rat.neg_neg, Rat.neg_zero] at hle
          exact Rat.le_antisymm hle (f64MagRat_nonneg b)
        have hbe := f64_toNat_decomp b
        simp only [hs, ↓reduceIte] at hbe
        have hex0 : f64Exp b = 0 ∧ f64Mant b = 0 := by
          unfold f64MagRat at hmag0
          by_cases he : f64Exp b == 0
          · simp only [he, ↓reduceIte] at hmag0
            have hm0 : (f64Mant b : Rat) = 0 := by
              have hp := pow2Z_pos (-1074)
              have hdiv := congrArg (· / pow2Z (-1074)) hmag0
              rw [Rat.mul_div_cancel (r_ne_gt hp), Rat.div_def, Rat.zero_mul] at hdiv
              exact hdiv
            exact ⟨eq_of_beq he, by exact_mod_cast hm0⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hmag0
            have hp := pow2Z_pos ((f64Exp b : Int) - 1075)
            have hge : (0 : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
              Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.two_pow_pos 52) (Nat.le_add_right _ _))
            exact absurd hmag0 (r_ne_gt (rat_mul_pos hge hp))
        have habs0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [f64AbsBits_toNat, hbe, hex0.1, hex0.2]; simp
        exact absurd (beq_iff_eq.mpr habs0) hz
      · exact Bool.eq_false_iff.mpr hs
    have hnbSign : f64Sign (b ^^^ 0x8000000000000000#64) = true := by
      unfold f64Sign at hpos ⊢
      rw [BitVec.getLsbD_xor, hpos]; decide
    have hnbFin : f64IsFinite (b ^^^ 0x8000000000000000#64) = true := by
      rwa [f64IsFinite_fneg]
    have hnbNotNan : ¬(0x7FF0000000000000#64 <
        ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64)) := by
      intro hlt
      have hnan := (f64IsNaN_iff _).mpr hlt
      have hfn := isFloatNaN_false_of_finite hnbFin
      rw [hnan] at hfn; cases hfn
    have hnbNotInf : ((b ^^^ 0x8000000000000000#64) == 0x7FF0000000000000#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hnbFin; revert hnbFin; decide
    have hnbNotZ : ((b ^^^ 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64 == 0#64) = false := by
      rw [bv64_and_abs_xor_sign]; exact Bool.eq_false_iff.mpr hz
    unfold f64NextDn f64NextUp
    simp only [hnbNotNan, hnbNotInf, hnbNotZ, hnbSign, Bool.false_eq_true, ↓reduceIte]
    rw [f64IsFinite_fneg, f64IsFinite_iff_exp_lt]
    have hbe := f64_toNat_decomp (b ^^^ 0x8000000000000000#64)
    simp only [hnbSign, ↓reduceIte, f64Exp_fneg, f64Mant_fneg] at hbe
    have hmlt := f64Mant_lt b
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · exact Nat.pos_of_ne_zero fun ht => h0 (BitVec.eq_of_toNat_eq ht)
    rw [f64AbsBits_toNat] at habsPos
    have hbeB := f64_toNat_decomp b
    simp only [hpos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbeB
    have hlt63 : f64Exp b * 2 ^ 52 + f64Mant b < 2047 * 2 ^ 52 := by
      have h1 := Nat.mul_le_mul_right (2 ^ 52) (Nat.le_of_lt_succ hexp)
      have h2 := Nat.add_lt_add_of_le_of_lt h1 hmlt
      rwa [show 2046 * 2 ^ 52 + 2 ^ 52 = 2047 * 2 ^ 52 by decide] at h2
    have hbe' : (b ^^^ 0x8000000000000000#64).toNat =
        2 ^ 63 + (f64Exp b * 2 ^ 52 + f64Mant b) := by
      rw [hbe, Nat.add_assoc]
    have hem_pos : 0 < f64Exp b * 2 ^ 52 + f64Mant b := by
      rwa [hbeB, Nat.mod_eq_of_lt (Nat.lt_trans hlt63 (by decide))] at habsPos
    have hnb_ge1 : 1 ≤ (b ^^^ 0x8000000000000000#64).toNat := by
      rw [hbe']; exact Nat.le_trans hem_pos (Nat.le_add_left _ _)
    have hpred : ((b ^^^ 0x8000000000000000#64) - 1#64).toNat =
        (b ^^^ 0x8000000000000000#64).toNat - 1 := bv64_sub1_toNat hnb_ge1
    have hs' : f64Sign ((b ^^^ 0x8000000000000000#64) - 1#64) = true := by
      rw [f64Sign_iff_ge, hpred, hbe', Nat.add_sub_assoc hem_pos]
      exact Nat.le_add_right _ _
    have hde' := f64_toNat_decomp ((b ^^^ 0x8000000000000000#64) - 1#64)
    simp only [hs', ↓reduceIte, hpred] at hde'
    have hlt_sub : f64Exp ((b ^^^ 0x8000000000000000#64) - 1#64) * 2 ^ 52 +
        f64Mant ((b ^^^ 0x8000000000000000#64) - 1#64) < 2047 * 2 ^ 52 := by
      have heq : 2 ^ 63 + (f64Exp ((b ^^^ 0x8000000000000000#64) - 1#64) * 2 ^ 52 +
            f64Mant ((b ^^^ 0x8000000000000000#64) - 1#64)) =
          2 ^ 63 + ((f64Exp b * 2 ^ 52 + f64Mant b) - 1) := by
        rw [← Nat.add_sub_assoc hem_pos, ← hbe', hde', Nat.add_assoc]
      rw [Nat.add_left_cancel heq]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt63
    exact nat_mul_lt_of_lt_mul_add hlt_sub

/-- Outward-rounded `f64_sqrt_hi` finiteness & rational upper bound for `0 ≤ x ≤ 2^900`:
given `hsFin : f64IsFinite (f64Sqrt x) = true`, `ivNextUp (f64Sqrt x)` is finite, nonnegative,
satisfies `val(x) ≤ val(r)²`, AND for EVERY `B ≥ 0` with `val(x) ≤ B²`,
`val(r) ≤ (1 + 8 * u64) * B + 8 * eta64`! -/
public theorem ivNextUp_sqrt_bound {x : BitVec 64}
    (hx : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxBd : f64ValRat x ≤ pow2Z 900)
    (hsFin : f64IsFinite (f64Sqrt x) = true) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
    (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) := by
  intro r
  obtain ⟨hsNN, hdnSq, hupSq⟩ := sqrt_bracket_rat hx hxNN hsFin
  have hsNotNan : isFloatNaN .d (f64Sqrt x) = false := isFloatNaN_false_of_finite hsFin
  have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true :=
    f64NextDn_finite_of_nonneg hsFin hsNN
  have hdnStep := f64ValRat_sub_nextDn_le hsFin hdnFin
  rw [rat_abs_eq (f64ValRat (f64Sqrt x)), ite_eq_left hsNN] at hdnStep
  have huSmall : 8 * u64 ≤ (1 : Rat) / 2 := by
    have h1 : 8 * u64 = pow2Z (-50) := by unfold u64; rw [r_p2_mul8]; rfl
    rw [h1, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  have h2u_half : 2 * u64 ≤ (1 : Rat) / 2 :=
    r_tr (r_mr (by decide : (2 : Rat) ≤ 8) (Rat.le_of_lt u64_pos)) huSmall
  have h4u_1 : 4 * u64 ≤ 1 :=
    r_tr (r_tr (r_mr (by decide : (4 : Rat) ≤ 8) (Rat.le_of_lt u64_pos)) huSmall)
      ((rat_div_le_iff (by decide : (0 : Rat) < 2)).mpr (by rw [Rat.one_mul]; decide))
  have hsBound : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * B + 4 * eta64 := by
    intro B hB hBsq
    have hdnLeB : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B := by
      by_cases hdnNN : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x))
      · exact rat_le_of_sq_le hdnNN hB (r_tr (hdnSq hdnFin hdnNN) hBsq)
      · exact r_tr (Rat.le_of_lt (r_lt_of_not_le hdnNN)) hB
    have h1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ B + 2 * eta64 := by
      have ha := r_add_le hdnStep hdnLeB
      rw [r_sub_add_cancel] at ha
      have hb := r_ar (c := -(2 * u64 * f64ValRat (f64Sqrt x))) ha
      rw [show f64ValRat (f64Sqrt x) + -(2 * u64 * f64ValRat (f64Sqrt x)) =
            (1 - 2 * u64) * f64ValRat (f64Sqrt x) by
          rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg],
        show 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 + B +
              -(2 * u64 * f64ValRat (f64Sqrt x)) = B + 2 * eta64 by
          rw [show 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 + B +
                -(2 * u64 * f64ValRat (f64Sqrt x)) =
              (2 * u64 * f64ValRat (f64Sqrt x) + -(2 * u64 * f64ValRat (f64Sqrt x))) +
              (B + 2 * eta64) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at hb
      exact hb
    have hhalf_le : (1 : Rat) / 2 ≤ 1 - 2 * u64 := by
      have h12 : (1 : Rat) - 1 / 2 = 1 / 2 := by
        have hm : (1 - (1 : Rat) / 2) * 2 = 1 := by
          rw [r_sub_mul, Rat.one_mul, r_half_mul_two]
          change ((2 : Nat) : Rat) - ((1 : Nat) : Rat) = ((1 : Nat) : Rat)
          have h2 : ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat) := by
            rw [← Rat.natCast_add]
          rw [h2, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        exact (Rat.mul_div_cancel (a := 1 - (1 : Rat) / 2) (by decide : (2 : Rat) ≠ 0)).symm.trans
          (congrArg (· / 2) hm)
      rw [← h12]; exact r_sub_le Rat.le_refl h2u_half
    have hdenPos : 0 < 1 - 2 * u64 :=
      r_lt_le (rat_div_pos (by decide : (0 : Rat) < 1) (by decide : (0 : Rat) < 2)) hhalf_le
    have hdiv := rat_div_le_div_of_nonneg_right h1 hdenPos
    rw [Rat.mul_comm (1 - 2 * u64), Rat.mul_div_cancel (r_ne_gt hdenPos)] at hdiv
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      rw [rat_div_le_iff hdenPos]
      have hle : 2 * u64 ≤ 4 * u64 * (1 - 2 * u64) := by
        have hm := r_ml hhalf_le (r_mn (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
        rwa [show 4 * u64 * (1 / 2) = 2 * u64 by
          have hm2 : 4 * u64 * (1 / 2) * 2 = 2 * u64 * 2 := by
            rw [Rat.mul_assoc (4 * u64), r_half_mul_two, Rat.mul_one,
              show 2 * u64 * 2 = (2 * 2) * u64 by ac_rfl,
              show (2 : Rat) * 2 = 4 by
                change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
                rw [← Rat.natCast_mul]]
          exact (Rat.mul_div_cancel (a := 4 * u64 * (1 / 2)) (by decide : (2 : Rat) ≠ 0)).symm.trans
            ((congrArg (· / 2) hm2).trans (Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)))] at hm
      rw [Rat.add_mul, Rat.one_mul]
      have ha := r_al (c := 1 - 2 * u64) hle
      rwa [show 1 - 2 * u64 + 2 * u64 = 1 from r_sub_add_cancel 1 (2 * u64)] at ha
    have hmul := r_ml hinv (r_an hB (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos)))
    rw [show (B + 2 * eta64) * (1 / (1 - 2 * u64)) = (B + 2 * eta64) / (1 - 2 * u64) by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]] at hmul
    have he2 : 2 * eta64 * (1 + 4 * u64) ≤ 4 * eta64 := by
      have h142 : 1 + 4 * u64 ≤ 2 := by
        rw [show (2 : Rat) = 1 + 1 by
          change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]]
        exact r_al h4u_1
      have hm := r_ml h142 (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos))
      rwa [show 2 * eta64 * 2 = 4 * eta64 by
        rw [show 2 * eta64 * 2 = (2 * 2) * eta64 by ac_rfl,
          show (2 : Rat) * 2 = 4 by
            change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
            rw [← Rat.natCast_mul]]] at hm
    have hcomb := r_tr hdiv hmul
    rw [Rat.add_mul, Rat.mul_comm B (1 + 4 * u64)] at hcomb
    exact r_tr hcomb (r_al he2)
  have hsLe1000 : (f64ValRat (f64Sqrt x)).abs ≤ pow2Z 1000 := by
    rw [rat_abs_eq, ite_eq_left hsNN]
    have hB : f64ValRat x ≤ ratSq (pow2Z 450) := by
      unfold ratSq; rw [← pow2Z_add]; exact hxBd
    have hb := hsBound (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB
    have h142 : 1 + 4 * u64 ≤ 2 := by
      rw [show (2 : Rat) = 1 + 1 by
        change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]]
      exact r_al h4u_1
    have h1 : (1 + 4 * u64) * pow2Z 450 ≤ 2 * pow2Z 450 :=
      r_mr h142 (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 4 * eta64 ≤ pow2Z 450 := by
      have : 4 * eta64 = pow2Z (-1073) := by unfold eta64; rw [r_p2_mul4]; rfl
      rw [this]; exact pow2Z_le_of_le (by decide)
    have h3 : 2 * pow2Z 450 + pow2Z 450 ≤ pow2Z 1000 := by
      have h452 : 2 * pow2Z 450 + pow2Z 450 ≤ pow2Z 452 := by
        rw [show (452 : Int) = 450 + 2 by decide, ← r_p2_mul4,
          show (4 : Rat) * pow2Z 450 = 2 * pow2Z 450 + pow2Z 450 + pow2Z 450 by
            rw [show (4 : Rat) = 2 + 1 + 1 by
              change ((4 : Nat) : Rat) = ((2 : Nat) : Rat) + ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
              rw [← Rat.natCast_add, ← Rat.natCast_add], Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        exact r_le_add_r (Rat.le_of_lt (pow2Z_pos 450))
      exact r_tr h452 (pow2Z_le_of_le (by decide))
    exact r_tr hb (r_tr (r_add_le h1 h2) h3)
  obtain ⟨hrFin, hrGt, hrStep⟩ := ivNextUp_finite_and_err hsFin hsLe1000
  rw [rat_abs_eq (f64ValRat (f64Sqrt x)), ite_eq_left hsNN] at hrStep
  have hrSq : f64ValRat x ≤ ratSq (f64ValRat r) := by
    dsimp only [r]
    rw [ivNextUp_valRat_eq_f64NextUp _ hsNotNan]
    have hupF' : f64IsFinite (f64NextUp (f64Sqrt x)) = true := by
      rwa [← f64IsFinite_ivNextUp _ hsNotNan]
    exact hupSq hupF'
  refine ⟨hrFin, r_tr hsNN (Rat.le_of_lt hrGt), hrSq, fun B hB hBsq => ?_⟩
  have hb := hsBound B hB hBsq
  have h8u2 : 8 * u64 ≤ 2 :=
    r_tr huSmall ((rat_div_le_iff (by decide : (0 : Rat) < 2)).mpr (by
      rw [show (2 : Rat) * 2 = 4 by
        change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat); rw [← Rat.natCast_mul]]
      decide))
  have hu2 : 8 * u64 * u64 ≤ 2 * u64 := r_mr h8u2 (Rat.le_of_lt u64_pos)
  have huE : 8 * u64 * eta64 ≤ 2 * eta64 := r_mr h8u2 (Rat.le_of_lt eta64_pos)
  have h1 : (1 + 2 * u64) * ((1 + 4 * u64) * B + 4 * eta64) + 2 * eta64 ≤
      (1 + 8 * u64) * B + 8 * eta64 := by
    have hmulB : (1 + 2 * u64) * (1 + 4 * u64) ≤ 1 + 8 * u64 := by
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_one,
        show 2 * u64 * (4 * u64) = 8 * u64 * u64 by
          rw [show 2 * u64 * (4 * u64) = (2 * 4) * u64 * u64 by ac_rfl,
            show (2 : Rat) * 4 = 8 by
              change ((2 : Nat) : Rat) * ((4 : Nat) : Rat) = ((8 : Nat) : Rat)
              rw [← Rat.natCast_mul]],
        show 1 + 4 * u64 + (2 * u64 + 8 * u64 * u64) = 1 + (4 * u64 + 2 * u64 + 8 * u64 * u64) by
          ac_rfl,
        show (1 : Rat) + 8 * u64 = 1 + (4 * u64 + 2 * u64 + 2 * u64) by
          rw [show (8 : Rat) = 4 + 2 + 2 by
            change ((8 : Nat) : Rat) = ((4 : Nat) : Rat) + ((2 : Nat) : Rat) + ((2 : Nat) : Rat)
            rw [← Rat.natCast_add, ← Rat.natCast_add], Rat.add_mul, Rat.add_mul]]
      exact r_al (r_al hu2)
    have hmulE : (1 + 2 * u64) * (4 * eta64) + 2 * eta64 ≤ 8 * eta64 := by
      rw [Rat.add_mul, Rat.one_mul,
        show 2 * u64 * (4 * eta64) = 8 * u64 * eta64 by
          rw [show 2 * u64 * (4 * eta64) = (2 * 4) * u64 * eta64 by ac_rfl,
            show (2 : Rat) * 4 = 8 by
              change ((2 : Nat) : Rat) * ((4 : Nat) : Rat) = ((8 : Nat) : Rat)
              rw [← Rat.natCast_mul]],
        show (8 : Rat) * eta64 = 4 * eta64 + 2 * eta64 + 2 * eta64 by
          rw [show (8 : Rat) = 4 + 2 + 2 by
            change ((8 : Nat) : Rat) = ((4 : Nat) : Rat) + ((2 : Nat) : Rat) + ((2 : Nat) : Rat)
            rw [← Rat.natCast_add, ← Rat.natCast_add], Rat.add_mul, Rat.add_mul]]
      exact r_ar (r_al huE)
    rw [Rat.mul_add (1 + 2 * u64), ← Rat.mul_assoc (1 + 2 * u64), Rat.add_assoc]
    exact r_add_le (r_mr hmulB hB) hmulE
  have hm := r_ml hb (r_an (by decide : (0 : Rat) ≤ 1)
    (r_mn (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt u64_pos)))
  have hrLe : f64ValRat r ≤ (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
    have h2 := r_sub_le_iff.mp hrStep
    rwa [show 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 + f64ValRat (f64Sqrt x) =
        (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 by
      rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h2
  exact r_tr hrLe (r_tr (r_ar hm) h1)

/-- Square-root-free product bound: from `0 ≤ a, 0 ≤ b`, `a² ≤ A`, `b² ≤ B`, and `A * B ≤ C²`
(`0 ≤ C`), deduce `a * b ≤ C`. -/
public theorem mul_le_of_sq_bounds {a b A B C : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (haSq : ratSq a ≤ A) (hbSq : ratSq b ≤ B) (hAB : A * B ≤ ratSq C) :
    a * b ≤ C := by
  have hprodSq : ratSq (a * b) ≤ ratSq C := by
    have h1 : ratSq (a * b) = ratSq a * ratSq b := by unfold ratSq; ac_rfl
    have hAnn : 0 ≤ A := r_tr (ratSq_nonneg a) haSq
    rw [h1]
    exact r_tr (r_mr haSq (ratSq_nonneg b)) (r_tr (r_ml hbSq hAnn) hAB)
  exact rat_le_of_sq_le (r_mn ha hb) hC hprodSq

end

/-! ## 3. Computable Outward-Rounding Error Floors & Dual-Gap Iteration Bounds (`<= std3`) -/

namespace BwenBoxRegime

variable {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)

/-- Upper bound `n * M_r²` on `‖B.res β‖₂²`. -/
@[expose] public def M_fit : Rat := (n : Rat) * ratSq R.M_r

/-- Upper bound `p * (M_lam * M_β + M_ρ * M_β²)` on the regularizer sum. -/
@[expose] public def M_reg : Rat :=
  (p : Rat) * (R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β)

/-- Upper bound `n * M_X * M_rHat` on `|X_jᵀ θ̂|` for `|θ̂_i| ≤ M_rHat`. -/
@[expose] public def M_dual_v : Rat := (n : Rat) * R.M_X * R.M_rHat

/-- Upper bound `n * (M_y * M_rHat + M_rHat²)` on `|⟨y, θ̂⟩| + ‖θ̂‖₂²`. -/
@[expose] public def M_dfit : Rat := (n : Rat) * (R.M_y * R.M_rHat + ratSq R.M_rHat)

/-- Upper bound on `∑_j |conjCoord j (X_jᵀ θ̂)|`. -/
@[expose] public def M_conj : Rat :=
  (p : Rat) * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β)

/-- Entry-bound Frobenius squared upper bound `n * p * M_X² ≥ B.frobSq`. -/
@[expose] public def F_X2 : Rat := (n : Rat) * (p : Rat) * ratSq R.M_X

/-- Residual refresh perturbation squared `n * δ_r0² ≥ ‖θ̂ - B.res β‖₂²`. -/
@[expose] public def δ_res2 : Rat := (n : Rat) * ratSq R.δ_r0

/-- Computable outward-rounding overhead of `bwen_primal_upper` (`P_hi - B.obj β ≤ E_primal_hi`). -/
@[expose] public def E_primal_hi : Rat :=
  512 * ((n : Rat) + (p : Rat) + 1) * u64 * (R.M_fit + R.M_reg) +
  512 * ((n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1) * (R.M_r + R.M_ρ + 1) * eta64

/-- Per-coordinate dual correlation enclosure half-width in `bwen_group_conj_hi`
(valid for BOTH `iv_dot_f64` AND the `iv_dot_and_norm_f64` + `iv_norm_enclose_pair` fast path!). -/
@[expose] public def δ_dual_v : Rat :=
  64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
  128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
  64 * (n : Rat) * eta64

/-- Per-coordinate conjugate rounding overhead of `bwen_coord_conj_hi_p`. -/
@[expose] public def δ_conj : Rat :=
  4 * R.M_β * R.δ_dual_v +
  128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) +
  128 * (R.M_β + R.M_ρ + 1) * eta64 + 128 * pow2Z (-870)

/-- Computable outward-rounding overhead of `bwen_dual_lower` (`B.dualObj θ̂ - D_lo ≤ E_dual_lo`).
-/
@[expose] public def E_dual_lo : Rat :=
  128 * ((n : Rat) + 1) * u64 * R.M_dfit +
  2 * (p : Rat) * R.δ_conj +
  64 * ((p : Rat) + 1) * u64 * R.M_conj +
  128 * ((n : Rat) + (p : Rat) + 1) * eta64

/-- Regime A (`ρMin > 0`) primal-to-dual amplification factor `3 + 2 F_X2 / ρMin`. -/
@[expose] public def C_dual_rho : Rat := 3 + 2 * R.F_X2 / R.ρMin

/-- Regime A (`ρMin > 0`) residual-perturbation dual-gap overhead `(1 + F_X2 / ρMin) * δ_res2`. -/
@[expose] public def E_res_rho : Rat := (1 + R.F_X2 / R.ρMin) * R.δ_res2

/-- Regime A (`ρMin > 0`) total IEEE-754 outward-rounded certificate tolerance floor. -/
@[expose] public def E_cert_rho : Rat :=
  (1 + 4 * u64) * (R.E_res_rho + R.E_primal_hi + R.E_dual_lo) + 4 * eta64

/-- Regime A (`ρMin > 0`) primal suboptimality target guaranteeing `f64_sub_hi P_hi D_lo ≤ tol`. -/
@[expose] public def primalTargetRho (tol : Rat) : Rat :=
  (tol - R.E_cert_rho) / ((1 + 4 * u64) * R.C_dual_rho)

/-- Regime B (`ρ = 0`, finite box) base outward-rounding certificate floor. -/
@[expose] public def E_cert_box_base : Rat :=
  (1 + 4 * u64) * (R.E_primal_hi + R.E_dual_lo) + 4 * eta64

/-- Regime B (`ρ = 0`, finite box) exact dual-gap margin `η = (tol - E_cert_box_base) / (1 + 4 u)`.
-/
@[expose] public def dualMarginBox (tol : Rat) : Rat :=
  (tol - R.E_cert_box_base) / (1 + 4 * u64)

/-- Regime B (`ρ = 0`, finite box) primal suboptimality target guaranteeing
`f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def primalTargetBox (tol : Rat) : Rat :=
  let η := R.dualMarginBox tol
  (η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2) /
    (3 + 2 * R.D_box2 * R.F_X2 / η)

/-- **Computable A Priori Dual-Gap Iteration Bound (Regime A, `ρMin > 0`, `<= std3`):**
Running `≥ bwenDualGapIterBoundRho R H0 tol` covering cycles guarantees BOTH primal suboptimality
`≤ primalTargetRho tol` AND outward-rounded certificate acceptance `f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def bwenDualGapIterBoundRho (H0 tol : Rat) : Nat :=
  bwenCodeIterBound p R.ρMin R.L R.E_cyc H0 (R.primalTargetRho tol)

/-- **Computable A Priori Dual-Gap Iteration Bound (Regime B, `ρ = 0` finite box, `<= std3`):**
Running `≥ bwenDualGapIterBoundBox R H0 tol` covering cycles guarantees BOTH primal suboptimality
`≤ primalTargetBox tol` AND outward-rounded certificate acceptance `f64_sub_hi P_hi D_lo ≤ tol`! -/
@[expose] public def bwenDualGapIterBoundBox (H0 tol : Rat) : Nat :=
  bwenCodeIterBoundRho0 R H0 (R.primalTargetBox tol)

/-- Positive-ridge no-underflow guard for `bwen_half_conj_hi`: every coordinate ridge is either
exact `0` or at least `2^{-200}` (automatically satisfied when `2^{-200} ≤ ρMin` or `∀ j, rho j =
0`). -/
@[expose] public def RhoWellSeparated {n p : Nat} {B : BwenProblem n p}
    (_R : BwenBoxRegime B) : Prop :=
  ∀ j : Fin p, B.rho j = 0 ∨ pow2Z (-200) ≤ B.rho j

public section

theorem M_fit_nonneg : 0 ≤ R.M_fit := r_mn r_nn (ratSq_nonneg R.M_r)

theorem M_reg_nonneg : 0 ≤ R.M_reg :=
  r_mn r_nn (r_an (r_mn R.hMlam R.hMβ) (r_mn R.hMρ (ratSq_nonneg R.M_β)))

theorem M_dual_v_nonneg : 0 ≤ R.M_dual_v := r_mn (r_mn r_nn R.hMX) R.M_rHat_nonneg

theorem M_dfit_nonneg : 0 ≤ R.M_dfit :=
  r_mn r_nn (r_an (r_mn R.hMy R.M_rHat_nonneg) (ratSq_nonneg R.M_rHat))

theorem M_conj_nonneg : 0 ≤ R.M_conj :=
  r_mn r_nn (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg R.M_β)))

theorem F_X2_nonneg : 0 ≤ R.F_X2 := r_mn (r_mn r_nn r_nn) (ratSq_nonneg R.M_X)

theorem frobSq_le_F_X2 : B.frobSq ≤ R.F_X2 := B.frobSq_le_of_entry_bound R.hX

theorem δ_res2_nonneg : 0 ≤ R.δ_res2 := r_mn r_nn (ratSq_nonneg R.δ_r0)

theorem E_primal_hi_nonneg : 0 ≤ R.E_primal_hi :=
  r_an
    (r_mn (r_mn (r_mn (by decide) (r_an (r_an r_nn r_nn) (by decide))) (Rat.le_of_lt u64_pos))
      (r_an R.M_fit_nonneg R.M_reg_nonneg))
    (r_mn (r_mn (r_mn (by decide) (r_an (r_an (r_an (r_mn r_nn r_nn) r_nn) r_nn) (by decide)))
      (r_an (r_an R.M_r_nonneg R.hMρ) (by decide))) (Rat.le_of_lt eta64_pos))

theorem δ_dual_v_nonneg : 0 ≤ R.δ_dual_v :=
  r_an
    (r_an
      (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)) R.hMX)
        R.M_rHat_nonneg)
      (r_mn (r_mn (r_mn (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos))
        (r_an (r_an R.hMX R.M_rHat_nonneg) (by decide))) (Rat.le_of_lt (pow2Z_pos (-537)))))
    (r_mn (r_mn (by decide) r_nn) (Rat.le_of_lt eta64_pos))

theorem δ_conj_nonneg : 0 ≤ R.δ_conj :=
  r_an
    (r_an
      (r_an (r_mn (r_mn (by decide) R.hMβ) R.δ_dual_v_nonneg)
        (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos))
          (r_an (r_mn R.hMβ (r_an R.M_dual_v_nonneg R.hMlam)) (r_mn R.hMρ (ratSq_nonneg R.M_β)))))
      (r_mn (r_mn (by decide) (r_an (r_an R.hMβ R.hMρ) (by decide))) (Rat.le_of_lt eta64_pos)))
    (r_mn (by decide) (Rat.le_of_lt (pow2Z_pos (-870))))

theorem E_dual_lo_nonneg : 0 ≤ R.E_dual_lo :=
  r_an
    (r_an
      (r_an
        (r_mn (r_mn (r_mn (by decide) (r_an r_nn (by decide))) (Rat.le_of_lt u64_pos))
          R.M_dfit_nonneg)
        (r_mn (r_mn (by decide) r_nn) R.δ_conj_nonneg))
      (r_mn (r_mn (r_mn (by decide) (r_an r_nn (by decide))) (Rat.le_of_lt u64_pos))
        R.M_conj_nonneg))
    (r_mn (r_mn (by decide) (r_an (r_an r_nn r_nn) (by decide))) (Rat.le_of_lt eta64_pos))

theorem C_dual_rho_pos (hρ : 0 < R.ρMin) : 0 < R.C_dual_rho :=
  r_lt_le (by decide : (0 : Rat) < 3)
    (r_le_add_r (rat_div_nonneg (r_mn (by decide) R.F_X2_nonneg) hρ))

theorem E_cert_rho_pos (hρ : 0 < R.ρMin) : 0 < R.E_cert_rho := by
  unfold E_cert_rho E_res_rho
  have h1 :=
    r_mn (r_an (by decide : (0 : Rat) ≤ 1) (rat_div_nonneg R.F_X2_nonneg hρ)) R.δ_res2_nonneg
  have h2 := r_mn (r_an (by decide : (0 : Rat) ≤ 1)
      (r_mn (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos)))
    (r_an (r_an h1 R.E_primal_hi_nonneg) R.E_dual_lo_nonneg)
  exact r_lt_le (rat_mul_pos (by decide : (0 : Rat) < 4) eta64_pos) (r_le_add_l h2)

theorem E_cert_box_base_pos : 0 < R.E_cert_box_base := by
  unfold E_cert_box_base
  have h1 := r_mn (r_an (by decide : (0 : Rat) ≤ 1)
      (r_mn (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos)))
    (r_an R.E_primal_hi_nonneg R.E_dual_lo_nonneg)
  exact r_lt_le (rat_mul_pos (by decide : (0 : Rat) < 4) eta64_pos) (r_le_add_l h1)

/-- **Pure Outward-Rounded Certificate Bridge (Regime A, `ρMin > 0`, `<= std3`):**
Once `β` is box-feasible with primal suboptimality `B.obj β - B.obj β* ≤ R.primalTargetRho tol`,
`θ̂` is within `R.δ_r0` per coordinate of `B.res β`, and `P_hi`, `D_lo`, `gap_hi` satisfy the
outward-rounding envelopes, then `gap_hi` is guaranteed nonnegative and `≤ tol`! -/
public theorem dual_gap_cert_of_primal_err_rho
    (hρ : 0 < R.ρMin) {βstar β : RVec p} {θ : RVec n} {P_hi D_lo gap_hi tol : Rat}
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ)
    (hβ : B.BoxFeas β)
    (hPrim : B.obj β - B.obj βstar ≤ R.primalTargetRho tol)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hPhiLo : B.obj β ≤ P_hi) (hPhiHi : P_hi ≤ B.obj β + R.E_primal_hi)
    (hDloHi : D_lo ≤ B.dualObj θ) (hDloLo : B.dualObj θ - R.E_dual_lo ≤ D_lo)
    (hGapLo : P_hi - D_lo ≤ gap_hi)
    (hGapHi : gap_hi ≤ (P_hi - D_lo) + 4 * u64 * (P_hi - D_lo).abs + 4 * eta64) :
    0 ≤ gap_hi ∧ gap_hi ≤ tol := by
  have hweak := B.bwen_weak_duality hβ θ
  have hdiffNN : 0 ≤ P_hi - D_lo := r_sub_nn (r_tr hDloHi (r_tr hweak hPhiLo))
  rw [rat_abs_eq (P_hi - D_lo), ite_eq_left hdiffNN] at hGapHi
  have hresSq : normSq (vecSub θ (B.res β)) ≤ R.δ_res2 := by
    unfold normSq vecSub δ_res2
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.δ_r0, ite_eq_left R.δ_r0_nonneg]; exact hθ i
  have hdg := B.dualGap_le_of_primal_err_rho hρ R.hrhoLo hstar hmin hβ θ
  have hfx := R.frobSq_le_F_X2
  have hPrimNN : 0 ≤ B.obj β - B.obj βstar := r_sub_nn (hmin β hβ)
  have hfxDiv : B.frobSq / R.ρMin ≤ R.F_X2 / R.ρMin := rat_div_le_div_of_nonneg_right hfx hρ
  have hterm1 : (3 + 2 * B.frobSq / R.ρMin) * (B.obj β - B.obj βstar) ≤
      R.C_dual_rho * (B.obj β - B.obj βstar) := by
    unfold C_dual_rho
    have h2 : 2 * B.frobSq / R.ρMin ≤ 2 * R.F_X2 / R.ρMin :=
      rat_div_le_div_of_nonneg_right (r_ml hfx (by decide : (0 : Rat) ≤ 2)) hρ
    exact r_mr (r_al h2) hPrimNN
  have hterm2 : (1 + B.frobSq / R.ρMin) * normSq (vecSub θ (B.res β)) ≤ R.E_res_rho := by
    unfold E_res_rho
    exact r_tr (r_mr (r_al hfxDiv) (normSq_nonneg _))
      (r_ml hresSq (r_an (by decide) (rat_div_nonneg R.F_X2_nonneg hρ)))
  have hdgBd : B.dualGap β θ ≤ R.C_dual_rho * R.primalTargetRho tol + R.E_res_rho := by
    have hm := r_ml hPrim (Rat.le_of_lt (R.C_dual_rho_pos hρ))
    exact r_tr hdg (r_add_le (r_tr hterm1 hm) hterm2)
  have h14u : 0 < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hdiffBd : P_hi - D_lo ≤ R.C_dual_rho * R.primalTargetRho tol + R.E_res_rho +
      R.E_primal_hi + R.E_dual_lo := by
    unfold BwenProblem.dualGap at hdgBd
    have hsub := r_sub_le hPhiHi hDloLo
    rw [show B.obj β + R.E_primal_hi - (B.dualObj θ - R.E_dual_lo) =
        (B.obj β - B.dualObj θ) + R.E_primal_hi + R.E_dual_lo by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hsub
    exact r_tr hsub (r_ar (r_ar hdgBd))
  have hmul := r_ml hdiffBd (Rat.le_of_lt h14u)
  have hcancel : (1 + 4 * u64) * (R.C_dual_rho * R.primalTargetRho tol) = tol - R.E_cert_rho := by
    unfold primalTargetRho
    rw [← Rat.mul_assoc, r_mul_div_cancel (r_ne_gt (rat_mul_pos h14u (R.C_dual_rho_pos hρ)))]
  have hgap1 : gap_hi ≤ (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64 := by
    rwa [show P_hi - D_lo + 4 * u64 * (P_hi - D_lo) + 4 * eta64 =
        (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64 by
      rw [Rat.add_mul 1, Rat.one_mul]] at hGapHi
  have hfin := r_tr hgap1 (r_ar hmul)
  rw [show (1 + 4 * u64) * (R.C_dual_rho * R.primalTargetRho tol + R.E_res_rho +
          R.E_primal_hi + R.E_dual_lo) + 4 * eta64 =
      (1 + 4 * u64) * (R.C_dual_rho * R.primalTargetRho tol) + R.E_cert_rho by
      unfold E_cert_rho
      rw [Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64),
        Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64)]; ac_rfl,
    hcancel, r_sub_add_cancel] at hfin
  exact ⟨r_tr hdiffNN hGapLo, hfin⟩

/-- **Pure Outward-Rounded Certificate Bridge (Regime B, `ρ = 0` finite box, `<= std3`):**
Once `β` is box-feasible with primal suboptimality `B.obj β - B.obj β* ≤ R.primalTargetBox tol`,
`θ̂` is within `R.δ_r0` per coordinate of `B.res β`, and `tol > R.E_cert_box_base`, then
`gap_hi` is guaranteed nonnegative and `≤ tol`! -/
public theorem dual_gap_cert_of_primal_err_box
    {βstar β : RVec p} {θ : RVec n} {P_hi D_lo gap_hi tol : Rat}
    (hTolBase : R.E_cert_box_base < tol)
    (hstar : B.BoxFeas βstar) (hmin : ∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ)
    (hβ : B.BoxFeas β)
    (hPrim : B.obj β - B.obj βstar ≤ R.primalTargetBox tol)
    (hθ : ∀ i : Fin n, (θ i - B.res β i).abs ≤ R.δ_r0)
    (hPhiLo : B.obj β ≤ P_hi) (hPhiHi : P_hi ≤ B.obj β + R.E_primal_hi)
    (hDloHi : D_lo ≤ B.dualObj θ) (hDloLo : B.dualObj θ - R.E_dual_lo ≤ D_lo)
    (hGapLo : P_hi - D_lo ≤ gap_hi)
    (hGapHi : gap_hi ≤ (P_hi - D_lo) + 4 * u64 * (P_hi - D_lo).abs + 4 * eta64) :
    0 ≤ gap_hi ∧ gap_hi ≤ tol := by
  have hweak := B.bwen_weak_duality hβ θ
  have hdiffNN : 0 ≤ P_hi - D_lo := r_sub_nn (r_tr hDloHi (r_tr hweak hPhiLo))
  rw [rat_abs_eq (P_hi - D_lo), ite_eq_left hdiffNN] at hGapHi
  have h14u : 0 < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  let η := R.dualMarginBox tol
  have hηPos : 0 < η := rat_div_pos (r_sub_pos hTolBase) h14u
  have hresSq : normSq (vecSub θ (B.res β)) ≤ R.δ_res2 := by
    unfold normSq vecSub δ_res2
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.δ_r0, ite_eq_left R.δ_r0_nonneg]; exact hθ i
  have hdg := B.dualGap_le_of_primal_err_box hstar hmin hβ θ hηPos
  have hfx := R.frobSq_le_F_X2
  have hDboxEq : B.boxDiamSq = R.D_box2 := rfl
  have hPrimNN : 0 ≤ B.obj β - B.obj βstar := r_sub_nn (hmin β hβ)
  have hdfLe : B.boxDiamSq * B.frobSq / η ≤ R.D_box2 * R.F_X2 / η := by
    rw [hDboxEq]
    exact rat_div_le_div_of_nonneg_right (r_ml hfx B.boxDiamSq_nonneg) hηPos
  have hCboxPos : 0 < 3 + 2 * R.D_box2 * R.F_X2 / η :=
    r_lt_le (by decide : (0 : Rat) < 3)
      (r_le_add_r (rat_div_nonneg
        (r_mn (r_mn (by decide) (hDboxEq ▸ B.boxDiamSq_nonneg)) R.F_X2_nonneg) hηPos))
  have hterm1 : (3 + 2 * B.boxDiamSq * B.frobSq / η) * (B.obj β - B.obj βstar) ≤
      (3 + 2 * R.D_box2 * R.F_X2 / η) * R.primalTargetBox tol := by
    have h2 : 2 * B.boxDiamSq * B.frobSq / η ≤ 2 * R.D_box2 * R.F_X2 / η := by
      have hm := r_ml hdfLe (by decide : (0 : Rat) ≤ 2)
      rwa [show 2 * (B.boxDiamSq * B.frobSq / η) = 2 * B.boxDiamSq * B.frobSq / η by
          rw [Rat.div_def, Rat.div_def]; ac_rfl,
        show 2 * (R.D_box2 * R.F_X2 / η) = 2 * R.D_box2 * R.F_X2 / η by
          rw [Rat.div_def, Rat.div_def]; ac_rfl] at hm
    exact r_tr (r_mr (r_al h2) hPrimNN) (r_ml hPrim (Rat.le_of_lt hCboxPos))
  have hterm2 : (1 + B.boxDiamSq * B.frobSq / η) * normSq (vecSub θ (B.res β)) ≤
      (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 :=
    r_tr (r_mr (r_al hdfLe) (normSq_nonneg _))
      (r_ml hresSq (r_an (by decide)
        (rat_div_nonneg (r_mn (hDboxEq ▸ B.boxDiamSq_nonneg) R.F_X2_nonneg) hηPos)))
  have hcancel : (3 + 2 * R.D_box2 * R.F_X2 / η) * R.primalTargetBox tol =
      η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 := by
    unfold primalTargetBox; exact r_mul_div_cancel (r_ne_gt hCboxPos) _
  have hdgLe : B.dualGap β θ ≤ η := by
    have h1 := r_tr hdg (r_add_le (r_ar hterm1) hterm2)
    rw [hcancel, show η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 + η / 2 +
        (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 = η by
      rw [show η / 2 - (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 + η / 2 +
            (1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 =
          ((1 + R.D_box2 * R.F_X2 / η) * R.δ_res2 + -((1 + R.D_box2 * R.F_X2 / η) * R.δ_res2)) +
          (η / 2 + η / 2) by simp only [Rat.sub_eq_add_neg]; ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add, ← r_two_mul, Rat.mul_comm, r_div_two_mul_two]] at h1
    exact h1
  have hdiffBd : P_hi - D_lo ≤ η + R.E_primal_hi + R.E_dual_lo := by
    unfold BwenProblem.dualGap at hdgLe
    have hsub := r_sub_le hPhiHi hDloLo
    rw [show B.obj β + R.E_primal_hi - (B.dualObj θ - R.E_dual_lo) =
        (B.obj β - B.dualObj θ) + R.E_primal_hi + R.E_dual_lo by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hsub
    exact r_tr hsub (r_ar (r_ar hdgLe))
  have hmul := r_ml hdiffBd (Rat.le_of_lt h14u)
  have hηCancel : (1 + 4 * u64) * η = tol - R.E_cert_box_base := by
    dsimp only [η]; unfold dualMarginBox; exact r_mul_div_cancel (r_ne_gt h14u) _
  have hgap1 : gap_hi ≤ (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64 := by
    rwa [show P_hi - D_lo + 4 * u64 * (P_hi - D_lo) + 4 * eta64 =
        (1 + 4 * u64) * (P_hi - D_lo) + 4 * eta64 by
      rw [Rat.add_mul 1, Rat.one_mul]] at hGapHi
  have hfin := r_tr hgap1 (r_ar hmul)
  rw [show (1 + 4 * u64) * (η + R.E_primal_hi + R.E_dual_lo) + 4 * eta64 =
      (1 + 4 * u64) * η + R.E_cert_box_base by
      unfold E_cert_box_base
      rw [Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64)]
      ac_rfl,
    hηCancel, r_sub_add_cancel] at hfin
  exact ⟨r_tr hdiffNN hGapLo, hfin⟩

end

end BwenBoxRegime

#assert_std3 BwenProblem.stationary_of_global_min
#assert_std3 BwenProblem.conjCoord_lipschitz
#assert_std3 BwenProblem.dualGap_le_of_primal_err_rho
#assert_std3 BwenProblem.dualGap_res_le_of_primal_err_rho
#assert_std3 BwenProblem.dualGap_le_of_primal_err_box
#assert_std3 ivNextUp_of_nearest_bound
#assert_std3 ivNextDn_of_nearest_bound
#assert_std3 ivNextUp_sqrt_bound
#assert_std3 BwenBoxRegime.dual_gap_cert_of_primal_err_rho
#assert_std3 BwenBoxRegime.dual_gap_cert_of_primal_err_box

end LeanQbe.T.Examples.NumOpt.Spec
