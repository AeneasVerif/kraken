/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
public import LeanQbe.T.Examples.Flint.Proofs.RealTransExp
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Elementary Analysis for `cAtanhHalf`, `cLog2`, `cLog`, & `cAtanh` (`Proofs/RealTransLog.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all logarithmic & inverse-hyperbolic laws:
* `rt_cAtanhHalf_ofRat_tail`: exact geometric tail bound on `[-1/2, 1/2]`
* `rt_pow_diff_quad_err`: shared quadratic power-series increment bound (reused by `cAtanHalf`)
* `rt_cExp_two_cAtanhHalf`: Euler telescoping proof of `cExp (2 * cAtanhHalf u) = (1 + u)/(1 - u)`
* `rt_cExp_cLog2`: odd/even doubling + Bernoulli proof of `cExp cLog2 = 2`
* `rt_cExp_cLog`: `0 < x → cExp (cLog x) = x`
* `rt_cLog_one`, `rt_cLog_two`, `rt_cLog_mul`, `rt_cLog_inv`, `rt_cLog_div`, `rt_cLog_cExp`,
  `rt_cLog_mono`, `rt_cLog_cSqrt`
* `rt_cAtanh_eq_half_cLog`, `rt_cAtanh_ofRat_half_eq`, `rt_cAtanh_neg`, `rt_cAtanh_lipschitz`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. `cAtanhHalf` Tail, Zero, Negation, & Shared Quadratic Power-Series Increment -/

public theorem rt_cAtanhHalf_ofRat_tail (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2)
    {k : Nat} (hk : 1 ≤ k) :
    let tail := m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (rtAtanhSum m k - tail) ≤ cAtanhHalf (CReal.ofRat m) ∧
    cAtanhHalf (CReal.ofRat m) ≤ CReal.ofRat (rtAtanhSum m k + tail) := by
  dsimp only
  have happrox := hR.cAtanhHalf_ofRat_approx hm
  apply rt_inBall_of_ratSum_tail (by decide : (0 : Rat) ≤ 2) happrox (N := k)
  intro M hMk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMk
  have hshift : ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) (k + d) -
      ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k =
      ratSum (fun i => m ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : Nat) : Rat)) d := by
    clear hMk; induction d with
    | zero => simp [ratSum]; grind
    | succ r ih => rw [Nat.add_succ, ratSum, ratSum, ← ih]; grind
  change (ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) (k + d) -
    ratSum (fun j => m ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) k).abs ≤ _
  rw [hshift]
  have hm2_nn : 0 ≤ m * m := by
    by_cases h0 : 0 ≤ m
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (show 0 ≤ -m by grind) (show 0 ≤ -m by grind); grind
  have hm2_lt1 : m * m < 1 := by
    have h2 := Rat.mul_le_mul_of_nonneg_left hm (Rat.abs_nonneg (x := m))
    have h3 := Rat.mul_le_mul_of_nonneg_right hm (show (0 : Rat) ≤ 1 / 2 by grind)
    rw [← rt_rat_abs_mul, Rat.abs_of_nonneg hm2_nn] at h2; grind
  have hpow_even : ∀ n : Nat, m.abs ^ (2 * n) = (m * m) ^ n := fun n => by
    induction n with
    | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Rat.pow_succ, Rat.pow_succ, ih,
        Rat.pow_succ, Rat.mul_assoc, ← rt_rat_abs_mul, Rat.abs_of_nonneg hm2_nn]
  have hkpos : (0 : Rat) < ((2 * k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have habs := rt_ratSum_abs_le (fun i => m ^ (2 * (k + i) + 1) / ((2 * (k + i) + 1 : Nat) : Rat))
    (fun i => (m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat)) * (m * m) ^ i) d fun i _ => by
      have hipos : (0 : Rat) < ((2 * (k + i) + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
      rw [rt_rat_abs_div_pos hipos, rt_rat_abs_pow, Rat.pow_succ, hpow_even, rt_rat_pow_add]
      have hden : ((2 * k + 1 : Nat) : Rat) ≤ ((2 * (k + i) + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have h1 := rt_rat_div_le_div_left
        (a := (m * m) ^ k * (m * m) ^ i * m.abs)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg hm2_nn) (Rat.pow_nonneg hm2_nn))
          Rat.abs_nonneg) hkpos hden
      rw [Rat.div_def, Rat.div_def] at h1 ⊢; grind
  rw [rt_ratSum_scale] at habs
  have hgeom : ratSum (fun i => (m * m) ^ i) d ≤ 1 / (1 - m * m) := by
    have hg := rt_ratSum_geom (m * m) d
    have hpos : 0 < 1 - m * m := by grind
    have hne : 1 - m * m ≠ 0 := Rat.ne_of_gt hpos
    have hnn : 0 ≤ (m * m) ^ d := Rat.pow_nonneg hm2_nn
    have h1 : ratSum (fun i => (m * m) ^ i) d = (1 - (m * m) ^ d) / (1 - m * m) := by
      have := congrArg (· * (1 - m * m)⁻¹) hg; rw [Rat.div_def]; grind
    rw [h1]; exact rt_rat_div_le_div_right (by grind) (Rat.le_of_lt hpos)
  have hbase_nn : 0 ≤ m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg (Rat.pow_nonneg hm2_nn))
      (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
  have hmul := Rat.mul_le_mul_of_nonneg_left hgeom hbase_nn
  have hfin : m.abs * (m * m) ^ k / ((2 * k + 1 : Nat) : Rat) * (1 / (1 - m * m)) =
      m.abs * ((m * m) ^ k / (1 - m * m)) / ((2 * k + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  grind

public theorem rt_cAtanhHalf_zero (hR : RealRefSpec) : cAtanhHalf 0 = 0 := by
  have ht := rt_cAtanhHalf_ofRat_tail hR (m := 0) (by rw [Rat.abs_zero]; grind)
    (k := 1) (Nat.le_refl 1)
  dsimp only at ht
  have hs : rtAtanhSum 0 1 = 0 := by
    change (0 : Rat) + (0 : Rat) ^ 1 / ((1 : Nat) : Rat) = 0
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_one, h1]; grind
  have h0 : (0 : Rat).abs = 0 := Rat.abs_zero
  rw [hs, h0] at ht
  have htail0 : (0 : Rat) * ((0 * 0) ^ 1 / (1 - 0 * 0)) / ((2 * 1 + 1 : Nat) : Rat) = 0 := by
    rw [Rat.zero_mul, Rat.div_def, Rat.zero_mul]
  rw [htail0] at ht
  have h1 : (0 : Rat) - 0 = 0 := by grind
  have h2 : (0 : Rat) + 0 = 0 := by grind
  rw [h1, h2] at ht
  exact CReal.le_antisymm ht.2 ht.1

private theorem rt_rat_pow_sub_eq_sum (a b : Rat) (n : Nat) :
    b ^ (n + 1) - a ^ (n + 1) = (b - a) * ratSum (fun j => b ^ j * a ^ (n - j)) (n + 1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Rat.pow_one, Nat.sub_zero, ratSum, Rat.pow_zero, Rat.mul_one,
      Rat.zero_add]
  | succ k ih =>
    have hsplit : b ^ (k + 2) - a ^ (k + 2) =
        a * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * b ^ (k + 1) := by
      rw [Rat.pow_succ b (k + 1), Rat.pow_succ a (k + 1)]; grind
    rw [hsplit, ih]
    have hsum : ratSum (fun j => b ^ j * a ^ (k + 1 - j)) (k + 2) =
        a * ratSum (fun j => b ^ j * a ^ (k - j)) (k + 1) + b ^ (k + 1) := by
      rw [ratSum, Nat.sub_self, Rat.pow_zero, Rat.mul_one, ← rt_ratSum_scale]
      congr 1; apply rt_ratSum_congr; intro j hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, Rat.pow_succ]; grind
    rw [hsum]; grind

private theorem rt_rat_pow_sub_abs_half {a b : Rat} (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2)
    (hab : a ≤ b) (j : Nat) :
    (b ^ j - a ^ j).abs ≤ (j : Rat) * (b - a) * twoPowInv (j - 1) := by
  cases j with
  | zero => simp [Rat.pow_zero, Rat.sub_self]
  | succ r =>
    rw [rt_rat_pow_sub_eq_sum, rt_rat_abs_mul, Rat.abs_of_nonneg (show 0 ≤ b - a by grind),
      Nat.add_sub_cancel]
    have hsum := rt_ratSum_abs_le (fun i => b ^ i * a ^ (r - i))
      (fun _ => twoPowInv r) (r + 1) fun i hi => by
        rw [rt_rat_abs_mul, rt_rat_abs_pow, rt_rat_abs_pow]
        have h1 := rt_rat_pow_le_pow Rat.abs_nonneg hb i
        have h2 := rt_rat_pow_le_pow Rat.abs_nonneg ha (r - i)
        have hm := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg Rat.abs_nonneg))
          (Rat.mul_le_mul_of_nonneg_left h2 (Rat.pow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind)))
        rw [← rt_rat_pow_add, show i + (r - i) = r by omega, rt_half_pow_eq] at hm
        exact hm
    have hconst : ∀ (c : Rat) (m : Nat), ratSum (fun _ => c) m = (m : Rat) * c := by
      intro c m; induction m with
      | zero => change (0 : Rat) = (0 : Rat) * c; grind
      | succ t ih => rw [ratSum, ih, Rat.natCast_add]; grind
    rw [hconst] at hsum
    have := Rat.mul_le_mul_of_nonneg_left hsum (show 0 ≤ b - a by grind)
    grind

/-- Shared quadratic power-series increment bound on `[-1/2, 1/2]` (used by both `cAtanhHalf`
and `cAtanHalf`). -/
public theorem rt_pow_diff_quad_err {a b : Rat} (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2)
    (hab : a ≤ b) (k : Nat) :
    ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
      (b - a) * a ^ (2 * k)).abs ≤ 2 * (b - a) * (b - a) * twoPowInv (k + 1) := by
  have hdx : 0 ≤ b - a := by grind
  cases k with
  | zero =>
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_zero, h1, Rat.mul_one]
    have hsub : (b - a) / 1 - (b - a) = 0 := by grind
    rw [hsub, Rat.abs_zero]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hdx) hdx)
      (rt_twoPowInv_nonneg 1)
  | succ r =>
    let k := r + 1
    have hpos : (0 : Rat) < ((2 * k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have hne : ((2 * k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hpos
    have hconst : ratSum (fun _ => a ^ (2 * k)) (2 * k + 1) =
        ((2 * k + 1 : Nat) : Rat) * a ^ (2 * k) := by
      have h : ∀ (c : Rat) (m : Nat), ratSum (fun _ => c) m = (m : Rat) * c := by
        intro c m; induction m with
        | zero => change (0 : Rat) = (0 : Rat) * c; grind
        | succ t ih => rw [ratSum, ih, Rat.natCast_add]; grind
      exact h _ _
    have hident : (b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
        (b - a) * a ^ (2 * k) =
        ((b - a) / ((2 * k + 1 : Nat) : Rat)) *
          ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1) := by
      rw [rt_rat_pow_sub_eq_sum]
      have hsub : ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1) =
          ratSum (fun j => b ^ j * a ^ (2 * k - j)) (2 * k + 1) -
            ratSum (fun _ => a ^ (2 * k)) (2 * k + 1) := by
        rw [← rt_ratSum_sub]
        apply rt_ratSum_congr; intro j hj
        have hpow : a ^ j * a ^ (2 * k - j) = a ^ (2 * k) := by
          rw [← rt_rat_pow_add, show j + (2 * k - j) = 2 * k by omega]
        grind
      rw [hsub, hconst, Rat.div_def, Rat.div_def]
      have hc := Rat.mul_inv_cancel ((2 * k + 1 : Nat) : Rat) hne
      grind
    rw [hident, rt_rat_abs_mul, rt_rat_abs_div_pos hpos, Rat.abs_of_nonneg hdx]
    have hsum_le : (ratSum (fun j => (b ^ j - a ^ j) * a ^ (2 * k - j)) (2 * k + 1)).abs ≤
        ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) := by
      apply rt_ratSum_abs_le; intro j hj
      cases j with
      | zero => simp [Rat.pow_zero, Rat.sub_self]
      | succ j' =>
        rw [rt_rat_abs_mul, rt_rat_abs_pow]
        have h1 := rt_rat_pow_sub_abs_half ha hb hab (j' + 1)
        have h2 : a.abs ^ (2 * k - (j' + 1)) ≤ twoPowInv (2 * k - (j' + 1)) := by
          rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow Rat.abs_nonneg ha _
        have hprod := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg Rat.abs_nonneg))
          (Rat.mul_le_mul_of_nonneg_left h2
            (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hdx) (rt_twoPowInv_nonneg _)))
        have hadd : twoPowInv (j' + 1 - 1) * twoPowInv (2 * k - (j' + 1)) =
            twoPowInv (2 * k - 1) := by
          rw [← rt_twoPowInv_add]; congr 1; omega
        rw [Rat.mul_assoc, hadd] at hprod; grind
    have hsum_j : ∀ m : Nat, ratSum (fun j => (j : Rat)) (m + 1) =
        ((m * (m + 1) : Nat) : Rat) / 2 := by
      intro m; induction m with
      | zero => change (0 : Rat) + (0 : Rat) = (0 : Rat) / 2; grind
      | succ t ih =>
        rw [ratSum, ih]
        have hcast : (((t + 1) * (t + 2) : Nat) : Rat) =
            ((t * (t + 1) : Nat) : Rat) + 2 * ((t + 1 : Nat) : Rat) := by
          have hnat : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by grind
          rw [hnat, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul]; rfl
        rw [hcast, Rat.div_def, Rat.div_def]; grind
    have hfact_sum : ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) =
        ((2 * k + 1 : Nat) : Rat) * ((k : Rat) * ((b - a) * twoPowInv (2 * k - 1))) := by
      have hsc : ratSum (fun j => (j : Rat) * ((b - a) * twoPowInv (2 * k - 1))) (2 * k + 1) =
          ((b - a) * twoPowInv (2 * k - 1)) * ratSum (fun j => (j : Rat)) (2 * k + 1) := by
        rw [← rt_ratSum_scale]; apply rt_ratSum_congr; intro j _; exact Rat.mul_comm _ _
      rw [hsc, hsum_j (2 * k)]
      have h2k : ((2 * k * (2 * k + 1) : Nat) : Rat) / 2 =
          ((2 * k + 1 : Nat) : Rat) * (k : Rat) := by
        have hnat : 2 * k * (2 * k + 1) = 2 * ((2 * k + 1) * k) := by
          rw [Nat.mul_assoc 2 k (2 * k + 1), Nat.mul_comm k (2 * k + 1)]
        rw [hnat, Rat.natCast_mul, Rat.natCast_mul, Rat.div_def]; grind
      rw [h2k]; grind
    rw [hfact_sum] at hsum_le
    have hdivnn : 0 ≤ (b - a) / ((2 * k + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hdx (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have hmul := Rat.mul_le_mul_of_nonneg_left hsum_le hdivnn
    have hcan : (b - a) / ((2 * k + 1 : Nat) : Rat) *
        (((2 * k + 1 : Nat) : Rat) * ((k : Rat) * ((b - a) * twoPowInv (2 * k - 1)))) =
        (b - a) * (b - a) * ((k : Rat) * twoPowInv (2 * k - 1)) := by
      rw [Rat.div_def]; have hc := Rat.inv_mul_cancel ((2 * k + 1 : Nat) : Rat) hne; grind
    rw [hcan] at hmul
    have hk_pow : k ≤ 2 ^ r := by
      dsimp only [k]; have := rt_nat_lt_two_pow r; omega
    have hk_le : (k : Rat) * twoPowInv (2 * k - 1) ≤ 2 * twoPowInv (k + 1) := by
      have h1 : (k : Rat) ≤ (2 : Rat) ^ r := by
        have := Rat.natCast_le_natCast.mpr hk_pow; rwa [Rat.natCast_pow] at this
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rt_twoPowInv_nonneg (2 * k - 1))
      have hidx : 2 * k - 1 = k + r := by dsimp only [k]; omega
      rw [hidx, rt_twoPowInv_mul_pow] at h2
      have h2k := rt_twoPowInv_add_self k
      grind
    have hfinal := Rat.mul_le_mul_of_nonneg_left hk_le (Rat.mul_nonneg hdx hdx)
    grind

/-! ## 2. Euler Telescoping: `cExp (2 * cAtanhHalf u) = (1 + u) / (1 - u)` on `[-1/2, 1/2]` -/

private theorem rt_cAtanhHalf_inc_quad (hR : RealRefSpec) {a b : Rat}
    (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2) (hab : a ≤ b) :
    CReal.ofRat (-(2 * (b - a) * (b - a))) ≤
      (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 - a * a)) ∧
    (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 - a * a)) ≤
      CReal.ofRat (2 * (b - a) * (b - a)) := by
  have hdx : 0 ≤ b - a := by grind
  have ha2_nn : 0 ≤ a * a := by
    by_cases h0 : 0 ≤ a
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
  have ha2_le : a * a ≤ 1 / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left ha (Rat.abs_nonneg (x := a))
    have h2 := Rat.mul_le_mul_of_nonneg_right ha (show (0 : Rat) ≤ 1 / 2 by grind)
    rw [← rt_rat_abs_mul, Rat.abs_of_nonneg ha2_nn] at h1; grind
  have ha_pow : ∀ k : Nat, a ^ (2 * k) = (a * a) ^ k := fun k => by
    induction k with
    | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Rat.pow_succ, Rat.pow_succ, ih,
        Rat.pow_succ, Rat.mul_assoc]
  have hgeom_err : ∀ N : Nat,
      ((b - a) * ratSum (fun k => a ^ (2 * k)) N - (b - a) / (1 - a * a)).abs ≤
        (4 / 3 : Rat) * (b - a) * twoPowInv N := fun N => by
    have hcongr : ratSum (fun k => a ^ (2 * k)) N = ratSum (fun k => (a * a) ^ k) N :=
      rt_ratSum_congr fun k _ => ha_pow k
    rw [hcongr]
    have hg := rt_ratSum_geom (a * a) N
    have hpos : 0 < 1 - a * a := by grind
    have hne : 1 - a * a ≠ 0 := Rat.ne_of_gt hpos
    have hsum : ratSum (fun k => (a * a) ^ k) N = (1 - (a * a) ^ N) / (1 - a * a) := by
      have := congrArg (· * (1 - a * a)⁻¹) hg; rw [Rat.div_def]; grind
    rw [hsum]
    have hsub : (b - a) * ((1 - (a * a) ^ N) / (1 - a * a)) - (b - a) / (1 - a * a) =
        -((b - a) * (a * a) ^ N / (1 - a * a)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hsub, Rat.abs_neg, rt_rat_abs_div_pos hpos, rt_rat_abs_mul,
      Rat.abs_of_nonneg hdx, Rat.abs_of_nonneg (Rat.pow_nonneg ha2_nn)]
    have h1 : (a * a) ^ N ≤ twoPowInv N := by
      rw [← rt_half_pow_eq]
      exact rt_rat_pow_le_pow ha2_nn (by grind) N
    have h2 : (b - a) * (a * a) ^ N / (1 - a * a) ≤ (b - a) * twoPowInv N / (3 / 4 : Rat) :=
      Rat.le_trans
        (rt_rat_div_le_div_right (Rat.mul_le_mul_of_nonneg_left h1 hdx) (Rat.le_of_lt hpos))
        (rt_rat_div_le_div_left (Rat.mul_nonneg hdx (rt_twoPowInv_nonneg N))
          (show (0 : Rat) < 3 / 4 by grind) (by grind))
    have h3 : (b - a) * twoPowInv N / (3 / 4 : Rat) = (4 / 3 : Rat) * (b - a) * twoPowInv N := by
      rw [Rat.div_def]; grind
    rwa [h3] at h2
  have hsum_diff : ∀ N : Nat,
      ((rtAtanhSum b N - rtAtanhSum a N) - (b - a) * ratSum (fun k => a ^ (2 * k)) N).abs ≤
        2 * (b - a) * (b - a) := fun N => by
    have hrew : (rtAtanhSum b N - rtAtanhSum a N) - (b - a) * ratSum (fun k => a ^ (2 * k)) N =
        ratSum (fun k => (b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
          (b - a) * a ^ (2 * k)) N := by
      unfold rtAtanhSum; rw [← rt_ratSum_sub, ← rt_ratSum_scale, ← rt_ratSum_sub]
      apply rt_ratSum_congr; intro k _; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hrew]
    have habs := rt_ratSum_abs_le _
      (fun k => (2 * (b - a) * (b - a)) * twoPowInv (k + 1)) N
      fun k _ => rt_pow_diff_quad_err ha hb hab k
    rw [rt_ratSum_scale, rt_ratSum_twoPowInv_succ] at habs
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hdx) hdx
    have hle1 : 1 - twoPowInv N ≤ 1 := by have := rt_twoPowInv_nonneg N; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hle1 hnn
    grind
  have happroxA := hR.cAtanhHalf_ofRat_approx ha
  have happroxB := hR.cAtanhHalf_ofRat_approx hb
  let C : Rat := 4 + (4 / 3 : Rat) * (b - a)
  have hCnn : 0 ≤ C := by dsimp only [C]; grind
  have hstepN : ∀ N : Nat,
      CReal.ofRat (-(2 * (b - a) * (b - a) + C * twoPowInv N)) ≤
        (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 - a * a)) ∧
      (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 - a * a)) ≤
        CReal.ofRat (2 * (b - a) * (b - a) + C * twoPowInv N) := fun N => by
    have hA := happroxA N; have hB := happroxB N
    dsimp only at hA hB
    have hd1 := rt_rat_abs_le_iff.mp (hsum_diff N)
    have hd2 := rt_rat_abs_le_iff.mp (hgeom_err N)
    have htot1 : -(2 * (b - a) * (b - a) + C * twoPowInv N) ≤
        ((rtAtanhSum b N - 2 * twoPowInv N) - (rtAtanhSum a N + 2 * twoPowInv N)) -
          (b - a) / (1 - a * a) := by dsimp only [C]; grind
    have htot2 : ((rtAtanhSum b N + 2 * twoPowInv N) - (rtAtanhSum a N - 2 * twoPowInv N)) -
          (b - a) / (1 - a * a) ≤
        2 * (b - a) * (b - a) + C * twoPowInv N := by dsimp only [C]; grind
    have hc1 := (CReal.ofRat_le_iff _ _).mpr htot1
    have hc2 := (CReal.ofRat_le_iff _ _).mpr htot2
    rw [CReal.ofRat_sub, CReal.ofRat_sub] at hc1 hc2
    have hba1 : CReal.ofRat (rtAtanhSum b N - 2 * twoPowInv N) -
        CReal.ofRat (rtAtanhSum a N + 2 * twoPowInv N) ≤
        cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a) := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ hB.1)
        (CReal.add_le_add_left _ (CReal.neg_le_neg hA.2))
    have hba2 : cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a) ≤
        CReal.ofRat (rtAtanhSum b N + 2 * twoPowInv N) -
        CReal.ofRat (rtAtanhSum a N - 2 * twoPowInv N) := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ hB.2)
        (CReal.add_le_add_left _ (CReal.neg_le_neg hA.1))
    constructor
    · rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc1
      exact CReal.le_trans hc1 (CReal.add_le_add_right _ hba1)
    · rw [CReal.sub_eq_add_neg]; rw [CReal.sub_eq_add_neg] at hc2
      exact CReal.le_trans (CReal.add_le_add_right _ hba2) hc2
  constructor
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N; have := (hstepN N).1; grind
  · apply CReal.le_of_forall_add_twoPowInv hCnn; intro N; have := (hstepN N).2; grind

public theorem rt_cExp_two_cAtanhHalf (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    cExp (CReal.ofRat 2 * cAtanhHalf u) = (1 + u) / (1 - u) := by
  let G : CReal → CReal := fun t => ((1 - t) / (1 + t)) * cExp (CReal.ofRat 2 * cAtanhHalf t)
  have hG0 : G 0 = 1 := by
    dsimp only [G]; rw [rt_cAtanhHalf_zero hR, CReal.mul_zero, rt_cExp_zero hR]; grind
  have hAtanhBnd : ∀ t : CReal, CReal.ofRat (-(1 / 2)) ≤ t → t ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-1) ≤ cAtanhHalf t ∧ cAtanhHalf t ≤ CReal.ofRat 1 := by
    intro t ht1 ht2
    have h := hR.cAtanhHalf_lip (x := t) (y := 0) (δ := 1 / 2) (by grind) ⟨by grind, by grind⟩
    rw [rt_cAtanhHalf_zero hR, CReal.sub_zero] at h
    exact ⟨by have := h.1; grind, by have := h.2; grind⟩
  have hExpBnd : ∀ t : CReal, CReal.ofRat (-(1 / 2)) ≤ t → t ≤ CReal.ofRat (1 / 2) →
      (0 : CReal) ≤ cExp (CReal.ofRat 2 * cAtanhHalf t) ∧
      cExp (CReal.ofRat 2 * cAtanhHalf t) ≤ CReal.ofRat 9 := by
    intro t ht1 ht2
    have ha := hAtanhBnd t ht1 ht2
    have hle2 : CReal.ofRat 2 * cAtanhHalf t ≤ CReal.ofRat ((2 : Nat) : Rat) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left ha.2 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
      rwa [CReal.ofRat_one, CReal.mul_one] at h1
    have h3 := rt_cExp_nat_le_pow3 hR 2
    have h9 : (3 : Rat) ^ 2 = 9 := by decide
    rw [h9] at h3
    exact ⟨(rt_cExp_pos hR _).1, CReal.le_trans (rt_cExp_mono hR hle2) h3⟩
  have hquad : ∀ a b : Rat, -(1 / 2 : Rat) ≤ a → a ≤ b → b ≤ 1 / 2 →
      CReal.ofRat (-(200000 * (b - a) * (b - a))) ≤ G (CReal.ofRat b) - G (CReal.ofRat a) ∧
      G (CReal.ofRat b) - G (CReal.ofRat a) ≤ CReal.ofRat (200000 * (b - a) * (b - a)) := by
    intro a b ha1 hab hb2
    have ha : a.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨ha1, by grind⟩
    have hb : b.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨by grind, hb2⟩
    let h : Rat := b - a
    have hh0 : 0 ≤ h := by dsimp only [h]; grind
    have hh1 : h ≤ 1 := by dsimp only [h]; grind
    let Δ : CReal := CReal.ofRat 2 * (cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a))
    have hΔlip : CReal.ofRat (-(4 * h)) ≤ Δ ∧ Δ ≤ CReal.ofRat (4 * h) := by
      have hl := hR.cAtanhHalf_lip (x := CReal.ofRat b) (y := CReal.ofRat a) (δ := h) hh0
        ⟨by dsimp only [h]; grind, by dsimp only [h]; grind⟩
      have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
      have h1 := CReal.mul_le_mul_of_nonneg_left hl.1 h2nn
      have h2 := CReal.mul_le_mul_of_nonneg_left hl.2 h2nn
      rw [← CReal.ofRat_mul] at h1 h2
      have he1 : 2 * -(2 * h) = -(4 * h) := by grind
      have he2 : 2 * (2 * h) = 4 * h := by grind
      rw [he1] at h1; rw [he2] at h2; exact ⟨h1, h2⟩
    have hΔ4 : CReal.ofRat (-((4 : Nat) : Rat)) ≤ Δ ∧ Δ ≤ CReal.ofRat ((4 : Nat) : Rat) := by
      have h4cast : ((4 : Nat) : Rat) = 4 := rfl
      rw [h4cast]
      have := (CReal.ofRat_le_iff (4 * h) 4).mpr (by grind)
      have := (CReal.ofRat_le_iff (-4) (-(4 * h))).mpr (by grind)
      exact ⟨CReal.le_trans this hΔlip.1, CReal.le_trans hΔlip.2 ‹_›⟩
    have hExpQ := rt_cExp_quad_err hR (B := 4) (by decide) hΔ4
    have h81 : (3 : Rat) ^ 4 = 81 := by decide
    rw [h81] at hExpQ
    have hΔsq : Δ * Δ ≤ CReal.ofRat (16 * h * h) := by
      have hm := rt_creal_mul_abs_bound (u := Δ) (v := Δ) (Bu := CReal.ofRat (4 * h))
        (Bv := CReal.ofRat (4 * h)) ⟨by rw [← CReal.ofRat_neg]; exact hΔlip.1, hΔlip.2⟩
        ⟨by rw [← CReal.ofRat_neg]; exact hΔlip.1, hΔlip.2⟩
      have heq : CReal.ofRat (4 * h) * CReal.ofRat (4 * h) = CReal.ofRat (16 * h * h) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [heq] at hm; exact hm.2
    have hExpΔ : CReal.ofRat (-(1296 * h * h)) ≤ cExp Δ - (1 + Δ) ∧
        cExp Δ - (1 + Δ) ≤ CReal.ofRat (1296 * h * h) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hΔsq (by grind : (0 : CReal) ≤ CReal.ofRat 81)
      have heq : CReal.ofRat 81 * CReal.ofRat (16 * h * h) = CReal.ofRat (1296 * h * h) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [heq] at h1; exact ⟨by grind, by grind⟩
    have hInc := rt_cAtanhHalf_inc_quad hR ha hb hab
    let d : Rat := 2 * h / (1 - a * a)
    have hΔd : CReal.ofRat (-(4 * h * h)) ≤ Δ - CReal.ofRat d ∧
        Δ - CReal.ofRat d ≤ CReal.ofRat (4 * h * h) := by
      have hd_eq : CReal.ofRat d = CReal.ofRat 2 * CReal.ofRat ((b - a) / (1 - a * a)) := by
        rw [← CReal.ofRat_mul]; congr 1; dsimp only [d, h]; rw [Rat.div_def, Rat.div_def]; grind
      have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
      have h1 := CReal.mul_le_mul_of_nonneg_left hInc.1 h2nn
      have h2 := CReal.mul_le_mul_of_nonneg_left hInc.2 h2nn
      rw [← CReal.ofRat_mul] at h1 h2
      have he1 : 2 * -(2 * (b - a) * (b - a)) = -(4 * h * h) := by dsimp only [h]; grind
      have he2 : 2 * (2 * (b - a) * (b - a)) = 4 * h * h := by dsimp only [h]; grind
      have hsub : CReal.ofRat 2 * ((cAtanhHalf (CReal.ofRat b) - cAtanhHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 - a * a))) = Δ - CReal.ofRat d := by
        dsimp only [Δ]; rw [hd_eq]; grind
      rw [he1, hsub] at h1; rw [he2, hsub] at h2; exact ⟨h1, h2⟩
    let e2 : CReal := cExp Δ - (1 + CReal.ofRat d)
    have he2 : -CReal.ofRat (1300 * h * h) ≤ e2 ∧ e2 ≤ CReal.ofRat (1300 * h * h) := by
      have hsplit : e2 = (cExp Δ - (1 + Δ)) + (Δ - CReal.ofRat d) := by dsimp only [e2]; grind
      have hsum : CReal.ofRat (1296 * h * h) + CReal.ofRat (4 * h * h) =
          CReal.ofRat (1300 * h * h) := by rw [← CReal.ofRat_add]; congr 1; grind
      have hn1 : CReal.ofRat (-(1296 * h * h)) + CReal.ofRat (-(4 * h * h)) =
          -CReal.ofRat (1300 * h * h) := by
        rw [← CReal.ofRat_add, ← CReal.ofRat_neg]; congr 1; grind
      rw [hsplit]
      exact ⟨by rw [← hn1]; exact CReal.le_trans (CReal.add_le_add_right _ hExpΔ.1)
                  (CReal.add_le_add_left _ hΔd.1),
             by rw [← hsum]; exact CReal.le_trans (CReal.add_le_add_right _ hExpΔ.2)
                  (CReal.add_le_add_left _ hΔd.2)⟩
    have h1pa : (1 / 2 : Rat) ≤ 1 + a := by grind
    have h1ma : (1 / 2 : Rat) ≤ 1 - a := by grind
    have h1pb : (1 / 2 : Rat) ≤ 1 + b := by grind
    have h1ma2 : (3 / 4 : Rat) ≤ 1 - a * a := by
      have : a * a ≤ 1 / 4 := by
        have hm := Rat.mul_le_mul_of_nonneg_left ha (Rat.abs_nonneg (x := a))
        have hm2 := Rat.mul_le_mul_of_nonneg_right ha (show (0 : Rat) ≤ 1 / 2 by grind)
        have ha2 : 0 ≤ a * a := by
          by_cases h0 : 0 ≤ a
          · exact Rat.mul_nonneg h0 h0
          · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
        rw [← rt_rat_abs_mul, Rat.abs_of_nonneg ha2] at hm; grind
      grind
    have hd_bnd : 0 ≤ d ∧ d ≤ 3 * h := by
      dsimp only [d]
      have hpos : 0 < 1 - a * a := by grind
      have hnn : 0 ≤ 2 * h / (1 - a * a) := by
        rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
      have hle : 2 * h / (1 - a * a) ≤ 2 * h / (3 / 4 : Rat) :=
        rt_rat_div_le_div_left (by grind) (show (0 : Rat) < 3 / 4 by grind) h1ma2
      have h34 : 2 * h / (3 / 4 : Rat) = (8 / 3 : Rat) * h := by rw [Rat.div_def]; grind
      rw [h34] at hle; exact ⟨hnn, by grind⟩
    let e1 : Rat := 2 * h * h / ((1 - a) * (1 + a) * (1 + b))
    have he1_bnd : 0 ≤ e1 ∧ e1 ≤ 16 * h * h := by
      dsimp only [e1]
      have hden : (1 / 8 : Rat) ≤ (1 - a) * (1 + a) * (1 + b) := by
        have h12 : (1 / 4 : Rat) ≤ (1 - a) * (1 + a) := by
          have := Rat.mul_le_mul_of_nonneg_left h1pa (show (0 : Rat) ≤ 1 / 2 by grind)
          have := Rat.mul_le_mul_of_nonneg_right h1ma (by grind : (0 : Rat) ≤ 1 + a); grind
        have := Rat.mul_le_mul_of_nonneg_left h1pb (show (0 : Rat) ≤ 1 / 4 by grind)
        have := Rat.mul_le_mul_of_nonneg_right h12 (by grind : (0 : Rat) ≤ 1 + b); grind
      have hpos : 0 < (1 - a) * (1 + a) * (1 + b) := by grind
      have hnn : 0 ≤ 2 * h * h := Rat.mul_nonneg (by grind) hh0
      have hle : 2 * h * h / ((1 - a) * (1 + a) * (1 + b)) ≤ 2 * h * h / (1 / 8 : Rat) :=
        rt_rat_div_le_div_left hnn (show (0 : Rat) < 1 / 8 by grind) hden
      have h18 : 2 * h * h / (1 / 8 : Rat) = 16 * h * h := by rw [Rat.div_def]; grind
      rw [h18] at hle
      exact ⟨(by rw [Rat.div_def]; exact Rat.mul_nonneg hnn (Rat.le_of_lt (Rat.inv_pos.mpr hpos))),
        hle⟩
    have hfrac : (1 - b) / (1 + b) = ((1 - a) / (1 + a)) * (1 - d + e1) := by
      dsimp only [d, e1, h]
      have hne1 : 1 - a ≠ 0 := by grind
      have hne2 : 1 + a ≠ 0 := by grind
      have hne3 : 1 + b ≠ 0 := by grind
      have hne4 : 1 - a * a ≠ 0 := by grind
      have hfac : (1 - a) * (1 + a) = 1 - a * a := by grind
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      have hc1 := Rat.mul_inv_cancel (1 - a) hne1
      have hc2 := Rat.mul_inv_cancel (1 + a) hne2
      have hc3 := Rat.mul_inv_cancel (1 + b) hne3
      have hc4 := Rat.mul_inv_cancel (1 - a * a) hne4
      have hinv : ((1 - a) * (1 + a) * (1 + b))⁻¹ = (1 - a * a)⁻¹ * (1 + b)⁻¹ := by
        rw [hfac, Rat.inv_mul_rev]; grind
      rw [hinv]; grind
    have hGdiff : G (CReal.ofRat b) - G (CReal.ofRat a) =
        CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) *
          ((CReal.ofRat (1 - d + e1)) * cExp Δ - 1) := by
      dsimp only [G]
      have hexp_eq : cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat b)) =
          cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) * cExp Δ := by
        rw [← rt_cExp_add hR]; congr 1; dsimp only [Δ]; grind
      rw [hexp_eq]
      have hfb : (1 - CReal.ofRat b) / (1 + CReal.ofRat b) = CReal.ofRat ((1 - b) / (1 + b)) := by
        rw [CReal.ofRat_div]; grind
      have hfa : (1 - CReal.ofRat a) / (1 + CReal.ofRat a) = CReal.ofRat ((1 - a) / (1 + a)) := by
        rw [CReal.ofRat_div]; grind
      rw [hfb, hfa, hfrac, CReal.ofRat_mul]; grind
    rw [hGdiff]
    have hcore_eq : CReal.ofRat (1 - d + e1) * cExp Δ - 1 =
        CReal.ofRat (-(d * d)) + CReal.ofRat e1 * cExp Δ + CReal.ofRat (1 - d) * e2 := by
      have hce : cExp Δ = 1 + CReal.ofRat d + e2 := by dsimp only [e2]; grind
      rw [CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_one, CReal.ofRat_neg, CReal.ofRat_mul]
      conv => lhs; rw [hce]
      grind
    have hcExpΔ_bnd : -CReal.ofRat 81 ≤ cExp Δ ∧ cExp Δ ≤ CReal.ofRat 81 := by
      have hpos := (rt_cExp_pos hR Δ).1
      have hle := CReal.le_trans (rt_cExp_mono hR hΔ4.2) (rt_cExp_nat_le_pow3 hR 4)
      rw [h81] at hle; exact ⟨by grind, hle⟩
    have hm1 := rt_creal_mul_abs_bound (u := CReal.ofRat e1) (v := cExp Δ)
      (Bu := CReal.ofRat (16 * h * h)) (Bv := CReal.ofRat 81)
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (by grind),
       (CReal.ofRat_le_iff _ _).mpr he1_bnd.2⟩ hcExpΔ_bnd
    have hm2 := rt_creal_mul_abs_bound (u := CReal.ofRat (1 - d)) (v := e2)
      (Bu := CReal.ofRat 4) (Bv := CReal.ofRat (1300 * h * h))
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (by grind),
       (CReal.ofRat_le_iff _ _).mpr (by grind)⟩ he2
    have hdsq : 0 ≤ d * d ∧ d * d ≤ 9 * h * h := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hd_bnd.1
      have h2 := Rat.mul_le_mul_of_nonneg_right hd_bnd.2 (by grind : 0 ≤ 3 * h)
      exact ⟨Rat.mul_nonneg hd_bnd.1 hd_bnd.1, by grind⟩
    have hcore : -CReal.ofRat (7000 * h * h) ≤ CReal.ofRat (1 - d + e1) * cExp Δ - 1 ∧
        CReal.ofRat (1 - d + e1) * cExp Δ - 1 ≤ CReal.ofRat (7000 * h * h) := by
      rw [hcore_eq]
      have hdd : -CReal.ofRat (9 * h * h) ≤ CReal.ofRat (-(d * d)) ∧
          CReal.ofRat (-(d * d)) ≤ CReal.ofRat (9 * h * h) :=
        ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (by grind),
         (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
      have hnn := Rat.mul_nonneg hh0 hh0
      have hsum_le : CReal.ofRat (9 * h * h) + CReal.ofRat (16 * h * h) * CReal.ofRat 81 +
          CReal.ofRat 4 * CReal.ofRat (1300 * h * h) ≤ CReal.ofRat (7000 * h * h) := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
        exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact ⟨by grind, by grind⟩
    have hfac_bnd : (0 : CReal) ≤ CReal.ofRat ((1 - a) / (1 + a)) *
        cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ∧
        CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ≤
          CReal.ofRat 27 := by
      have hq : 0 ≤ (1 - a) / (1 + a) ∧ (1 - a) / (1 + a) ≤ 3 := by
        have hpos : 0 < 1 + a := by grind
        have hle := Rat.le_trans
          (rt_rat_div_le_div_right (show 1 - a ≤ 3 / 2 by grind) (Rat.le_of_lt hpos))
          (rt_rat_div_le_div_left (show (0 : Rat) ≤ 3 / 2 by grind)
            (show (0 : Rat) < 1 / 2 by grind) h1pa)
        have h3 : (3 / 2 : Rat) / (1 / 2 : Rat) = 3 := by rw [Rat.div_def]; grind
        rw [h3] at hle
        have hq_nn : 0 ≤ (1 - a) / (1 + a) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        exact ⟨hq_nn, hle⟩
      have hexp := hExpBnd (CReal.ofRat a) ((CReal.ofRat_le_iff _ _).mpr ha1)
        ((CReal.ofRat_le_iff _ _).mpr (by grind))
      have hq0 : (0 : CReal) ≤ CReal.ofRat ((1 - a) / (1 + a)) := (CReal.ofRat_le_iff 0 _).mpr hq.1
      have hq3 : CReal.ofRat ((1 - a) / (1 + a)) ≤ CReal.ofRat 3 :=
        (CReal.ofRat_le_iff _ _).mpr hq.2
      have hle27 : CReal.ofRat ((1 - a) / (1 + a)) *
          cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)) ≤ CReal.ofRat 3 * CReal.ofRat 9 :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hexp.2 hq0)
          (CReal.mul_le_mul_of_nonneg_right hq3 (by grind))
      rw [← CReal.ofRat_mul] at hle27
      have h27 : (3 : Rat) * 9 = 27 := by grind
      rw [h27] at hle27
      exact ⟨CReal.mul_nonneg hq0 hexp.1, hle27⟩
    have hfinal := rt_creal_mul_abs_bound
      (u := CReal.ofRat ((1 - a) / (1 + a)) * cExp (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat a)))
      (v := CReal.ofRat (1 - d + e1) * cExp Δ - 1)
      (Bu := CReal.ofRat 27) (Bv := CReal.ofRat (7000 * h * h))
      ⟨by grind, hfac_bnd.2⟩ hcore
    have hle200 : CReal.ofRat 27 * CReal.ofRat (7000 * h * h) ≤
        CReal.ofRat (200000 * h * h) := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr (by
        have := Rat.mul_nonneg hh0 hh0; grind)
    exact ⟨by grind, by grind⟩
  have hGrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 → G (CReal.ofRat q) = 1 := by
    intro q hq1 hq2
    have hq := rt_const_of_quad_inc (F := G) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200000)
      (by decide) hquad hq1 hq2
    have h0 := rt_const_of_quad_inc (F := G) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200000)
      (by decide) hquad (x := 0) (by grind) (by grind)
    rw [hq, ← h0]; exact hG0
  obtain ⟨M2, hM2def⟩ : ∃ M : Rat, M = ((4 * (2 * 2) ^ (2 * 2) : Nat) : Rat) := ⟨_, rfl⟩
  have hM2nn : 0 ≤ M2 := by rw [hM2def]; exact Rat.natCast_nonneg
  have hGlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(1 / 2)) ≤ a → a ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-(1 / 2)) ≤ b → b ≤ CReal.ofRat (1 / 2) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-((3 * (4 * M2) + 9 * 8) * δ)) ≤ G a - G b ∧
      G a - G b ≤ CReal.ofRat ((3 * (4 * M2) + 9 * 8) * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
      (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
    have h1pa_ge : CReal.ofRat (1 / 2) ≤ 1 + a := by
      have h1 : (1 : CReal) + CReal.ofRat (-(1 / 2)) = CReal.ofRat (1 / 2) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      have h2 := CReal.add_le_add_left (1 : CReal) ha1; rwa [h1] at h2
    have h1pb_ge : CReal.ofRat (1 / 2) ≤ 1 + b := by
      have h1 : (1 : CReal) + CReal.ofRat (-(1 / 2)) = CReal.ofRat (1 / 2) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      have h2 := CReal.add_le_add_left (1 : CReal) hb1; rwa [h1] at h2
    have h1ma_ge : CReal.ofRat (1 / 2) ≤ 1 - a := by
      have h1 : (1 : CReal) - CReal.ofRat (1 / 2) = CReal.ofRat (1 / 2) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_sub]; congr 1; grind
      have h2 := CReal.add_le_add_left (1 : CReal) (CReal.neg_le_neg ha2)
      rw [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg, h1] at h2; exact h2
    have h1ma_le : 1 - a ≤ CReal.ofRat (3 / 2) := by
      have h1 : (1 : CReal) - CReal.ofRat (-(1 / 2)) = CReal.ofRat (3 / 2) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_sub]; congr 1; grind
      have h2 := CReal.add_le_add_left (1 : CReal) (CReal.neg_le_neg ha1)
      rw [← CReal.sub_eq_add_neg, ← CReal.sub_eq_add_neg, h1] at h2; exact h2
    have hpa : (0 : CReal) < 1 + a :=
      ⟨CReal.le_trans hhalf_pos.1 h1pa_ge,
       fun h0 => hhalf_pos.2 (CReal.le_antisymm hhalf_pos.1 (h0 ▸ h1pa_ge))⟩
    have hpb : (0 : CReal) < 1 + b :=
      ⟨CReal.le_trans hhalf_pos.1 h1pb_ge,
       fun h0 => hhalf_pos.2 (CReal.le_antisymm hhalf_pos.1 (h0 ▸ h1pb_ge))⟩
    have hfa_bnd : -CReal.ofRat 3 ≤ (1 - a) / (1 + a) ∧ (1 - a) / (1 + a) ≤ CReal.ofRat 3 := by
      have hinv := rt_creal_inv_pos hpa
      have hlo : (0 : CReal) ≤ (1 - a) / (1 + a) := by
        rw [CReal.div_eq_mul_inv]
        exact CReal.mul_nonneg (CReal.le_trans hhalf_pos.1 h1ma_ge) hinv.1
      have hhi : (1 - a) / (1 + a) ≤ CReal.ofRat 3 := by
        have h32 : CReal.ofRat (3 / 2) ≤ CReal.ofRat 3 * (1 + a) := by
          have h := CReal.mul_le_mul_of_nonneg_left h1pa_ge
            ((CReal.ofRat_le_iff 0 3).mpr (by decide))
          rw [← CReal.ofRat_mul] at h
          have heq : (3 : Rat) * (1 / 2) = 3 / 2 := by grind
          rwa [heq] at h
        have h2 := CReal.mul_le_mul_of_nonneg_right (CReal.le_trans h1ma_le h32) hinv.1
        rw [CReal.mul_assoc, CReal.mul_inv_cancel hpa.2.symm, CReal.mul_one,
          ← CReal.div_eq_mul_inv] at h2
        exact h2
      have h3nn : (0 : CReal) ≤ CReal.ofRat 3 := (CReal.ofRat_le_iff 0 3).mpr (by decide)
      exact ⟨by grind, hhi⟩
    have hfb_diff : -CReal.ofRat (8 * δ) ≤ (1 - a) / (1 + a) - (1 - b) / (1 + b) ∧
        (1 - a) / (1 + a) - (1 - b) / (1 + b) ≤ CReal.ofRat (8 * δ) := by
      have hpa_ne : 1 + a ≠ 0 := hpa.2.symm
      have hpb_ne : 1 + b ≠ 0 := hpb.2.symm
      have hden_ge : CReal.ofRat (1 / 4) ≤ (1 + a) * (1 + b) := by
        have h1 := CReal.mul_le_mul_of_nonneg_left h1pb_ge hhalf_pos.1
        have h2 := CReal.mul_le_mul_of_nonneg_right h1pa_ge hpb.1
        have h14 : CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) = CReal.ofRat (1 / 4) := by
          rw [← CReal.ofRat_mul]; congr 1; grind
        rw [h14] at h1; exact CReal.le_trans h1 h2
      have hden_pos : (0 : CReal) < (1 + a) * (1 + b) := by
        have := CReal.mul_lt_mul_of_pos_left hpb hpa; rwa [CReal.mul_zero] at this
      have hinv := rt_creal_inv_pos hden_pos
      have hinv_le : ((1 + a) * (1 + b))⁻¹ ≤ CReal.ofRat 4 := by
        have h1 := CReal.mul_le_mul_of_nonneg_right hden_ge hinv.1
        rw [CReal.mul_inv_cancel hden_pos.2.symm] at h1
        have h2 := CReal.mul_le_mul_of_nonneg_left h1 ((CReal.ofRat_le_iff 0 4).mpr (by decide))
        have h41 : CReal.ofRat 4 * CReal.ofRat (1 / 4) = 1 := by
          rw [← CReal.ofRat_mul]; congr 1; grind
        rw [← CReal.mul_assoc, h41, CReal.one_mul, CReal.mul_one] at h2; exact h2
      have hident : (1 - a) / (1 + a) - (1 - b) / (1 + b) =
          -(CReal.ofRat 2 * (a - b)) * ((1 + a) * (1 + b))⁻¹ := by
        have hmul : ((1 - a) / (1 + a) - (1 - b) / (1 + b)) * ((1 + a) * (1 + b)) =
            -(CReal.ofRat 2 * (a - b)) := by
          rw [CReal.sub_mul, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
          have h1 : (1 - a) * (1 + a)⁻¹ * ((1 + a) * (1 + b)) = (1 - a) * (1 + b) := by
            rw [← CReal.mul_assoc, CReal.mul_assoc (1 - a),
              CReal.inv_mul_cancel hpa_ne, CReal.mul_one]
          have h2 : (1 - b) * (1 + b)⁻¹ * ((1 + a) * (1 + b)) = (1 - b) * (1 + a) := by
            rw [CReal.mul_comm (1 + a), ← CReal.mul_assoc, CReal.mul_assoc (1 - b),
              CReal.inv_mul_cancel hpb_ne, CReal.mul_one]
          rw [h1, h2]; grind
        have h1 := congrArg (· * ((1 + a) * (1 + b))⁻¹) hmul
        rw [CReal.mul_assoc, CReal.mul_inv_cancel hden_pos.2.symm, CReal.mul_one] at h1
        exact h1
      rw [hident]
      have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
      have h2ab1 : -CReal.ofRat (2 * δ) ≤ -(CReal.ofRat 2 * (a - b)) := by
        have h := CReal.mul_le_mul_of_nonneg_left hxy.2 h2nn
        rw [← CReal.ofRat_mul] at h; exact CReal.neg_le_neg h
      have h2ab2 : -(CReal.ofRat 2 * (a - b)) ≤ CReal.ofRat (2 * δ) := by
        have h := CReal.mul_le_mul_of_nonneg_left hxy.1 h2nn
        rw [← CReal.ofRat_mul, show (2 : Rat) * -δ = -(2 * δ) by grind, CReal.ofRat_neg] at h
        have := CReal.neg_le_neg h; rwa [CReal.neg_neg] at this
      have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
      have hm := rt_creal_mul_abs_bound (u := -(CReal.ofRat 2 * (a - b)))
        (v := ((1 + a) * (1 + b))⁻¹) (Bu := CReal.ofRat (2 * δ)) (Bv := CReal.ofRat 4)
        ⟨h2ab1, h2ab2⟩
        ⟨CReal.le_trans (by have := CReal.neg_le_neg h4nn; rwa [CReal.neg_zero] at this)
          hinv.1, hinv_le⟩
      have heq : CReal.ofRat (2 * δ) * CReal.ofRat 4 = CReal.ofRat (8 * δ) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [heq] at hm; exact hm
    have hexp_diff : -CReal.ofRat (4 * M2 * δ) ≤
        cExp (CReal.ofRat 2 * cAtanhHalf a) - cExp (CReal.ofRat 2 * cAtanhHalf b) ∧
        cExp (CReal.ofRat 2 * cAtanhHalf a) - cExp (CReal.ofRat 2 * cAtanhHalf b) ≤
          CReal.ofRat (4 * M2 * δ) := by
      have haB := hAtanhBnd a ha1 ha2; have hbB := hAtanhBnd b hb1 hb2
      have hl1 := hR.cAtanhHalf_lip hδ hxy
      have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
      have h2cast : ((2 : Nat) : Rat) = 2 := rfl
      have h2a1 : CReal.ofRat (-((2 : Nat) : Rat)) ≤ CReal.ofRat 2 * cAtanhHalf a := by
        have h := CReal.mul_le_mul_of_nonneg_left haB.1 h2nn
        rw [← CReal.ofRat_mul] at h; rw [h2cast]; simpa [show (2 : Rat) * -1 = -2 by grind] using h
      have h2a2 : CReal.ofRat 2 * cAtanhHalf a ≤ CReal.ofRat ((2 : Nat) : Rat) := by
        have h := CReal.mul_le_mul_of_nonneg_left haB.2 h2nn
        rwa [CReal.ofRat_one, CReal.mul_one] at h
      have h2b1 : CReal.ofRat (-((2 : Nat) : Rat)) ≤ CReal.ofRat 2 * cAtanhHalf b := by
        have h := CReal.mul_le_mul_of_nonneg_left hbB.1 h2nn
        rw [← CReal.ofRat_mul] at h; rw [h2cast]; simpa [show (2 : Rat) * -1 = -2 by grind] using h
      have h2b2 : CReal.ofRat 2 * cAtanhHalf b ≤ CReal.ofRat ((2 : Nat) : Rat) := by
        have h := CReal.mul_le_mul_of_nonneg_left hbB.2 h2nn
        rwa [CReal.ofRat_one, CReal.mul_one] at h
      have h2d1 : CReal.ofRat (-(4 * δ)) ≤
          CReal.ofRat 2 * cAtanhHalf a - CReal.ofRat 2 * cAtanhHalf b := by
        have h := CReal.mul_le_mul_of_nonneg_left hl1.1 h2nn
        rw [← CReal.ofRat_mul, show (2 : Rat) * -(2 * δ) = -(4 * δ) by grind, CReal.mul_sub] at h
        exact h
      have h2d2 : CReal.ofRat 2 * cAtanhHalf a - CReal.ofRat 2 * cAtanhHalf b ≤
          CReal.ofRat (4 * δ) := by
        have h := CReal.mul_le_mul_of_nonneg_left hl1.2 h2nn
        rw [← CReal.ofRat_mul, show (2 : Rat) * (2 * δ) = 4 * δ by grind, CReal.mul_sub] at h
        exact h
      have hlip := hR.cExp_lip 2 (by decide) (δ := 4 * δ) (by grind)
        ⟨h2a1, h2a2⟩ ⟨h2b1, h2b2⟩ ⟨h2d1, h2d2⟩
      dsimp only at hlip; rw [← hM2def] at hlip
      have heq : M2 * (4 * δ) = 4 * M2 * δ := by grind
      rw [heq] at hlip
      exact ⟨by rw [← CReal.ofRat_neg]; exact hlip.1, hlip.2⟩
    have hexpB := hExpBnd b hb1 hb2
    have hmul := rt_creal_mul_sub_lip hfa_bnd ⟨by grind, hexpB.2⟩ hfb_diff hexp_diff
    have heq : CReal.ofRat 3 * CReal.ofRat (4 * M2 * δ) + CReal.ofRat 9 * CReal.ofRat (8 * δ) =
        CReal.ofRat ((3 * (4 * M2) + 9 * 8) * δ) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
    dsimp only [G]; rw [heq] at hmul
    exact ⟨by rw [CReal.ofRat_neg]; exact hmul.1, hmul.2⟩
  have hGu : G u = 1 :=
    rt_creal_eq_of_rat_eq_box (f := G) (g := fun _ => 1) (lo := -(1 / 2)) (hi := 1 / 2)
      (Lf := 3 * (4 * M2) + 9 * 8) (Lg := 0) (by grind) Rat.le_refl hGlip
      (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
      hGrat h1 h2
  dsimp only [G] at hGu
  have hne1 : 1 - u ≠ 0 := by grind
  have hne2 : 1 + u ≠ 0 := by grind
  grind

/-! ## 3. Odd/Even Doubling Proof of `cExp cLog2 = 2` -/

private def rtLog1mSeq (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : RegSeq where
  approx n := ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n
  regular m n := by
    have hterm : ∀ k : Nat, (r ^ (k + 1) / ((k + 1 : Nat) : Rat)).abs ≤ twoPowInv (k + 1) := by
      intro k
      have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos k)
      rw [rt_rat_abs_div_pos hkpos, rt_rat_abs_pow, Rat.abs_of_nonneg hr0]
      have h1 : r ^ (k + 1) / ((k + 1 : Nat) : Rat) ≤ r ^ (k + 1) / 1 :=
        rt_rat_div_le_div_left (Rat.pow_nonneg hr0) (by decide)
          (Rat.natCast_le_natCast.mpr (Nat.succ_pos k))
      have h2 : r ^ (k + 1) ≤ twoPowInv (k + 1) := by
        rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow hr0 hr (k + 1)
      grind
    by_cases hmn : m ≤ n
    · rw [Rat.abs_sub_comm]
      have h1 := rt_ratSum_sub_abs_le _ (fun k => twoPowInv (k + 1)) hterm hmn
      have h2 := rt_ratSum_twoPowInv_tail hmn
      have := rt_twoPowInv_nonneg n; grind
    · have h1 := rt_ratSum_sub_abs_le _ (fun k => twoPowInv (k + 1)) hterm (show n ≤ m by omega)
      have h2 := rt_ratSum_twoPowInv_tail (show n ≤ m by omega)
      have := rt_twoPowInv_nonneg m; grind

private def rtLog1m (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) : CReal :=
  Quotient.mk RegSeq.setoid (rtLog1mSeq r hr0 hr)

private theorem rtLog1m_approx (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : Nat) :
    CReal.ofRat (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n - twoPowInv n) ≤
      rtLog1m r hr0 hr ∧
    rtLog1m r hr0 hr ≤
      CReal.ofRat (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) n + twoPowInv n) := by
  have hb : CReal.inBall (rtLog1m r hr0 hr)
      ⟨(rtLog1mSeq r hr0 hr).approx n, twoPowInv n, rt_twoPowInv_nonneg n⟩ := by
    unfold rtLog1m
    apply CReal.inBall_of_approx
    intro m; rw [Rat.add_comm]; exact (rtLog1mSeq r hr0 hr).regular m n
  exact hb

private theorem rtLog1m_half_eq_cLog2 (hR : RealRefSpec) :
    rtLog1m (1 / 2) (by grind) Rat.le_refl = cLog2 := by
  have hterm : ∀ k : Nat, (1 / 2 : Rat) ^ (k + 1) / ((k + 1 : Nat) : Rat) =
      (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1)) := fun k => by
    rw [rt_half_pow_eq]; unfold twoPowInv
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have hdiff : ∀ n : Nat,
      CReal.ofRat (-(2 * twoPowInv n)) ≤ rtLog1m (1 / 2) (by grind) Rat.le_refl - cLog2 ∧
      rtLog1m (1 / 2) (by grind) Rat.le_refl - cLog2 ≤ CReal.ofRat (2 * twoPowInv n) := fun n => by
    have h1 := rtLog1m_approx (1 / 2) (by grind) Rat.le_refl n
    have h2 := hR.cLog2_approx n
    have hsum : ratSum (fun k => (1 / 2 : Rat) ^ (k + 1) / ((k + 1 : Nat) : Rat)) n =
        ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n :=
      rt_ratSum_congr fun k _ => hterm k
    rw [hsum] at h1
    have hlo : CReal.ofRat (-(2 * twoPowInv n)) ≤
        CReal.ofRat (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n -
          twoPowInv n) -
        CReal.ofRat (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n +
          twoPowInv n) := by rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hhi : CReal.ofRat
          (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n +
          twoPowInv n) -
        CReal.ofRat (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n -
          twoPowInv n) ≤ CReal.ofRat (2 * twoPowInv n) := by
      rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
    constructor
    · apply CReal.le_trans hlo
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ h1.1)
        (CReal.add_le_add_left _ (CReal.neg_le_neg h2.2))
    · apply CReal.le_trans _ hhi
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ h1.2)
        (CReal.add_le_add_left _ (CReal.neg_le_neg h2.1))
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := 2) (by decide) fun n => by have := (hdiff n).2; grind)
    (CReal.le_of_forall_add_twoPowInv (C := 2) (by decide) fun n => by have := (hdiff n).1; grind)

private theorem rtLog1m_double (hR : RealRefSpec) {r : Rat} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    have hr2_0 : 0 ≤ r * r := Rat.mul_nonneg hr0 hr0
    have hr2_le : r * r ≤ 1 / 2 := by
      have := Rat.mul_le_mul_of_nonneg_left hr hr0
      have := Rat.mul_le_mul_of_nonneg_right hr (show (0 : Rat) ≤ 1 / 2 by grind); grind
    CReal.ofRat 2 * rtLog1m r hr0 hr =
      CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le := by
  have hr2_0 : 0 ≤ r * r := Rat.mul_nonneg hr0 hr0
  have hr2_le : r * r ≤ 1 / 2 := by
    have := Rat.mul_le_mul_of_nonneg_left hr hr0
    have := Rat.mul_le_mul_of_nonneg_right hr (show (0 : Rat) ≤ 1 / 2 by grind); grind
  have hsum_eq : ∀ N : Nat,
      2 * ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) (2 * N) =
      2 * ratSum (fun j => r ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) N +
      ratSum (fun j => (r * r) ^ (j + 1) / ((j + 1 : Nat) : Rat)) N := by
    intro N; induction N with
    | zero => simp [ratSum]; grind
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ratSum, ratSum, ratSum, ratSum]
      have hpow : (r * r) ^ (k + 1) = r ^ (2 * k + 1 + 1) := by
        clear ih; induction k with
        | zero => rw [Rat.pow_one, Rat.pow_succ, Rat.pow_one]
        | succ j ihj =>
          rw [Rat.pow_succ (r * r), ihj,
            show 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 2 by omega,
            rt_rat_pow_add r (2 * j + 1 + 1) 2]
          congr 1; rw [Rat.pow_succ r 1, Rat.pow_one]
      have hden : ((2 * k + 1 + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
        have hnat : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [hnat, Rat.natCast_mul]; rfl
      have hterm2 : 2 * (r ^ (2 * k + 1 + 1) / ((2 * k + 1 + 1 : Nat) : Rat)) =
          (r * r) ^ (k + 1) / ((k + 1 : Nat) : Rat) := by
        rw [hpow, hden, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
      grind
  have hdiffN : ∀ N : Nat,
      CReal.ofRat (-(7 * twoPowInv N)) ≤
        CReal.ofRat 2 * rtLog1m r hr0 hr -
          (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le) ∧
      CReal.ofRat 2 * rtLog1m r hr0 hr -
          (CReal.ofRat 2 * cAtanhHalf (CReal.ofRat r) + rtLog1m (r * r) hr2_0 hr2_le) ≤
        CReal.ofRat (7 * twoPowInv N) := fun N => by
    have h1 := rtLog1m_approx r hr0 hr (2 * N)
    have h2 := hR.cAtanhHalf_ofRat_approx (q := r) (by rwa [Rat.abs_of_nonneg hr0]) N
    dsimp only at h2
    have h3 := rtLog1m_approx (r * r) hr2_0 hr2_le N
    have hanti := rt_twoPowInv_anti (show N ≤ 2 * N by omega)
    have hs := hsum_eq N
    have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
    have h1L := CReal.mul_le_mul_of_nonneg_left h1.1 h2nn
    have h1R := CReal.mul_le_mul_of_nonneg_left h1.2 h2nn
    have h2L := CReal.mul_le_mul_of_nonneg_left h2.1 h2nn
    have h2R := CReal.mul_le_mul_of_nonneg_left h2.2 h2nn
    rw [← CReal.ofRat_mul] at h1L h1R h2L h2R
    have hsumL := CReal.le_trans (CReal.add_le_add_right _ h2L) (CReal.add_le_add_left _ h3.1)
    have hsumR := CReal.le_trans (CReal.add_le_add_right _ h2R) (CReal.add_le_add_left _ h3.2)
    rw [← CReal.ofRat_add] at hsumL hsumR
    have hlo : CReal.ofRat (-(7 * twoPowInv N)) ≤
        CReal.ofRat (2 * (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) (2 * N) -
          twoPowInv (2 * N))) -
        CReal.ofRat (2 * (ratSum (fun j => r ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) N +
          2 * twoPowInv N) +
          (ratSum (fun j => (r * r) ^ (j + 1) / ((j + 1 : Nat) : Rat)) N + twoPowInv N)) := by
      rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hhi : CReal.ofRat (2 * (ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) (2 * N) +
          twoPowInv (2 * N))) -
        CReal.ofRat (2 * (ratSum (fun j => r ^ (2 * j + 1) / ((2 * j + 1 : Nat) : Rat)) N -
          2 * twoPowInv N) +
          (ratSum (fun j => (r * r) ^ (j + 1) / ((j + 1 : Nat) : Rat)) N - twoPowInv N)) ≤
        CReal.ofRat (7 * twoPowInv N) := by
      rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
    constructor
    · apply CReal.le_trans hlo
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ h1L)
        (CReal.add_le_add_left _ (CReal.neg_le_neg hsumR))
    · apply CReal.le_trans _ hhi
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ h1R)
        (CReal.add_le_add_left _ (CReal.neg_le_neg hsumL))
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv (C := 7) (by decide) fun N => by have := (hdiffN N).2; grind)
    (CReal.le_of_forall_add_twoPowInv (C := 7) (by decide) fun N => by have := (hdiffN N).1; grind)

private theorem rtLog1m_bounds (r : Rat) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    (0 : CReal) ≤ rtLog1m r hr0 hr ∧ rtLog1m r hr0 hr ≤ 1 := by
  have happrox := rtLog1m_approx r hr0 hr
  constructor
  · have h := rt_ge_of_ratSum_ge (C := 1) (by decide)
      (fun M => by simpa [Rat.one_mul] using happrox M) (N := 0) (L := 0) fun M _ =>
        rt_ratSum_nonneg fun k _ => by
          rw [Rat.div_def]
          have hkpos : (0 : Rat) < (k : Rat) + 1 := by
            have : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg; grind
          exact Rat.mul_nonneg (Rat.pow_nonneg hr0) (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
    exact h
  · have h := rt_le_of_ratSum_le (C := 1) (by decide)
      (fun M => by simpa [Rat.one_mul] using happrox M) (N := 0) (U := 1) fun M _ => by
        have h1 : ratSum (fun k => r ^ (k + 1) / ((k + 1 : Nat) : Rat)) M ≤
            ratSum (fun k => twoPowInv (k + 1)) M := by
          apply rt_ratSum_le_ratSum; intro k _
          have h1' : r ^ (k + 1) / ((k + 1 : Nat) : Rat) ≤ r ^ (k + 1) / 1 :=
            rt_rat_div_le_div_left (Rat.pow_nonneg hr0) (by decide)
              (Rat.natCast_le_natCast.mpr (Nat.succ_pos k))
          have h2' : r ^ (k + 1) ≤ twoPowInv (k + 1) := by
            rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow hr0 hr (k + 1)
          grind
        rw [rt_ratSum_twoPowInv_succ] at h1
        have := rt_twoPowInv_nonneg M; grind
    exact h

private def rtSeqX : Nat → Rat
  | 0 => 1 / 2
  | m + 1 => rtSeqX m * rtSeqX m

public theorem rt_cExp_cLog2 (hR : RealRefSpec) : cExp cLog2 = CReal.ofRat 2 := by
  let seqX : Nat → Rat := rtSeqX
  have hseqX : ∀ m : Nat, 0 ≤ seqX m ∧ seqX m ≤ 1 / 2 := fun m => by
    induction m with
    | zero => exact ⟨by dsimp only [seqX, rtSeqX]; grind, Rat.le_refl⟩
    | succ k ih =>
      dsimp only [seqX, rtSeqX] at ih ⊢
      have h1 := Rat.mul_le_mul_of_nonneg_left ih.2 ih.1
      have h2 := Rat.mul_le_mul_of_nonneg_right ih.2 (show (0 : Rat) ≤ 1 / 2 by grind)
      exact ⟨Rat.mul_nonneg ih.1 ih.1, by grind⟩
  let a : Nat → CReal := fun m =>
    CReal.ofRat (1 - seqX m) * cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2)
  have ha_sq : ∀ m : Nat, a m * a m = a (m + 1) := fun m => by
    dsimp only [a]
    have hdbl := rtLog1m_double hR (hseqX m).1 (hseqX m).2
    have hm1 : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat (seqX m) :=
      (CReal.ofRat_le_iff _ _).mpr (by have := (hseqX m).1; grind)
    have hm2 : CReal.ofRat (seqX m) ≤ CReal.ofRat (1 / 2) :=
      (CReal.ofRat_le_iff _ _).mpr (hseqX m).2
    have hexp2 : cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) *
        cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) =
        ((1 + CReal.ofRat (seqX m)) / (1 - CReal.ofRat (seqX m))) *
          cExp (rtLog1m (seqX (m + 1)) (hseqX (m + 1)).1 (hseqX (m + 1)).2) := by
      have hadd : rtLog1m (seqX m) (hseqX m).1 (hseqX m).2 +
          rtLog1m (seqX m) (hseqX m).1 (hseqX m).2 =
          CReal.ofRat 2 * rtLog1m (seqX m) (hseqX m).1 (hseqX m).2 := by grind
      rw [← rt_cExp_add hR, hadd, hdbl, rt_cExp_add hR, rt_cExp_two_cAtanhHalf hR hm1 hm2]; rfl
    have hne : 1 - CReal.ofRat (seqX m) ≠ 0 := by
      have hlt : CReal.ofRat (seqX m) < 1 :=
        (CReal.ofRat_lt_iff _ 1).mpr (by have := (hseqX m).2; grind)
      grind
    have h1mx : CReal.ofRat (1 - seqX m) = 1 - CReal.ofRat (seqX m) := by grind
    have h1mx2 : CReal.ofRat (1 - seqX (m + 1)) =
        (1 - CReal.ofRat (seqX m)) * (1 + CReal.ofRat (seqX m)) := by
      change CReal.ofRat (1 - seqX m * seqX m) = _; grind
    rw [h1mx2]
    calc
      CReal.ofRat (1 - seqX m) * cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) *
          (CReal.ofRat (1 - seqX m) * cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2))
        = (1 - CReal.ofRat (seqX m)) * (1 - CReal.ofRat (seqX m)) *
          (cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) *
            cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2)) := by rw [h1mx]; grind
      _ = (1 - CReal.ofRat (seqX m)) * (1 - CReal.ofRat (seqX m)) *
          (((1 + CReal.ofRat (seqX m)) / (1 - CReal.ofRat (seqX m))) *
            cExp (rtLog1m (seqX (m + 1)) (hseqX (m + 1)).1 (hseqX (m + 1)).2)) := by rw [hexp2]
      _ = (1 - CReal.ofRat (seqX m)) * (1 + CReal.ofRat (seqX m)) *
          cExp (rtLog1m (seqX (m + 1)) (hseqX (m + 1)).1 (hseqX (m + 1)).2) := by grind
  have ha_pow : ∀ m : Nat, (a 0) ^ (2 ^ m) = a m := fun m => by
    induction m with
    | zero => change a 0 * 1 = a 0; rw [CReal.mul_one]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      change CReal.pow (a 0) (2 ^ k + 2 ^ k) = a (k + 1)
      rw [CReal.pow_add]
      change (a 0) ^ (2 ^ k) * (a 0) ^ (2 ^ k) = a (k + 1)
      rw [ih, ha_sq]
  have ha_bnd : ∀ m : Nat, CReal.ofRat (1 / 2) ≤ a m ∧ a m ≤ CReal.ofRat 3 := fun m => by
    dsimp only [a]
    have hL := rtLog1m_bounds (seqX m) (hseqX m).1 (hseqX m).2
    have hE1 : 1 ≤ cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) := by
      have := rt_cExp_mono hR hL.1; rwa [rt_cExp_zero hR] at this
    have hE3 : cExp (rtLog1m (seqX m) (hseqX m).1 (hseqX m).2) ≤ CReal.ofRat 3 :=
      CReal.le_trans (rt_cExp_mono hR hL.2) (rt_cExp_one_le_three hR)
    have h1x_lo : CReal.ofRat (1 / 2) ≤ CReal.ofRat (1 - seqX m) :=
      (CReal.ofRat_le_iff _ _).mpr (by have := (hseqX m).2; grind)
    have h1x_hi : CReal.ofRat (1 - seqX m) ≤ 1 :=
      (CReal.ofRat_le_iff _ _).mpr (by have := (hseqX m).1; grind)
    have h1x_nn : (0 : CReal) ≤ CReal.ofRat (1 - seqX m) :=
      (CReal.ofRat_le_iff 0 _).mpr (by have := (hseqX m).2; grind)
    constructor
    · have := CReal.mul_le_mul_of_nonneg_left hE1 h1x_nn
      rw [CReal.mul_one] at this; exact CReal.le_trans h1x_lo this
    · have h1 := CReal.mul_le_mul_of_nonneg_left hE3 h1x_nn
      have h2 := CReal.mul_le_mul_of_nonneg_right h1x_hi ((CReal.ofRat_le_iff 0 3).mpr (by decide))
      rw [CReal.one_mul] at h2; exact CReal.le_trans h1 h2
  have hpow_unbdd : ∀ (u : CReal), 1 < u → ∀ (K : Nat),
      ∃ m : Nat, CReal.ofRat (K : Rat) < u ^ (2 ^ m) := by
    intro u hu K
    have hd : (0 : CReal) < u - 1 := by grind
    obtain ⟨B, hB, _, hBhi⟩ := rt_creal_exists_nat_bound (u - 1)⁻¹
    let m : Nat := (K + 1) * B + 1
    refine ⟨m, ?_⟩
    have hbern := rt_bernoulli_creal hd.1 (2 ^ m)
    have hu_eq : 1 + (u - 1) = u := by grind
    rw [hu_eq] at hbern
    have h1le : 1 ≤ (u - 1) * CReal.ofRat (B : Rat) := by
      have := CReal.mul_le_mul_of_nonneg_left hBhi hd.1
      rwa [CReal.mul_inv_cancel hd.2.symm] at this
    have h2m_gt : (K + 1) * B < 2 ^ m := Nat.lt_of_lt_of_le (by dsimp only [m]; omega)
      (Nat.le_of_lt (rt_nat_lt_two_pow m))
    have hBpos : (0 : CReal) < CReal.ofRat (B : Rat) :=
      (CReal.ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (by omega))
    have hmul : CReal.ofRat ((K + 1 : Nat) : Rat) ≤ ((2 ^ m : Nat) : CReal) * (u - 1) := by
      have h1 : CReal.ofRat (((K + 1) * B : Nat) : Rat) ≤ ((2 ^ m : Nat) : CReal) :=
        (CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h2m_gt))
      have h2 := CReal.mul_le_mul_of_nonneg_right h1 hd.1
      have h3 : CReal.ofRat ((K + 1 : Nat) : Rat) ≤
          CReal.ofRat (((K + 1) * B : Nat) : Rat) * (u - 1) := by
        rw [Rat.natCast_mul, CReal.ofRat_mul, CReal.mul_assoc,
          CReal.mul_comm (CReal.ofRat (B : Rat))]
        have := CReal.mul_le_mul_of_nonneg_left (c := CReal.ofRat ((K + 1 : Nat) : Rat)) h1le
          ((CReal.ofRat_le_iff 0 ((K + 1 : Nat) : Rat)).mpr Rat.natCast_nonneg)
        rwa [CReal.mul_one] at this
      exact CReal.le_trans h3 h2
    have hKlt : CReal.ofRat (K : Rat) < 1 + CReal.ofRat ((K + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind
    grind
  have ha0_eq1 : a 0 = 1 := by
    rcases CReal.le_total (a 0) 1 with hle | hge
    · by_cases heq : a 0 = 1
      · exact heq
      · exfalso
        have ha0_pos : (0 : CReal) < a 0 := by
          have hhalf0 : (0 : CReal) < CReal.ofRat (1 / 2) :=
            (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
          have hle0 := (ha_bnd 0).1
          exact ⟨CReal.le_trans hhalf0.1 hle0,
            fun h0 => hhalf0.2 (CReal.le_antisymm hhalf0.1 (h0 ▸ hle0))⟩
        have hinv_gt1 : 1 < (a 0)⁻¹ := by
          have hlt : a 0 < 1 := ⟨hle, heq⟩
          have h := CReal.mul_lt_mul_of_pos_right hlt (rt_creal_inv_pos ha0_pos)
          rwa [CReal.mul_inv_cancel ha0_pos.2.symm, CReal.one_mul] at h
        obtain ⟨m, hm⟩ := hpow_unbdd (a 0)⁻¹ hinv_gt1 2
        have hprod1 : (a 0)⁻¹ ^ (2 ^ m) * (a 0) ^ (2 ^ m) = 1 := by
          have hinv_pow : ∀ n : Nat, (a 0)⁻¹ ^ n * (a 0) ^ n = 1 := fun n => by
            induction n with
            | zero => change (1 : CReal) * 1 = 1; rw [CReal.mul_one]
            | succ j ih =>
              change ((a 0)⁻¹ * (a 0)⁻¹ ^ j) * (a 0 * (a 0) ^ j) = 1
              have hc := CReal.inv_mul_cancel ha0_pos.2.symm; grind
          exact hinv_pow (2 ^ m)
        rw [ha_pow m] at hprod1
        have h2 : (a 0)⁻¹ ^ (2 ^ m) ≤ CReal.ofRat 2 := by
          have hlo := (ha_bnd m).1
          have hnn : 0 ≤ (a 0)⁻¹ ^ (2 ^ m) := by
            have := rt_creal_inv_pos ha0_pos
            have hpow_nn : ∀ n : Nat, 0 ≤ (a 0)⁻¹ ^ n := fun n => by
              induction n with
              | zero => exact CReal.zero_lt_one.1
              | succ j ih => exact CReal.mul_nonneg this.1 ih
            exact hpow_nn (2 ^ m)
          have h1 := CReal.mul_le_mul_of_nonneg_left hlo hnn
          rw [hprod1] at h1
          have h2m := CReal.mul_le_mul_of_nonneg_right h1 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
          have hhalf2 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
            rw [← CReal.ofRat_mul]; congr 1; grind
          rw [CReal.mul_assoc, hhalf2, CReal.mul_one, CReal.one_mul] at h2m; exact h2m
        grind
    · by_cases heq : 1 = a 0
      · exact heq.symm
      · exfalso
        obtain ⟨m, hm⟩ := hpow_unbdd (a 0) ⟨hge, heq⟩ 3
        rw [ha_pow m] at hm
        have hhi := (ha_bnd m).2; grind
  have hhalf : a 0 = CReal.ofRat (1 / 2) * cExp cLog2 := by
    change CReal.ofRat (1 - 1 / 2) * cExp (rtLog1m (1 / 2) _ _) = _
    have h12 : (1 : Rat) - 1 / 2 = 1 / 2 := by grind
    rw [h12, rtLog1m_half_eq_cLog2 hR]
  rw [hhalf] at ha0_eq1
  have h2 := congrArg (CReal.ofRat 2 * ·) ha0_eq1
  have h2h : CReal.ofRat 2 * CReal.ofRat (1 / 2) = 1 := by rw [← CReal.ofRat_mul]; congr 1; grind
  rw [← CReal.mul_assoc, h2h, CReal.one_mul, CReal.mul_one] at h2; exact h2

/-! ## 4. `cExp (cLog x) = x`, Derived `cLog` Laws, & `cAtanh` Laws -/

public theorem rt_cExp_int_mul_cLog2 (hR : RealRefSpec) (k : Int) :
    cExp (CReal.ofRat (k : Rat) * cLog2) = CReal.ofRat ((2 : Rat) ^ k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.zpow_natCast]
    rw [rt_cExp_nat_mul hR, rt_cExp_cLog2 hR, CReal.ofRat_pow_grind]
  | negSucc n =>
    have heq : (Int.negSucc n : Rat) = -((n + 1 : Nat) : Rat) := by
      rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]
      rfl
    rw [heq, CReal.ofRat_neg, CReal.neg_mul, rt_cExp_neg hR, rt_cExp_nat_mul hR,
      rt_cExp_cLog2 hR, ← CReal.ofRat_pow_grind, ← CReal.ofRat_inv]
    rfl

public theorem rt_cExp_cLog (hR : RealRefSpec) {x : CReal} (hx : (0 : CReal) < x) :
    cExp (cLog x) = x := by
  obtain ⟨k, hm1, hm2, hlog⟩ := hR.cLog_spec hx
  let m : CReal := x * CReal.ofRat ((2 : Rat) ^ (-k))
  have hm_lo : CReal.ofRat (1 / 2) ≤ m := hm1
  have hm_hi : m ≤ CReal.ofRat 2 := hm2
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
    (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
  let u : CReal := (m - 1) / (m + 1)
  have hmp1_pos : (0 : CReal) < m + 1 := by grind
  have hu_bnd : CReal.ofRat (-(1 / 2)) ≤ u ∧ u ≤ CReal.ofRat (1 / 2) := by
    have hinv := rt_creal_inv_pos hmp1_pos
    have h2m : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * (m + 1)) = m + 1 := by
      have h2h : CReal.ofRat 2 * CReal.ofRat (1 / 2) = 1 := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [← CReal.mul_assoc, h2h, CReal.one_mul]
    have hhalf_le : CReal.ofRat (1 / 2) * (m + 1) ≤ CReal.ofRat (3 / 2) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left (show m + 1 ≤ CReal.ofRat 3 by grind) hhalf_pos.1
      rw [← CReal.ofRat_mul] at h1
      have h32 : (1 / 2 : Rat) * 3 = 3 / 2 := by grind
      rwa [h32] at h1
    have hlo_m : -(CReal.ofRat (1 / 2) * (m + 1)) ≤ m - 1 := by
      have h1 : CReal.ofRat (1 / 2) * (m + 1) + (m - 1) =
          CReal.ofRat (3 / 2) * m - CReal.ofRat (1 / 2) := by
        have h32 : CReal.ofRat (1 / 2) + 1 = CReal.ofRat (3 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
        have h12 : CReal.ofRat (1 / 2) - 1 = -CReal.ofRat (1 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_sub, ← CReal.ofRat_neg]; congr 1; grind
        grind
      have h2 : (0 : CReal) ≤ CReal.ofRat (3 / 2) * m - CReal.ofRat (1 / 2) := by
        have h32p : (0 : CReal) ≤ CReal.ofRat (3 / 2) :=
          (CReal.ofRat_le_iff 0 (3 / 2)).mpr (by grind)
        have hmul := CReal.mul_le_mul_of_nonneg_left hm_lo h32p
        rw [← CReal.ofRat_mul] at hmul
        have h34 : CReal.ofRat (1 / 2) ≤ CReal.ofRat ((3 / 2 : Rat) * (1 / 2)) :=
          (CReal.ofRat_le_iff _ _).mpr (by grind)
        have := CReal.le_trans h34 hmul; grind
      grind
    have hhi_m : m - 1 ≤ CReal.ofRat (1 / 2) * (m + 1) := by
      have h1 : CReal.ofRat (1 / 2) * (m + 1) - (m - 1) =
          CReal.ofRat (3 / 2) - CReal.ofRat (1 / 2) * m := by
        have h32 : CReal.ofRat (1 / 2) + 1 = CReal.ofRat (3 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
        have h12 : CReal.ofRat (1 / 2) - 1 = -CReal.ofRat (1 / 2) := by
          rw [← CReal.ofRat_one, ← CReal.ofRat_sub, ← CReal.ofRat_neg]; congr 1; grind
        grind
      have h2 : CReal.ofRat (1 / 2) * m ≤ 1 := by
        have hmul := CReal.mul_le_mul_of_nonneg_left hm_hi hhalf_pos.1
        rw [← CReal.ofRat_mul] at hmul
        have h11 : (1 / 2 : Rat) * 2 = 1 := by grind
        rwa [h11, CReal.ofRat_one] at hmul
      have h13 : (1 : CReal) ≤ CReal.ofRat (3 / 2) := (CReal.ofRat_le_iff 1 (3 / 2)).mpr (by grind)
      grind
    have h1 := CReal.mul_le_mul_of_nonneg_right hlo_m hinv.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hhi_m hinv.1
    rw [CReal.neg_mul, CReal.mul_assoc, CReal.mul_inv_cancel hmp1_pos.2.symm, CReal.mul_one] at h1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hmp1_pos.2.symm, CReal.mul_one] at h2
    dsimp only [u]; rw [CReal.div_eq_mul_inv]; exact ⟨by rw [CReal.ofRat_neg]; exact h1, h2⟩
  have hquot : (1 + u) / (1 - u) = m := by
    dsimp only [u]; have hne : m + 1 ≠ 0 := hmp1_pos.2.symm; grind
  rw [hlog, rt_cExp_add hR]
  change cExp (CReal.ofRat 2 * cAtanhHalf u) * cExp (CReal.ofRat (k : Rat) * cLog2) = x
  rw [rt_cExp_two_cAtanhHalf hR hu_bnd.1 hu_bnd.2, hquot, rt_cExp_int_mul_cLog2 hR]
  dsimp only [m]
  rw [CReal.mul_assoc, ← CReal.ofRat_mul, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    Int.add_left_neg, Rat.zpow_zero, CReal.ofRat_one, CReal.mul_one]

public theorem rt_cLog_one (hR : RealRefSpec) : cLog 1 = 0 := by
  apply rt_cExp_inj hR
  rw [rt_cExp_cLog hR CReal.zero_lt_one, rt_cExp_zero hR]

public theorem rt_cLog_two (hR : RealRefSpec) : cLog (CReal.ofRat 2) = cLog2 := by
  apply rt_cExp_inj hR
  rw [rt_cExp_cLog hR (by grind), rt_cExp_cLog2 hR]

public theorem rt_cLog_mul (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a * b) = cLog a + cLog b := by
  apply rt_cExp_inj hR
  have hab : (0 : CReal) < a * b := by
    have := CReal.mul_lt_mul_of_pos_left hb ha; rwa [CReal.mul_zero] at this
  rw [rt_cExp_cLog hR hab, rt_cExp_add hR, rt_cExp_cLog hR ha, rt_cExp_cLog hR hb]

public theorem rt_cLog_inv (hR : RealRefSpec) {a : CReal} (ha : (0 : CReal) < a) :
    cLog a⁻¹ = -cLog a := by
  have h := rt_cLog_mul hR ha (rt_creal_inv_pos ha)
  rw [CReal.mul_inv_cancel ha.2.symm, rt_cLog_one hR] at h; grind

public theorem rt_cLog_div (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    cLog (a / b) = cLog a - cLog b := by
  rw [CReal.div_eq_mul_inv, rt_cLog_mul hR ha (rt_creal_inv_pos hb), rt_cLog_inv hR hb]; grind

public theorem rt_cLog_cExp (hR : RealRefSpec) (x : CReal) : cLog (cExp x) = x := by
  apply rt_cExp_inj hR; exact rt_cExp_cLog hR (rt_cExp_pos hR x)

public theorem rt_cLog_mono (hR : RealRefSpec) {a b : CReal}
    (ha : (0 : CReal) < a) (hab : a ≤ b) : cLog a ≤ cLog b := by
  have hb : (0 : CReal) < b := by grind
  rcases CReal.le_total (cLog a) (cLog b) with h | h
  · exact h
  · by_cases heq : cLog b = cLog a
    · rw [heq]; exact CReal.le_refl _
    · exfalso
      have hlt := rt_cExp_strictMono hR ⟨h, heq⟩
      rw [rt_cExp_cLog hR hb, rt_cExp_cLog hR ha] at hlt; grind

public theorem rt_cLog_cSqrt (hR : RealRefSpec) {x : CReal} (hx : (0 : CReal) < x) :
    cLog (cSqrt x) = CReal.ofRat (1 / 2) * cLog x := by
  have hrt := rt_cSqrt_pos hx
  have h := rt_cLog_mul hR hrt hrt
  rw [cSqrt_mul_self hx.1] at h; grind

public theorem rt_cAtanh_eq_half_cLog (hR : RealRefSpec) {x : CReal}
    (h1 : -(1 : CReal) < x) (h2 : x < 1) :
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x)) :=
  hR.cAtanh_of_mem h1 h2

public theorem rt_cAtanh_ofRat_half_eq (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2) :
    cAtanh (CReal.ofRat m) = cAtanhHalf (CReal.ofRat m) := by
  have hm1 : CReal.ofRat (-(1 / 2)) ≤ CReal.ofRat m :=
    (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).1
  have hm2 : CReal.ofRat m ≤ CReal.ofRat (1 / 2) :=
    (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).2
  have hlo : -(1 : CReal) < CReal.ofRat m := by
    have h := (CReal.ofRat_lt_iff (-1) m).mpr (by have := (rt_rat_abs_le_iff.mp hm).1; grind)
    rwa [CReal.ofRat_neg, CReal.ofRat_one] at h
  have hhi : CReal.ofRat m < 1 :=
    (CReal.ofRat_lt_iff m 1).mpr (by have := (rt_rat_abs_le_iff.mp hm).2; grind)
  rw [hR.cAtanh_of_mem hlo hhi]
  have hqPos : (0 : CReal) < (1 + CReal.ofRat m) / (1 - CReal.ofRat m) :=
    rt_creal_div_pos (by grind) (by grind)
  have h2eq : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog ((1 + CReal.ofRat m) /
      (1 - CReal.ofRat m))) = CReal.ofRat 2 * cAtanhHalf (CReal.ofRat m) := by
    apply rt_cExp_inj hR
    have hl : CReal.ofRat 2 * (CReal.ofRat (1 / 2) * cLog ((1 + CReal.ofRat m) /
        (1 - CReal.ofRat m))) = cLog ((1 + CReal.ofRat m) / (1 - CReal.ofRat m)) := by grind
    rw [hl, rt_cExp_cLog hR hqPos, rt_cExp_two_cAtanhHalf hR hm1 hm2]
  grind

public theorem rt_cAtanh_neg (hR : RealRefSpec) (x : CReal) : cAtanh (-x) = -cAtanh x := by
  by_cases h : -(1 : CReal) < x ∧ x < 1
  · have hneg : -(1 : CReal) < -x ∧ -x < 1 := ⟨by grind, by grind⟩
    rw [hR.cAtanh_of_mem hneg.1 hneg.2, hR.cAtanh_of_mem h.1 h.2]
    have hqPos : (0 : CReal) < (1 + x) / (1 - x) := rt_creal_div_pos (by grind) (by grind)
    have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
      have h1 : 1 + x ≠ 0 := by grind
      have h2 : 1 - x ≠ 0 := by grind
      have h3 : (1 + x) / (1 - x) ≠ 0 := hqPos.2.symm
      have hm : (1 + -x) / (1 - -x) * ((1 + x) / (1 - x)) = 1 := by grind
      have h4 := congrArg (· * ((1 + x) / (1 - x))⁻¹) hm
      rw [CReal.mul_assoc, CReal.mul_inv_cancel h3, CReal.mul_one, CReal.one_mul] at h4
      exact h4
    rw [hinv, rt_cLog_inv hR hqPos]; grind
  · have hneg : ¬ (-(1 : CReal) < -x ∧ -x < 1) := fun ⟨a, b⟩ => h ⟨by grind, by grind⟩
    rw [hR.cAtanh_of_not_mem hneg, hR.cAtanh_of_not_mem h, CReal.neg_zero]

set_option maxHeartbeats 400000 in
public theorem rt_cAtanh_lipschitz (hR : RealRefSpec) {x y : CReal} {B r : Rat}
    (hB0 : 0 ≤ B) (hB1 : B < 1) (hr : 0 ≤ r)
    (hx : CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B)
    (hy : CReal.ofRat (-B) ≤ y ∧ y ≤ CReal.ofRat B)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-(r / (1 - B * B))) ≤ cAtanh x - cAtanh y ∧
    cAtanh x - cAtanh y ≤ CReal.ofRat (r / (1 - B * B)) := by
  have h1mB : 0 < 1 - B := by grind
  have h1mB2 : 0 < 1 - B * B := by
    have : B * B < 1 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hB1) hB0
      have h2 := Rat.mul_lt_mul_of_pos_right hB1 (by decide : (0 : Rat) < 1); grind
    grind
  have hlog_le_self : ∀ t : CReal, 0 ≤ t → cLog (1 + t) ≤ t := fun t ht => by
    have h1 := rt_cLog_mono hR (show (0 : CReal) < 1 + t by grind)
      (rt_one_add_le_cExp_of_nonneg hR ht)
    rwa [rt_cLog_cExp hR] at h1
  have hord : ∀ u v : CReal, CReal.ofRat (-B) ≤ u → u ≤ v → v ≤ CReal.ofRat B →
      0 ≤ cAtanh v - cAtanh u ∧
      cAtanh v - cAtanh u ≤ (v - u) * CReal.ofRat (1 / ((1 - B) * (1 - B))) := by
    intro u v hu huv hv
    have hBm1 : CReal.ofRat B < 1 := (CReal.ofRat_lt_iff B 1).mpr hB1
    have hn1B : -(1 : CReal) < CReal.ofRat (-B) := by
      have h := (CReal.ofRat_lt_iff (-1) (-B)).mpr (by grind)
      rwa [CReal.ofRat_neg, CReal.ofRat_one] at h
    have hu_in : -(1 : CReal) < u ∧ u < 1 := ⟨by grind, by grind⟩
    have hv_in : -(1 : CReal) < v ∧ v < 1 := ⟨by grind, by grind⟩
    rw [hR.cAtanh_of_mem hv_in.1 hv_in.2, hR.cAtanh_of_mem hu_in.1 hu_in.2]
    have hpu : (0 : CReal) < 1 + u := by grind
    have hmu : (0 : CReal) < 1 - u := by grind
    have hpv : (0 : CReal) < 1 + v := by grind
    have hmv : (0 : CReal) < 1 - v := by grind
    have hqu := rt_creal_div_pos hpu hmu
    have hqv := rt_creal_div_pos hpv hmv
    have hsub : CReal.ofRat (1 / 2) * cLog ((1 + v) / (1 - v)) -
        CReal.ofRat (1 / 2) * cLog ((1 + u) / (1 - u)) =
        CReal.ofRat (1 / 2) * cLog (((1 + v) / (1 - v)) / ((1 + u) / (1 - u))) := by
      rw [rt_cLog_div hR hqv hqu]; grind
    rw [hsub]
    let t : CReal := CReal.ofRat 2 * (v - u) / ((1 + u) * (1 - v))
    have ht_nn : 0 ≤ t := by
      dsimp only [t]; rw [CReal.div_eq_mul_inv]
      have hden := CReal.mul_lt_mul_of_pos_left hmv hpu; rw [CReal.mul_zero] at hden
      have h2vu : 0 ≤ CReal.ofRat 2 * (v - u) :=
        CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) (by grind)
      exact CReal.mul_nonneg h2vu (rt_creal_inv_pos hden).1
    have hq_eq : ((1 + v) / (1 - v)) / ((1 + u) / (1 - u)) = 1 + t := by
      dsimp only [t]
      have h1 : 1 - v ≠ 0 := hmv.2.symm; have h2 : 1 + u ≠ 0 := hpu.2.symm
      have h3 : 1 - u ≠ 0 := hmu.2.symm; grind
    rw [hq_eq]
    have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) :=
      (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
    constructor
    · have h0 := rt_cLog_mono hR CReal.zero_lt_one (show 1 ≤ 1 + t by grind)
      rw [rt_cLog_one hR] at h0; exact CReal.mul_nonneg hhalf_nn h0
    · have hle := hlog_le_self t ht_nn
      have h1mB_cr : (0 : CReal) ≤ CReal.ofRat (1 - B) :=
        (CReal.ofRat_le_iff 0 (1 - B)).mpr (Rat.le_of_lt h1mB)
      have hden_ge : CReal.ofRat ((1 - B) * (1 - B)) ≤ (1 + u) * (1 - v) := by
        rw [CReal.ofRat_mul]
        have h1 := CReal.mul_le_mul_of_nonneg_left
          (show CReal.ofRat (1 - B) ≤ 1 - v by grind) h1mB_cr
        have h2 := CReal.mul_le_mul_of_nonneg_right (show CReal.ofRat (1 - B) ≤ 1 + u by grind)
          (show (0 : CReal) ≤ 1 - v by grind)
        exact CReal.le_trans h1 h2
      have hden_pos : (0 : CReal) < (1 + u) * (1 - v) := by
        have := CReal.mul_lt_mul_of_pos_left hmv hpu; rwa [CReal.mul_zero] at this
      have hinv := rt_creal_inv_pos hden_pos
      have hinv_le : ((1 + u) * (1 - v))⁻¹ ≤ CReal.ofRat (1 / ((1 - B) * (1 - B))) := by
        have h1 := CReal.mul_le_mul_of_nonneg_right hden_ge hinv.1
        rw [CReal.mul_inv_cancel hden_pos.2.symm] at h1
        have hp : 0 < (1 - B) * (1 - B) := Rat.mul_pos h1mB h1mB
        have hinv_nn : (0 : Rat) ≤ 1 / ((1 - B) * (1 - B)) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr hp))
        have h2 := CReal.mul_le_mul_of_nonneg_left h1 ((CReal.ofRat_le_iff 0 _).mpr hinv_nn)
        have hc : CReal.ofRat (1 / ((1 - B) * (1 - B))) * CReal.ofRat ((1 - B) * (1 - B)) = 1 := by
          rw [← CReal.ofRat_mul, Rat.div_mul_cancel (Rat.ne_of_gt hp)]; rfl
        rw [← CReal.mul_assoc, hc, CReal.one_mul, CReal.mul_one] at h2; exact h2
      have hht : CReal.ofRat (1 / 2) * t = (v - u) * ((1 + u) * (1 - v))⁻¹ := by
        dsimp only [t]; rw [CReal.div_eq_mul_inv]; grind
      have hm := CReal.mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ v - u by grind)
      have hhalf := CReal.mul_le_mul_of_nonneg_left hle hhalf_nn
      rw [hht] at hhalf; exact CReal.le_trans hhalf hm
  have hstep_rat : ∀ a b : Rat, -B ≤ a → a ≤ b → b ≤ B →
      CReal.ofRat (-(1 / (1 - B * B) * (b - a) +
        (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a))) ≤
        cAtanh (CReal.ofRat b) - cAtanh (CReal.ofRat a) ∧
      cAtanh (CReal.ofRat b) - cAtanh (CReal.ofRat a) ≤
        CReal.ofRat (1 / (1 - B * B) * (b - a) +
          (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a)) := by
    intro a b ha hab hb
    have hdx : 0 ≤ b - a := by grind
    have ha_in : -(1 : CReal) < CReal.ofRat a ∧ CReal.ofRat a < 1 := by
      have h1 := (CReal.ofRat_lt_iff (-1) a).mpr (by grind)
      rw [CReal.ofRat_neg, CReal.ofRat_one] at h1
      exact ⟨h1, (CReal.ofRat_lt_iff a 1).mpr (by grind)⟩
    have hb_in : -(1 : CReal) < CReal.ofRat b ∧ CReal.ofRat b < 1 := by
      have h1 := (CReal.ofRat_lt_iff (-1) b).mpr (by grind)
      rw [CReal.ofRat_neg, CReal.ofRat_one] at h1
      exact ⟨h1, (CReal.ofRat_lt_iff b 1).mpr (by grind)⟩
    have hord_ab := hord (CReal.ofRat a) (CReal.ofRat b) ((CReal.ofRat_le_iff _ _).mpr ha)
      ((CReal.ofRat_le_iff _ _).mpr hab) ((CReal.ofRat_le_iff _ _).mpr hb)
    constructor
    · have hnn : 0 ≤ 1 / (1 - B * B) * (b - a) +
          (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a) := by
        have h1 : 0 ≤ 1 / (1 - B * B) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2))
        have h2 : 0 ≤ 1 / ((1 - B * B) * (1 - B)) := by
          rw [Rat.div_def]; exact Rat.mul_nonneg (by decide)
            (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos h1mB2 h1mB)))
        exact Rat.add_nonneg (Rat.mul_nonneg h1 hdx) (Rat.mul_nonneg (Rat.mul_nonneg h2 hdx) hdx)
      have hle0 : CReal.ofRat (-(1 / (1 - B * B) * (b - a) +
          (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a))) ≤ 0 :=
        (CReal.ofRat_le_iff _ 0).mpr (by grind)
      exact CReal.le_trans hle0 hord_ab.1
    · rw [hR.cAtanh_of_mem hb_in.1 hb_in.2, hR.cAtanh_of_mem ha_in.1 ha_in.2]
      have hpu : (0 : CReal) < 1 + CReal.ofRat a := by grind
      have hmu : (0 : CReal) < 1 - CReal.ofRat a := by grind
      have hpv : (0 : CReal) < 1 + CReal.ofRat b := by grind
      have hmv : (0 : CReal) < 1 - CReal.ofRat b := by grind
      have hsub : CReal.ofRat (1 / 2) * cLog ((1 + CReal.ofRat b) / (1 - CReal.ofRat b)) -
          CReal.ofRat (1 / 2) * cLog ((1 + CReal.ofRat a) / (1 - CReal.ofRat a)) =
          CReal.ofRat (1 / 2) * cLog (((1 + CReal.ofRat b) / (1 - CReal.ofRat b)) /
            ((1 + CReal.ofRat a) / (1 - CReal.ofRat a))) := by
        rw [rt_cLog_div hR (rt_creal_div_pos hpv hmv) (rt_creal_div_pos hpu hmu)]; grind
      rw [hsub]
      let t : Rat := 2 * (b - a) / ((1 + a) * (1 - b))
      have hden_pos : 0 < (1 + a) * (1 - b) := Rat.mul_pos (by grind) (by grind)
      have ht_nn : 0 ≤ t := by
        dsimp only [t]; rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
      have hq_eq : ((1 + CReal.ofRat b) / (1 - CReal.ofRat b)) /
          ((1 + CReal.ofRat a) / (1 - CReal.ofRat a)) = 1 + CReal.ofRat t := by
        dsimp only [t]; rw [CReal.ofRat_div]
        have h1 : 1 - CReal.ofRat b ≠ 0 := hmv.2.symm
        have h2 : 1 + CReal.ofRat a ≠ 0 := hpu.2.symm
        have h3 : 1 - CReal.ofRat a ≠ 0 := hmu.2.symm; grind
      rw [hq_eq]
      have hle := CReal.mul_le_mul_of_nonneg_left
        (hlog_le_self (CReal.ofRat t) ((CReal.ofRat_le_iff 0 t).mpr ht_nn))
        ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind))
      have hrat_le : (1 / 2 : Rat) * t ≤ 1 / (1 - B * B) * (b - a) +
          (1 / ((1 - B * B) * (1 - B))) * (b - a) * (b - a) := by
        dsimp only [t]
        have h1ma2 : 1 - B * B ≤ 1 - a * a := by
          have ha2 : a * a ≤ B * B := by
            have habs : a.abs ≤ B := rt_rat_abs_le_iff.mpr ⟨ha, by grind⟩
            have h1 := Rat.mul_le_mul_of_nonneg_left habs (Rat.abs_nonneg (x := a))
            have h2 := Rat.mul_le_mul_of_nonneg_right habs hB0
            have ha2nn : 0 ≤ a * a := by
              by_cases h0 : 0 ≤ a
              · exact Rat.mul_nonneg h0 h0
              · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
            rw [← rt_rat_abs_mul, Rat.abs_of_nonneg ha2nn] at h1; exact Rat.le_trans h1 h2
          grind
        have h1ma2_pos : 0 < 1 - a * a := by grind
        have hident : (1 / 2 : Rat) * (2 * (b - a) / ((1 + a) * (1 - b))) =
            (b - a) / (1 - a * a) + (b - a) * (b - a) / ((1 - a * a) * (1 - b)) := by
          have h1 : 1 + a ≠ 0 := by grind
          have h2 : 1 - b ≠ 0 := by grind
          have h3 : 1 - a * a ≠ 0 := by grind
          have h4 : (1 + a) * (1 - a) = 1 - a * a := by grind
          have h5 : (1 + a) * (1 - b) = (1 - a * a) - (1 + a) * (b - a) := by grind
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_mul_rev]
          have c1 := Rat.mul_inv_cancel (1 + a) h1
          have c2 := Rat.mul_inv_cancel (1 - b) h2
          have c3 := Rat.mul_inv_cancel (1 - a * a) h3
          grind
        rw [hident]
        have hterm1 : (b - a) / (1 - a * a) ≤ 1 / (1 - B * B) * (b - a) := by
          have h := rt_rat_div_le_div_left (a := b - a) hdx h1mB2 h1ma2
          rw [Rat.div_def, Rat.div_def] at h ⊢; grind
        have hterm2 : (b - a) * (b - a) / ((1 - a * a) * (1 - b)) ≤
            1 / ((1 - B * B) * (1 - B)) * (b - a) * (b - a) := by
          have hden : (1 - B * B) * (1 - B) ≤ (1 - a * a) * (1 - b) :=
            Rat.le_trans
              (Rat.mul_le_mul_of_nonneg_left (show 1 - B ≤ 1 - b by grind) (Rat.le_of_lt h1mB2))
              (Rat.mul_le_mul_of_nonneg_right h1ma2 (by grind : 0 ≤ 1 - b))
          have h := rt_rat_div_le_div_left (a := (b - a) * (b - a))
            (Rat.mul_nonneg hdx hdx) (Rat.mul_pos h1mB2 h1mB) hden
          rw [Rat.div_def, Rat.div_def] at h ⊢; grind
        grind
      exact CReal.le_trans hle
        (by rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hrat_le)
  have hCnn : 0 ≤ 1 / ((1 - B * B) * (1 - B)) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (by decide)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos h1mB2 h1mB)))
  have hrat_lip : ∀ a b : Rat, -B ≤ a → a ≤ b → b ≤ B →
      cAtanh (CReal.ofRat b) - cAtanh (CReal.ofRat a) ≤ CReal.ofRat (1 / (1 - B * B) * (b - a)) :=
    fun a b ha hab hb => (rt_lip_of_local_deriv hCnn hstep_rat ha hab hb).2
  have hcreal_lip : ∀ u v : CReal, CReal.ofRat (-B) ≤ u → u ≤ v → v ≤ CReal.ofRat B →
      cAtanh v - cAtanh u ≤ CReal.ofRat (1 / (1 - B * B)) * (v - u) := by
    intro u v hu huv hv
    let L0 : Rat := 1 / ((1 - B) * (1 - B))
    have hL0nn : 0 ≤ L0 := by
      dsimp only [L0]; rw [Rat.div_def]
      exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos h1mB h1mB)))
    have hL1nn : 0 ≤ 1 / (1 - B * B) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2))
    apply CReal.le_of_forall_add_twoPowInv (C := 2 * L0 + 2 * (1 / (1 - B * B))) (by grind)
    intro n
    obtain ⟨qu, hqu1, hqu2, hquLo, hquHi⟩ := rt_creal_approx_rat_in hu (CReal.le_trans huv hv) n
    obtain ⟨qv, hqv1, hqv2, hqvLo, hqvHi⟩ := rt_creal_approx_rat_in (CReal.le_trans hu huv) hv n
    have hdu : CReal.ofRat (-(L0 * twoPowInv n)) ≤ cAtanh u - cAtanh (CReal.ofRat qu) ∧
        cAtanh u - cAtanh (CReal.ofRat qu) ≤ CReal.ofRat (L0 * twoPowInv n) := by
      rcases CReal.le_total u (CReal.ofRat qu) with hle | hge
      · have h := hord u (CReal.ofRat qu) hu hle ((CReal.ofRat_le_iff _ _).mpr hqu2)
        have hm := CReal.mul_le_mul_of_nonneg_right
          (show CReal.ofRat qu - u ≤ CReal.ofRat (twoPowInv n) by grind)
          ((CReal.ofRat_le_iff 0 L0).mpr hL0nn)
        exact ⟨by grind, by grind⟩
      · have h := hord (CReal.ofRat qu) u ((CReal.ofRat_le_iff _ _).mpr hqu1) hge
          (CReal.le_trans huv hv)
        have hm := CReal.mul_le_mul_of_nonneg_right
          (show u - CReal.ofRat qu ≤ CReal.ofRat (twoPowInv n) by grind)
          ((CReal.ofRat_le_iff 0 L0).mpr hL0nn)
        exact ⟨by grind, by grind⟩
    have hdv : CReal.ofRat (-(L0 * twoPowInv n)) ≤ cAtanh v - cAtanh (CReal.ofRat qv) ∧
        cAtanh v - cAtanh (CReal.ofRat qv) ≤ CReal.ofRat (L0 * twoPowInv n) := by
      rcases CReal.le_total v (CReal.ofRat qv) with hle | hge
      · have h := hord v (CReal.ofRat qv) (CReal.le_trans hu huv) hle
          ((CReal.ofRat_le_iff _ _).mpr hqv2)
        have hm := CReal.mul_le_mul_of_nonneg_right
          (show CReal.ofRat qv - v ≤ CReal.ofRat (twoPowInv n) by grind)
          ((CReal.ofRat_le_iff 0 L0).mpr hL0nn)
        exact ⟨by grind, by grind⟩
      · have h := hord (CReal.ofRat qv) v ((CReal.ofRat_le_iff _ _).mpr hqv1) hge hv
        have hm := CReal.mul_le_mul_of_nonneg_right
          (show v - CReal.ofRat qv ≤ CReal.ofRat (twoPowInv n) by grind)
          ((CReal.ofRat_le_iff 0 L0).mpr hL0nn)
        exact ⟨by grind, by grind⟩
    have hq_diff : cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu) ≤
        CReal.ofRat (1 / (1 - B * B)) * (v - u) +
          CReal.ofRat (2 * (1 / (1 - B * B)) * twoPowInv n) := by
      rcases @Rat.le_total qu qv with hle | hge
      · have h := hrat_lip qu qv hqu1 hle hqv2
        have h1 : CReal.ofRat qv ≤ v + CReal.ofRat (twoPowInv n) := by
          have := CReal.add_le_add_right (CReal.ofRat qv + CReal.ofRat (twoPowInv n)) hqvLo
          rw [CReal.ofRat_neg] at this; grind
        have h2 : -CReal.ofRat qu ≤ -u + CReal.ofRat (twoPowInv n) := by
          have := CReal.neg_le_neg hquHi
          have := CReal.add_le_add_right (CReal.ofRat (twoPowInv n)) this; grind
        have hdif : CReal.ofRat (qv - qu) ≤ (v - u) + CReal.ofRat (2 * twoPowInv n) := by
          have hsum := CReal.le_trans (CReal.add_le_add_right (-CReal.ofRat qu) h1)
            (CReal.add_le_add_left (v + CReal.ofRat (twoPowInv n)) h2)
          have hl : CReal.ofRat qv + -CReal.ofRat qu = CReal.ofRat (qv - qu) := by
            rw [← CReal.sub_eq_add_neg, CReal.ofRat_sub]
          have hr : (v + CReal.ofRat (twoPowInv n)) + (-u + CReal.ofRat (twoPowInv n)) =
              (v - u) + CReal.ofRat (2 * twoPowInv n) := by
            have h2t : CReal.ofRat (twoPowInv n) + CReal.ofRat (twoPowInv n) =
                CReal.ofRat (2 * twoPowInv n) := by rw [← CReal.ofRat_add]; congr 1; grind
            grind
          rw [hl, hr] at hsum; exact hsum
        have hm := CReal.mul_le_mul_of_nonneg_left hdif ((CReal.ofRat_le_iff 0 _).mpr hL1nn)
        rw [CReal.mul_add, ← CReal.ofRat_mul, ← CReal.ofRat_mul] at hm
        have heq : (1 / (1 - B * B)) * (2 * twoPowInv n) =
            2 * (1 / (1 - B * B)) * twoPowInv n := by grind
        rw [heq] at hm
        exact CReal.le_trans h hm
      · have h := (hord (CReal.ofRat qv) (CReal.ofRat qu) ((CReal.ofRat_le_iff _ _).mpr hqv1)
          ((CReal.ofRat_le_iff _ _).mpr hge) ((CReal.ofRat_le_iff _ _).mpr hqu2)).1
        have hnn1 : 0 ≤ CReal.ofRat (1 / (1 - B * B)) * (v - u) :=
          CReal.mul_nonneg ((CReal.ofRat_le_iff 0 _).mpr hL1nn) (by grind)
        have hnn2 : (0 : CReal) ≤ CReal.ofRat (2 * (1 / (1 - B * B)) * twoPowInv n) :=
          (CReal.ofRat_le_iff 0 _).mpr
            (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hL1nn) (rt_twoPowInv_nonneg n))
        grind
    have h1 := CReal.add_le_add_right (cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu)) hdv.2
    have h2 := CReal.add_le_add_left (CReal.ofRat (L0 * twoPowInv n)) hq_diff
    have h3 := CReal.add_le_add_right (-cAtanh u + cAtanh (CReal.ofRat qu)) (CReal.le_trans h1 h2)
    have hdu' : -cAtanh u + cAtanh (CReal.ofRat qu) ≤ CReal.ofRat (L0 * twoPowInv n) := by
      have := CReal.neg_le_neg hdu.1; rw [← CReal.ofRat_neg, Rat.neg_neg] at this; grind
    have h4 := CReal.le_trans h3 (CReal.add_le_add_left _ hdu')
    have htel : (cAtanh v - cAtanh (CReal.ofRat qv)) +
        (cAtanh (CReal.ofRat qv) - cAtanh (CReal.ofRat qu)) +
        (-cAtanh u + cAtanh (CReal.ofRat qu)) = cAtanh v - cAtanh u := by grind
    have hsum : CReal.ofRat (L0 * twoPowInv n) +
        (CReal.ofRat (1 / (1 - B * B)) * (v - u) +
          CReal.ofRat (2 * (1 / (1 - B * B)) * twoPowInv n)) +
        CReal.ofRat (L0 * twoPowInv n) =
        CReal.ofRat (1 / (1 - B * B)) * (v - u) +
        CReal.ofRat ((2 * L0 + 2 * (1 / (1 - B * B))) * twoPowInv n) := by
      have hs : CReal.ofRat (L0 * twoPowInv n) + CReal.ofRat (2 * (1 / (1 - B * B)) * twoPowInv n) +
          CReal.ofRat (L0 * twoPowInv n) =
          CReal.ofRat ((2 * L0 + 2 * (1 / (1 - B * B))) * twoPowInv n) := by
        rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
      grind
    rw [htel, hsum] at h4; exact h4
  have h1mB2_cr : (0 : CReal) ≤ CReal.ofRat (1 / (1 - B * B)) :=
    (CReal.ofRat_le_iff 0 _).mpr (by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2)))
  have hmul_r : CReal.ofRat (1 / (1 - B * B)) * CReal.ofRat r = CReal.ofRat (r / (1 - B * B)) := by
    rw [← CReal.ofRat_mul]; congr 1; rw [Rat.div_def, Rat.div_def]; grind
  rcases CReal.le_total y x with hle | hge
  · have h1 := (hord y x hy.1 hle hx.2).1
    have h2 := hcreal_lip y x hy.1 hle hx.2
    have h3 := CReal.mul_le_mul_of_nonneg_left hxy.2 h1mB2_cr
    rw [hmul_r] at h3
    have h4 : (0 : CReal) ≤ CReal.ofRat (r / (1 - B * B)) :=
      (CReal.ofRat_le_iff 0 _).mpr (by
        rw [Rat.div_def]; exact Rat.mul_nonneg hr (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2)))
    exact ⟨by grind, CReal.le_trans h2 h3⟩
  · have h1 := (hord x y hx.1 hge hy.2).1
    have h2 := hcreal_lip x y hx.1 hge hy.2
    have hyx : y - x ≤ CReal.ofRat r := by
      have := CReal.neg_le_neg hxy.1; rw [← CReal.ofRat_neg, Rat.neg_neg] at this; grind
    have h3 := CReal.mul_le_mul_of_nonneg_left hyx h1mB2_cr
    rw [hmul_r] at h3
    have h4 : (0 : CReal) ≤ CReal.ofRat (r / (1 - B * B)) :=
      (CReal.ofRat_le_iff 0 _).mpr (by
        rw [Rat.div_def]; exact Rat.mul_nonneg hr (Rat.le_of_lt (Rat.inv_pos.mpr h1mB2)))
    exact ⟨by
        have := CReal.neg_le_neg (CReal.le_trans h2 h3)
        rwa [← CReal.ofRat_neg, show -(cAtanh y - cAtanh x) = cAtanh x - cAtanh y by
          clear hord hcreal_lip h1 h2 h3 h4 hyx hxy h1mB2_cr hmul_r; grind] at this,
      CReal.le_trans (by
        have := CReal.neg_le_neg h1
        rwa [show -(cAtanh y - cAtanh x) = cAtanh x - cAtanh y by
          clear hord hcreal_lip h1 h2 h3 h4 hyx hxy h1mB2_cr hmul_r; grind,
          show -(0 : CReal) = 0 by
            clear hord hcreal_lip h1 h2 h3 h4 hyx hxy h1mB2_cr hmul_r; grind] at this) h4⟩

#assert_std3 rt_cAtanhHalf_ofRat_tail
#assert_std3 rt_pow_diff_quad_err
#assert_std3 rt_cExp_two_cAtanhHalf
#assert_std3 rt_cExp_cLog2
#assert_std3 rt_cExp_cLog
#assert_std3 rt_cLog_cSqrt
#assert_std3 rt_cAtanh_ofRat_half_eq
#assert_std3 rt_cAtanh_lipschitz

end LeanQbe.T.Examples.Flint.Proofs
