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
public import LeanQbe.T.Examples.Flint.Proofs.RealTransLog
public import LeanQbe.T.Examples.Flint.Proofs.RealTransTrig
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Elementary Analysis for `cAtanHalf`, `cAtan`, & `cPi` (`Flint/Proofs/RealTransAtan.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all arctangent, `π`, and global trig identities:
* `rt_cAtanHalf_ofRat_tail`: Leibniz alternating-series tail on `[-1/2, 1/2]`
* `rt_cSin_cCos_cAtanHalf`: Euler telescoping proof of `sin(atan u) = u/√(1+u²)`,
  `cos(atan u) = 1/√(1+u²)` on `[-1/2, 1/2]`
* `rt_cSin_cCos_cAtan`: global `sin(atan x) = x/√(1+x²)`, `cos(atan x) = 1/√(1+x²)` on `ℝ`
* `rt_cAtanHalf_halve`: `2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u` on `[-1/2, 1/2]`
* `rt_cSin_cCos_half_pi`: Machin complex-multiplication proof of `sin(π/2) = 1`, `cos(π/2) = 0`
* `rt_cPi_bounds`: `3 < cPi < 16/5` (`0 < cPi`)
* `rt_cSin_cCos_pos_quad1`, `rt_cSin_strictMono_half_pi`, `rt_cCos_ne_one_of_pos_lt_two_pi`
* `rt_cAtan_zero`, `rt_cAtan_neg`, `rt_cAtan_nonneg`, `rt_cAtan_bounds`, `rt_cAtan_one`,
  `rt_cAtan_add_inv`, `rt_cAtan_lipschitz`, `rt_cAtan_double_lt1`, `rt_cAtan_double_gt1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. `cAtanHalf` Tail, Zero, Negation, & Unit Bounds on `[-1/2, 1/2]` -/

private theorem rt_atan_term_anti {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    ∀ k : Nat, u ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1 : Nat) : Rat) ≤
      u ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := fun k => by
  have hu2 : u ^ 2 ≤ 1 := by
    rw [Rat.pow_succ, Rat.pow_one]
    have h1 := Rat.mul_le_mul_of_nonneg_left hu1 hu0
    have h2 := Rat.mul_le_mul_of_nonneg_right hu1 (show (0 : Rat) ≤ 1 / 2 by grind); grind
  have hnum : u ^ (2 * (k + 1) + 1) ≤ u ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k + 1)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : ((2 * k + 1 : Nat) : Rat) ≤ ((2 * (k + 1) + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  exact Rat.le_trans
    (rt_rat_div_le_div_right hnum Rat.natCast_nonneg)
    (rt_rat_div_le_div_left (a := u ^ (2 * k + 1)) (Rat.pow_nonneg hu0)
      (Rat.natCast_pos.mpr (by omega)) hden)

private theorem rt_rat_neg_pow_odd' (q : Rat) (k : Nat) :
    (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_one]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, rt_rat_pow_add (-q) (2 * j + 1) 2,
      rt_rat_pow_add q (2 * j + 1) 2, ih, Rat.pow_succ (-q) 1, Rat.pow_one,
      Rat.pow_succ q 1, Rat.pow_one]; grind

public theorem rt_cAtanHalf_neg (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-(1 / 2)) ≤ x) (hx2 : x ≤ CReal.ofRat (1 / 2)) :
    cAtanHalf (-x) = -cAtanHalf x := by
  have hrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 →
      cAtanHalf (-CReal.ofRat q) = -cAtanHalf (CReal.ofRat q) := by
    intro q hq1 hq2
    have hq : q.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨hq1, hq2⟩
    have hnq : (-q).abs ≤ 1 / 2 := by rwa [Rat.abs_neg]
    rw [← CReal.ofRat_neg]
    have h1 := hR.cAtanHalf_ofRat_approx hq
    have h2 := hR.cAtanHalf_ofRat_approx hnq
    have hsum_neg : ∀ N : Nat, rtAtanSum (-q) N = -rtAtanSum q N := fun N => by
      unfold rtAtanSum; rw [← rt_ratSum_neg]
      apply rt_ratSum_congr; intro i _
      rw [rt_rat_neg_pow_odd', Rat.div_def, Rat.div_def]; grind
    have hdiffN : ∀ N : Nat,
        CReal.ofRat (-(4 * twoPowInv N)) ≤
          cAtanHalf (CReal.ofRat (-q)) - -cAtanHalf (CReal.ofRat q) ∧
        cAtanHalf (CReal.ofRat (-q)) - -cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat (4 * twoPowInv N) :=
      fun N => by
        have ha := h1 N; have hb := h2 N; dsimp only at ha hb
        have hs := hsum_neg N; unfold rtAtanSum at hs; rw [hs] at hb
        have hlo : CReal.ofRat (-(4 * twoPowInv N)) ≤
            CReal.ofRat (-rtAtanSum q N - 2 * twoPowInv N) +
            CReal.ofRat (rtAtanSum q N - 2 * twoPowInv N) := by
          rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
        have hhi : CReal.ofRat (-rtAtanSum q N + 2 * twoPowInv N) +
            CReal.ofRat (rtAtanSum q N + 2 * twoPowInv N) ≤ CReal.ofRat (4 * twoPowInv N) := by
          rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
        rw [CReal.sub_eq_add_neg, CReal.neg_neg]
        exact ⟨CReal.le_trans hlo (CReal.le_trans (CReal.add_le_add_right _ hb.1)
                 (CReal.add_le_add_left _ ha.1)),
               CReal.le_trans (CReal.le_trans (CReal.add_le_add_right _ hb.2)
                 (CReal.add_le_add_left _ ha.2)) hhi⟩
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 4) (by decide)
        fun N => by have := (hdiffN N).2; grind)
      (CReal.le_of_forall_add_twoPowInv (C := 4) (by decide)
        fun N => by have := (hdiffN N).1; grind)
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cAtanHalf (-t)) (g := fun t => -cAtanHalf t)
    (lo := -(1 / 2)) (hi := 1 / 2) (Lf := 2) (Lg := 2) (by decide) (by decide)
    (fun a b δ hδ _ _ _ _ hxy => hR.cAtanHalf_lip (x := -a) (y := -b) hδ ⟨by grind, by grind⟩)
    (fun a b δ hδ _ _ _ _ hxy => by
      have h := hR.cAtanHalf_lip hδ hxy
      exact ⟨by have := h.2; grind, by have := h.1; grind⟩)
    hrat hx1 hx2

public theorem rt_cAtanHalf_ofRat_tail (hR : RealRefSpec) {m : Rat} (hm : m.abs ≤ 1 / 2)
    {k : Nat} (_hk : 1 ≤ k) :
    CReal.ofRat (rtAtanSum m k - m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
      cAtanHalf (CReal.ofRat m) ∧
    cAtanHalf (CReal.ofRat m) ≤
      CReal.ofRat (rtAtanSum m k + m.abs ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by
  have hnonneg : ∀ v : Rat, 0 ≤ v → v ≤ 1 / 2 →
      CReal.ofRat (rtAtanSum v k - v ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) ≤
        cAtanHalf (CReal.ofRat v) ∧
      cAtanHalf (CReal.ofRat v) ≤
        CReal.ofRat (rtAtanSum v k + v ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)) := by
    intro v hv0 hv1
    have happrox := hR.cAtanHalf_ofRat_approx (q := v) (by rwa [Rat.abs_of_nonneg hv0])
    apply rt_inBall_of_ratSum_tail (by decide : (0 : Rat) ≤ 2) happrox (N := k)
    intro M hMk
    have hnn_term : ∀ i : Nat, 0 ≤ v ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat) := fun i => by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.pow_nonneg hv0)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
    have hleib := rt_leibniz_ratSum_rem (fun i => v ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))
      (rt_atan_term_anti hv0 hv1) hnn_term hMk
    have heq : ∀ n : Nat,
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * v ^ (2 * i + 1) /
          ((2 * i + 1 : Nat) : Rat)) n =
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (v ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))) n := fun n =>
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
    change (ratSum _ M - ratSum _ k).abs ≤ _
    rw [heq M, heq k]; exact hleib
  by_cases hm0 : 0 ≤ m
  · rw [Rat.abs_of_nonneg hm0]; exact hnonneg m hm0 (by rw [Rat.abs_of_nonneg hm0] at hm; exact hm)
  · have hnm0 : 0 ≤ -m := by grind
    have hnm1 : -m ≤ 1 / 2 := by have := (rt_rat_abs_le_iff.mp hm).1; grind
    have h := hnonneg (-m) hnm0 hnm1
    have hsum_neg : rtAtanSum (-m) k = -rtAtanSum m k := by
      unfold rtAtanSum; rw [← rt_ratSum_neg]
      apply rt_ratSum_congr; intro i _
      rw [rt_rat_neg_pow_odd', Rat.div_def, Rat.div_def]; grind
    have habs : m.abs = -m := Rat.abs_of_nonpos (by grind)
    have hneg_eq : cAtanHalf (CReal.ofRat (-m)) = -cAtanHalf (CReal.ofRat m) := by
      rw [CReal.ofRat_neg]
      exact rt_cAtanHalf_neg hR ((CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).1)
        ((CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hm).2)
    rw [hneg_eq, hsum_neg] at h
    rw [habs]; exact ⟨by have := h.2; grind, by have := h.1; grind⟩

public theorem rt_cAtanHalf_zero (hR : RealRefSpec) : cAtanHalf 0 = 0 := by
  have ht := rt_cAtanHalf_ofRat_tail hR (m := 0) (by rw [Rat.abs_zero]; grind)
    (k := 1) (Nat.le_refl 1)
  have hs : rtAtanSum 0 1 = 0 := by
    change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (0 : Rat) ^ 1 / ((1 : Nat) : Rat) = 0
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_one, h1]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind
  have h0 : (0 : Rat).abs = 0 := Rat.abs_zero
  rw [hs, h0] at ht
  have hp0 : (0 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) = 0 := by
    rw [Rat.pow_succ, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  rw [hp0] at ht
  have h1 : (0 : Rat) - 0 = 0 := by grind
  have h2 : (0 : Rat) + 0 = 0 := by grind
  rw [h1, h2] at ht
  exact CReal.le_antisymm ht.2 ht.1

public theorem rt_cAtanHalf_nonneg_le_self (hR : RealRefSpec) {x : CReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ CReal.ofRat (1 / 2)) : 0 ≤ cAtanHalf x ∧ cAtanHalf x ≤ x := by
  have hrat : ∀ q : Rat, 0 ≤ q → q ≤ 1 / 2 →
      (0 : CReal) ≤ cAtanHalf (CReal.ofRat q) ∧ cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat q := by
    intro q hq0 hq1
    have happrox := hR.cAtanHalf_ofRat_approx (q := q) (by rwa [Rat.abs_of_nonneg hq0])
    have hleib : ∀ N, 0 ≤ rtAtanSum q N ∧ rtAtanSum q N ≤ q := fun N => by
      have hnn_term : ∀ i : Nat, 0 ≤ q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat) := fun i => by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
          (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
      have h := rt_leibniz_ratSum_zero_bounds (fun i => q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))
        (rt_atan_term_anti hq0 hq1) hnn_term N
      have heq : rtAtanSum q N = ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / ((2 * i + 1 : Nat) : Rat))) N :=
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
      have ha0 : q ^ (2 * 0 + 1) / ((2 * 0 + 1 : Nat) : Rat) = q := by
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, h1]; grind
      rw [heq]; rw [ha0] at h; exact h
    exact ⟨rt_ge_of_ratSum_ge (by decide) happrox (N := 0) (L := 0) (fun N _ => (hleib N).1),
           rt_le_of_ratSum_le (by decide) happrox (N := 0) (U := q) (fun N _ => (hleib N).2)⟩
  constructor
  · exact rt_creal_le_of_rat_le_box (f := fun _ => 0) (g := cAtanHalf) (lo := 0) (hi := 1 / 2)
      (Lf := 0) (Lg := 2) Rat.le_refl (by decide)
      (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
      (fun _ _ _ hδ _ _ _ _ hxy => hR.cAtanHalf_lip hδ hxy)
      (fun q h1 h2 => (hrat q h1 h2).1) hx0 hx1
  · exact rt_creal_le_of_rat_le_box (f := cAtanHalf) (g := id) (lo := 0) (hi := 1 / 2)
      (Lf := 2) (Lg := 1) (by decide) (by decide)
      (fun _ _ _ hδ _ _ _ _ hxy => hR.cAtanHalf_lip hδ hxy)
      (fun _ _ _ _ _ _ _ _ hxy => by simpa [Rat.one_mul] using hxy)
      (fun q h1 h2 => (hrat q h1 h2).2) hx0 hx1

public theorem rt_cAtanHalf_bounds (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-(1 / 2)) ≤ x) (hx2 : x ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat (-(1 / 2)) ≤ cAtanHalf x ∧ cAtanHalf x ≤ CReal.ofRat (1 / 2) := by
  rcases CReal.le_total 0 x with hge | hle
  · have h := rt_cAtanHalf_nonneg_le_self hR hge hx2; exact ⟨by grind, by grind⟩
  · have hnx : 0 ≤ -x := by grind
    have hnx2 : -x ≤ CReal.ofRat (1 / 2) := by grind
    have h := rt_cAtanHalf_nonneg_le_self hR hnx hnx2
    rw [rt_cAtanHalf_neg hR hx1 hx2] at h; exact ⟨by grind, by grind⟩

/-! ## 2. Euler Telescoping for `sin(cAtanHalf u)` & `cos(cAtanHalf u)` -/

private theorem rt_cAtanHalf_inc_quad (hR : RealRefSpec) {a b : Rat}
    (ha : a.abs ≤ 1 / 2) (hb : b.abs ≤ 1 / 2) (hab : a ≤ b) :
    CReal.ofRat (-(2 * (b - a) * (b - a))) ≤
      (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 + a * a)) ∧
    (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
        CReal.ofRat ((b - a) / (1 + a * a)) ≤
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
  have halt_pow : ∀ k : Nat, (-(a * a)) ^ k =
      (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k) := fun k => by
    induction k with
    | zero =>
      rw [Rat.pow_zero, Nat.mul_zero, Rat.pow_zero]
      simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.mul_one]
    | succ r ih =>
      have hpar : (r + 1) % 2 = 1 ↔ ¬ r % 2 = 1 := by omega
      rw [Rat.pow_succ, ih, show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Rat.pow_succ, Rat.pow_succ]
      by_cases hr : r % 2 = 1
      · simp only [hr, hpar, not_true_eq_false, ↓reduceIte]; grind
      · simp only [hr, hpar, not_false_eq_true, ↓reduceIte]; grind
  have hgeom_err : ∀ N : Nat,
      ((b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N -
        (b - a) / (1 + a * a)).abs ≤ (b - a) * twoPowInv N := fun N => by
    have hcongr : ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N =
        ratSum (fun k => (-(a * a)) ^ k) N := rt_ratSum_congr fun k _ => (halt_pow k).symm
    rw [hcongr]
    have hg := rt_ratSum_geom (-(a * a)) N
    have h1p : 1 - -(a * a) = 1 + a * a := by grind
    rw [h1p] at hg
    have hpos : 0 < 1 + a * a := by grind
    have hne : 1 + a * a ≠ 0 := Rat.ne_of_gt hpos
    have hsum : ratSum (fun k => (-(a * a)) ^ k) N = (1 - (-(a * a)) ^ N) / (1 + a * a) := by
      have := congrArg (· * (1 + a * a)⁻¹) hg; rw [Rat.div_def]; grind
    rw [hsum]
    have hsub : (b - a) * ((1 - (-(a * a)) ^ N) / (1 + a * a)) - (b - a) / (1 + a * a) =
        -((b - a) * (-(a * a)) ^ N / (1 + a * a)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hsub, Rat.abs_neg, rt_rat_abs_div_pos hpos, rt_rat_abs_mul, Rat.abs_of_nonneg hdx,
      rt_rat_abs_pow, Rat.abs_neg, Rat.abs_of_nonneg ha2_nn]
    have h1 : (a * a) ^ N ≤ twoPowInv N := by
      rw [← rt_half_pow_eq]; exact rt_rat_pow_le_pow ha2_nn (by grind) N
    have h2 : (b - a) * (a * a) ^ N / (1 + a * a) ≤ (b - a) * twoPowInv N / 1 :=
      Rat.le_trans
        (rt_rat_div_le_div_right (Rat.mul_le_mul_of_nonneg_left h1 hdx) (Rat.le_of_lt hpos))
        (rt_rat_div_le_div_left (a := (b - a) * twoPowInv N)
          (Rat.mul_nonneg hdx (rt_twoPowInv_nonneg N)) (by decide) (by grind))
    grind
  have hsum_diff : ∀ N : Nat,
      ((rtAtanSum b N - rtAtanSum a N) -
        (b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N).abs ≤
        2 * (b - a) * (b - a) := fun N => by
    have hrew : (rtAtanSum b N - rtAtanSum a N) -
        (b - a) * ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) * a ^ (2 * k)) N =
        ratSum (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) *
          ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) -
            (b - a) * a ^ (2 * k))) N := by
      unfold rtAtanSum; rw [← rt_ratSum_sub, ← rt_ratSum_scale, ← rt_ratSum_sub]
      apply rt_ratSum_congr; intro k _; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hrew]
    have habs := rt_ratSum_abs_le
      (fun k => (if k % 2 = 1 then (-1 : Rat) else 1) *
        ((b ^ (2 * k + 1) - a ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat) - (b - a) * a ^ (2 * k)))
      (fun k => (2 * (b - a) * (b - a)) * twoPowInv (k + 1)) N fun k _ => by
        rw [rt_rat_abs_mul]
        have hs : (if k % 2 = 1 then (-1 : Rat) else 1).abs = 1 := by split <;> decide
        rw [hs, Rat.one_mul]; exact rt_pow_diff_quad_err ha hb hab k
    rw [rt_ratSum_scale, rt_ratSum_twoPowInv_succ] at habs
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hdx) hdx
    have hle1 : 1 - twoPowInv N ≤ 1 := by have := rt_twoPowInv_nonneg N; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hle1 hnn
    rw [Rat.mul_one] at h2; exact Rat.le_trans habs h2
  have happroxA := hR.cAtanHalf_ofRat_approx ha
  have happroxB := hR.cAtanHalf_ofRat_approx hb
  let C : Rat := 4 + (b - a)
  have hCnn : 0 ≤ C := by dsimp only [C]; grind
  have hstepN : ∀ N : Nat,
      CReal.ofRat (-(2 * (b - a) * (b - a) + C * twoPowInv N)) ≤
        (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 + a * a)) ∧
      (cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)) -
          CReal.ofRat ((b - a) / (1 + a * a)) ≤
        CReal.ofRat (2 * (b - a) * (b - a) + C * twoPowInv N) := fun N => by
    have hA := happroxA N; have hB := happroxB N; dsimp only at hA hB
    have hd1 := rt_rat_abs_le_iff.mp (hsum_diff N)
    have hd2 := rt_rat_abs_le_iff.mp (hgeom_err N)
    have htot1 : -(2 * (b - a) * (b - a) + C * twoPowInv N) ≤
        ((rtAtanSum b N - 2 * twoPowInv N) - (rtAtanSum a N + 2 * twoPowInv N)) -
          (b - a) / (1 + a * a) := by dsimp only [C]; grind
    have htot2 : ((rtAtanSum b N + 2 * twoPowInv N) - (rtAtanSum a N - 2 * twoPowInv N)) -
          (b - a) / (1 + a * a) ≤
        2 * (b - a) * (b - a) + C * twoPowInv N := by dsimp only [C]; grind
    have hc1 := (CReal.ofRat_le_iff _ _).mpr htot1
    have hc2 := (CReal.ofRat_le_iff _ _).mpr htot2
    rw [CReal.ofRat_sub, CReal.ofRat_sub] at hc1 hc2
    have hba1 : CReal.ofRat (rtAtanSum b N - 2 * twoPowInv N) -
        CReal.ofRat (rtAtanSum a N + 2 * twoPowInv N) ≤
        cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a) := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact CReal.le_trans (CReal.add_le_add_right _ hB.1)
        (CReal.add_le_add_left _ (CReal.neg_le_neg hA.2))
    have hba2 : cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a) ≤
        CReal.ofRat (rtAtanSum b N + 2 * twoPowInv N) -
        CReal.ofRat (rtAtanSum a N - 2 * twoPowInv N) := by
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

private theorem rt_cSqrt_one_add_sq_bounds (u : CReal)
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    1 ≤ cSqrt (1 + u * u) ∧ cSqrt (1 + u * u) ≤ CReal.ofRat 2 := by
  have hsq_nn := CReal.sq_nonneg u
  have hge1 := rt_cSqrt_ge_one (show 1 ≤ 1 + u * u by grind)
  have hu2 : u * u ≤ 1 := by
    have hlo : -(1 : CReal) ≤ u := by
      have := (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)
      rw [CReal.ofRat_neg, CReal.ofRat_one] at this; exact CReal.le_trans this h1
    have hhi : u ≤ 1 := CReal.le_trans h2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind))
    have hm := rt_creal_mul_abs_bound (u := u) (v := u) (Bu := 1) (Bv := 1) ⟨hlo, hhi⟩ ⟨hlo, hhi⟩
    rw [CReal.mul_one] at hm; exact hm.2
  have hle4 : 1 + u * u ≤ CReal.ofRat 2 * CReal.ofRat 2 := by
    have h4 : (2 : CReal) ≤ CReal.ofRat 2 * CReal.ofRat 2 := by
      rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff 2 (2 * 2)).mpr (by grind)
    grind
  have hle2 : cSqrt (1 + u * u) ≤ CReal.ofRat 2 := by
    have := rt_cSqrt_mono (by grind : 0 ≤ 1 + u * u) hle4
    have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
    have h4 : cSqrt (CReal.ofRat 2 * CReal.ofRat 2) = CReal.ofRat 2 :=
      CReal.eq_of_sq_eq (cSqrt_nonneg _) h2nn (cSqrt_mul_self (CReal.mul_nonneg h2nn h2nn))
    rwa [h4] at this
  exact ⟨hge1, hle2⟩

private theorem rt_cSqrt_one_add_sq_inv_lip {a b : CReal} {δ : Rat} (_hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    -CReal.ofRat δ ≤ (cSqrt (1 + a * a))⁻¹ - (cSqrt (1 + b * b))⁻¹ ∧
    (cSqrt (1 + a * a))⁻¹ - (cSqrt (1 + b * b))⁻¹ ≤ CReal.ofRat δ := by
  let sa := cSqrt (1 + a * a); let sb := cSqrt (1 + b * b)
  have hsa := rt_cSqrt_one_add_sq_bounds a ha1 ha2
  have hsb := rt_cSqrt_one_add_sq_bounds b hb1 hb2
  have hsa_pos : (0 : CReal) < sa := by grind
  have hsb_pos : (0 : CReal) < sb := by grind
  have hdiff_s : sb - sa = (b - a) * (a + b) / (sa + sb) := by
    have hden : sa + sb ≠ 0 := by grind
    have hsqa : sa * sa = 1 + a * a := cSqrt_mul_self (by have := CReal.sq_nonneg a; grind)
    have hsqb : sb * sb = 1 + b * b := cSqrt_mul_self (by have := CReal.sq_nonneg b; grind)
    have h1 : (sb - sa) * (sa + sb) = (b - a) * (a + b) := by grind
    grind
  have hinv_diff : sa⁻¹ - sb⁻¹ = (sb - sa) * (sa * sb)⁻¹ := by
    have h1 : sa ≠ 0 := hsa_pos.2.symm; have h2 : sb ≠ 0 := hsb_pos.2.symm
    have h3 : sa * sb ≠ 0 := by intro h0; rcases CReal.mul_eq_zero_iff.mp h0 with h | h <;> grind
    have hm : (sa⁻¹ - sb⁻¹) * (sa * sb) = sb - sa := by grind
    have h4 := congrArg (· * (sa * sb)⁻¹) hm
    rw [CReal.mul_assoc, CReal.mul_inv_cancel h3, CReal.mul_one] at h4; exact h4
  have hden_ge1 : 1 ≤ sa * sb := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hsb.1 (show 0 ≤ sa by grind)
    rw [CReal.mul_one] at h1; exact CReal.le_trans hsa.1 h1
  have hinv_le1 : (0 : CReal) ≤ (sa * sb)⁻¹ ∧ (sa * sb)⁻¹ ≤ 1 := by
    have hp : (0 : CReal) < sa * sb := by grind
    have hi := rt_creal_inv_pos hp
    have h1 := CReal.mul_le_mul_of_nonneg_right hden_ge1 hi.1
    rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1
    exact ⟨hi.1, h1⟩
  have hsum_inv : (0 : CReal) ≤ (sa + sb)⁻¹ ∧ (sa + sb)⁻¹ ≤ 1 := by
    have hp : (0 : CReal) < sa + sb := by grind
    have hi := rt_creal_inv_pos hp
    have h1 := CReal.mul_le_mul_of_nonneg_right (show 1 ≤ sa + sb by grind) hi.1
    rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1
    exact ⟨hi.1, h1⟩
  have hba_ab := rt_creal_mul_abs_bound (u := b - a) (v := a + b) (Bu := CReal.ofRat δ) (Bv := 1)
    ⟨by have := CReal.neg_le_neg hxy.2; grind,
     by have := CReal.neg_le_neg hxy.1; rw [CReal.ofRat_neg, CReal.neg_neg] at this; grind⟩
    ⟨by have hsum : CReal.ofRat (-(1 / 2)) + CReal.ofRat (-(1 / 2)) = -1 := by
          rw [← CReal.ofRat_add, ← CReal.ofRat_one, ← CReal.ofRat_neg]; congr 1; grind
        rw [← hsum]
        exact CReal.le_trans (CReal.add_le_add_right _ ha1) (CReal.add_le_add_left _ hb1),
     by have hsum : CReal.ofRat (1 / 2) + CReal.ofRat (1 / 2) = 1 := by
          rw [← CReal.ofRat_add, ← CReal.ofRat_one]; congr 1; grind
        rw [← hsum]
        exact CReal.le_trans (CReal.add_le_add_right _ ha2) (CReal.add_le_add_left _ hb2)⟩
  rw [CReal.mul_one] at hba_ab
  have hsd := rt_creal_mul_abs_bound (u := (b - a) * (a + b)) (v := (sa + sb)⁻¹)
    (Bu := CReal.ofRat δ) (Bv := 1) hba_ab ⟨by grind, hsum_inv.2⟩
  rw [CReal.mul_one, ← CReal.div_eq_mul_inv, ← hdiff_s] at hsd
  have hfin := rt_creal_mul_abs_bound hsd (Bv := 1) ⟨by grind, hinv_le1.2⟩
  rw [CReal.mul_one, ← hinv_diff] at hfin; exact hfin

private theorem rt_atanHalf_rot_quad (hR : RealRefSpec) :
    let R : CReal → CReal :=
    fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    let I : CReal → CReal :=
    fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
    ∀ a b : Rat, -(1 / 2 : Rat) ≤ a → a ≤ b → b ≤ 1 / 2 →
      (CReal.ofRat (-(200 * (b - a) * (b - a))) ≤ R (CReal.ofRat b) - R (CReal.ofRat a) ∧
       R (CReal.ofRat b) - R (CReal.ofRat a) ≤ CReal.ofRat (200 * (b - a) * (b - a))) ∧
      (CReal.ofRat (-(200 * (b - a) * (b - a))) ≤ I (CReal.ofRat b) - I (CReal.ofRat a) ∧
       I (CReal.ofRat b) - I (CReal.ofRat a) ≤ CReal.ofRat (200 * (b - a) * (b - a))) := by
  dsimp only
  let R : CReal → CReal :=
    fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  let I : CReal → CReal :=
    fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  intro a b ha1 hab hb2
  have ha : a.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨ha1, by grind⟩
  have hb : b.abs ≤ 1 / 2 := rt_rat_abs_le_iff.mpr ⟨by grind, hb2⟩
  let h : Rat := b - a
  have hh0 : 0 ≤ h := by dsimp only [h]; grind
  have hh1 : h ≤ 1 := by dsimp only [h]; grind
  have hh2_nn : 0 ≤ h * h := Rat.mul_nonneg hh0 hh0
  let Δ : CReal := cAtanHalf (CReal.ofRat b) - cAtanHalf (CReal.ofRat a)
  let d : Rat := h / (1 + a * a)
  have ha2_nn : 0 ≤ a * a := by
    by_cases h0 : 0 ≤ a
    · exact Rat.mul_nonneg h0 h0
    · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
  have hd_bnd : 0 ≤ d ∧ d ≤ h := by
    dsimp only [d]
    have hpos : 0 < 1 + a * a := by grind
    have h1 := rt_rat_div_le_div_left (a := h) hh0 (by decide) (by grind : (1 : Rat) ≤ 1 + a * a)
    exact ⟨(by rw [Rat.div_def]; exact Rat.mul_nonneg hh0 (Rat.le_of_lt (Rat.inv_pos.mpr hpos))),
      by grind⟩
  have hΔlip : -CReal.ofRat (2 * h) ≤ Δ ∧ Δ ≤ CReal.ofRat (2 * h) := by
    have hl := hR.cAtanHalf_lip (x := CReal.ofRat b) (y := CReal.ofRat a) (δ := h) hh0
      ⟨by dsimp only [h]; grind, by dsimp only [h]; grind⟩
    dsimp only [Δ]; exact ⟨by rw [← CReal.ofRat_neg]; exact hl.1, hl.2⟩
  have hΔsq : Δ * Δ ≤ CReal.ofRat (4 * h * h) := by
    have hm := rt_creal_mul_abs_bound hΔlip hΔlip
    have heq : CReal.ofRat (2 * h) * CReal.ofRat (2 * h) = CReal.ofRat (4 * h * h) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    rw [heq] at hm; exact hm.2
  let ec : CReal := cCos Δ - 1
  let es : CReal := cSin Δ - CReal.ofRat d
  have hec : -CReal.ofRat (4 * h * h) ≤ ec ∧ ec ≤ CReal.ofRat (4 * h * h) := by
    have hq := rt_cCos_sub_one_quad hR Δ; dsimp only [ec]; exact ⟨by grind, by grind⟩
  have hes : -CReal.ofRat (10 * h * h) ≤ es ∧ es ≤ CReal.ofRat (10 * h * h) := by
    have hq := rt_cSin_sub_self_quad hR Δ
    have hinc := rt_cAtanHalf_inc_quad hR ha hb hab
    have h2Δ : CReal.ofRat 2 * (Δ * Δ) ≤ CReal.ofRat (8 * h * h) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hΔsq ((CReal.ofRat_le_iff 0 2).mpr (by decide))
      have heq : CReal.ofRat 2 * CReal.ofRat (4 * h * h) = CReal.ofRat (8 * h * h) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rwa [heq] at h1
    have hsp : es = (cSin Δ - Δ) + (Δ - CReal.ofRat d) := by dsimp only [es]; grind
    have hsum : CReal.ofRat (8 * h * h) + CReal.ofRat (2 * h * h) = CReal.ofRat (10 * h * h) := by
      rw [← CReal.ofRat_add]; congr 1; grind
    have hnsum : -CReal.ofRat (8 * h * h) + CReal.ofRat (-(2 * h * h)) =
        -CReal.ofRat (10 * h * h) := by
      rw [← CReal.ofRat_neg, ← CReal.ofRat_add, ← CReal.ofRat_neg]; congr 1; grind
    have hq1 : -CReal.ofRat (8 * h * h) ≤ cSin Δ - Δ := CReal.le_trans (CReal.neg_le_neg h2Δ) hq.1
    have hq2 : cSin Δ - Δ ≤ CReal.ofRat (8 * h * h) := CReal.le_trans hq.2 h2Δ
    rw [hsp]
    exact ⟨by rw [← hnsum]; exact CReal.le_trans (CReal.add_le_add_right _ hq1)
                (CReal.add_le_add_left _ hinc.1),
           by rw [← hsum]; exact CReal.le_trans (CReal.add_le_add_right _ hq2)
                (CReal.add_le_add_left _ hinc.2)⟩
  let sa : CReal := cSqrt (1 + CReal.ofRat a * CReal.ofRat a)
  let sb : CReal := cSqrt (1 + CReal.ofRat b * CReal.ofRat b)
  have hsa := rt_cSqrt_one_add_sq_bounds (CReal.ofRat a) ((CReal.ofRat_le_iff _ _).mpr ha1)
    ((CReal.ofRat_le_iff _ _).mpr (by grind))
  have hsb := rt_cSqrt_one_add_sq_bounds (CReal.ofRat b) ((CReal.ofRat_le_iff _ _).mpr (by grind))
    ((CReal.ofRat_le_iff _ _).mpr hb2)
  have hsa_pos : (0 : CReal) < sa := by grind
  have hsb_pos : (0 : CReal) < sb := by grind
  let r : CReal := sa / sb
  have hr_bnd : CReal.ofRat (1 / 2) ≤ r ∧ r ≤ CReal.ofRat 2 := by
    have hinv := rt_creal_inv_pos hsb_pos
    have hlo : CReal.ofRat (1 / 2) * sb ≤ sa := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hsb.2
        ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind))
      have h12 : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [h12] at h1; exact CReal.le_trans h1 hsa.1
    have hhi : sa ≤ CReal.ofRat 2 * sb := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hsb.1 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
      rw [CReal.mul_one] at h1; exact CReal.le_trans hsa.2 h1
    have h1 := CReal.mul_le_mul_of_nonneg_right hlo hinv.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hhi hinv.1
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hsb_pos.2.symm, CReal.mul_one,
      ← CReal.div_eq_mul_inv] at h1 h2
    exact ⟨h1, h2⟩
  let er : CReal := r - CReal.ofRat (1 - a * d)
  have her : -CReal.ofRat (4 * h * h) ≤ er ∧ er ≤ CReal.ofRat (4 * h * h) := by
    have hsqa : sa * sa = CReal.ofRat (1 + a * a) := by
      dsimp only [sa]
      rw [cSqrt_mul_self (by have := CReal.sq_nonneg (CReal.ofRat a); grind)]; grind
    have hsqb : sb * sb = CReal.ofRat (1 + b * b) := by
      dsimp only [sb]
      rw [cSqrt_mul_self (by have := CReal.sq_nonneg (CReal.ofRat b); grind)]; grind
    have hr2 : r * r = CReal.ofRat ((1 + a * a) / (1 + b * b)) := by
      dsimp only [r]; have hne : sb ≠ 0 := hsb_pos.2.symm
      have hne2 : sb * sb ≠ 0 := by
        intro h0; rcases CReal.mul_eq_zero_iff.mp h0 with h | h <;> grind
      rw [CReal.ofRat_div, ← hsqa, ← hsqb]; grind
    have hdiff_sq : (1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d) =
        h * h * (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h) /
          ((1 + b * b) * (1 + a * a) * (1 + a * a)) := by
      have hb_eq : b = a + h := by dsimp only [h]; grind
      have hb2_nn : 0 ≤ b * b := by
        by_cases h0 : 0 ≤ b
        · exact Rat.mul_nonneg h0 h0
        · have := Rat.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -b by grind); grind
      have hne1 : 1 + a * a ≠ 0 := by grind
      have hne2 : 1 + b * b ≠ 0 := by grind
      dsimp only [d]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_mul_rev]
      have c1 := Rat.mul_inv_cancel (1 + a * a) hne1
      have c2 := Rat.mul_inv_cancel (1 + b * b) hne2
      rw [hb_eq] at hne2 c2 ⊢; grind
    have hpoly_abs : (2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h).abs ≤ 4 := by
      have ha1' : -(1 / 2 : Rat) ≤ a ∧ a ≤ 1 / 2 := rt_rat_abs_le_iff.mp ha
      have ha2_le : a * a ≤ 1 / 4 := by
        have h1 := Rat.mul_le_mul_of_nonneg_left ha (Rat.abs_nonneg (x := a))
        have h2 := Rat.mul_le_mul_of_nonneg_right ha (show (0 : Rat) ≤ 1 / 2 by grind)
        rw [← rt_rat_abs_mul, Rat.abs_of_nonneg ha2_nn] at h1; grind
      have ha4_le : a * a * (a * a) ≤ 1 / 16 := by
        have h1 := Rat.mul_le_mul_of_nonneg_left ha2_le ha2_nn
        have h2 := Rat.mul_le_mul_of_nonneg_right ha2_le (show (0 : Rat) ≤ 1 / 4 by grind); grind
      have hah : -h ≤ 2 * a * h ∧ 2 * a * h ≤ h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right (show -1 ≤ 2 * a by grind) hh0
        have h2 := Rat.mul_le_mul_of_nonneg_right (show 2 * a ≤ 1 by grind) hh0; grind
      have ha2h2 : 0 ≤ a * a * h * h ∧ a * a * h * h ≤ 1 / 4 := by
        have h1 := Rat.mul_le_mul_of_nonneg_left (show h * h ≤ 1 by
          have := Rat.mul_le_mul_of_nonneg_left hh1 hh0; grind) ha2_nn
        exact ⟨Rat.mul_nonneg (Rat.mul_nonneg ha2_nn hh0) hh0, by grind⟩
      have ha4_nn : 0 ≤ a * a * (a * a) := Rat.mul_nonneg ha2_nn ha2_nn
      have hpoly_eq : 2 * a * a * a * a + a * a - 1 + 2 * a * h - a * a * h * h =
          2 * (a * a * (a * a)) + a * a - 1 + 2 * a * h - a * a * h * h := by grind
      rw [hpoly_eq, rt_rat_abs_le_iff]; grind
    have hden_ge1 : (1 : Rat) ≤ (1 + b * b) * (1 + a * a) * (1 + a * a) := by
      have hb2_nn : 0 ≤ b * b := by
        by_cases h0 : 0 ≤ b
        · exact Rat.mul_nonneg h0 h0
        · have := Rat.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -b by grind); grind
      have h1 : (1 : Rat) ≤ (1 + b * b) * (1 + a * a) := by
        have h := Rat.mul_le_mul_of_nonneg_left (c := 1 + b * b)
          (show (1 : Rat) ≤ 1 + a * a by grind) (by grind)
        rw [Rat.mul_one] at h; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left (c := (1 + b * b) * (1 + a * a))
        (show (1 : Rat) ≤ 1 + a * a by grind) (by grind)
      rw [Rat.mul_one] at h2; grind
    have hsq_abs : ((1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d)).abs ≤ 4 * h * h := by
      rw [hdiff_sq, rt_rat_abs_div_pos (by grind), rt_rat_abs_mul, Rat.abs_of_nonneg hh2_nn]
      have hnum := Rat.mul_le_mul_of_nonneg_left hpoly_abs hh2_nn
      have hdiv := Rat.le_trans
        (rt_rat_div_le_div_right hnum (by grind))
        (rt_rat_div_le_div_left (a := h * h * 4) (Rat.mul_nonneg hh2_nn (by decide))
          (by decide) hden_ge1)
      grind
    have hsum_ge1 : 1 ≤ r + CReal.ofRat (1 - a * d) := by
      have had : -(1 / 2 : Rat) ≤ a * d ∧ a * d ≤ 1 / 2 := by
        have h1 := Rat.mul_le_mul_of_nonneg_right (rt_rat_abs_le_iff.mp ha).1 hd_bnd.1
        have h2 := Rat.mul_le_mul_of_nonneg_right (rt_rat_abs_le_iff.mp ha).2 hd_bnd.1
        grind
      have h1m : CReal.ofRat (1 / 2) ≤ CReal.ofRat (1 - a * d) :=
        (CReal.ofRat_le_iff _ _).mpr (by grind)
      have h12 : CReal.ofRat (1 / 2) + CReal.ofRat (1 / 2) = 1 := by
        rw [← CReal.ofRat_add, ← CReal.ofRat_one]; congr 1; grind
      rw [← h12]
      exact CReal.le_trans (CReal.add_le_add_right _ hr_bnd.1) (CReal.add_le_add_left _ h1m)
    have hinv_le1 : (0 : CReal) ≤ (r + CReal.ofRat (1 - a * d))⁻¹ ∧
        (r + CReal.ofRat (1 - a * d))⁻¹ ≤ 1 := by
      have hp : (0 : CReal) < r + CReal.ofRat (1 - a * d) := by grind
      have hi := rt_creal_inv_pos hp
      have h1 := CReal.mul_le_mul_of_nonneg_right hsum_ge1 hi.1
      rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1; exact ⟨hi.1, h1⟩
    have her_eq : er = (r * r - CReal.ofRat (1 - a * d) * CReal.ofRat (1 - a * d)) *
        (r + CReal.ofRat (1 - a * d))⁻¹ := by
      dsimp only [er]
      have hne : r + CReal.ofRat (1 - a * d) ≠ 0 := by grind
      have hm : (r - CReal.ofRat (1 - a * d)) * (r + CReal.ofRat (1 - a * d)) =
          r * r - CReal.ofRat (1 - a * d) * CReal.ofRat (1 - a * d) := by grind
      have h1 := congrArg (· * (r + CReal.ofRat (1 - a * d))⁻¹) hm
      rw [CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one] at h1; exact h1
    rw [her_eq, hr2, ← CReal.ofRat_mul, ← CReal.ofRat_sub]
    have h1 := rt_rat_abs_le_iff.mp hsq_abs
    have hm := rt_creal_mul_abs_bound
      (u := CReal.ofRat ((1 + a * a) / (1 + b * b) - (1 - a * d) * (1 - a * d)))
      (v := (r + CReal.ofRat (1 - a * d))⁻¹) (Bu := CReal.ofRat (4 * h * h)) (Bv := 1)
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr h1.1,
       (CReal.ofRat_le_iff _ _).mpr h1.2⟩ ⟨by grind, hinv_le1.2⟩
    rwa [CReal.mul_one] at hm
  let dx : CReal := (cCos Δ + CReal.ofRat b * cSin Δ) / sb - 1 / sa
  let dy : CReal := (CReal.ofRat b * cCos Δ - cSin Δ) / sb - CReal.ofRat a / sa
  have hcs_bnd : -CReal.ofRat 2 ≤ cCos Δ + CReal.ofRat b * cSin Δ ∧
      cCos Δ + CReal.ofRat b * cSin Δ ≤ CReal.ofRat 2 := by
    have hc := rt_cCos_bounds hR Δ; have hs := rt_cSin_bounds hR Δ
    have hm := rt_creal_mul_abs_bound (u := CReal.ofRat b) (v := cSin Δ) (Bu := 1) (Bv := 1)
      ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    rw [CReal.mul_one] at hm; exact ⟨by grind, by grind⟩
  have hsc_bnd : -CReal.ofRat 2 ≤ CReal.ofRat b * cCos Δ - cSin Δ ∧
      CReal.ofRat b * cCos Δ - cSin Δ ≤ CReal.ofRat 2 := by
    have hc := rt_cCos_bounds hR Δ; have hs := rt_cSin_bounds hR Δ
    have hm := rt_creal_mul_abs_bound (u := CReal.ofRat b) (v := cCos Δ) (Bu := 1) (Bv := 1)
      ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    rw [CReal.mul_one] at hm; exact ⟨by grind, by grind⟩
  have h1mad_bnd : -CReal.ofRat 2 ≤ CReal.ofRat (1 - a * d) ∧
      CReal.ofRat (1 - a * d) ≤ CReal.ofRat 2 := by
    have had : -(1 / 2 : Rat) ≤ a * d ∧ a * d ≤ 1 / 2 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (rt_rat_abs_le_iff.mp ha).1 hd_bnd.1
      have h2 := Rat.mul_le_mul_of_nonneg_right (rt_rat_abs_le_iff.mp ha).2 hd_bnd.1; grind
    exact ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (by grind),
           (CReal.ofRat_le_iff _ _).mpr (by grind)⟩
  have hsa_inv : (0 : CReal) ≤ sa⁻¹ ∧ sa⁻¹ ≤ 1 := by
    have hi := rt_creal_inv_pos hsa_pos
    have h1 := CReal.mul_le_mul_of_nonneg_right hsa.1 hi.1
    rw [CReal.one_mul, CReal.mul_inv_cancel hsa_pos.2.symm] at h1; exact ⟨hi.1, h1⟩
  have hb_unit : -(1 : CReal) ≤ CReal.ofRat b ∧ CReal.ofRat b ≤ 1 := by
    have h1 := (CReal.ofRat_le_iff (-1) b).mpr (by have := (rt_rat_abs_le_iff.mp hb).1; grind)
    rw [CReal.ofRat_neg, CReal.ofRat_one] at h1
    exact ⟨h1, (CReal.ofRat_le_iff b 1).mpr (by have := (rt_rat_abs_le_iff.mp hb).2; grind)⟩
  have h14 : CReal.ofRat (4 * h * h) + CReal.ofRat (10 * h * h) = CReal.ofRat (14 * h * h) := by
    rw [← CReal.ofRat_add]; congr 1; grind
  have hdx_bnd : -CReal.ofRat (50 * h * h) ≤ dx ∧ dx ≤ CReal.ofRat (50 * h * h) := by
    have hdx_eq : dx = ((cCos Δ + CReal.ofRat b * cSin Δ) * r - 1) * sa⁻¹ := by
      dsimp only [dx, r]; have h1 : sa ≠ 0 := hsa_pos.2.symm; have h2 : sb ≠ 0 := hsb_pos.2.symm
      grind
    have hrem_eq : (cCos Δ + CReal.ofRat b * cSin Δ) * r - 1 =
        CReal.ofRat (h * d - a * a * d * d - a * h * d * d) +
        (cCos Δ + CReal.ofRat b * cSin Δ) * er +
        (ec + CReal.ofRat b * es) * CReal.ofRat (1 - a * d) := by
      have hba : b = a + h := by dsimp only [h]; grind
      have h1 : (1 + b * d) * (1 - a * d) - 1 = h * d - a * a * d * d - a * h * d * d := by
        rw [hba]; grind
      have h1c : CReal.ofRat (h * d - a * a * d * d - a * h * d * d) =
          (1 + CReal.ofRat b * CReal.ofRat d) * CReal.ofRat (1 - a * d) - 1 := by
        rw [← h1, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_add,
          CReal.ofRat_mul, CReal.ofRat_one]
      have hcc : cCos Δ = 1 + ec := by dsimp only [ec]; grind
      have hss : cSin Δ = CReal.ofRat d + es := by dsimp only [es]; grind
      have hrr : r = CReal.ofRat (1 - a * d) + er := by dsimp only [er]; grind
      rw [h1c]; conv => lhs; rw [hrr]
      have hfac : (cCos Δ + CReal.ofRat b * cSin Δ) =
          (1 + CReal.ofRat b * CReal.ofRat d) + (ec + CReal.ofRat b * es) := by
        rw [hcc, hss]; grind
      grind
    have hrat_poly : -(3 * h * h) ≤ h * d - a * a * d * d - a * h * d * d ∧
        h * d - a * a * d * d - a * h * d * d ≤ 3 * h * h := by
      have hhd : 0 ≤ h * d ∧ h * d ≤ h * h :=
        ⟨Rat.mul_nonneg hh0 hd_bnd.1, Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hh0⟩
      have hdd : 0 ≤ d * d ∧ d * d ≤ h * h :=
        ⟨Rat.mul_nonneg hd_bnd.1 hd_bnd.1,
         Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hd_bnd.1)
           (Rat.mul_le_mul_of_nonneg_right hd_bnd.2 hh0)⟩
      have ha2_le : a * a ≤ 1 := by
        have h1 := Rat.mul_le_mul_of_nonneg_left ha (Rat.abs_nonneg (x := a))
        have h2 := Rat.mul_le_mul_of_nonneg_right ha (show (0 : Rat) ≤ 1 / 2 by grind)
        rw [← rt_rat_abs_mul, Rat.abs_of_nonneg ha2_nn] at h1; grind
      have ha2d2 : 0 ≤ a * a * d * d ∧ a * a * d * d ≤ h * h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right ha2_le hdd.1
        have h2 := Rat.mul_le_mul_of_nonneg_left hdd.2 (by decide : (0 : Rat) ≤ 1)
        exact ⟨Rat.mul_nonneg (Rat.mul_nonneg ha2_nn hd_bnd.1) hd_bnd.1, by grind⟩
      have hahd2 : -(h * h) ≤ a * h * d * d ∧ a * h * d * d ≤ h * h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (show -1 ≤ a by have := (rt_rat_abs_le_iff.mp ha).1; grind) (Rat.mul_nonneg hh0 hdd.1)
        have h2 := Rat.mul_le_mul_of_nonneg_right
          (show a ≤ 1 by have := (rt_rat_abs_le_iff.mp ha).2; grind) (Rat.mul_nonneg hh0 hdd.1)
        have h3 := Rat.mul_le_mul_of_nonneg_right hh1 hdd.1
        grind
      grind
    have hm1 := rt_creal_mul_abs_bound hcs_bnd her
    have hm_bes := rt_creal_mul_abs_bound (u := CReal.ofRat b) (v := es) (Bu := 1)
      (Bv := CReal.ofRat (10 * h * h)) hb_unit hes
    rw [CReal.one_mul] at hm_bes
    have hm2 := rt_creal_mul_abs_bound (u := ec + CReal.ofRat b * es)
      (v := CReal.ofRat (1 - a * d)) (Bu := CReal.ofRat (14 * h * h)) (Bv := CReal.ofRat 2)
      ⟨by rw [← h14, CReal.neg_add]; exact CReal.le_trans (CReal.add_le_add_right _ hec.1)
            (CReal.add_le_add_left _ hm_bes.1),
       by rw [← h14]; exact CReal.le_trans (CReal.add_le_add_right _ hec.2)
            (CReal.add_le_add_left _ hm_bes.2)⟩ h1mad_bnd
    have htot : -CReal.ofRat (50 * h * h) ≤ (cCos Δ + CReal.ofRat b * cSin Δ) * r - 1 ∧
        (cCos Δ + CReal.ofRat b * cSin Δ) * r - 1 ≤ CReal.ofRat (50 * h * h) := by
      rw [hrem_eq]
      have hp1 := (CReal.ofRat_le_iff _ _).mpr hrat_poly.1
      have hp2 := (CReal.ofRat_le_iff _ _).mpr hrat_poly.2
      have hsum : CReal.ofRat (3 * h * h) + CReal.ofRat 2 * CReal.ofRat (4 * h * h) +
          CReal.ofRat (14 * h * h) * CReal.ofRat 2 ≤ CReal.ofRat (50 * h * h) := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
        exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact ⟨by grind, by grind⟩
    rw [hdx_eq]
    have hfin := rt_creal_mul_abs_bound htot (Bv := 1) ⟨by grind, hsa_inv.2⟩
    rwa [CReal.mul_one] at hfin
  have hdy_bnd : -CReal.ofRat (50 * h * h) ≤ dy ∧ dy ≤ CReal.ofRat (50 * h * h) := by
    have hdy_eq : dy = ((CReal.ofRat b * cCos Δ - cSin Δ) * r - CReal.ofRat a) * sa⁻¹ := by
      dsimp only [dy, r]; have h1 : sa ≠ 0 := hsa_pos.2.symm; have h2 : sb ≠ 0 := hsb_pos.2.symm
      grind
    have hrem_eq : (CReal.ofRat b * cCos Δ - cSin Δ) * r - CReal.ofRat a =
        CReal.ofRat (a * d * d - a * h * d) +
        (CReal.ofRat b * cCos Δ - cSin Δ) * er +
        (CReal.ofRat b * ec - es) * CReal.ofRat (1 - a * d) := by
      have hba : b = a + h := by dsimp only [h]; grind
      have hd_mul : d * (1 + a * a) = h := by
        dsimp only [d]; exact Rat.div_mul_cancel (by grind : 1 + a * a ≠ 0)
      have h1 : (b - d) * (1 - a * d) - a = a * d * d - a * h * d := by rw [hba]; grind
      have h1c : CReal.ofRat (a * d * d - a * h * d) =
          (CReal.ofRat b - CReal.ofRat d) * CReal.ofRat (1 - a * d) - CReal.ofRat a := by
        rw [← h1, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_sub]
      have hcc : cCos Δ = 1 + ec := by dsimp only [ec]; grind
      have hss : cSin Δ = CReal.ofRat d + es := by dsimp only [es]; grind
      have hrr : r = CReal.ofRat (1 - a * d) + er := by dsimp only [er]; grind
      rw [h1c]; conv => lhs; rw [hrr]
      have hfac : (CReal.ofRat b * cCos Δ - cSin Δ) =
          (CReal.ofRat b - CReal.ofRat d) + (CReal.ofRat b * ec - es) := by
        rw [hcc, hss]; grind
      grind
    have hrat_poly : -(2 * h * h) ≤ a * d * d - a * h * d ∧
        a * d * d - a * h * d ≤ 2 * h * h := by
      have hhd : 0 ≤ h * d ∧ h * d ≤ h * h :=
        ⟨Rat.mul_nonneg hh0 hd_bnd.1, Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hh0⟩
      have hdd : 0 ≤ d * d ∧ d * d ≤ h * h :=
        ⟨Rat.mul_nonneg hd_bnd.1 hd_bnd.1,
         Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hd_bnd.2 hd_bnd.1)
           (Rat.mul_le_mul_of_nonneg_right hd_bnd.2 hh0)⟩
      have hadd : -(h * h) ≤ a * d * d ∧ a * d * d ≤ h * h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (show -1 ≤ a by have := (rt_rat_abs_le_iff.mp ha).1; grind) hdd.1
        have h2 := Rat.mul_le_mul_of_nonneg_right
          (show a ≤ 1 by have := (rt_rat_abs_le_iff.mp ha).2; grind) hdd.1
        grind
      have hahd : -(h * h) ≤ a * h * d ∧ a * h * d ≤ h * h := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (show -1 ≤ a by have := (rt_rat_abs_le_iff.mp ha).1; grind) hhd.1
        have h2 := Rat.mul_le_mul_of_nonneg_right
          (show a ≤ 1 by have := (rt_rat_abs_le_iff.mp ha).2; grind) hhd.1
        grind
      grind
    have hm1 := rt_creal_mul_abs_bound hsc_bnd her
    have hm_bec := rt_creal_mul_abs_bound (u := CReal.ofRat b) (v := ec) (Bu := 1)
      (Bv := CReal.ofRat (4 * h * h)) hb_unit hec
    rw [CReal.one_mul] at hm_bec
    have hm2 := rt_creal_mul_abs_bound (u := CReal.ofRat b * ec - es)
      (v := CReal.ofRat (1 - a * d)) (Bu := CReal.ofRat (14 * h * h)) (Bv := CReal.ofRat 2)
      ⟨by rw [← h14, CReal.neg_add, CReal.sub_eq_add_neg]
          exact CReal.le_trans (CReal.add_le_add_right _ hm_bec.1)
            (CReal.add_le_add_left _ (CReal.neg_le_neg hes.2)),
       by rw [← h14, CReal.sub_eq_add_neg]
          exact CReal.le_trans (CReal.add_le_add_right _ hm_bec.2)
            (CReal.add_le_add_left _
              (by have := CReal.neg_le_neg hes.1; rwa [CReal.neg_neg] at this))⟩
      h1mad_bnd
    have htot : -CReal.ofRat (50 * h * h) ≤ (CReal.ofRat b * cCos Δ - cSin Δ) * r - CReal.ofRat a ∧
        (CReal.ofRat b * cCos Δ - cSin Δ) * r - CReal.ofRat a ≤ CReal.ofRat (50 * h * h) := by
      rw [hrem_eq]
      have hp1 := (CReal.ofRat_le_iff _ _).mpr hrat_poly.1
      have hp2 := (CReal.ofRat_le_iff _ _).mpr hrat_poly.2
      have hsum : CReal.ofRat (2 * h * h) + CReal.ofRat 2 * CReal.ofRat (4 * h * h) +
          CReal.ofRat (14 * h * h) * CReal.ofRat 2 ≤ CReal.ofRat (50 * h * h) := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add]
        exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      exact ⟨by grind, by grind⟩
    rw [hdy_eq]
    have hfin := rt_creal_mul_abs_bound htot (Bv := 1) ⟨by grind, hsa_inv.2⟩
    rwa [CReal.mul_one] at hfin
  have hadd := rt_cSin_cCos_add hR (cAtanHalf (CReal.ofRat a)) Δ
  have harg : cAtanHalf (CReal.ofRat a) + Δ = cAtanHalf (CReal.ofRat b) := by
    dsimp only [Δ]; grind
  rw [harg] at hadd
  have hRdiff : R (CReal.ofRat b) - R (CReal.ofRat a) =
      cCos (cAtanHalf (CReal.ofRat a)) * dx + cSin (cAtanHalf (CReal.ofRat a)) * dy := by
    dsimp only [R, dx, dy]; rw [hadd.1, hadd.2]; grind
  have hIdiff : I (CReal.ofRat b) - I (CReal.ofRat a) =
      cCos (cAtanHalf (CReal.ofRat a)) * dy - cSin (cAtanHalf (CReal.ofRat a)) * dx := by
    dsimp only [I, dx, dy]; rw [hadd.1, hadd.2]; grind
  have hca := rt_cCos_bounds hR (cAtanHalf (CReal.ofRat a))
  have hsa' := rt_cSin_bounds hR (cAtanHalf (CReal.ofRat a))
  have mRx := rt_creal_mul_abs_bound (Bu := 1) ⟨by grind, hca.2⟩ hdx_bnd
  have mRy := rt_creal_mul_abs_bound (Bu := 1) ⟨by grind, hsa'.2⟩ hdy_bnd
  have mIy := rt_creal_mul_abs_bound (Bu := 1) ⟨by grind, hca.2⟩ hdy_bnd
  have mIx := rt_creal_mul_abs_bound (Bu := 1) ⟨by grind, hsa'.2⟩ hdx_bnd
  rw [CReal.one_mul] at mRx mRy mIy mIx
  have h100_200 : CReal.ofRat (50 * h * h) + CReal.ofRat (50 * h * h) ≤
      CReal.ofRat (200 * h * h) := by
    rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
  rw [hRdiff, hIdiff]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem rt_atanHalf_trig_lip (hR : RealRefSpec) {a b : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (ha1 : CReal.ofRat (-(1 / 2)) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2))
    (hb1 : CReal.ofRat (-(1 / 2)) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2))
    (hxy : CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ) :
    let M1 : Rat := ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat)
    (-CReal.ofRat (2 * M1 * δ) ≤ cSin (cAtanHalf a) - cSin (cAtanHalf b) ∧
     cSin (cAtanHalf a) - cSin (cAtanHalf b) ≤ CReal.ofRat (2 * M1 * δ)) ∧
    (-CReal.ofRat (2 * M1 * δ) ≤ cCos (cAtanHalf a) - cCos (cAtanHalf b) ∧
     cCos (cAtanHalf a) - cCos (cAtanHalf b) ≤ CReal.ofRat (2 * M1 * δ)) := by
  dsimp only
  obtain ⟨M1, hM1def⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  rw [← hM1def]
  have haB := rt_cAtanHalf_bounds hR ha1 ha2
  have hbB := rt_cAtanHalf_bounds hR hb1 hb2
  have hdl := hR.cAtanHalf_lip hδ hxy
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  have hlo1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ CReal.ofRat (-(1 / 2)) :=
    (CReal.ofRat_le_iff _ _).mpr (by rw [h1]; grind)
  have hhi1 : CReal.ofRat (1 / 2) ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    (CReal.ofRat_le_iff _ _).mpr (by rw [h1]; grind)
  have haB1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ cAtanHalf a ∧
      cAtanHalf a ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    ⟨CReal.le_trans hlo1 haB.1, CReal.le_trans haB.2 hhi1⟩
  have hbB1 : CReal.ofRat (-((1 : Nat) : Rat)) ≤ cAtanHalf b ∧
      cAtanHalf b ≤ CReal.ofRat ((1 : Nat) : Rat) :=
    ⟨CReal.le_trans hlo1 hbB.1, CReal.le_trans hbB.2 hhi1⟩
  have hS := hR.cSin_lip 1 (Nat.le_refl 1) (δ := 2 * δ) (by grind) haB1 hbB1 hdl
  have hC := hR.cCos_lip 1 (Nat.le_refl 1) (δ := 2 * δ) (by grind) haB1 hbB1 hdl
  dsimp only at hS hC; rw [← hM1def] at hS hC
  have heq : M1 * (2 * δ) = 2 * M1 * δ := by grind
  rw [heq] at hS hC
  exact ⟨⟨by rw [← CReal.ofRat_neg]; exact hS.1, hS.2⟩,
         ⟨by rw [← CReal.ofRat_neg]; exact hC.1, hC.2⟩⟩

private theorem rt_atanHalf_R_eq_one (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    (cCos (cAtanHalf u) + u * cSin (cAtanHalf u)) / cSqrt (1 + u * u) = 1 := by
  let R : CReal → CReal :=
    fun t => (cCos (cAtanHalf t) + t * cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  have hR0 : R 0 = 1 := by
    dsimp only [R]; rw [rt_cAtanHalf_zero hR, rt_cCos_zero hR, rt_cSin_zero hR]
    have h0 : (1 : CReal) + 0 * 0 = 1 := by grind
    rw [h0, rt_cSqrt_one]; grind
  have hquad := rt_atanHalf_rot_quad hR
  dsimp only at hquad
  have hRrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 → R (CReal.ofRat q) = 1 := by
    intro q hq1 hq2
    have hq := rt_const_of_quad_inc (F := R) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200)
      (by decide) (fun a b h1 h2 h3 => (hquad a b h1 h2 h3).1) hq1 hq2
    have h0 := rt_const_of_quad_inc (F := R) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200)
      (by decide) (fun a b h1 h2 h3 => (hquad a b h1 h2 h3).1) (x := 0) (by grind) (by grind)
    rw [hq, ← h0]; exact hR0
  obtain ⟨M1, hM1def⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  have hM1nn : 0 ≤ M1 := by rw [hM1def]; exact Rat.natCast_nonneg
  exact rt_creal_eq_of_rat_eq_box (f := R) (g := fun _ => 1) (lo := -(1 / 2)) (hi := 1 / 2)
    (Lf := 4 * M1 + 3) (Lg := 0) (by grind) Rat.le_refl
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have htl := rt_atanHalf_trig_lip hR hδ ha1 ha2 hb1 hb2 hxy
      dsimp only at htl; rw [← hM1def] at htl
      obtain ⟨hSl, hCl⟩ := htl
      have hinv := rt_cSqrt_one_add_sq_inv_lip hδ ha1 ha2 hb1 hb2 hxy
      have hlo1 : -(1 : CReal) ≤ CReal.ofRat (-(1 / 2)) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
        exact (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)
      have ha_unit : -(1 : CReal) ≤ a ∧ a ≤ 1 :=
        ⟨CReal.le_trans hlo1 ha1,
         CReal.le_trans ha2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind))⟩
      have hsb_sin := rt_cSin_bounds hR (cAtanHalf b)
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hsb_sin
      have hm_ts := rt_creal_mul_sub_lip (a1 := a) (a2 := b)
        (b1 := cSin (cAtanHalf a)) (b2 := cSin (cAtanHalf b)) (A := 1) (B := 1)
        ha_unit hsb_sin
        ⟨by rw [← CReal.ofRat_neg]; exact hxy.1, hxy.2⟩ hSl
      rw [CReal.one_mul, CReal.one_mul] at hm_ts
      have hnum_diff : -CReal.ofRat ((4 * M1 + 1) * δ) ≤
          (cCos (cAtanHalf a) + a * cSin (cAtanHalf a)) -
            (cCos (cAtanHalf b) + b * cSin (cAtanHalf b)) ∧
          (cCos (cAtanHalf a) + a * cSin (cAtanHalf a)) -
            (cCos (cAtanHalf b) + b * cSin (cAtanHalf b)) ≤
          CReal.ofRat ((4 * M1 + 1) * δ) := by
        have hsum : CReal.ofRat (2 * M1 * δ) + (CReal.ofRat (2 * M1 * δ) + CReal.ofRat δ) =
            CReal.ofRat ((4 * M1 + 1) * δ) := by
          rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
        exact ⟨by grind, by grind⟩
      have hnum_bnd : -CReal.ofRat 2 ≤ cCos (cAtanHalf a) + a * cSin (cAtanHalf a) ∧
          cCos (cAtanHalf a) + a * cSin (cAtanHalf a) ≤ CReal.ofRat 2 := by
        have hc := rt_cCos_bounds hR (cAtanHalf a); have hs := rt_cSin_bounds hR (cAtanHalf a)
        rw [CReal.ofRat_neg, CReal.ofRat_one] at hc hs
        have hm := rt_creal_mul_abs_bound (u := a) (v := cSin (cAtanHalf a)) (Bu := 1) (Bv := 1)
          ha_unit hs
        rw [CReal.mul_one] at hm; exact ⟨by grind, by grind⟩
      have hsb := rt_cSqrt_one_add_sq_bounds b hb1 hb2
      have hsb_inv : -1 ≤ (cSqrt (1 + b * b))⁻¹ ∧ (cSqrt (1 + b * b))⁻¹ ≤ 1 := by
        have hp : (0 : CReal) < cSqrt (1 + b * b) := by grind
        have hi := rt_creal_inv_pos hp
        have h1 := CReal.mul_le_mul_of_nonneg_right hsb.1 hi.1
        rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1; exact ⟨by grind, h1⟩
      have hfin := rt_creal_mul_sub_lip hnum_bnd hsb_inv hnum_diff hinv
      have hsum : CReal.ofRat 2 * CReal.ofRat δ + 1 * CReal.ofRat ((4 * M1 + 1) * δ) =
          CReal.ofRat ((4 * M1 + 3) * δ) := by
        rw [CReal.one_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
      dsimp only [R]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      rw [hsum] at hfin; exact ⟨by rw [CReal.ofRat_neg]; exact hfin.1, hfin.2⟩)
    (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
    hRrat h1 h2

private theorem rt_atanHalf_I_eq_zero (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    (u * cCos (cAtanHalf u) - cSin (cAtanHalf u)) / cSqrt (1 + u * u) = 0 := by
  let I : CReal → CReal :=
    fun t => (t * cCos (cAtanHalf t) - cSin (cAtanHalf t)) / cSqrt (1 + t * t)
  have hI0 : I 0 = 0 := by
    dsimp only [I]; rw [rt_cAtanHalf_zero hR, rt_cCos_zero hR, rt_cSin_zero hR]
    have h0 : (1 : CReal) + 0 * 0 = 1 := by grind
    rw [h0, rt_cSqrt_one]; grind
  have hquad := rt_atanHalf_rot_quad hR
  dsimp only at hquad
  have hIrat : ∀ q : Rat, -(1 / 2 : Rat) ≤ q → q ≤ 1 / 2 → I (CReal.ofRat q) = 0 := by
    intro q hq1 hq2
    have hq := rt_const_of_quad_inc (F := I) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200)
      (by decide) (fun a b h1 h2 h3 => (hquad a b h1 h2 h3).2) hq1 hq2
    have h0 := rt_const_of_quad_inc (F := I) (lo := -(1 / 2)) (hi := 1 / 2) (C := 200)
      (by decide) (fun a b h1 h2 h3 => (hquad a b h1 h2 h3).2) (x := 0) (by grind) (by grind)
    rw [hq, ← h0]; exact hI0
  obtain ⟨M1, hM1def⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  have hM1nn : 0 ≤ M1 := by rw [hM1def]; exact Rat.natCast_nonneg
  exact rt_creal_eq_of_rat_eq_box (f := I) (g := fun _ => 0) (lo := -(1 / 2)) (hi := 1 / 2)
    (Lf := 4 * M1 + 3) (Lg := 0) (by grind) Rat.le_refl
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have htl := rt_atanHalf_trig_lip hR hδ ha1 ha2 hb1 hb2 hxy
      dsimp only at htl; rw [← hM1def] at htl
      obtain ⟨hSl, hCl⟩ := htl
      have hinv := rt_cSqrt_one_add_sq_inv_lip hδ ha1 ha2 hb1 hb2 hxy
      have hlo1 : -(1 : CReal) ≤ CReal.ofRat (-(1 / 2)) := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_neg]
        exact (CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)
      have ha_unit : -(1 : CReal) ≤ a ∧ a ≤ 1 :=
        ⟨CReal.le_trans hlo1 ha1,
         CReal.le_trans ha2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind))⟩
      have hsb_cos := rt_cCos_bounds hR (cAtanHalf b)
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hsb_cos
      have hm_tc := rt_creal_mul_sub_lip (a1 := a) (a2 := b)
        (b1 := cCos (cAtanHalf a)) (b2 := cCos (cAtanHalf b)) (A := 1) (B := 1)
        ha_unit hsb_cos
        ⟨by rw [← CReal.ofRat_neg]; exact hxy.1, hxy.2⟩ hCl
      rw [CReal.one_mul, CReal.one_mul] at hm_tc
      have hnum_diff : -CReal.ofRat ((4 * M1 + 1) * δ) ≤
          (a * cCos (cAtanHalf a) - cSin (cAtanHalf a)) -
            (b * cCos (cAtanHalf b) - cSin (cAtanHalf b)) ∧
          (a * cCos (cAtanHalf a) - cSin (cAtanHalf a)) -
            (b * cCos (cAtanHalf b) - cSin (cAtanHalf b)) ≤
          CReal.ofRat ((4 * M1 + 1) * δ) := by
        have hsum : CReal.ofRat (2 * M1 * δ) + (CReal.ofRat (2 * M1 * δ) + CReal.ofRat δ) =
            CReal.ofRat ((4 * M1 + 1) * δ) := by
          rw [← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
        exact ⟨by grind, by grind⟩
      have hnum_bnd : -CReal.ofRat 2 ≤ a * cCos (cAtanHalf a) - cSin (cAtanHalf a) ∧
          a * cCos (cAtanHalf a) - cSin (cAtanHalf a) ≤ CReal.ofRat 2 := by
        have hc := rt_cCos_bounds hR (cAtanHalf a); have hs := rt_cSin_bounds hR (cAtanHalf a)
        rw [CReal.ofRat_neg, CReal.ofRat_one] at hc hs
        have hm := rt_creal_mul_abs_bound (u := a) (v := cCos (cAtanHalf a)) (Bu := 1) (Bv := 1)
          ha_unit hc
        rw [CReal.mul_one] at hm; exact ⟨by grind, by grind⟩
      have hsb := rt_cSqrt_one_add_sq_bounds b hb1 hb2
      have hsb_inv : -1 ≤ (cSqrt (1 + b * b))⁻¹ ∧ (cSqrt (1 + b * b))⁻¹ ≤ 1 := by
        have hp : (0 : CReal) < cSqrt (1 + b * b) := by grind
        have hi := rt_creal_inv_pos hp
        have h1 := CReal.mul_le_mul_of_nonneg_right hsb.1 hi.1
        rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1; exact ⟨by grind, h1⟩
      have hfin := rt_creal_mul_sub_lip hnum_bnd hsb_inv hnum_diff hinv
      have hsum : CReal.ofRat 2 * CReal.ofRat δ + 1 * CReal.ofRat ((4 * M1 + 1) * δ) =
          CReal.ofRat ((4 * M1 + 3) * δ) := by
        rw [CReal.one_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
      dsimp only [I]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      rw [hsum] at hfin; exact ⟨by rw [CReal.ofRat_neg]; exact hfin.1, hfin.2⟩)
    (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
    hIrat h1 h2

public theorem rt_cSin_cCos_cAtanHalf (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    cSin (cAtanHalf u) = u / cSqrt (1 + u * u) ∧
    cCos (cAtanHalf u) = 1 / cSqrt (1 + u * u) := by
  have hRu := rt_atanHalf_R_eq_one hR h1 h2
  have hIu := rt_atanHalf_I_eq_zero hR h1 h2
  have hsu := rt_cSqrt_one_add_sq_bounds u h1 h2
  have hsu_ne : cSqrt (1 + u * u) ≠ 0 := by grind
  have hsq : cSqrt (1 + u * u) * cSqrt (1 + u * u) = 1 + u * u :=
    cSqrt_mul_self (by have := CReal.sq_nonneg u; grind)
  have h1p_ne : 1 + u * u ≠ 0 := by have := CReal.sq_nonneg u; grind
  have heq1 : cCos (cAtanHalf u) + u * cSin (cAtanHalf u) = cSqrt (1 + u * u) := by grind
  have heq2 : u * cCos (cAtanHalf u) - cSin (cAtanHalf u) = 0 := by grind
  exact ⟨by grind, by grind⟩

/-! ## 3. Global `cAtan` Trig Identities, Halving, Machin `π`, & Monotonicity -/

public theorem rt_atanHalve_abs_le_one (x : CReal) :
    CReal.ofRat (-1) ≤ rtAtanHalve x ∧ rtAtanHalve x ≤ CReal.ofRat 1 := by
  unfold rtAtanHalve
  have hnn := cSqrt_nonneg (1 + x * x)
  have hsq : x * x ≤ cSqrt (1 + x * x) * cSqrt (1 + x * x) := by
    rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)]; grind
  have hgeAbs : -x ≤ cSqrt (1 + x * x) ∧ x ≤ cSqrt (1 + x * x) := by
    constructor
    · rcases CReal.le_total (-x) (cSqrt (1 + x * x)) with h | h
      · exact h
      · exfalso
        have hlt : cSqrt (1 + x * x) < -x := ⟨h, fun heq => by
          have := congrArg (fun t => t * t) heq
          rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)] at this; grind⟩
        have h1 := CReal.mul_le_mul_of_nonneg_right h hnn
        have h2 := CReal.mul_lt_mul_of_pos_left hlt (by grind : (0 : CReal) < -x)
        have h3 : cSqrt (1 + x * x) * cSqrt (1 + x * x) < (-x) * (-x) := by grind
        rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at h3; grind
    · rcases CReal.le_total x (cSqrt (1 + x * x)) with h | h
      · exact h
      · exfalso
        have hlt : cSqrt (1 + x * x) < x := ⟨h, fun heq => by
          have := congrArg (fun t => t * t) heq
          rw [cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)] at this; grind⟩
        have h1 := CReal.mul_le_mul_of_nonneg_right h hnn
        have h2 := CReal.mul_lt_mul_of_pos_left hlt (by grind : (0 : CReal) < x)
        grind
  have hdenPos : (0 : CReal) < 1 + cSqrt (1 + x * x) := by grind
  have hinvPos := rt_creal_inv_pos hdenPos
  have hL := CReal.mul_le_mul_of_nonneg_right (show -(1 + cSqrt (1 + x * x)) ≤ x by grind) hinvPos.1
  have hR := CReal.mul_le_mul_of_nonneg_right (show x ≤ 1 + cSqrt (1 + x * x) by grind) hinvPos.1
  rw [CReal.neg_mul, CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hL
  rw [CReal.mul_inv_cancel hdenPos.2.symm, ← CReal.div_eq_mul_inv] at hR
  exact ⟨by rw [CReal.ofRat_neg, CReal.ofRat_one]; exact hL, by rw [CReal.ofRat_one]; exact hR⟩

public theorem rt_atanHalve_unit_le_half {u : CReal}
    (h1 : CReal.ofRat (-1) ≤ u) (h2 : u ≤ CReal.ofRat 1) :
    CReal.ofRat (-(1 / 2)) ≤ rtAtanHalve u ∧ rtAtanHalve u ≤ CReal.ofRat (1 / 2) := by
  unfold rtAtanHalve
  have hrt := rt_cSqrt_ge_one (show 1 ≤ 1 + u * u by have := CReal.sq_nonneg u; grind)
  have hdenPos : (0 : CReal) < 1 + cSqrt (1 + u * u) := by grind
  have hinvPos := rt_creal_inv_pos hdenPos
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
  have h2ge : CReal.ofRat 2 ≤ 1 + cSqrt (1 + u * u) := by
    have : CReal.ofRat 2 = (1 : CReal) + 1 := by
      rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
    rw [this]; exact CReal.add_le_add_left 1 hrt
  have hge1 : 1 ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) := by
    have hm := CReal.mul_le_mul_of_nonneg_left h2ge hhalf_nn
    rw [← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one] at hm; exact hm
  have hL := CReal.mul_le_mul_of_nonneg_right
    (show -(CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u))) ≤ u by
      rw [CReal.ofRat_neg, CReal.ofRat_one] at h1
      exact CReal.le_trans (CReal.neg_le_neg hge1) h1) hinvPos.1
  have hR := CReal.mul_le_mul_of_nonneg_right
    (show u ≤ CReal.ofRat (1 / 2) * (1 + cSqrt (1 + u * u)) by
      rw [CReal.ofRat_one] at h2; exact CReal.le_trans h2 hge1) hinvPos.1
  rw [CReal.neg_mul, CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at hL
  rw [CReal.mul_assoc, CReal.mul_inv_cancel hdenPos.2.symm, CReal.mul_one,
    ← CReal.div_eq_mul_inv] at hR
  exact ⟨by rw [CReal.ofRat_neg]; exact hL, hR⟩

public theorem rt_atanHalve_neg (x : CReal) : rtAtanHalve (-x) = -rtAtanHalve x := by
  unfold rtAtanHalve
  have hsq : (-x) * (-x) = x * x := by grind
  rw [hsq]; grind

public theorem rt_atanHalve_nonneg_le_half (x : CReal) (hx : 0 ≤ x) :
    0 ≤ rtAtanHalve x ∧ rtAtanHalve x ≤ CReal.ofRat (1 / 2) * x := by
  unfold rtAtanHalve
  have hrt := rt_cSqrt_ge_one (show 1 ≤ 1 + x * x by have := CReal.sq_nonneg x; grind)
  have hdenPos : (0 : CReal) < 1 + cSqrt (1 + x * x) := by grind
  have hinv := rt_creal_inv_pos hdenPos
  have hle : (1 + cSqrt (1 + x * x))⁻¹ ≤ CReal.ofRat (1 / 2) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right
      (show CReal.ofRat 2 ≤ 1 + cSqrt (1 + x * x) by grind) hinv.1
    rw [CReal.mul_inv_cancel hdenPos.2.symm] at h1
    have h2 := CReal.mul_le_mul_of_nonneg_left h1 ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind))
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind,
      CReal.ofRat_one, CReal.one_mul, CReal.mul_one] at h2; exact h2
  rw [CReal.div_eq_mul_inv]
  exact ⟨CReal.mul_nonneg hx hinv.1, by
    have := CReal.mul_le_mul_of_nonneg_left hle hx; grind⟩

private theorem rt_cSin_cCos_double_of_atanHalve (hR : RealRefSpec) {x θ : CReal}
    (hs : cSin θ = rtAtanHalve x / cSqrt (1 + rtAtanHalve x * rtAtanHalve x))
    (hc : cCos θ = 1 / cSqrt (1 + rtAtanHalve x * rtAtanHalve x)) :
    cSin (CReal.ofRat 2 * θ) = x / cSqrt (1 + x * x) ∧
    cCos (CReal.ofRat 2 * θ) = 1 / cSqrt (1 + x * x) := by
  have hadd := rt_cSin_cCos_add hR θ θ
  have h2θ : θ + θ = CReal.ofRat 2 * θ := by grind
  rw [h2θ, hs, hc] at hadd
  let s := cSqrt (1 + x * x)
  let h := rtAtanHalve x
  let t := cSqrt (1 + h * h)
  have hs_ge : 1 ≤ s := rt_cSqrt_ge_one (show 1 ≤ 1 + x * x by have := CReal.sq_nonneg x; grind)
  have ht_ge : 1 ≤ t := rt_cSqrt_ge_one (show 1 ≤ 1 + h * h by have := CReal.sq_nonneg h; grind)
  have hs_sq : s * s = 1 + x * x := cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)
  have ht_sq : t * t = 1 + h * h := cSqrt_mul_self (by have := CReal.sq_nonneg h; grind)
  have h_def : h * (1 + s) = x := by
    dsimp only [h, rtAtanHalve, s]; have hne : 1 + s ≠ 0 := by grind
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.mul_one]
  have h1ph2 : (1 + h * h) * (1 + s) = CReal.ofRat 2 * s := by
    have hne : 1 + s ≠ 0 := by grind
    have hmul : (1 + h * h) * ((1 + s) * (1 + s)) = CReal.ofRat 2 * s * (1 + s) := by
      have : h * h * ((1 + s) * (1 + s)) = (h * (1 + s)) * (h * (1 + s)) := by grind
      rw [CReal.add_mul, CReal.one_mul, this, h_def]; grind
    have h1 := congrArg (· * (1 + s)⁻¹) hmul
    rw [CReal.mul_assoc (1 + h * h), CReal.mul_assoc (1 + s), CReal.mul_inv_cancel hne,
      CReal.mul_one, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one] at h1
    exact h1
  have h1mh2 : (1 - h * h) * (1 + s) = CReal.ofRat 2 := by
    have hne : 1 + s ≠ 0 := by grind
    have hmul : (1 - h * h) * ((1 + s) * (1 + s)) = CReal.ofRat 2 * (1 + s) := by
      have : h * h * ((1 + s) * (1 + s)) = (h * (1 + s)) * (h * (1 + s)) := by grind
      rw [CReal.sub_mul, CReal.one_mul, this, h_def]; grind
    have h1 := congrArg (· * (1 + s)⁻¹) hmul
    rw [CReal.mul_assoc (1 - h * h), CReal.mul_assoc (1 + s), CReal.mul_inv_cancel hne,
      CReal.mul_one, CReal.mul_assoc, CReal.mul_inv_cancel hne, CReal.mul_one] at h1
    exact h1
  have ht_ne : t ≠ 0 := by grind
  have hs_ne : s ≠ 0 := by grind
  have h1ph2_ne : 1 + h * h ≠ 0 := by have := CReal.sq_nonneg h; grind
  have h1ps_ne : 1 + s ≠ 0 := by grind
  rw [hadd.1, hadd.2]
  change (h / t) * (1 / t) + (1 / t) * (h / t) = x / s ∧
    (1 / t) * (1 / t) - (h / t) * (h / t) = 1 / s
  constructor
  · have hl : (h / t) * (1 / t) + (1 / t) * (h / t) = CReal.ofRat 2 * h / (1 + h * h) := by
      rw [← ht_sq]; grind
    rw [hl]; grind
  · have hl : (1 / t) * (1 / t) - (h / t) * (h / t) = (1 - h * h) / (1 + h * h) := by
      rw [← ht_sq]; grind
    rw [hl]; grind

public theorem rt_cSin_cCos_cAtan (hR : RealRefSpec) (x : CReal) :
    cSin (cAtan x) = x / cSqrt (1 + x * x) ∧
    cCos (cAtan x) = 1 / cSqrt (1 + x * x) := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hbase := rt_cSin_cCos_cAtanHalf hR h2.1 h2.2
  have hstep1 := rt_cSin_cCos_double_of_atanHalve hR hbase.1 hbase.2
  have hstep2 := rt_cSin_cCos_double_of_atanHalve hR hstep1.1 hstep1.2
  have h4 : CReal.ofRat 2 * (CReal.ofRat 2 * cAtanHalf (rtAtanHalve (rtAtanHalve x))) =
      CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve x)) := by grind
  rwa [h4] at hstep2

public theorem rt_cSin_strictMono_unit (hR : RealRefSpec) {a b : CReal}
    (ha : CReal.ofRat (-1) ≤ a) (hab : a < b) (hb : b ≤ 1) : cSin a < cSin b := by
  let m := CReal.ofRat (1 / 2) * (a + b)
  let d := CReal.ofRat (1 / 2) * (b - a)
  have h1 := (rt_cSin_cCos_add hR m d).1
  have h2 := (rt_cSin_cCos_add hR m (-d)).1
  have hsum : m + d = b := by dsimp only [m, d]; grind
  have hdif : m + -d = a := by dsimp only [m, d]; grind
  rw [hsum] at h1; rw [hdif, rt_cSin_neg hR, rt_cCos_neg hR] at h2
  have hsub : cSin b - cSin a = CReal.ofRat 2 * cCos m * cSin d := by grind
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
    (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
  have hm_lo : CReal.ofRat (-1) ≤ m := by
    have hsum : CReal.ofRat (-2) ≤ a + b := by
      have h2 : CReal.ofRat (-2) = CReal.ofRat (-1) + CReal.ofRat (-1) := by
        rw [← CReal.ofRat_add]; congr 1; grind
      rw [h2]; exact CReal.le_trans (CReal.add_le_add_right _ ha)
        (CReal.add_le_add_left _ (CReal.le_trans ha hab.1))
    have hm1 := CReal.mul_le_mul_of_nonneg_left hsum hhalf_pos.1
    rw [← CReal.ofRat_mul, show (1 / 2 : Rat) * -2 = -1 by grind] at hm1; exact hm1
  have hm_hi : m ≤ 1 := by
    have hsum : a + b ≤ CReal.ofRat 2 := by
      have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
        rw [← CReal.ofRat_one, ← CReal.ofRat_add]; congr 1; grind
      rw [h2]; exact CReal.le_trans (CReal.add_le_add_right _ (CReal.le_trans hab.1 hb))
        (CReal.add_le_add_left _ hb)
    have hm1 := CReal.mul_le_mul_of_nonneg_left hsum hhalf_pos.1
    rw [← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one] at hm1; exact hm1
  have hcm : (0 : CReal) < cCos m := by
    have h := rt_cCos_ge_half_unit hR hm_lo hm_hi
    exact ⟨CReal.le_trans hhalf_pos.1 h,
      fun h0 => hhalf_pos.2 (CReal.le_antisymm hhalf_pos.1 (h0 ▸ h))⟩
  have hd_pos : (0 : CReal) < d := by
    have h := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < b - a by grind) hhalf_pos
    rwa [CReal.mul_zero] at h
  have hd_le1 : d ≤ 1 := by
    have hsub2 : b - a ≤ CReal.ofRat 2 := by
      rw [CReal.ofRat_neg, CReal.ofRat_one] at ha; grind
    have h := CReal.mul_le_mul_of_nonneg_left hsub2 hhalf_pos.1
    rw [← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind, CReal.ofRat_one] at h; exact h
  have hsd : (0 : CReal) < cSin d := rt_cSin_pos_unit hR hd_pos hd_le1
  have hpos : (0 : CReal) < CReal.ofRat 2 * cCos m * cSin d := by
    have h2c : (0 : CReal) < CReal.ofRat 2 * cCos m := by
      have := CReal.mul_lt_mul_of_pos_left hcm ((CReal.ofRat_lt_iff 0 2).mpr (by decide))
      rwa [CReal.mul_zero] at this
    have := CReal.mul_lt_mul_of_pos_left hsd h2c; rwa [CReal.mul_zero] at this
  grind

public theorem rt_cAtanHalf_halve (hR : RealRefSpec) {u : CReal}
    (h1 : CReal.ofRat (-(1 / 2)) ≤ u) (h2 : u ≤ CReal.ofRat (1 / 2)) :
    CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u := by
  have hu1 : CReal.ofRat (-1) ≤ u :=
    CReal.le_trans ((CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)) h1
  have hu2 : u ≤ CReal.ofRat 1 :=
    CReal.le_trans h2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind))
  have hh := rt_atanHalve_unit_le_half hu1 hu2
  have hsin1 := rt_cSin_cCos_cAtanHalf hR h1 h2
  have hsin2 := rt_cSin_cCos_double_of_atanHalve hR
    (rt_cSin_cCos_cAtanHalf hR hh.1 hh.2).1 (rt_cSin_cCos_cAtanHalf hR hh.1 hh.2).2
  have hsin_eq : cSin (CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)) = cSin (cAtanHalf u) := by
    rw [hsin2.1, hsin1.1]
  have hb1 := rt_cAtanHalf_bounds hR h1 h2
  have hb2 := rt_cAtanHalf_bounds hR hh.1 hh.2
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h2lo : CReal.ofRat (-1) ≤ CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) := by
    have h := CReal.mul_le_mul_of_nonneg_left hb2.1 h2nn
    rw [← CReal.ofRat_mul, show (2 : Rat) * -(1 / 2) = -1 by grind] at h; exact h
  have h2hi : CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) ≤ 1 := by
    have h := CReal.mul_le_mul_of_nonneg_left hb2.2 h2nn
    rw [← CReal.ofRat_mul, show (2 : Rat) * (1 / 2) = 1 by grind, CReal.ofRat_one] at h; exact h
  have h1lo : CReal.ofRat (-1) ≤ cAtanHalf u :=
    CReal.le_trans ((CReal.ofRat_le_iff (-1) (-(1 / 2))).mpr (by grind)) hb1.1
  have h1hi : cAtanHalf u ≤ 1 :=
    CReal.le_trans hb1.2 ((CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind))
  rcases CReal.le_total (CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)) (cAtanHalf u) with hle | hge
  · by_cases heq : CReal.ofRat 2 * cAtanHalf (rtAtanHalve u) = cAtanHalf u
    · exact heq
    · exfalso
      have hlt := rt_cSin_strictMono_unit hR h2lo ⟨hle, heq⟩ h1hi
      rw [hsin_eq] at hlt; exact hlt.2 rfl
  · by_cases heq : cAtanHalf u = CReal.ofRat 2 * cAtanHalf (rtAtanHalve u)
    · exact heq.symm
    · exfalso
      have hlt := rt_cSin_strictMono_unit hR h1lo ⟨hge, heq⟩ h2hi
      rw [hsin_eq] at hlt; exact hlt.2 rfl

/-! ## 4. Machin's Miracle: `sin(π/2) = 1`, `cos(π/2) = 0`, & `3 < π < 16/5` -/

public theorem rt_cSin_cCos_half_pi (hR : RealRefSpec) :
    cSin (CReal.ofRat (1 / 2) * cPi) = 1 ∧ cCos (CReal.ofRat (1 / 2) * cPi) = 0 := by
  let α : CReal := cAtanHalf (CReal.ofRat (1 / 5))
  let β : CReal := cAtanHalf (CReal.ofRat (1 / 239))
  have hα := rt_cSin_cCos_cAtanHalf hR (u := CReal.ofRat (1 / 5))
    ((CReal.ofRat_le_iff _ _).mpr (by grind)) ((CReal.ofRat_le_iff _ _).mpr (by grind))
  have hβ := rt_cSin_cCos_cAtanHalf hR (u := CReal.ofRat (1 / 239))
    ((CReal.ofRat_le_iff _ _).mpr (by grind)) ((CReal.ofRat_le_iff _ _).mpr (by grind))
  let s5 := cSqrt (1 + CReal.ofRat (1 / 5) * CReal.ofRat (1 / 5))
  let s239 := cSqrt (1 + CReal.ofRat (1 / 239) * CReal.ofRat (1 / 239))
  have hs5_sq : s5 * s5 = CReal.ofRat (26 / 25) := by
    dsimp only [s5]
    rw [cSqrt_mul_self (by
      rw [← CReal.ofRat_one, ← CReal.ofRat_mul, ← CReal.ofRat_add]
      exact (CReal.ofRat_le_iff 0 _).mpr (by grind))]
    rw [← CReal.ofRat_one, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
  have hs239_sq : s239 * s239 = CReal.ofRat (57122 / 57121) := by
    dsimp only [s239]
    rw [cSqrt_mul_self (by
      rw [← CReal.ofRat_one, ← CReal.ofRat_mul, ← CReal.ofRat_add]
      exact (CReal.ofRat_le_iff 0 _).mpr (by grind))]
    rw [← CReal.ofRat_one, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
  have hs5_ne : s5 ≠ 0 := by intro h0; rw [h0, CReal.zero_mul] at hs5_sq; grind
  have hs239_ne : s239 ≠ 0 := by intro h0; rw [h0, CReal.zero_mul] at hs239_sq; grind
  have h2α := rt_cSin_cCos_add hR α α
  have h2α_val : cSin (CReal.ofRat 2 * α) = CReal.ofRat (5 / 13) ∧
      cCos (CReal.ofRat 2 * α) = CReal.ofRat (12 / 13) := by
    have hsum : α + α = CReal.ofRat 2 * α := by grind
    rw [hsum, hα.1, hα.2] at h2α
    change cSin (CReal.ofRat 2 * α) = (CReal.ofRat (1 / 5) / s5) * (1 / s5) +
      (1 / s5) * (CReal.ofRat (1 / 5) / s5) ∧ _ at h2α
    have hs : cSin (CReal.ofRat 2 * α) = CReal.ofRat (2 / 5) / (s5 * s5) := by rw [h2α.1]; grind
    have hc : cCos (CReal.ofRat 2 * α) = CReal.ofRat (24 / 25) / (s5 * s5) := by rw [h2α.2]; grind
    rw [hs, hc, hs5_sq, ← CReal.ofRat_div, ← CReal.ofRat_div]
    exact ⟨by congr 1; grind, by congr 1; grind⟩
  have h4α := rt_cSin_cCos_add hR (CReal.ofRat 2 * α) (CReal.ofRat 2 * α)
  have h4α_val : cSin (CReal.ofRat 4 * α) = CReal.ofRat (120 / 169) ∧
      cCos (CReal.ofRat 4 * α) = CReal.ofRat (119 / 169) := by
    have hsum : CReal.ofRat 2 * α + CReal.ofRat 2 * α = CReal.ofRat 4 * α := by grind
    rw [hsum, h2α_val.1, h2α_val.2] at h4α
    exact ⟨by rw [h4α.1, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind,
           by rw [h4α.2, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub]; congr 1; grind⟩
  have hqpi := rt_cSin_cCos_add hR (CReal.ofRat 4 * α) (-β)
  rw [rt_cSin_neg hR, rt_cCos_neg hR, h4α_val.1, h4α_val.2, hβ.1, hβ.2] at hqpi
  have hqpi_eq : cSin (CReal.ofRat 4 * α + -β) = cCos (CReal.ofRat 4 * α + -β) := by
    rw [hqpi.1, hqpi.2]
    change CReal.ofRat (120 / 169) * (1 / s239) +
        CReal.ofRat (119 / 169) * -(CReal.ofRat (1 / 239) / s239) =
      CReal.ofRat (119 / 169) * (1 / s239) -
        CReal.ofRat (120 / 169) * -(CReal.ofRat (1 / 239) / s239)
    have hnum : CReal.ofRat (120 / 169) - CReal.ofRat (119 / 169) * CReal.ofRat (1 / 239) =
        CReal.ofRat (119 / 169) + CReal.ofRat (120 / 169) * CReal.ofRat (1 / 239) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub, ← CReal.ofRat_add]
      congr 1; grind
    grind
  have hqpi_sq : cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β) =
      CReal.ofRat (1 / 2) := by
    have hpyth := rt_cSin_sq_add_cCos_sq hR (CReal.ofRat 4 * α + -β)
    rw [← hqpi_eq] at hpyth
    have h2 : CReal.ofRat 2 *
        (cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β)) = 1 := by
      have : CReal.ofRat 2 * (cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β)) =
          cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β) +
          cSin (CReal.ofRat 4 * α + -β) * cSin (CReal.ofRat 4 * α + -β) := by grind
      rw [this]; exact hpyth
    have hm := congrArg (CReal.ofRat (1 / 2) * ·) h2
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind,
      CReal.ofRat_one, CReal.one_mul, CReal.mul_one] at hm; exact hm
  have hhalf := rt_cSin_cCos_add hR (CReal.ofRat 4 * α + -β) (CReal.ofRat 4 * α + -β)
  have harg : (CReal.ofRat 4 * α + -β) + (CReal.ofRat 4 * α + -β) = CReal.ofRat (1 / 2) * cPi := by
    rw [hR.cPi_def_eq]; dsimp only [α, β]
    rw [CReal.mul_sub, ← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h8 : (1 / 2 : Rat) * 16 = 8 := by grind
    have h2 : (1 / 2 : Rat) * 4 = 2 := by grind
    rw [h8, h2]; grind
  rw [harg, ← hqpi_eq] at hhalf
  exact ⟨by rw [hhalf.1, hqpi_sq, ← CReal.ofRat_add]; congr 1; grind,
         by rw [hhalf.2, CReal.sub_self]⟩

public theorem rt_cPi_bounds (hR : RealRefSpec) :
    CReal.ofRat 3 < cPi ∧ cPi < CReal.ofRat (16 / 5) := by
  have h5 := rt_cAtanHalf_ofRat_tail hR (m := 1 / 5) (by rw [Rat.abs_of_nonneg (by grind)]; grind)
    (k := 1) (Nat.le_refl 1)
  have h239 := rt_cAtanHalf_ofRat_tail hR (m := 1 / 239)
    (by rw [Rat.abs_of_nonneg (by grind)]; grind) (k := 1) (Nat.le_refl 1)
  have hs5 : rtAtanSum (1 / 5) 1 = 1 / 5 := by
    change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (1 / 5 : Rat) ^ 1 /
      ((1 : Nat) : Rat) = 1 / 5
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_one, h1]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind
  have hs239 : rtAtanSum (1 / 239) 1 = 1 / 239 := by
    change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (1 / 239 : Rat) ^ 1 /
      ((1 : Nat) : Rat) = 1 / 239
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_one, h1]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind
  have ha5 : (1 / 5 : Rat).abs = 1 / 5 := Rat.abs_of_nonneg (by grind)
  have ha239 : (1 / 239 : Rat).abs = 1 / 239 := Rat.abs_of_nonneg (by grind)
  rw [hs5, ha5] at h5; rw [hs239, ha239] at h239
  have h5_lo : CReal.ofRat (74 / 375) ≤ cAtanHalf (CReal.ofRat (1 / 5)) := by
    have hrat : (74 / 375 : Rat) = 1 / 5 - (1 / 5 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) := by
      have h3 : ((2 * 1 + 1 : Nat) : Rat) = 3 := rfl
      rw [h3, Rat.pow_succ, Rat.pow_succ, Rat.pow_one]; grind
    rw [hrat]; exact h5.1
  have h5_hi : cAtanHalf (CReal.ofRat (1 / 5)) ≤ CReal.ofRat (1 / 5) :=
    (rt_cAtanHalf_nonneg_le_self hR ((CReal.ofRat_le_iff 0 _).mpr (by grind))
      ((CReal.ofRat_le_iff _ _).mpr (by grind))).2
  have h239_lo : CReal.ofRat (1 / 400) ≤ cAtanHalf (CReal.ofRat (1 / 239)) := by
    have hrat : (1 / 400 : Rat) ≤ 1 / 239 - (1 / 239 : Rat) ^ 3 / ((2 * 1 + 1 : Nat) : Rat) := by
      have h3 : ((2 * 1 + 1 : Nat) : Rat) = 3 := rfl
      rw [h3, Rat.pow_succ, Rat.pow_succ, Rat.pow_one]; grind
    exact CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hrat) h239.1
  have h239_hi : cAtanHalf (CReal.ofRat (1 / 239)) ≤ CReal.ofRat (1 / 239) :=
    (rt_cAtanHalf_nonneg_le_self hR ((CReal.ofRat_le_iff 0 _).mpr (by grind))
      ((CReal.ofRat_le_iff _ _).mpr (by grind))).2
  rw [hR.cPi_def_eq]
  have h16nn : (0 : CReal) ≤ CReal.ofRat 16 := (CReal.ofRat_le_iff 0 16).mpr (by decide)
  have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
  have hlo1 : CReal.ofRat (16 * (74 / 375 : Rat)) ≤
      CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) := by
    rw [CReal.ofRat_mul]; exact CReal.mul_le_mul_of_nonneg_left h5_lo h16nn
  have hlo2 : CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239)) ≤
      CReal.ofRat (4 * (1 / 239 : Rat)) := by
    rw [CReal.ofRat_mul]; exact CReal.mul_le_mul_of_nonneg_left h239_hi h4nn
  have hhi1 : CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) ≤
      CReal.ofRat (16 * (1 / 5 : Rat)) := by
    rw [CReal.ofRat_mul]; exact CReal.mul_le_mul_of_nonneg_left h5_hi h16nn
  have hhi2 : CReal.ofRat (4 * (1 / 400 : Rat)) ≤
      CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239)) := by
    rw [CReal.ofRat_mul]; exact CReal.mul_le_mul_of_nonneg_left h239_lo h4nn
  have h3_lt : CReal.ofRat 3 < CReal.ofRat (16 * (74 / 375 : Rat) - 4 * (1 / 239 : Rat)) :=
    (CReal.ofRat_lt_iff _ _).mpr (by grind)
  have h16_gt : CReal.ofRat (16 * (1 / 5 : Rat) - 4 * (1 / 400 : Rat)) < CReal.ofRat (16 / 5) :=
    (CReal.ofRat_lt_iff _ _).mpr (by grind)
  rw [CReal.ofRat_sub] at h3_lt h16_gt
  exact ⟨by grind, by grind⟩

public theorem rt_cPi_pos (hR : RealRefSpec) : (0 : CReal) < cPi := by
  have := (rt_cPi_bounds hR).1; grind

public theorem rt_cSin_cCos_sub_from_half_pi (hR : RealRefSpec) (t : CReal) :
    cSin (CReal.ofRat (1 / 2) * cPi - t) = cCos t ∧
    cCos (CReal.ofRat (1 / 2) * cPi - t) = cSin t := by
  have h := rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * cPi) (-t)
  rw [← CReal.sub_eq_add_neg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2,
    rt_cSin_neg hR, rt_cCos_neg hR] at h
  exact ⟨by grind, by grind⟩

public theorem rt_cSin_cCos_pos_quad1 (hR : RealRefSpec) {t : CReal}
    (ht0 : (0 : CReal) < t) (ht1 : t < CReal.ofRat (1 / 2) * cPi) :
    (0 : CReal) < cSin t ∧ (0 : CReal) < cCos t := by
  have hpi := rt_cPi_bounds hR
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
    (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
  have hhalf_pi_lt2 : CReal.ofRat (1 / 2) * cPi < CReal.ofRat 2 := by
    have h1 := CReal.mul_lt_mul_of_pos_left hpi.2 hhalf_pos
    rw [← CReal.ofRat_mul] at h1
    have h2 : CReal.ofRat ((1 / 2 : Rat) * (16 / 5)) < CReal.ofRat 2 :=
      (CReal.ofRat_lt_iff _ _).mpr (by grind)
    grind
  rcases CReal.le_total t 1 with hle | hge
  · have hcos_ge := rt_cCos_ge_half_unit hR (by rw [CReal.ofRat_neg, CReal.ofRat_one]; grind) hle
    exact ⟨rt_cSin_pos_unit hR ht0 hle,
      ⟨CReal.le_trans hhalf_pos.1 hcos_ge, fun h0 =>
        hhalf_pos.2 (CReal.le_antisymm hhalf_pos.1 (h0 ▸ hcos_ge))⟩⟩
  · let s : CReal := CReal.ofRat (1 / 2) * cPi - t
    have hs0 : (0 : CReal) < s := by dsimp only [s]; grind
    have hs1 : s ≤ 1 := by dsimp only [s]; grind
    have hshift := rt_cSin_cCos_sub_from_half_pi hR s
    have ht_eq : CReal.ofRat (1 / 2) * cPi - s = t := by dsimp only [s]; grind
    rw [ht_eq] at hshift
    rw [hshift.1, hshift.2]
    have hcos_ge := rt_cCos_ge_half_unit hR (by rw [CReal.ofRat_neg, CReal.ofRat_one]; grind) hs1
    exact ⟨⟨CReal.le_trans hhalf_pos.1 hcos_ge, fun h0 =>
        hhalf_pos.2 (CReal.le_antisymm hhalf_pos.1 (h0 ▸ hcos_ge))⟩,
      rt_cSin_pos_unit hR hs0 hs1⟩

public theorem rt_cSin_strictMono_half_pi (hR : RealRefSpec) {a b : CReal}
    (ha : -(CReal.ofRat (1 / 2) * cPi) ≤ a) (hab : a < b) (hb : b ≤ CReal.ofRat (1 / 2) * cPi) :
    cSin a < cSin b := by
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
    (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
  let m := CReal.ofRat (1 / 2) * (a + b)
  let d := CReal.ofRat (1 / 2) * (b - a)
  have h1 := (rt_cSin_cCos_add hR m d).1
  have h2 := (rt_cSin_cCos_add hR m (-d)).1
  have hsum : m + d = b := by dsimp only [m, d]; grind
  have hdif : m + -d = a := by dsimp only [m, d]; grind
  rw [hsum] at h1; rw [hdif, rt_cSin_neg hR, rt_cCos_neg hR] at h2
  have hsub : cSin b - cSin a = CReal.ofRat 2 * cCos m * cSin d := by grind
  have h2pi : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
  have hm_lt : m < CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_lt_mul_of_pos_left (show a + b < cPi by grind) hhalf_pos; exact h
  have hnm_lt : -m < CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_lt_mul_of_pos_left (show -(a + b) < cPi by grind) hhalf_pos
    rw [CReal.mul_neg] at h; exact h
  have hcm : (0 : CReal) < cCos m := by
    rcases CReal.le_total 0 m with hm | hm
    · by_cases hm0 : m = 0
      · rw [hm0, rt_cCos_zero hR]; exact CReal.zero_lt_one
      · exact (rt_cSin_cCos_pos_quad1 hR ⟨hm, Ne.symm hm0⟩ hm_lt).2
    · by_cases hm0 : m = 0
      · rw [hm0, rt_cCos_zero hR]; exact CReal.zero_lt_one
      · rw [← rt_cCos_neg hR]
        exact (rt_cSin_cCos_pos_quad1 hR ⟨by grind, fun h0 => hm0 (by grind)⟩ hnm_lt).2
  have hd_pos : (0 : CReal) < d := by
    have h := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < b - a by grind) hhalf_pos
    rwa [CReal.mul_zero] at h
  have hd_le : d ≤ CReal.ofRat (1 / 2) * cPi :=
    CReal.mul_le_mul_of_nonneg_left (show b - a ≤ cPi by grind) hhalf_pos.1
  have hsd : (0 : CReal) < cSin d := by
    by_cases hdeq : d = CReal.ofRat (1 / 2) * cPi
    · rw [hdeq, (rt_cSin_cCos_half_pi hR).1]; exact CReal.zero_lt_one
    · exact (rt_cSin_cCos_pos_quad1 hR hd_pos ⟨hd_le, hdeq⟩).1
  have hpos : (0 : CReal) < CReal.ofRat 2 * cCos m * cSin d := by
    have h2c : (0 : CReal) < CReal.ofRat 2 * cCos m := by
      have := CReal.mul_lt_mul_of_pos_left hcm ((CReal.ofRat_lt_iff 0 2).mpr (by decide))
      rwa [CReal.mul_zero] at this
    have := CReal.mul_lt_mul_of_pos_left hsd h2c; rwa [CReal.mul_zero] at this
  grind

public theorem rt_cSin_inj_half_pi (hR : RealRefSpec) {a b : CReal}
    (ha1 : -(CReal.ofRat (1 / 2) * cPi) ≤ a) (ha2 : a ≤ CReal.ofRat (1 / 2) * cPi)
    (hb1 : -(CReal.ofRat (1 / 2) * cPi) ≤ b) (hb2 : b ≤ CReal.ofRat (1 / 2) * cPi)
    (heq : cSin a = cSin b) : a = b := by
  rcases CReal.le_total a b with hle | hge
  · by_cases h : a = b; · exact h
    · exfalso; have hlt := rt_cSin_strictMono_half_pi hR ha1 ⟨hle, h⟩ hb2
      rw [heq] at hlt; exact hlt.2 rfl
  · by_cases h : b = a; · exact h.symm
    · exfalso; have hlt := rt_cSin_strictMono_half_pi hR hb1 ⟨hge, h⟩ ha2
      rw [heq] at hlt; exact hlt.2 rfl

public theorem rt_cSin_cCos_pi (hR : RealRefSpec) : cSin cPi = 0 ∧ cCos cPi = -1 := by
  have h := rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * cPi) (CReal.ofRat (1 / 2) * cPi)
  have harg : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
  rw [harg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2] at h
  exact ⟨by grind, by grind⟩

public theorem rt_cCos_ne_one_of_pos_lt_two_pi (hR : RealRefSpec) {θ : CReal}
    (h0 : (0 : CReal) < θ) (h1 : θ < CReal.ofRat 2 * cPi) : cCos θ ≠ 1 := by
  intro heq
  let t := CReal.ofRat (1 / 2) * θ
  have h2t : cCos θ = 1 - CReal.ofRat 2 * (cSin t * cSin t) := by
    have h := (rt_cSin_cCos_add hR t t).2
    have hsq := rt_cSin_sq_add_cCos_sq hR t
    have harg : t + t = θ := by dsimp only [t]; grind
    rw [harg] at h; grind
  rw [h2t] at heq
  have hsin0 : cSin t = 0 := by
    have hsq0 : cSin t * cSin t = 0 := by grind
    exact (CReal.mul_eq_zero_iff.mp hsq0).elim id id
  have hhalf_pos : (0 : CReal) < CReal.ofRat (1 / 2) :=
    (CReal.ofRat_lt_iff 0 (1 / 2)).mpr (by grind)
  have ht0 : (0 : CReal) < t := by
    have h := CReal.mul_lt_mul_of_pos_left h0 hhalf_pos; rwa [CReal.mul_zero] at h
  have htpi : t < cPi := by
    have h := CReal.mul_lt_mul_of_pos_left h1 hhalf_pos
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind,
      CReal.ofRat_one, CReal.one_mul] at h; exact h
  rcases CReal.le_total t (CReal.ofRat (1 / 2) * cPi) with hle | hge
  · by_cases heq2 : t = CReal.ofRat (1 / 2) * cPi
    · rw [heq2, (rt_cSin_cCos_half_pi hR).1] at hsin0; exact CReal.one_ne_zero hsin0
    · have hp := (rt_cSin_cCos_pos_quad1 hR ht0 ⟨hle, heq2⟩).1; rw [hsin0] at hp; exact hp.2 rfl
  · by_cases heq2 : CReal.ofRat (1 / 2) * cPi = t
    · rw [← heq2, (rt_cSin_cCos_half_pi hR).1] at hsin0; exact CReal.one_ne_zero hsin0
    · let s := cPi - t
      have hs0 : (0 : CReal) < s := by dsimp only [s]; grind
      have h2pi : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
      have hs1 : s < CReal.ofRat (1 / 2) * cPi := by
        have hgt : CReal.ofRat (1 / 2) * cPi < t := ⟨hge, heq2⟩
        dsimp only [s]; grind
      have hsin_s : cSin s = cSin t := by
        have h := (rt_cSin_cCos_add hR cPi (-t)).1
        rw [← CReal.sub_eq_add_neg, (rt_cSin_cCos_pi hR).1, (rt_cSin_cCos_pi hR).2,
          rt_cSin_neg hR] at h
        dsimp only [s]; grind
      have hp := (rt_cSin_cCos_pos_quad1 hR hs0 hs1).1
      rw [hsin_s, hsin0] at hp; exact hp.2 rfl

/-! ## 5. Remaining `cAtan` Identities (`zero`, `neg`, `bounds`, `add_inv`, `lip`, `double`) -/

public theorem rt_cAtan_zero (hR : RealRefSpec) : cAtan 0 = 0 := by
  rw [hR.cAtan_def_eq 0]
  change CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve 0)) = 0
  have hh0 : rtAtanHalve 0 = 0 := by
    unfold rtAtanHalve; have : (1 : CReal) + 0 * 0 = 1 := by grind
    rw [this, rt_cSqrt_one]; grind
  rw [hh0, hh0, rt_cAtanHalf_zero hR, CReal.mul_zero]

public theorem rt_cAtan_neg (hR : RealRefSpec) (x : CReal) : cAtan (-x) = -cAtan x := by
  rw [hR.cAtan_def_eq (-x), hR.cAtan_def_eq x]
  change CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve (-x))) =
    -(CReal.ofRat 4 * cAtanHalf (rtAtanHalve (rtAtanHalve x)))
  rw [rt_atanHalve_neg, rt_atanHalve_neg]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  rw [rt_cAtanHalf_neg hR h2.1 h2.2]; grind

public theorem rt_cAtan_nonneg (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) : 0 ≤ cAtan x := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hn1 := (rt_atanHalve_nonneg_le_half x hx).1
  have hn2 := (rt_atanHalve_nonneg_le_half (rtAtanHalve x) hn1).1
  have h := (rt_cAtanHalf_nonneg_le_self hR hn2 h2.2).1
  exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 4).mpr (by decide)) h

public theorem rt_cAtan_le_self_nonneg (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) :
    cAtan x ≤ x := by
  rw [hR.cAtan_def_eq x]
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hn1 := rt_atanHalve_nonneg_le_half x hx
  have hn2 := rt_atanHalve_nonneg_le_half (rtAtanHalve x) hn1.1
  have h := (rt_cAtanHalf_nonneg_le_self hR hn2.1 h2.2).2
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
  have hq : rtAtanHalve (rtAtanHalve x) ≤ CReal.ofRat (1 / 4) * x := by
    have h1' := CReal.mul_le_mul_of_nonneg_left hn1.2 hhalf_nn
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * (1 / 2) = 1 / 4 by grind] at h1'
    exact CReal.le_trans hn2.2 h1'
  have hm := CReal.mul_le_mul_of_nonneg_left (CReal.le_trans h hq)
    ((CReal.ofRat_le_iff 0 4).mpr (by decide))
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (4 : Rat) * (1 / 4) = 1 by grind,
    CReal.ofRat_one, CReal.one_mul] at hm; exact hm

public theorem rt_cAtan_bounds (hR : RealRefSpec) (x : CReal) :
    -(CReal.ofRat (1 / 2) * cPi) < cAtan x ∧ cAtan x < CReal.ofRat (1 / 2) * cPi := by
  have h1 := rt_atanHalve_abs_le_one x
  have h2 := rt_atanHalve_unit_le_half h1.1 h1.2
  have hhb := rt_cAtanHalf_bounds hR h2.1 h2.2
  have hpi := rt_cPi_bounds hR
  have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
  have h2bnd : CReal.ofRat (-2) ≤ cAtan x ∧ cAtan x ≤ CReal.ofRat 2 := by
    rw [hR.cAtan_def_eq x]
    have hl := CReal.mul_le_mul_of_nonneg_left hhb.1 h4nn
    have hr := CReal.mul_le_mul_of_nonneg_left hhb.2 h4nn
    rw [← CReal.ofRat_mul, show (4 : Rat) * -(1 / 2) = -2 by grind] at hl
    rw [← CReal.ofRat_mul, show (4 : Rat) * (1 / 2) = 2 by grind] at hr
    exact ⟨hl, hr⟩
  have hcos_pos : (0 : CReal) < cCos (cAtan x) := by
    rw [(rt_cSin_cCos_cAtan hR x).2]
    exact rt_creal_div_pos CReal.zero_lt_one
      (rt_cSqrt_pos (by have := CReal.sq_nonneg x; grind))
  have hcos_nonpos_hi : ∀ t : CReal, CReal.ofRat (1 / 2) * cPi ≤ t → t ≤ cPi → cCos t ≤ 0 := by
    intro t ht1 ht2
    let s := t - CReal.ofRat (1 / 2) * cPi
    have hshift : cCos t = -cSin s := by
      have h := (rt_cSin_cCos_add hR s (CReal.ofRat (1 / 2) * cPi)).2
      have harg : s + CReal.ofRat (1 / 2) * cPi = t := by dsimp only [s]; grind
      rw [harg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2] at h; grind
    rw [hshift]
    have h2pi : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
    have hs_nn : 0 ≤ cSin s := by
      by_cases hs0 : s = 0
      · rw [hs0, rt_cSin_zero hR]; exact CReal.le_refl 0
      · by_cases hs1 : s = CReal.ofRat (1 / 2) * cPi
        · rw [hs1, (rt_cSin_cCos_half_pi hR).1]; exact CReal.zero_lt_one.1
        · exact (rt_cSin_cCos_pos_quad1 hR ⟨by dsimp only [s]; grind, Ne.symm hs0⟩
            ⟨by dsimp only [s]; grind, hs1⟩).1.1
    grind
  constructor
  · rcases CReal.le_total (-(CReal.ofRat (1 / 2) * cPi)) (cAtan x) with h | h
    · by_cases heq : -(CReal.ofRat (1 / 2) * cPi) = cAtan x
      · exfalso
        have hnp := hcos_nonpos_hi (-cAtan x) (by grind) (by grind)
        rw [rt_cCos_neg hR] at hnp; grind
      · exact ⟨h, heq⟩
    · exfalso
      have hnp := hcos_nonpos_hi (-cAtan x) (by grind) (by grind)
      rw [rt_cCos_neg hR] at hnp; grind
  · rcases CReal.le_total (cAtan x) (CReal.ofRat (1 / 2) * cPi) with h | h
    · by_cases heq : cAtan x = CReal.ofRat (1 / 2) * cPi
      · exfalso
        have hnp := hcos_nonpos_hi (cAtan x) (by grind) (by grind)
        grind
      · exact ⟨h, heq⟩
    · exfalso
      have hnp := hcos_nonpos_hi (cAtan x) h (by grind)
      grind

public theorem rt_cAtan_le_half_pi (hR : RealRefSpec) (x : CReal) :
    cAtan x ≤ CReal.ofRat (1 / 2) * cPi := (rt_cAtan_bounds hR x).2.1

public theorem rt_cAtan_one (hR : RealRefSpec) : cAtan 1 = CReal.ofRat (1 / 4) * cPi := by
  have hb := rt_cAtan_bounds hR 1
  have hpi := rt_cPi_pos hR
  have hq_pos : (0 : CReal) < CReal.ofRat (1 / 4) * cPi := by
    have := CReal.mul_lt_mul_of_pos_left hpi ((CReal.ofRat_lt_iff 0 (1 / 4)).mpr (by grind))
    rwa [CReal.mul_zero] at this
  have hq_lt : CReal.ofRat (1 / 4) * cPi < CReal.ofRat (1 / 2) * cPi :=
    CReal.mul_lt_mul_of_pos_right ((CReal.ofRat_lt_iff (1 / 4) (1 / 2)).mpr (by grind)) hpi
  have hs1 := (rt_cSin_cCos_cAtan hR 1).1
  have h2 : (1 : CReal) + 1 * 1 = CReal.ofRat 2 := by grind
  rw [h2] at hs1
  have hq_sin : cSin (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) := by
    have h := (rt_cSin_cCos_add hR (CReal.ofRat (1 / 4) * cPi) (CReal.ofRat (1 / 4) * cPi))
    have harg : CReal.ofRat (1 / 4) * cPi + CReal.ofRat (1 / 4) * cPi =
        CReal.ofRat (1 / 2) * cPi := by
      rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind
    rw [harg, (rt_cSin_cCos_half_pi hR).1, (rt_cSin_cCos_half_pi hR).2] at h
    have hpos := rt_cSin_cCos_pos_quad1 hR hq_pos hq_lt
    have hsc_eq : cSin (CReal.ofRat (1 / 4) * cPi) = cCos (CReal.ofRat (1 / 4) * cPi) :=
      CReal.eq_of_sq_eq hpos.1.1 hpos.2.1 (by grind)
    have hsq : cSin (CReal.ofRat (1 / 4) * cPi) * cSin (CReal.ofRat (1 / 4) * cPi) =
        CReal.ofRat (1 / 2) := by
      rw [← hsc_eq] at h
      have h2s : CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 4) * cPi) *
          cSin (CReal.ofRat (1 / 4) * cPi)) = 1 := by grind
      have hm := congrArg (CReal.ofRat (1 / 2) * ·) h2s
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (1 / 2 : Rat) * 2 = 1 by grind,
        CReal.ofRat_one, CReal.one_mul, CReal.mul_one] at hm; exact hm
    have h2pos : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by decide)
    apply CReal.eq_of_sq_eq hpos.1.1 (rt_creal_div_pos CReal.zero_lt_one (rt_cSqrt_pos h2pos)).1
    rw [hsq]
    have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = CReal.ofRat 2 :=
      cSqrt_mul_self h2pos.1
    have hne : cSqrt (CReal.ofRat 2) ≠ 0 := (rt_cSqrt_pos h2pos).2.symm
    have h12 : (1 : CReal) / CReal.ofRat 2 = CReal.ofRat (1 / 2) := by
      rw [CReal.ofRat_div, CReal.ofRat_one]
    rw [← h12]; grind
  exact rt_cSin_inj_half_pi hR hb.1.1 hb.2.1 (by grind) hq_lt.1 (by rw [hs1, hq_sin])

public theorem rt_cAtan_add_inv (hR : RealRefSpec) {u : CReal} (hu : (0 : CReal) < u) :
    cAtan u + cAtan (1 / u) = CReal.ofRat (1 / 2) * cPi := by
  have hb1 := rt_cAtan_bounds hR u
  have hb2 := rt_cAtan_bounds hR (1 / u)
  have hu_nn : 0 ≤ cAtan u := rt_cAtan_nonneg hR hu.1
  have h1 := rt_cSin_cCos_cAtan hR u
  have h2 := rt_cSin_cCos_cAtan hR (1 / u)
  have hsin_eq : cSin (cAtan (1 / u)) = cSin (CReal.ofRat (1 / 2) * cPi - cAtan u) := by
    rw [h2.1, (rt_cSin_cCos_sub_from_half_pi hR (cAtan u)).1, h1.2]
    have hsq : u * cSqrt (1 + (1 / u) * (1 / u)) = cSqrt (1 + u * u) := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg hu.1 (cSqrt_nonneg _)) (cSqrt_nonneg _)
      have hne : u ≠ 0 := hu.2.symm
      have hsq1 : cSqrt (1 + (1 / u) * (1 / u)) * cSqrt (1 + (1 / u) * (1 / u)) =
          1 + (1 / u) * (1 / u) := cSqrt_mul_self (by have := CReal.sq_nonneg (1 / u); grind)
      have hsq2 : cSqrt (1 + u * u) * cSqrt (1 + u * u) = 1 + u * u :=
        cSqrt_mul_self (by have := CReal.sq_nonneg u; grind)
      grind
    have hne1 : cSqrt (1 + (1 / u) * (1 / u)) ≠ 0 :=
      (rt_cSqrt_pos (by have := CReal.sq_nonneg (1 / u); grind)).2.symm
    have hne2 : cSqrt (1 + u * u) ≠ 0 :=
      (rt_cSqrt_pos (by have := CReal.sq_nonneg u; grind)).2.symm
    have hne3 : u ≠ 0 := hu.2.symm
    grind
  have heq := rt_cSin_inj_half_pi hR hb2.1.1 hb2.2.1 (by grind) (by grind) hsin_eq
  grind

public theorem rt_cAtan_sub_nonneg (hR : RealRefSpec) {x y : CReal}
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    cAtan x - cAtan y = cAtan ((x - y) / (1 + x * y)) := by
  have hx : 0 ≤ x := CReal.le_trans hy hyx
  have hb_x := rt_cAtan_bounds hR x
  have hb_y := rt_cAtan_bounds hR y
  have hxy_nn : 0 ≤ x * y := CReal.mul_nonneg hx hy
  have hden_pos : (0 : CReal) < 1 + x * y := by grind
  let q : CReal := (x - y) / (1 + x * y)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]; rw [CReal.div_eq_mul_inv]
    exact CReal.mul_nonneg (by grind) (rt_creal_inv_pos hden_pos).1
  have hb_q := rt_cAtan_bounds hR q
  have hsin_diff : cSin (cAtan x - cAtan y) = cSin (cAtan q) := by
    have hadd := (rt_cSin_cCos_add hR (cAtan x) (-cAtan y)).1
    rw [← CReal.sub_eq_add_neg, rt_cSin_neg hR, rt_cCos_neg hR] at hadd
    rw [hadd, (rt_cSin_cCos_cAtan hR x).1, (rt_cSin_cCos_cAtan hR x).2,
      (rt_cSin_cCos_cAtan hR y).1, (rt_cSin_cCos_cAtan hR y).2, (rt_cSin_cCos_cAtan hR q).1]
    have hrt_eq : (1 + x * y) * cSqrt (1 + q * q) = cSqrt (1 + x * x) * cSqrt (1 + y * y) := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg hden_pos.1 (cSqrt_nonneg _))
        (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
      have hsqx : cSqrt (1 + x * x) * cSqrt (1 + x * x) = 1 + x * x :=
        cSqrt_mul_self (by have := CReal.sq_nonneg x; grind)
      have hsqy : cSqrt (1 + y * y) * cSqrt (1 + y * y) = 1 + y * y :=
        cSqrt_mul_self (by have := CReal.sq_nonneg y; grind)
      have hsqq : cSqrt (1 + q * q) * cSqrt (1 + q * q) = 1 + q * q :=
        cSqrt_mul_self (by have := CReal.sq_nonneg q; grind)
      have hne : 1 + x * y ≠ 0 := hden_pos.2.symm
      dsimp only [q] at hsqq ⊢; grind
    have hne1 : cSqrt (1 + x * x) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg x; grind)).2.symm
    have hne2 : cSqrt (1 + y * y) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg y; grind)).2.symm
    have hne3 : cSqrt (1 + q * q) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg q; grind)).2.symm
    have hne4 : 1 + x * y ≠ 0 := hden_pos.2.symm
    dsimp only [q] at hrt_eq ⊢; grind
  have hlo : -(CReal.ofRat (1 / 2) * cPi) ≤ cAtan x - cAtan y := by
    have := rt_cAtan_nonneg hR hx; grind
  have hhi : cAtan x - cAtan y ≤ CReal.ofRat (1 / 2) * cPi := by
    have := rt_cAtan_nonneg hR hy; grind
  exact rt_cSin_inj_half_pi hR hlo hhi hb_q.1.1 hb_q.2.1 hsin_diff

public theorem rt_cAtan_lipschitz (hR : RealRefSpec) {x y : CReal} {r : Rat} (hr : 0 ≤ r)
    (hxy : CReal.ofRat (-r) ≤ x - y ∧ x - y ≤ CReal.ofRat r) :
    CReal.ofRat (-r) ≤ cAtan x - cAtan y ∧ cAtan x - cAtan y ≤ CReal.ofRat r := by
  have hord : ∀ a b : CReal, a ≤ b → 0 ≤ cAtan b - cAtan a ∧ cAtan b - cAtan a ≤ b - a := by
    intro a b hab
    rcases CReal.le_total 0 a with ha | ha
    · rw [rt_cAtan_sub_nonneg hR ha hab]
      have hden : 1 ≤ 1 + b * a := by
        have := CReal.mul_nonneg (CReal.le_trans ha hab) ha; grind
      have hq_nn : 0 ≤ (b - a) / (1 + b * a) := by
        rw [CReal.div_eq_mul_inv]; exact CReal.mul_nonneg (by grind) (rt_creal_inv_pos (by grind)).1
      have hq_le : (b - a) / (1 + b * a) ≤ b - a := by
        have hp : (0 : CReal) < 1 + b * a := by grind
        have hi := rt_creal_inv_pos hp
        have h1 := CReal.mul_le_mul_of_nonneg_right hden hi.1
        rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1
        rw [CReal.div_eq_mul_inv]
        have := CReal.mul_le_mul_of_nonneg_left h1 (show 0 ≤ b - a by grind)
        rwa [CReal.mul_one] at this
      exact ⟨rt_cAtan_nonneg hR hq_nn, CReal.le_trans (rt_cAtan_le_self_nonneg hR hq_nn) hq_le⟩
    · rcases CReal.le_total 0 b with hb | hb
      · have h1 := rt_cAtan_nonneg hR hb
        have h2 := rt_cAtan_nonneg hR (show 0 ≤ -a by grind)
        have h3 := rt_cAtan_le_self_nonneg hR hb
        have h4 := rt_cAtan_le_self_nonneg hR (show 0 ≤ -a by grind)
        rw [rt_cAtan_neg hR] at h2 h4; exact ⟨by grind, by grind⟩
      · have hnb : 0 ≤ -b := by grind
        have hnba : -b ≤ -a := by grind
        have h := rt_cAtan_sub_nonneg hR hnb hnba
        rw [rt_cAtan_neg hR, rt_cAtan_neg hR] at h
        have hden : 1 ≤ 1 + (-a) * (-b) := by
          have := CReal.mul_nonneg (CReal.le_trans hnb hnba) hnb; grind
        have hq_nn : 0 ≤ (-a - -b) / (1 + (-a) * (-b)) := by
          rw [CReal.div_eq_mul_inv]
          exact CReal.mul_nonneg (by grind) (rt_creal_inv_pos (by grind)).1
        have hq_le : (-a - -b) / (1 + (-a) * (-b)) ≤ b - a := by
          have hp : (0 : CReal) < 1 + (-a) * (-b) := by grind
          have hi := rt_creal_inv_pos hp
          have h1 := CReal.mul_le_mul_of_nonneg_right hden hi.1
          rw [CReal.one_mul, CReal.mul_inv_cancel hp.2.symm] at h1
          rw [CReal.div_eq_mul_inv]
          have := CReal.mul_le_mul_of_nonneg_left h1 (show 0 ≤ -a - -b by grind)
          rw [CReal.mul_one] at this; grind
        have heq : cAtan b - cAtan a = cAtan ((-a - -b) / (1 + (-a) * (-b))) := by grind
        rw [heq]
        exact ⟨rt_cAtan_nonneg hR hq_nn, CReal.le_trans (rt_cAtan_le_self_nonneg hR hq_nn) hq_le⟩
  rcases CReal.le_total y x with hle | hge
  · have h := hord y x hle
    have hr0 : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hr
    exact ⟨by grind, by grind⟩
  · have h := hord x y hge
    have hr0 : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hr
    exact ⟨by grind, by grind⟩

public theorem rt_cAtan_strictMono (hR : RealRefSpec) {a b : CReal} (hab : a < b) :
    cAtan a < cAtan b := by
  have hb_a := rt_cAtan_bounds hR a; have hb_b := rt_cAtan_bounds hR b
  have hs_lt : cSin (cAtan a) < cSin (cAtan b) := by
    rw [(rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR b).1]
    have hdiff : b / cSqrt (1 + b * b) - a / cSqrt (1 + a * a) =
        (b * cSqrt (1 + a * a) - a * cSqrt (1 + b * b)) /
          (cSqrt (1 + a * a) * cSqrt (1 + b * b)) := by
      have h1 : cSqrt (1 + a * a) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg a; grind)).2.symm
      have h2 : cSqrt (1 + b * b) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg b; grind)).2.symm
      grind
    have hnum_pos : (0 : CReal) < b * cSqrt (1 + a * a) - a * cSqrt (1 + b * b) := by
      have hsa := rt_cSqrt_pos (show (0 : CReal) < 1 + a * a by have := CReal.sq_nonneg a; grind)
      have hsb := rt_cSqrt_pos (show (0 : CReal) < 1 + b * b by have := CReal.sq_nonneg b; grind)
      rcases CReal.le_total 0 a with ha | ha
      · have hsq_lt : (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) <
            (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) := by
          have h1 : cSqrt (1 + b * b) * cSqrt (1 + b * b) = 1 + b * b :=
            cSqrt_mul_self (by have := CReal.sq_nonneg b; grind)
          have h2 : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
            cSqrt_mul_self (by have := CReal.sq_nonneg a; grind)
          have hba : (0 : CReal) < (b - a) * (b + a) := by
            have := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < b + a by grind)
              (show (0 : CReal) < b - a by grind)
            rwa [CReal.mul_zero] at this
          have hl : (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) = a * a * (1 + b * b) := by
            rw [← h1]; grind
          have hr : (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) = b * b * (1 + a * a) := by
            rw [← h2]; grind
          rw [hl, hr]; grind
        rcases CReal.le_total (b * cSqrt (1 + a * a)) (a * cSqrt (1 + b * b)) with hle | hge
        · exfalso
          have hnn1 : 0 ≤ b * cSqrt (1 + a * a) := CReal.mul_nonneg (by grind) hsa.1
          have hnn2 : 0 ≤ a * cSqrt (1 + b * b) := CReal.mul_nonneg ha hsb.1
          have := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hnn1)
            (CReal.mul_le_mul_of_nonneg_right hle hnn2)
          grind
        · refine ⟨by grind, fun h0 => ?_⟩
          have heq : b * cSqrt (1 + a * a) = a * cSqrt (1 + b * b) := by grind
          rw [heq] at hsq_lt; exact hsq_lt.2 rfl
      · rcases CReal.le_total 0 b with hb | hb
        · by_cases ha0 : a = 0
          · subst ha0; have hp := CReal.mul_lt_mul_of_pos_left hsa (by grind : (0 : CReal) < b)
            rw [CReal.mul_zero] at hp; grind
          · have h1 := CReal.mul_le_mul_of_nonneg_left hsa.1 hb
            have h2 := CReal.mul_lt_mul_of_pos_left hsb (show (0 : CReal) < -a by grind)
            rw [CReal.mul_zero] at h1 h2; grind
        · have hsq_lt : (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) <
              (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) := by
            have h1 : cSqrt (1 + b * b) * cSqrt (1 + b * b) = 1 + b * b :=
              cSqrt_mul_self (by have := CReal.sq_nonneg b; grind)
            have h2 : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
              cSqrt_mul_self (by have := CReal.sq_nonneg a; grind)
            have hba : (0 : CReal) < (b - a) * (-(a + b)) := by
              have := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < -(a + b) by grind)
                (show (0 : CReal) < b - a by grind)
              rwa [CReal.mul_zero] at this
            have hl : (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) = b * b * (1 + a * a) := by
              rw [← h2]; grind
            have hr : (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) = a * a * (1 + b * b) := by
              rw [← h1]; grind
            rw [hl, hr]; grind
          rcases CReal.le_total (b * cSqrt (1 + a * a)) (a * cSqrt (1 + b * b)) with hle | hge
          · exfalso
            have hnn1 : 0 ≤ -(a * cSqrt (1 + b * b)) := by
              have := CReal.mul_nonneg (show 0 ≤ -a by grind) hsb.1; grind
            have hnn2 : 0 ≤ -(b * cSqrt (1 + a * a)) := by
              have := CReal.mul_nonneg (show 0 ≤ -b by grind) hsa.1; grind
            have hneg_le : -(a * cSqrt (1 + b * b)) ≤ -(b * cSqrt (1 + a * a)) := by grind
            have hm := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hneg_le hnn1)
              (CReal.mul_le_mul_of_nonneg_right hneg_le hnn2)
            have hs1 : (-(a * cSqrt (1 + b * b))) * (-(a * cSqrt (1 + b * b))) =
                (a * cSqrt (1 + b * b)) * (a * cSqrt (1 + b * b)) := by grind
            have hs2 : (-(b * cSqrt (1 + a * a))) * (-(b * cSqrt (1 + a * a))) =
                (b * cSqrt (1 + a * a)) * (b * cSqrt (1 + a * a)) := by grind
            rw [hs1, hs2] at hm; grind
          · refine ⟨by grind, fun h0 => ?_⟩
            have heq : b * cSqrt (1 + a * a) = a * cSqrt (1 + b * b) := by grind
            rw [heq] at hsq_lt; exact hsq_lt.2 rfl
    have hden_pos : (0 : CReal) < cSqrt (1 + a * a) * cSqrt (1 + b * b) := by
      have := CReal.mul_lt_mul_of_pos_left
        (rt_cSqrt_pos (show (0 : CReal) < 1 + b * b by have := CReal.sq_nonneg b; grind))
        (rt_cSqrt_pos (show (0 : CReal) < 1 + a * a by have := CReal.sq_nonneg a; grind))
      rwa [CReal.mul_zero] at this
    have hpos := rt_creal_div_pos hnum_pos hden_pos
    rw [← hdiff] at hpos; grind
  rcases CReal.le_total (cAtan a) (cAtan b) with hle | hge
  · refine ⟨hle, fun heq => by rw [heq] at hs_lt; exact hs_lt.2 rfl⟩
  · exfalso
    by_cases heq : cAtan b = cAtan a
    · rw [heq] at hs_lt; exact hs_lt.2 rfl
    · have := rt_cSin_strictMono_half_pi hR hb_b.1.1 ⟨hge, heq⟩ hb_a.2.1; grind

public theorem rt_cAtan_double_lt1 (hR : RealRefSpec) {a : CReal}
    (ha1 : -(1 : CReal) < a) (ha2 : a < 1) :
    cAtan (CReal.ofRat 2 * a / (1 - a * a)) = CReal.ofRat 2 * cAtan a := by
  have h1ma2 : (0 : CReal) < 1 - a * a := by
    have := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < 1 - a by grind)
      (show (0 : CReal) < 1 + a by grind)
    rw [CReal.mul_zero] at this; grind
  have hb_l := rt_cAtan_bounds hR (CReal.ofRat 2 * a / (1 - a * a))
  have ha_hi : cAtan a < CReal.ofRat (1 / 4) * cPi := by
    rw [← rt_cAtan_one hR]; exact rt_cAtan_strictMono hR ha2
  have ha_lo : -(CReal.ofRat (1 / 4) * cPi) < cAtan a := by
    have h := rt_cAtan_strictMono hR ha1
    rw [rt_cAtan_neg hR, rt_cAtan_one hR] at h; exact h
  have hsin_eq : cSin (cAtan (CReal.ofRat 2 * a / (1 - a * a))) =
      cSin (CReal.ofRat 2 * cAtan a) := by
    have h2 := (rt_cSin_cCos_add hR (cAtan a) (cAtan a)).1
    have harg : cAtan a + cAtan a = CReal.ofRat 2 * cAtan a := by grind
    rw [harg, (rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR a).2] at h2
    rw [(rt_cSin_cCos_cAtan hR _).1, h2]
    let q := CReal.ofRat 2 * a / (1 - a * a)
    have hrt : (1 - a * a) * cSqrt (1 + q * q) = 1 + a * a := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg h1ma2.1 (cSqrt_nonneg _))
        (by have := CReal.sq_nonneg a; grind)
      have hsq : cSqrt (1 + q * q) * cSqrt (1 + q * q) = 1 + q * q :=
        cSqrt_mul_self (by have := CReal.sq_nonneg q; grind)
      have hne : 1 - a * a ≠ 0 := h1ma2.2.symm
      dsimp only [q] at hsq ⊢; grind
    have hsqa : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
      cSqrt_mul_self (by have := CReal.sq_nonneg a; grind)
    have hne1 : cSqrt (1 + a * a) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg a; grind)).2.symm
    have hne2 : cSqrt (1 + q * q) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg q; grind)).2.symm
    have hne3 : 1 - a * a ≠ 0 := h1ma2.2.symm
    have hne4 : 1 + a * a ≠ 0 := by have := CReal.sq_nonneg a; grind
    dsimp only [q] at hrt ⊢; grind
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have hlo : -(CReal.ofRat (1 / 2) * cPi) ≤ CReal.ofRat 2 * cAtan a := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_lo.1 h2nn
    rw [CReal.mul_neg, ← CReal.mul_assoc, ← CReal.ofRat_mul,
      show (2 : Rat) * (1 / 4) = 1 / 2 by grind] at h; exact h
  have hhi : CReal.ofRat 2 * cAtan a ≤ CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_hi.1 h2nn
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 4) = 1 / 2 by grind] at h
    exact h
  exact rt_cSin_inj_half_pi hR hb_l.1.1 hb_l.2.1 hlo hhi hsin_eq

public theorem rt_cAtan_double_gt1 (hR : RealRefSpec) {a : CReal} (ha : 1 < a) :
    cAtan (CReal.ofRat 2 * a / (1 - a * a)) + cPi = CReal.ofRat 2 * cAtan a := by
  have ha2m1 : (0 : CReal) < a * a - 1 := by
    have := CReal.mul_lt_mul_of_pos_left (show (0 : CReal) < a - 1 by grind)
      (show (0 : CReal) < a + 1 by grind)
    rw [CReal.mul_zero] at this; grind
  have hb_l := rt_cAtan_bounds hR (CReal.ofRat 2 * a / (1 - a * a))
  have hb_a := rt_cAtan_bounds hR a
  have ha_lo : CReal.ofRat (1 / 4) * cPi < cAtan a := by
    rw [← rt_cAtan_one hR]; exact rt_cAtan_strictMono hR ha
  have hsin_eq : cSin (cAtan (CReal.ofRat 2 * a / (1 - a * a))) =
      cSin (CReal.ofRat 2 * cAtan a - cPi) := by
    have hsub := (rt_cSin_cCos_add hR (CReal.ofRat 2 * cAtan a) (-cPi)).1
    rw [← CReal.sub_eq_add_neg, rt_cSin_neg hR, rt_cCos_neg hR, (rt_cSin_cCos_pi hR).1,
      (rt_cSin_cCos_pi hR).2] at hsub
    have h2 := (rt_cSin_cCos_add hR (cAtan a) (cAtan a)).1
    have harg : cAtan a + cAtan a = CReal.ofRat 2 * cAtan a := by grind
    rw [harg, (rt_cSin_cCos_cAtan hR a).1, (rt_cSin_cCos_cAtan hR a).2] at h2
    rw [(rt_cSin_cCos_cAtan hR _).1, hsub, h2]
    let q := CReal.ofRat 2 * a / (1 - a * a)
    have hrt : (a * a - 1) * cSqrt (1 + q * q) = 1 + a * a := by
      apply CReal.eq_of_sq_eq (CReal.mul_nonneg ha2m1.1 (cSqrt_nonneg _))
        (by have := CReal.sq_nonneg a; grind)
      have hsq : cSqrt (1 + q * q) * cSqrt (1 + q * q) = 1 + q * q :=
        cSqrt_mul_self (by have := CReal.sq_nonneg q; grind)
      have hne : 1 - a * a ≠ 0 := by grind
      dsimp only [q] at hsq ⊢; grind
    have hsqa : cSqrt (1 + a * a) * cSqrt (1 + a * a) = 1 + a * a :=
      cSqrt_mul_self (by have := CReal.sq_nonneg a; grind)
    have hne1 : cSqrt (1 + a * a) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg a; grind)).2.symm
    have hne2 : cSqrt (1 + q * q) ≠ 0 := (rt_cSqrt_pos (by have := CReal.sq_nonneg q; grind)).2.symm
    have hne3 : 1 - a * a ≠ 0 := by grind
    have hne4 : 1 + a * a ≠ 0 := by have := CReal.sq_nonneg a; grind
    dsimp only [q] at hrt ⊢; grind
  have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
  have h2pi : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
  have hlo : -(CReal.ofRat (1 / 2) * cPi) ≤ CReal.ofRat 2 * cAtan a - cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left ha_lo.1 h2nn
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 4) = 1 / 2 by grind] at h
    grind
  have hhi : CReal.ofRat 2 * cAtan a - cPi ≤ CReal.ofRat (1 / 2) * cPi := by
    have h := CReal.mul_le_mul_of_nonneg_left hb_a.2.1 h2nn
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, show (2 : Rat) * (1 / 2) = 1 by grind,
      CReal.ofRat_one, CReal.one_mul] at h
    have hpi0 := (rt_cPi_pos hR).1
    have hhalf0 : (0 : CReal) ≤ CReal.ofRat (1 / 2) * cPi :=
      CReal.mul_nonneg ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)) hpi0
    grind
  have heq := rt_cSin_inj_half_pi hR hb_l.1.1 hb_l.2.1 hlo hhi hsin_eq
  grind

#assert_std3 rt_cAtanHalf_ofRat_tail
#assert_std3 rt_cSin_cCos_cAtanHalf
#assert_std3 rt_cSin_cCos_cAtan
#assert_std3 rt_cAtanHalf_halve
#assert_std3 rt_cSin_cCos_half_pi
#assert_std3 rt_cPi_bounds
#assert_std3 rt_cCos_ne_one_of_pos_lt_two_pi
#assert_std3 rt_cAtan_add_inv
#assert_std3 rt_cAtan_lipschitz
#assert_std3 rt_cAtan_double_lt1
#assert_std3 rt_cAtan_double_gt1

end LeanQbe.T.Examples.Flint.Proofs
