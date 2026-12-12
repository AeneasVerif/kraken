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
# Elementary Analysis for `cSin` & `cCos` (`Flint/Proofs/RealTransTrig.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all real sine & cosine laws over `Ref/Real.lean`:
* `rt_cSin_zero`, `rt_cCos_zero`, `rt_cSin_neg`, `rt_cCos_neg`
* `rt_cSin_ofRat_tail`, `rt_cCos_ofRat_tail` (Leibniz alternating-series bounds on `(-1, 1)`)
* `rt_cSin_cCos_add` (Cauchy-product proof of angle addition on all of `ℝ`)
* `rt_cSin_sq_add_cCos_sq`, `rt_cSin_bounds`, `rt_cCos_bounds`, `rt_cSin_abs_le`,
  `rt_cSin_cCos_basic`
* `rt_cCos_ge_half_unit`, `rt_cSin_pos_unit`, `rt_cCos_sub_one_quad`, `rt_cSin_sub_self_quad`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Zero, Negation, & Leibniz Alternating-Series Tails on `(-1, 1)` -/

public theorem rt_cSin_zero (hR : RealRefSpec) : cSin 0 = 0 := by
  have happrox := hR.cSin_ofRat_approx (q := 0) (B := 1) (Nat.le_refl 1) (by decide)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hsum : ∀ M : Nat, rtSinSum 0 M = 0 := by
    intro M; induction M with
    | zero => rfl
    | succ k ih =>
      change rtSinSum 0 k + (if k % 2 = 1 then (-1 : Rat) else 1) * (0 : Rat) ^ (2 * k + 1) /
        (natFact (2 * k + 1) : Rat) = 0
      rw [ih, Rat.pow_succ, Rat.mul_zero, Rat.mul_zero, Rat.div_def, Rat.zero_mul]; grind
  have hball := rt_inBall_of_ratSum_tail hM happrox (N := 0) (mid := 0) (r := 0) fun M _ => by
    change (rtSinSum 0 M - 0).abs ≤ 0
    rw [hsum M, Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl
  have h1 : (0 : Rat) - 0 = 0 := by grind
  have h2 : (0 : Rat) + 0 = 0 := by grind
  rw [h1, h2, CReal.ofRat_zero] at hball
  exact CReal.le_antisymm hball.2 hball.1

public theorem rt_cCos_zero (hR : RealRefSpec) : cCos 0 = 1 := by
  have happrox := hR.cCos_ofRat_approx (q := 0) (B := 1) (Nat.le_refl 1) (by decide)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hsum : ∀ M : Nat, 1 ≤ M → rtCosSum 0 M = 1 := by
    intro M hM1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM1
    clear hM1; induction d with
    | zero =>
      change (0 : Rat) + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (0 : Rat) ^ 0 /
        (natFact 0 : Rat) = 1
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.pow_zero, natFact, h1]; grind
    | succ k ih =>
      change rtCosSum 0 (1 + k) + (if (1 + k) % 2 = 1 then (-1 : Rat) else 1) *
        (0 : Rat) ^ (2 * (1 + k)) / (natFact (2 * (1 + k)) : Rat) = 1
      rw [ih]
      have h0 : (0 : Rat) ^ (2 * (1 + k)) = 0 := by
        rw [show 2 * (1 + k) = (2 * k + 1) + 1 by omega, Rat.pow_succ, Rat.mul_zero]
      rw [h0]; grind
  have hball := rt_inBall_of_ratSum_tail hM happrox (N := 1) (mid := 1) (r := 0) fun M hM1 => by
    change (rtCosSum 0 M - 1).abs ≤ 0
    rw [hsum M hM1, Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl
  have h1 : (1 : Rat) - 0 = 1 := by grind
  have h2 : (1 : Rat) + 0 = 1 := by grind
  rw [h1, h2, CReal.ofRat_one] at hball
  exact CReal.le_antisymm hball.2 hball.1

private theorem rt_rat_neg_pow_odd (q : Rat) (k : Nat) :
    (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_one]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, rt_rat_pow_add (-q) (2 * j + 1) 2,
      rt_rat_pow_add q (2 * j + 1) 2, ih, Rat.pow_succ (-q) 1, Rat.pow_one,
      Rat.pow_succ q 1, Rat.pow_one]; grind

private theorem rt_rat_neg_pow_even (q : Rat) (k : Nat) : (-q) ^ (2 * k) = q ^ (2 * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, rt_rat_pow_add (-q) (2 * j) 2,
      rt_rat_pow_add q (2 * j) 2, ih, Rat.pow_succ (-q) 1, Rat.pow_one,
      Rat.pow_succ q 1, Rat.pow_one]; grind

public theorem rt_cSin_neg (hR : RealRefSpec) (x : CReal) : cSin (-x) = -cSin x := by
  obtain ⟨B, hB, hx1, hx2⟩ := rt_creal_exists_nat_bound x
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hrat : ∀ q : Rat, -(B : Rat) ≤ q → q ≤ (B : Rat) →
      cSin (-CReal.ofRat q) = -cSin (CReal.ofRat q) := by
    intro q hq1 hq2
    have hqB : q.abs ≤ (B : Rat) := rt_rat_abs_le_iff.mpr ⟨hq1, hq2⟩
    have hnqB : (-q).abs ≤ (B : Rat) := by rwa [Rat.abs_neg]
    rw [← CReal.ofRat_neg]
    have h1 := hR.cSin_ofRat_approx hB hqB
    have h2 := hR.cSin_ofRat_approx hB hnqB
    have hsum_neg : ∀ N : Nat, rtSinSum (-q) N = -rtSinSum q N := fun N => by
      unfold rtSinSum; rw [← rt_ratSum_neg]
      apply rt_ratSum_congr; intro i _
      rw [rt_rat_neg_pow_odd, Rat.div_def, Rat.div_def]; grind
    have hdiffN : ∀ N : Nat,
        CReal.ofRat (-(2 * M * twoPowInv N)) ≤ cSin (CReal.ofRat (-q)) - -cSin (CReal.ofRat q) ∧
        cSin (CReal.ofRat (-q)) - -cSin (CReal.ofRat q) ≤
          CReal.ofRat (2 * M * twoPowInv N) := fun N => by
      have ha := h1 N; have hb := h2 N
      dsimp only at ha hb; rw [← hMdef] at ha hb
      have hs := hsum_neg N; unfold rtSinSum at hs; rw [hs] at hb
      have hlo : CReal.ofRat (-(2 * M * twoPowInv N)) ≤
          CReal.ofRat (-rtSinSum q N - M * twoPowInv N) +
          CReal.ofRat (rtSinSum q N - M * twoPowInv N) := by
        rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      have hhi : CReal.ofRat (-rtSinSum q N + M * twoPowInv N) +
          CReal.ofRat (rtSinSum q N + M * twoPowInv N) ≤ CReal.ofRat (2 * M * twoPowInv N) := by
        rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      rw [CReal.sub_eq_add_neg, CReal.neg_neg]
      exact ⟨CReal.le_trans hlo (CReal.le_trans (CReal.add_le_add_right _ hb.1)
               (CReal.add_le_add_left _ ha.1)),
             CReal.le_trans (CReal.le_trans (CReal.add_le_add_right _ hb.2)
               (CReal.add_le_add_left _ ha.2)) hhi⟩
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 2 * M) (Rat.mul_nonneg (by decide) hMnn) fun N => by
        have := (hdiffN N).2; grind)
      (CReal.le_of_forall_add_twoPowInv (C := 2 * M) (Rat.mul_nonneg (by decide) hMnn) fun N => by
        have := (hdiffN N).1; grind)
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cSin (-t)) (g := fun t => -cSin t)
    (lo := -(B : Rat)) (hi := (B : Rat)) (Lf := M) (Lg := M) hMnn hMnn
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cSin_lip B hB hδ (x := -a) (y := -b) ⟨by grind, by grind⟩
        ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
      dsimp only at h; rwa [← hMdef] at h)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cSin_lip B hB hδ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hxy
      dsimp only at h; rw [← hMdef] at h
      exact ⟨by have := h.2; grind, by have := h.1; grind⟩)
    hrat hx1 hx2

public theorem rt_cCos_neg (hR : RealRefSpec) (x : CReal) : cCos (-x) = cCos x := by
  obtain ⟨B, hB, hx1, hx2⟩ := rt_creal_exists_nat_bound x
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hrat : ∀ q : Rat, -(B : Rat) ≤ q → q ≤ (B : Rat) →
      cCos (-CReal.ofRat q) = cCos (CReal.ofRat q) := by
    intro q hq1 hq2
    have hqB : q.abs ≤ (B : Rat) := rt_rat_abs_le_iff.mpr ⟨hq1, hq2⟩
    have hnqB : (-q).abs ≤ (B : Rat) := by rwa [Rat.abs_neg]
    rw [← CReal.ofRat_neg]
    have h1 := hR.cCos_ofRat_approx hB hqB
    have h2 := hR.cCos_ofRat_approx hB hnqB
    have hsum_eq : ∀ N : Nat, rtCosSum (-q) N = rtCosSum q N := fun N => by
      unfold rtCosSum; apply rt_ratSum_congr; intro i _; rw [rt_rat_neg_pow_even]
    have hdiffN : ∀ N : Nat,
        CReal.ofRat (-(2 * M * twoPowInv N)) ≤ cCos (CReal.ofRat (-q)) - cCos (CReal.ofRat q) ∧
        cCos (CReal.ofRat (-q)) - cCos (CReal.ofRat q) ≤
          CReal.ofRat (2 * M * twoPowInv N) := fun N => by
      have ha := h1 N; have hb := h2 N
      dsimp only at ha hb; rw [← hMdef] at ha hb
      have hs := hsum_eq N; unfold rtCosSum at hs; rw [hs] at hb
      have hlo : CReal.ofRat (-(2 * M * twoPowInv N)) ≤
          CReal.ofRat (rtCosSum q N - M * twoPowInv N) -
          CReal.ofRat (rtCosSum q N + M * twoPowInv N) := by
        rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      have hhi : CReal.ofRat (rtCosSum q N + M * twoPowInv N) -
          CReal.ofRat (rtCosSum q N - M * twoPowInv N) ≤ CReal.ofRat (2 * M * twoPowInv N) := by
        rw [← CReal.ofRat_sub]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
      constructor
      · apply CReal.le_trans hlo
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        exact CReal.le_trans (CReal.add_le_add_right _ hb.1)
          (CReal.add_le_add_left _ (CReal.neg_le_neg ha.2))
      · apply CReal.le_trans _ hhi
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        exact CReal.le_trans (CReal.add_le_add_right _ hb.2)
          (CReal.add_le_add_left _ (CReal.neg_le_neg ha.1))
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv (C := 2 * M) (Rat.mul_nonneg (by decide) hMnn) fun N => by
        have := (hdiffN N).2; grind)
      (CReal.le_of_forall_add_twoPowInv (C := 2 * M) (Rat.mul_nonneg (by decide) hMnn) fun N => by
        have := (hdiffN N).1; grind)
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cCos (-t)) (g := cCos)
    (lo := -(B : Rat)) (hi := (B : Rat)) (Lf := M) (Lg := M) hMnn hMnn
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cCos_lip B hB hδ (x := -a) (y := -b) ⟨by grind, by grind⟩
        ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
      dsimp only at h; rwa [← hMdef] at h)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cCos_lip B hB hδ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hxy
      dsimp only at h; rwa [← hMdef] at h)
    hrat hx1 hx2

private theorem rt_sin_term_anti {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : Nat, u ^ (2 * (k + 1) + 1) / (natFact (2 * (k + 1) + 1) : Rat) ≤
      u ^ (2 * k + 1) / (natFact (2 * k + 1) : Rat) := fun k => by
  have hu2 : u ^ 2 ≤ 1 := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hu1 hu0) (by grind)
  have hnum : u ^ (2 * (k + 1) + 1) ≤ u ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k + 1)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : natFact (2 * k + 1) ≤ natFact (2 * (k + 1) + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, natFact, natFact]
    have h1 : natFact (2 * k + 1) ≤ (2 * k + 2) * natFact (2 * k + 1) := by
      simpa [Nat.one_mul] using
        Nat.mul_le_mul_right (natFact (2 * k + 1)) (by omega : 1 ≤ 2 * k + 2)
    have h2 : (2 * k + 2) * natFact (2 * k + 1) ≤
        (2 * k + 3) * ((2 * k + 2) * natFact (2 * k + 1)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right ((2 * k + 2) * natFact (2 * k + 1))
        (by omega : 1 ≤ 2 * k + 3)
    exact Nat.le_trans h1 h2
  exact Rat.le_trans
    (rt_rat_div_le_div_right hnum Rat.natCast_nonneg)
    (rt_rat_div_le_div_left (Rat.pow_nonneg hu0) (rt_natFact_rat_pos _)
      (Rat.natCast_le_natCast.mpr hden))

private theorem rt_cos_term_anti {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : Nat, u ^ (2 * (k + 1)) / (natFact (2 * (k + 1)) : Rat) ≤
      u ^ (2 * k) / (natFact (2 * k) : Rat) := fun k => by
  have hu2 : u ^ 2 ≤ 1 := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hu1 hu0) (by grind)
  have hnum : u ^ (2 * (k + 1)) ≤ u ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : natFact (2 * k) ≤ natFact (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, natFact, natFact]
    have h1 : natFact (2 * k) ≤ (2 * k + 1) * natFact (2 * k) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (natFact (2 * k)) (by omega : 1 ≤ 2 * k + 1)
    have h2 : (2 * k + 1) * natFact (2 * k) ≤ (2 * k + 2) * ((2 * k + 1) * natFact (2 * k)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right ((2 * k + 1) * natFact (2 * k))
        (by omega : 1 ≤ 2 * k + 2)
    exact Nat.le_trans h1 h2
  exact Rat.le_trans
    (rt_rat_div_le_div_right hnum Rat.natCast_nonneg)
    (rt_rat_div_le_div_left (Rat.pow_nonneg hu0) (rt_natFact_rat_pos _)
      (Rat.natCast_le_natCast.mpr hden))

public theorem rt_cSin_ofRat_tail (hR : RealRefSpec) {u : Rat} (hu : u.abs < 1)
    {j : Nat} (_hj : 1 ≤ j) :
    let tail := u.abs ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)
    CReal.ofRat (rtSinSum u j - tail) ≤ cSin (CReal.ofRat u) ∧
    cSin (CReal.ofRat u) ≤ CReal.ofRat (rtSinSum u j + tail) := by
  dsimp only
  have hnonneg : ∀ v : Rat, 0 ≤ v → v ≤ 1 →
      CReal.ofRat (rtSinSum v j - v ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)) ≤
        cSin (CReal.ofRat v) ∧
      cSin (CReal.ofRat v) ≤
        CReal.ofRat (rtSinSum v j + v ^ (2 * j + 1) / (natFact (2 * j + 1) : Rat)) := by
    intro v hv0 hv1
    have happrox := hR.cSin_ofRat_approx (q := v) (B := 1) (Nat.le_refl 1)
      (by rwa [Rat.abs_of_nonneg hv0])
    have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
    apply rt_inBall_of_ratSum_tail hM happrox (N := j)
    intro M hMj
    have hnn_term : ∀ i : Nat, 0 ≤ v ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat) := fun i => by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.pow_nonneg hv0)
        (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos _)))
    have hleib := rt_leibniz_ratSum_rem (fun i => v ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))
      (rt_sin_term_anti hv0 hv1) hnn_term hMj
    have heq : ∀ n : Nat,
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * v ^ (2 * i + 1) /
          (natFact (2 * i + 1) : Rat)) n =
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (v ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) n := fun n =>
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
    change (ratSum _ M - ratSum _ j).abs ≤ _
    rw [heq M, heq j]; exact hleib
  by_cases hu0 : 0 ≤ u
  · rw [Rat.abs_of_nonneg hu0]; exact hnonneg u hu0 (by rw [Rat.abs_of_nonneg hu0] at hu; grind)
  · have hnu0 : 0 ≤ -u := by grind
    have hnu1 : -u ≤ 1 := by
      have := (rt_rat_abs_le_iff.mp (Rat.le_of_lt hu)).1; grind
    have h := hnonneg (-u) hnu0 hnu1
    have hsum_neg : rtSinSum (-u) j = -rtSinSum u j := by
      unfold rtSinSum; rw [← rt_ratSum_neg]
      apply rt_ratSum_congr; intro i _
      rw [rt_rat_neg_pow_odd, Rat.div_def, Rat.div_def]; grind
    have habs : u.abs = -u := Rat.abs_of_nonpos (by grind)
    rw [CReal.ofRat_neg, rt_cSin_neg hR, hsum_neg] at h
    rw [habs]; exact ⟨by have := h.2; grind, by have := h.1; grind⟩

public theorem rt_cCos_ofRat_tail (hR : RealRefSpec) {u : Rat} (hu : u.abs < 1)
    {j : Nat} (_hj : 1 ≤ j) :
    let tail := u.abs ^ (2 * j) / (natFact (2 * j) : Rat)
    CReal.ofRat (rtCosSum u j - tail) ≤ cCos (CReal.ofRat u) ∧
    cCos (CReal.ofRat u) ≤ CReal.ofRat (rtCosSum u j + tail) := by
  dsimp only
  have happrox := hR.cCos_ofRat_approx (q := u) (B := 1) (Nat.le_refl 1) (Rat.le_of_lt hu)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hu2_eq : ∀ i : Nat, u ^ (2 * i) = u.abs ^ (2 * i) := fun i => by
    by_cases h0 : 0 ≤ u
    · rw [Rat.abs_of_nonneg h0]
    · rw [Rat.abs_of_nonpos (by grind), rt_rat_neg_pow_even]
  apply rt_inBall_of_ratSum_tail hM happrox (N := j)
  intro M hMj
  have hnn_term : ∀ i : Nat, 0 ≤ u.abs ^ (2 * i) / (natFact (2 * i) : Rat) := fun i => by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg Rat.abs_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos _)))
  have hleib := rt_leibniz_ratSum_rem (fun i => u.abs ^ (2 * i) / (natFact (2 * i) : Rat))
    (rt_cos_term_anti Rat.abs_nonneg (Rat.le_of_lt hu)) hnn_term hMj
  have heq : ∀ n : Nat,
      ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * u ^ (2 * i) /
        (natFact (2 * i) : Rat)) n =
      ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
        (u.abs ^ (2 * i) / (natFact (2 * i) : Rat))) n := fun n =>
    rt_ratSum_congr fun i _ => by rw [hu2_eq i, Rat.div_def, Rat.div_def]; grind
  change (ratSum _ M - ratSum _ j).abs ≤ _
  rw [heq M, heq j]; exact hleib

/-! ## 2. Cauchy-Product Proof of `cSin (x + y)` & `cCos (x + y)` -/

private def rtIPow : Nat → Rat × Rat
  | 0 => (1, 0)
  | n + 1 => (-((rtIPow n).2), (rtIPow n).1)

private theorem rtIPow_add (a b : Nat) :
    (rtIPow (a + b)).1 = (rtIPow a).1 * (rtIPow b).1 - (rtIPow a).2 * (rtIPow b).2 ∧
    (rtIPow (a + b)).2 = (rtIPow a).1 * (rtIPow b).2 + (rtIPow a).2 * (rtIPow b).1 := by
  induction b with
  | zero => simp [rtIPow]; grind
  | succ k ih =>
    rw [Nat.add_succ, rtIPow, rtIPow]; dsimp only; rw [ih.1, ih.2]; exact ⟨by grind, by grind⟩

private theorem rtIPow_even_odd (k : Nat) :
    rtIPow (2 * k) = (if k % 2 = 1 then -1 else 1, 0) ∧
    rtIPow (2 * k + 1) = (0, if k % 2 = 1 then -1 else 1) := by
  induction k with
  | zero => simp [rtIPow]
  | succ j ih =>
    have hpar : (j + 1) % 2 = 1 ↔ ¬ j % 2 = 1 := by omega
    have h1 : rtIPow (2 * (j + 1)) = (-((rtIPow (2 * j + 1)).2), (rtIPow (2 * j + 1)).1) := rfl
    have h2 : rtIPow (2 * (j + 1) + 1) =
        (-((rtIPow (2 * (j + 1))).2), (rtIPow (2 * (j + 1))).1) := rfl
    rw [h1, ih.2]
    by_cases hj : j % 2 = 1
    · have h1' : (if (j + 1) % 2 = 1 then (-1 : Rat) else 1) = 1 := by simp [hpar, hj]
      simp only [hj, ↓reduceIte, h1']
      have hnn : -(-1 : Rat) = 1 := by grind
      rw [hnn]
      refine ⟨rfl, ?_⟩
      rw [h2, h1, ih.2]; simp only [hj, ↓reduceIte, hnn]; rfl
    · have h1' : (if (j + 1) % 2 = 1 then (-1 : Rat) else 1) = -1 := by simp [hpar, hj]
      constructor
      · simp only [hj, ↓reduceIte, h1']
      · rw [h2, h1, ih.2]; simp only [hj, ↓reduceIte, h1', Rat.neg_zero]

private theorem rtIPow_abs_le_one (n : Nat) :
    (rtIPow n).1.abs ≤ 1 ∧ (rtIPow n).2.abs ≤ 1 := by
  induction n with
  | zero => simp [rtIPow]; decide
  | succ k ih =>
    rw [rtIPow]; dsimp only; rw [Rat.abs_neg]; exact ⟨ih.2, ih.1⟩

private def rtCTerm (q : Rat) (n : Nat) : Rat :=
  (rtIPow n).1 * (q ^ n / (natFact n : Rat))

private def rtSTerm (q : Rat) (n : Nat) : Rat :=
  (rtIPow n).2 * (q ^ n / (natFact n : Rat))

private theorem rt_ratSum_cTerm_two (q : Rat) (N : Nat) :
    ratSum (rtCTerm q) (2 * N) = rtCosSum q N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ratSum, ratSum, ih]
    unfold rtCTerm rtCosSum
    rw [ratSum, (rtIPow_even_odd k).1, (rtIPow_even_odd k).2]
    dsimp only; rw [Rat.zero_mul, Rat.add_zero, Rat.div_def, Rat.div_def]; grind

private theorem rt_ratSum_sTerm_two (q : Rat) (N : Nat) :
    ratSum (rtSTerm q) (2 * N) = rtSinSum q N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ratSum, ratSum, ih]
    unfold rtSTerm rtSinSum
    rw [ratSum, (rtIPow_even_odd k).1, (rtIPow_even_odd k).2]
    dsimp only; rw [Rat.zero_mul, Rat.add_zero, Rat.div_def, Rat.div_def]; grind

private theorem rt_cSin_cCos_add_rat (hR : RealRefSpec) (p q : Rat) :
    cSin (CReal.ofRat (p + q)) =
      cSin (CReal.ofRat p) * cCos (CReal.ofRat q) + cCos (CReal.ofRat p) * cSin (CReal.ofRat q) ∧
    cCos (CReal.ofRat (p + q)) =
      cCos (CReal.ofRat p) * cCos (CReal.ofRat q) -
        cSin (CReal.ofRat p) * cSin (CReal.ofRat q) := by
  let B : Nat := p.num.natAbs + q.num.natAbs + 1
  have hB : 1 ≤ B := by omega
  have hp_num := rt_rat_abs_le_natAbs_num p
  have hq_num := rt_rat_abs_le_natAbs_num q
  have hBcast : (B : Rat) = (p.num.natAbs : Rat) + (q.num.natAbs : Rat) + 1 := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
  have hpB : p.abs ≤ (B : Rat) := by
    have : (0 : Rat) ≤ (q.num.natAbs : Rat) := Rat.natCast_nonneg; grind
  have hqB : q.abs ≤ (B : Rat) := by
    have : (0 : Rat) ≤ (p.num.natAbs : Rat) := Rat.natCast_nonneg; grind
  have hpqB : (p + q).abs ≤ (B : Rat) := by have := rt_rat_abs_add_le p q; grind
  have habsB : p.abs + q.abs ≤ (B : Rat) := by grind
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hM4 : M = 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) := by
    rw [hMdef, Rat.natCast_mul]; rfl
  have hTermBound : ∀ (u : Rat), u.abs ≤ (B : Rat) → ∀ k : Nat,
      (rtCTerm u k).abs ≤ u.abs ^ k / (natFact k : Rat) ∧
      (rtSTerm u k).abs ≤ u.abs ^ k / (natFact k : Rat) := by
    intro u _ k
    have hnn : 0 ≤ u.abs ^ k / (natFact k : Rat) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.pow_nonneg Rat.abs_nonneg)
        (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos k)))
    have hi := rtIPow_abs_le_one k
    constructor
    · unfold rtCTerm
      rw [rt_rat_abs_mul, rt_rat_abs_div_pos (rt_natFact_rat_pos k), rt_rat_abs_pow]
      have := Rat.mul_le_mul_of_nonneg_right hi.1 hnn; rwa [Rat.one_mul] at this
    · unfold rtSTerm
      rw [rt_rat_abs_mul, rt_rat_abs_div_pos (rt_natFact_rat_pos k), rt_rat_abs_pow]
      have := Rat.mul_le_mul_of_nonneg_right hi.2 hnn; rwa [Rat.one_mul] at this
  have hExpTail : ∀ N : Nat,
      rtCauchyTri (fun i => p.abs ^ i / (natFact i : Rat))
        (fun j => q.abs ^ j / (natFact j : Rat)) (2 * (2 * N)) -
      rtCauchyTri (fun i => p.abs ^ i / (natFact i : Rat))
        (fun j => q.abs ^ j / (natFact j : Rat)) (2 * N) ≤ M * twoPowInv N := fun N => by
    have htri : ∀ K : Nat, rtCauchyTri (fun i => p.abs ^ i / (natFact i : Rat))
        (fun j => q.abs ^ j / (natFact j : Rat)) K =
        ratSum (fun k => (p.abs + q.abs) ^ k / (natFact k : Rat)) K := fun K => by
      unfold rtCauchyTri; apply rt_ratSum_congr; intro n _; exact (rt_binom_fact p.abs q.abs n).symm
    rw [htri, htri]
    have hsum := rt_ratSum_sub_abs_le
      (fun k => (p.abs + q.abs) ^ k / (natFact k : Rat))
      (fun k => M * twoPowInv (k + 1))
      (fun k => by
        have hnn : 0 ≤ p.abs + q.abs := Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg
        rw [rt_rat_abs_div_pos (rt_natFact_rat_pos k), rt_rat_abs_pow, Rat.abs_of_nonneg hnn]
        have h1 := Rat.le_trans
          (rt_rat_div_le_div_right (rt_rat_pow_le_pow hnn habsB k) Rat.natCast_nonneg)
          (rt_pow_div_fact_le B hB k)
        have h2k : twoPowInv k = 2 * twoPowInv (k + 1) := by
          have := rt_twoPowInv_add_self k; grind
        have hnn12 : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) :=
          Rat.mul_nonneg Rat.natCast_nonneg (rt_twoPowInv_nonneg (k + 1))
        have hmul24 : (2 : Rat) * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) ≤
            4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) :=
          Rat.mul_le_mul_of_nonneg_right (by decide) hnn12
        rw [h2k] at h1; rw [hM4]
        have heq1 : (((2 * B) ^ (2 * B) : Nat) : Rat) * (2 * twoPowInv (k + 1)) =
            2 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := by
          rw [Rat.mul_comm (((2 * B) ^ (2 * B) : Nat) : Rat), Rat.mul_assoc,
            Rat.mul_comm (twoPowInv (k + 1))]
        have heq2 : 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) =
            4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := Rat.mul_assoc ..
        rw [heq1] at h1; rw [heq2]; exact Rat.le_trans h1 hmul24)
      (show 2 * N ≤ 2 * (2 * N) by omega)
    rw [rt_ratSum_scale, rt_ratSum_scale] at hsum
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (rt_ratSum_twoPowInv_tail (show 2 * N ≤ 2 * (2 * N) by omega)) hMnn
    have hanti := Rat.mul_le_mul_of_nonneg_left (rt_twoPowInv_anti (show N ≤ 2 * N by omega)) hMnn
    have h3 := (rt_rat_abs_le_iff.mp hsum).2; grind
  have hTriId : ∀ N : Nat,
      rtSinSum (p + q) N = rtCauchyTri (rtSTerm p) (rtCTerm q) (2 * N) +
        rtCauchyTri (rtCTerm p) (rtSTerm q) (2 * N) ∧
      rtCosSum (p + q) N = rtCauchyTri (rtCTerm p) (rtCTerm q) (2 * N) -
        rtCauchyTri (rtSTerm p) (rtSTerm q) (2 * N) := fun N => by
    rw [← rt_ratSum_sTerm_two, ← rt_ratSum_cTerm_two]
    unfold rtCauchyTri
    rw [← rt_ratSum_add, ← rt_ratSum_sub]
    constructor
    · apply rt_ratSum_congr; intro n _
      rw [← rt_ratSum_add]; unfold rtSTerm
      rw [rt_binom_fact p q n, ← rt_ratSum_scale]
      apply rt_ratSum_congr; intro i hi
      have hidx : i + (n - i) = n := by omega
      have hI := (rtIPow_add i (n - i)).2; rw [hidx] at hI
      unfold rtCTerm; rw [hI]; grind
    · apply rt_ratSum_congr; intro n _
      rw [← rt_ratSum_sub]; unfold rtCTerm
      rw [rt_binom_fact p q n, ← rt_ratSum_scale]
      apply rt_ratSum_congr; intro i hi
      have hidx : i + (n - i) = n := by omega
      have hI := (rtIPow_add i (n - i)).1; rw [hidx] at hI
      unfold rtSTerm; rw [hI]; grind
  have hSumBnd : ∀ (f : Nat → Rat), (∀ k, (f k).abs ≤ p.abs ^ k / (natFact k : Rat)) →
      ∀ K : Nat, (ratSum f K).abs ≤ M := by
    intro f hf K
    have h1 := rt_ratSum_abs_le f (fun k => (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv k) K
      fun k _ => Rat.le_trans (hf k)
        (Rat.le_trans (rt_rat_div_le_div_right (rt_rat_pow_le_pow Rat.abs_nonneg hpB k)
          Rat.natCast_nonneg) (rt_pow_div_fact_le B hB k))
    rw [rt_ratSum_scale] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv K)
      (Rat.natCast_nonneg (a := (2 * B) ^ (2 * B)))
    have hnn : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) := Rat.natCast_nonneg
    rw [hM4]; grind
  have hSinBnd : ∀ (u : Rat), u.abs ≤ (B : Rat) →
      -CReal.ofRat M ≤ cSin (CReal.ofRat u) ∧ cSin (CReal.ofRat u) ≤ CReal.ofRat M := by
    intro u hu
    have h0 := hR.cSin_ofRat_approx hB hu 0; dsimp only at h0
    have hs0 : rtSinSum u 0 = 0 := rfl
    unfold rtSinSum at hs0; rw [hs0, rt_twoPowInv_zero, Rat.mul_one, ← hMdef] at h0
    have hlo : (0 : Rat) - M = -M := by grind
    have hhi : (0 : Rat) + M = M := by grind
    rw [hlo, hhi, CReal.ofRat_neg] at h0; exact h0
  have hCosBnd : ∀ (u : Rat), u.abs ≤ (B : Rat) →
      -CReal.ofRat M ≤ cCos (CReal.ofRat u) ∧ cCos (CReal.ofRat u) ≤ CReal.ofRat M := by
    intro u hu
    have h0 := hR.cCos_ofRat_approx hB hu 0; dsimp only at h0
    have hs0 : rtCosSum u 0 = 0 := rfl
    unfold rtCosSum at hs0; rw [hs0, rt_twoPowInv_zero, Rat.mul_one, ← hMdef] at h0
    have hlo : (0 : Rat) - M = -M := by grind
    have hhi : (0 : Rat) + M = M := by grind
    rw [hlo, hhi, CReal.ofRat_neg] at h0; exact h0
  have hAppS : ∀ (u : Rat), u.abs ≤ (B : Rat) → ∀ N : Nat,
      CReal.ofRat (rtSinSum u N - M * twoPowInv N) ≤ cSin (CReal.ofRat u) ∧
      cSin (CReal.ofRat u) ≤ CReal.ofRat (rtSinSum u N + M * twoPowInv N) := fun u hu N => by
    rw [hMdef]; exact hR.cSin_ofRat_approx hB hu N
  have hAppC : ∀ (u : Rat), u.abs ≤ (B : Rat) → ∀ N : Nat,
      CReal.ofRat (rtCosSum u N - M * twoPowInv N) ≤ cCos (CReal.ofRat u) ∧
      cCos (CReal.ofRat u) ≤ CReal.ofRat (rtCosSum u N + M * twoPowInv N) := fun u hu N => by
    rw [hMdef]; exact hR.cCos_ofRat_approx hB hu N
  have hSpB : ∀ N, (rtSinSum p N).abs ≤ M := fun N => by
    rw [← rt_ratSum_sTerm_two]; exact hSumBnd _ (fun k => (hTermBound p hpB k).2) _
  have hCpB : ∀ N, (rtCosSum p N).abs ≤ M := fun N => by
    rw [← rt_ratSum_cTerm_two]; exact hSumBnd _ (fun k => (hTermBound p hpB k).1) _
  have hMulErr : ∀ (x y : CReal) (fx fy : Nat → Rat) (N : Nat),
      (CReal.ofRat (fx N - M * twoPowInv N) ≤ x ∧ x ≤ CReal.ofRat (fx N + M * twoPowInv N)) →
      (CReal.ofRat (fy N - M * twoPowInv N) ≤ y ∧ y ≤ CReal.ofRat (fy N + M * twoPowInv N)) →
      (fx N).abs ≤ M → (-CReal.ofRat M ≤ y ∧ y ≤ CReal.ofRat M) →
      -(CReal.ofRat (2 * M * M * twoPowInv N)) ≤ CReal.ofRat (fx N * fy N) - x * y ∧
      CReal.ofRat (fx N * fy N) - x * y ≤ CReal.ofRat (2 * M * M * twoPowInv N) := by
    intro x y fx fy N hx hy hfx hyB
    have hm := rt_creal_mul_sub_lip (a1 := CReal.ofRat (fx N)) (a2 := x)
      (b1 := CReal.ofRat (fy N)) (b2 := y) (A := CReal.ofRat M) (B := CReal.ofRat M)
      ⟨by rw [← CReal.ofRat_neg]; exact (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hfx).1,
       (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hfx).2⟩ hyB
      (da := CReal.ofRat (M * twoPowInv N)) (db := CReal.ofRat (M * twoPowInv N))
      ⟨by have := hx.2; grind, by have := hx.1; grind⟩
      ⟨by have := hy.2; grind, by have := hy.1; grind⟩
    have heq : CReal.ofRat M * CReal.ofRat (M * twoPowInv N) +
        CReal.ofRat M * CReal.ofRat (M * twoPowInv N) =
        CReal.ofRat (2 * M * M * twoPowInv N) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
    rw [heq, ← CReal.ofRat_mul] at hm; exact hm
  have hKnn : 0 ≤ 4 * M * M + 3 * M :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hMnn) hMnn)
      (Rat.mul_nonneg (by decide) hMnn)
  constructor
  · have hdiff : ∀ N : Nat,
        -(CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N)) ≤
          cSin (CReal.ofRat (p + q)) -
            (cSin (CReal.ofRat p) * cCos (CReal.ofRat q) +
              cCos (CReal.ofRat p) * cSin (CReal.ofRat q)) ∧
        cSin (CReal.ofRat (p + q)) -
            (cSin (CReal.ofRat p) * cCos (CReal.ofRat q) +
              cCos (CReal.ofRat p) * cSin (CReal.ofRat q)) ≤
          CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N) := fun N => by
      have hsc := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).2)
        (fun j => (hTermBound q hqB j).1) (2 * N)
      have hcs := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).1)
        (fun j => (hTermBound q hqB j).2) (2 * N)
      rw [rt_ratSum_sTerm_two, rt_ratSum_cTerm_two] at hsc
      rw [rt_ratSum_cTerm_two, rt_ratSum_sTerm_two] at hcs
      have hsc' := Rat.le_trans hsc (hExpTail N)
      have hcs' := Rat.le_trans hcs (hExpTail N)
      have hrat_err : (rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
          rtSinSum (p + q) N).abs ≤ 2 * M * twoPowInv N := by
        rw [(hTriId N).1]
        have hsp : rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
            (rtCauchyTri (rtSTerm p) (rtCTerm q) (2 * N) +
              rtCauchyTri (rtCTerm p) (rtSTerm q) (2 * N)) =
            (rtSinSum p N * rtCosSum q N - rtCauchyTri (rtSTerm p) (rtCTerm q) (2 * N)) +
            (rtCosSum p N * rtSinSum q N - rtCauchyTri (rtCTerm p) (rtSTerm q) (2 * N)) := by grind
        rw [hsp]
        have htri := rt_rat_abs_add_le
          (rtSinSum p N * rtCosSum q N - rtCauchyTri (rtSTerm p) (rtCTerm q) (2 * N))
          (rtCosSum p N * rtSinSum q N - rtCauchyTri (rtCTerm p) (rtSTerm q) (2 * N))
        grind
      have hm1 := hMulErr _ _ (rtSinSum p) (rtCosSum q) N (hAppS p hpB N) (hAppC q hqB N)
        (hSpB N) (hCosBnd q hqB)
      have hm2 := hMulErr _ _ (rtCosSum p) (rtSinSum q) N (hAppC p hpB N) (hAppS q hqB N)
        (hCpB N) (hSinBnd q hqB)
      have hpq := hAppS (p + q) hpqB N
      have hr1 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).1
      have hr2 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).2
      have hsum : CReal.ofRat (M * twoPowInv N) + CReal.ofRat (2 * M * twoPowInv N) +
          CReal.ofRat (2 * M * M * twoPowInv N) + CReal.ofRat (2 * M * M * twoPowInv N) =
          CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N) := by
        rw [← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
      have hrew : cSin (CReal.ofRat (p + q)) -
          (cSin (CReal.ofRat p) * cCos (CReal.ofRat q) +
            cCos (CReal.ofRat p) * cSin (CReal.ofRat q)) =
          (cSin (CReal.ofRat (p + q)) - CReal.ofRat (rtSinSum (p + q) N)) -
          CReal.ofRat (rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
            rtSinSum (p + q) N) +
          (CReal.ofRat (rtSinSum p N * rtCosSum q N) -
            cSin (CReal.ofRat p) * cCos (CReal.ofRat q)) +
          (CReal.ofRat (rtCosSum p N * rtSinSum q N) -
            cCos (CReal.ofRat p) * cSin (CReal.ofRat q)) := by
        rw [CReal.ofRat_sub, CReal.ofRat_add]; grind
      rw [hrew]; exact ⟨by grind, by grind⟩
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv hKnn fun N => by have := (hdiff N).2; grind)
      (CReal.le_of_forall_add_twoPowInv hKnn fun N => by have := (hdiff N).1; grind)
  · have hdiff : ∀ N : Nat,
        -(CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N)) ≤
          cCos (CReal.ofRat (p + q)) -
            (cCos (CReal.ofRat p) * cCos (CReal.ofRat q) -
              cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) ∧
        cCos (CReal.ofRat (p + q)) -
            (cCos (CReal.ofRat p) * cCos (CReal.ofRat q) -
              cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) ≤
          CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N) := fun N => by
      have hcc := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).1)
        (fun j => (hTermBound q hqB j).1) (2 * N)
      have hss := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).2)
        (fun j => (hTermBound q hqB j).2) (2 * N)
      rw [rt_ratSum_cTerm_two, rt_ratSum_cTerm_two] at hcc
      rw [rt_ratSum_sTerm_two, rt_ratSum_sTerm_two] at hss
      have hcc' := Rat.le_trans hcc (hExpTail N)
      have hss' := Rat.le_trans hss (hExpTail N)
      have hrat_err : (rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
          rtCosSum (p + q) N).abs ≤ 2 * M * twoPowInv N := by
        rw [(hTriId N).2]
        have hsp : rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
            (rtCauchyTri (rtCTerm p) (rtCTerm q) (2 * N) -
              rtCauchyTri (rtSTerm p) (rtSTerm q) (2 * N)) =
            (rtCosSum p N * rtCosSum q N - rtCauchyTri (rtCTerm p) (rtCTerm q) (2 * N)) +
            (-(rtSinSum p N * rtSinSum q N - rtCauchyTri (rtSTerm p) (rtSTerm q) (2 * N))) := by
          grind
        rw [hsp]
        have htri := rt_rat_abs_add_le
          (rtCosSum p N * rtCosSum q N - rtCauchyTri (rtCTerm p) (rtCTerm q) (2 * N))
          (-(rtSinSum p N * rtSinSum q N - rtCauchyTri (rtSTerm p) (rtSTerm q) (2 * N)))
        rw [Rat.abs_neg] at htri; grind
      have hm1 := hMulErr _ _ (rtCosSum p) (rtCosSum q) N (hAppC p hpB N) (hAppC q hqB N)
        (hCpB N) (hCosBnd q hqB)
      have hm2 := hMulErr _ _ (rtSinSum p) (rtSinSum q) N (hAppS p hpB N) (hAppS q hqB N)
        (hSpB N) (hSinBnd q hqB)
      have hpq := hAppC (p + q) hpqB N
      have hr1 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).1
      have hr2 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).2
      have hsum : CReal.ofRat (M * twoPowInv N) + CReal.ofRat (2 * M * twoPowInv N) +
          CReal.ofRat (2 * M * M * twoPowInv N) + CReal.ofRat (2 * M * M * twoPowInv N) =
          CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N) := by
        rw [← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1; grind
      have hrew : cCos (CReal.ofRat (p + q)) -
          (cCos (CReal.ofRat p) * cCos (CReal.ofRat q) -
            cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) =
          (cCos (CReal.ofRat (p + q)) - CReal.ofRat (rtCosSum (p + q) N)) -
          CReal.ofRat (rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
            rtCosSum (p + q) N) +
          (CReal.ofRat (rtCosSum p N * rtCosSum q N) -
            cCos (CReal.ofRat p) * cCos (CReal.ofRat q)) -
          (CReal.ofRat (rtSinSum p N * rtSinSum q N) -
            cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) := by
        rw [CReal.ofRat_sub, CReal.ofRat_sub]; grind
      rw [hrew]; exact ⟨by grind, by grind⟩
    exact CReal.le_antisymm
      (CReal.le_of_forall_add_twoPowInv hKnn fun N => by have := (hdiff N).2; grind)
      (CReal.le_of_forall_add_twoPowInv hKnn fun N => by have := (hdiff N).1; grind)

private theorem rt_lin_lip (f g : CReal → CReal) (c1 c2 : CReal) (B : Nat) (_hB : 1 ≤ B)
    (K M : Rat) (_hK : 0 ≤ K) (_hM : 0 ≤ M)
    (hc1 : -CReal.ofRat K ≤ c1 ∧ c1 ≤ CReal.ofRat K)
    (hc2 : -CReal.ofRat K ≤ c2 ∧ c2 ≤ CReal.ofRat K)
    (hf : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(B : Rat)) ≤ a → a ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ b → b ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ f a - f b ∧ f a - f b ≤ CReal.ofRat (M * δ))
    (hg : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(B : Rat)) ≤ a → a ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ b → b ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ g a - g b ∧ g a - g b ≤ CReal.ofRat (M * δ)) :
    ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(B : Rat)) ≤ a → a ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ b → b ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(2 * K * M * δ)) ≤
        (f a * c1 + g a * c2) - (f b * c1 + g b * c2) ∧
      (f a * c1 + g a * c2) - (f b * c1 + g b * c2) ≤
        CReal.ofRat (2 * K * M * δ) := by
  intro a b δ hδ ha1 ha2 hb1 hb2 hxy
  have hfa := hf a b δ hδ ha1 ha2 hb1 hb2 hxy
  have hga := hg a b δ hδ ha1 ha2 hb1 hb2 hxy
  have hm1 := rt_creal_mul_abs_bound (u := f a - f b) (v := c1)
    (Bu := CReal.ofRat (M * δ)) (Bv := CReal.ofRat K)
    ⟨by rw [← CReal.ofRat_neg]; exact hfa.1, hfa.2⟩ hc1
  have hm2 := rt_creal_mul_abs_bound (u := g a - g b) (v := c2)
    (Bu := CReal.ofRat (M * δ)) (Bv := CReal.ofRat K)
    ⟨by rw [← CReal.ofRat_neg]; exact hga.1, hga.2⟩ hc2
  have hsplit : (f a * c1 + g a * c2) - (f b * c1 + g b * c2) =
      (f a - f b) * c1 + (g a - g b) * c2 := by grind
  have hsum : CReal.ofRat (M * δ) * CReal.ofRat K + CReal.ofRat (M * δ) * CReal.ofRat K =
      CReal.ofRat (2 * K * M * δ) := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1; grind
  rw [hsplit]; exact ⟨by grind, by grind⟩

private theorem rt_cSin_cCos_add_right_rat (hR : RealRefSpec) (u : CReal) (q : Rat) :
    cSin (u + CReal.ofRat q) = cSin u * cCos (CReal.ofRat q) + cCos u * cSin (CReal.ofRat q) ∧
    cCos (u + CReal.ofRat q) = cCos u * cCos (CReal.ofRat q) - cSin u * cSin (CReal.ofRat q) := by
  obtain ⟨Bu, hBu, hu1, hu2⟩ := rt_creal_exists_nat_bound u
  let B : Nat := Bu + q.num.natAbs + 1
  have hB : 1 ≤ B := by omega
  have hq_abs := rt_rat_abs_le_natAbs_num q
  have hBcast : (B : Rat) = (Bu : Rat) + (q.num.natAbs : Rat) + 1 := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  obtain ⟨K1, _, hc1', hc2'⟩ := rt_creal_exists_nat_bound (cCos (CReal.ofRat q))
  obtain ⟨K2, _, hs1', hs2'⟩ := rt_creal_exists_nat_bound (cSin (CReal.ofRat q))
  obtain ⟨K, hKdef⟩ : ∃ K : Rat, K = ((max K1 K2 : Nat) : Rat) := ⟨_, rfl⟩
  have hKnn : 0 ≤ K := by rw [hKdef]; exact Rat.natCast_nonneg
  have hcB : -CReal.ofRat K ≤ cCos (CReal.ofRat q) ∧ cCos (CReal.ofRat q) ≤ CReal.ofRat K := by
    have hle : (K1 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_left _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K1 : Rat))).mpr (by grind)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hc1', CReal.le_trans hc2' hcr⟩
  have hsB : -CReal.ofRat K ≤ cSin (CReal.ofRat q) ∧ cSin (CReal.ofRat q) ≤ CReal.ofRat K := by
    have hle : (K2 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K2 : Rat))).mpr (by grind)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hs1', CReal.le_trans hs2' hcr⟩
  have hBu_le : (Bu : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hSlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(Bu : Rat)) ≤ a → a ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-(Bu : Rat)) ≤ b → b ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cSin a - cSin b ∧ cSin a - cSin b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBu_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(Bu : Rat))).mpr (by grind)
    have h := hR.cSin_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hClip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(Bu : Rat)) ≤ a → a ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-(Bu : Rat)) ≤ b → b ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cCos a - cCos b ∧ cCos a - cCos b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBu_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(Bu : Rat))).mpr (by grind)
    have h := hR.cCos_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hshift_in : ∀ t : CReal, CReal.ofRat (-(Bu : Rat)) ≤ t → t ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ t + CReal.ofRat q ∧ t + CReal.ofRat q ≤ CReal.ofRat (B : Rat) := by
    intro t ht1 ht2
    have hq1 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).1
    have hq2 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).2
    exact ⟨by grind, by grind⟩
  constructor
  · exact rt_creal_eq_of_rat_eq_box (f := fun t => cSin (t + CReal.ofRat q))
      (g := fun t => cSin t * cCos (CReal.ofRat q) + cCos t * cSin (CReal.ofRat q))
      (lo := -(Bu : Rat)) (hi := (Bu : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cSin_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (by rw [show (a + CReal.ofRat q) - (b + CReal.ofRat q) = a - b by grind]; exact hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cSin cCos (cCos (CReal.ofRat q)) (cSin (CReal.ofRat q)) Bu hBu K M hKnn hMnn
        hcB hsB hSlip hClip)
      (fun p _ _ => by rw [← CReal.ofRat_add]; exact (rt_cSin_cCos_add_rat hR p q).1)
      hu1 hu2
  · have h := rt_creal_eq_of_rat_eq_box (f := fun t => cCos (t + CReal.ofRat q))
      (g := fun t => cCos t * cCos (CReal.ofRat q) + cSin t * (-cSin (CReal.ofRat q)))
      (lo := -(Bu : Rat)) (hi := (Bu : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cCos_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (by rw [show (a + CReal.ofRat q) - (b + CReal.ofRat q) = a - b by grind]; exact hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cCos (CReal.ofRat q)) (-cSin (CReal.ofRat q)) Bu hBu K M hKnn hMnn
        hcB ⟨by grind, by grind⟩ hClip hSlip)
      (fun p _ _ => by
        rw [← CReal.ofRat_add, (rt_cSin_cCos_add_rat hR p q).2]; grind)
      hu1 hu2
    grind

public theorem rt_cSin_cCos_add (hR : RealRefSpec) (x y : CReal) :
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y := by
  obtain ⟨Bx, hBx, hx1, hx2⟩ := rt_creal_exists_nat_bound x
  obtain ⟨By, hBy, hy1, hy2⟩ := rt_creal_exists_nat_bound y
  let B : Nat := Bx + By + 1
  have hB : 1 ≤ B := by omega
  have hBcast : (B : Rat) = (Bx : Rat) + (By : Rat) + 1 := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  obtain ⟨K1, _, hc1', hc2'⟩ := rt_creal_exists_nat_bound (cCos x)
  obtain ⟨K2, _, hs1', hs2'⟩ := rt_creal_exists_nat_bound (cSin x)
  obtain ⟨K, hKdef⟩ : ∃ K : Rat, K = ((max K1 K2 : Nat) : Rat) := ⟨_, rfl⟩
  have hKnn : 0 ≤ K := by rw [hKdef]; exact Rat.natCast_nonneg
  have hcB : -CReal.ofRat K ≤ cCos x ∧ cCos x ≤ CReal.ofRat K := by
    have hle : (K1 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_left _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K1 : Rat))).mpr (by grind)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hc1', CReal.le_trans hc2' hcr⟩
  have hsB : -CReal.ofRat K ≤ cSin x ∧ cSin x ≤ CReal.ofRat K := by
    have hle : (K2 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K2 : Rat))).mpr (by grind)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hs1', CReal.le_trans hs2' hcr⟩
  have hBy_le : (By : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hSlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(By : Rat)) ≤ a → a ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(By : Rat)) ≤ b → b ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cSin a - cSin b ∧ cSin a - cSin b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBy_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(By : Rat))).mpr (by grind)
    have h := hR.cSin_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hClip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(By : Rat)) ≤ a → a ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(By : Rat)) ≤ b → b ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cCos a - cCos b ∧ cCos a - cCos b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBy_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(By : Rat))).mpr (by grind)
    have h := hR.cCos_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hshift_in : ∀ t : CReal, CReal.ofRat (-(By : Rat)) ≤ t → t ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ x + t ∧ x + t ≤ CReal.ofRat (B : Rat) := fun t ht1 ht2 =>
    ⟨by grind, by grind⟩
  constructor
  · have h := rt_creal_eq_of_rat_eq_box (f := fun t => cSin (x + t))
      (g := fun t => cCos t * cSin x + cSin t * cCos x)
      (lo := -(By : Rat)) (hi := (By : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cSin_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (by rw [show (x + a) - (x + b) = a - b by grind]; exact hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cSin x) (cCos x) By hBy K M hKnn hMnn hsB hcB hClip hSlip)
      (fun q _ _ => by rw [(rt_cSin_cCos_add_right_rat hR x q).1]; grind)
      hy1 hy2
    grind
  · have h := rt_creal_eq_of_rat_eq_box (f := fun t => cCos (x + t))
      (g := fun t => cCos t * cCos x + cSin t * (-cSin x))
      (lo := -(By : Rat)) (hi := (By : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cCos_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (by rw [show (x + a) - (x + b) = a - b by grind]; exact hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cCos x) (-cSin x) By hBy K M hKnn hMnn
        hcB ⟨by grind, by grind⟩ hClip hSlip)
      (fun q _ _ => by rw [(rt_cSin_cCos_add_right_rat hR x q).2]; grind)
      hy1 hy2
    grind

/-! ## 3. Derived `cSin` / `cCos` Identities, Bounds, & Quadratic Error Lemmas -/

public theorem rt_cSin_sq_add_cCos_sq (hR : RealRefSpec) (x : CReal) :
    cSin x * cSin x + cCos x * cCos x = 1 := by
  have h := (rt_cSin_cCos_add hR x (-x)).2
  rw [CReal.add_neg_cancel, rt_cCos_zero hR, rt_cSin_neg hR, rt_cCos_neg hR] at h
  grind

public theorem rt_cSin_bounds (hR : RealRefSpec) (x : CReal) :
    CReal.ofRat (-1) ≤ cSin x ∧ cSin x ≤ CReal.ofRat 1 := by
  have hsq : cSin x * cSin x ≤ 1 := by
    have := rt_cSin_sq_add_cCos_sq hR x; have := CReal.sq_nonneg (cCos x); grind
  constructor
  · rcases CReal.le_total (CReal.ofRat (-1)) (cSin x) with h | h
    · exact h
    · by_cases heq : cSin x = CReal.ofRat (-1)
      · rw [heq]; exact CReal.le_refl _
      · exfalso
        rw [CReal.ofRat_neg, CReal.ofRat_one] at h heq
        have hgt : 1 < -cSin x := ⟨by grind, fun h0 => heq (by grind)⟩
        have h1 := CReal.mul_lt_mul_of_pos_left hgt (show (0 : CReal) < -cSin x by grind)
        have h2 := CReal.mul_lt_mul_of_pos_right hgt CReal.zero_lt_one
        have hsq2 : (-cSin x) * (-cSin x) = cSin x * cSin x := by grind
        rw [hsq2] at h1; grind
  · rcases CReal.le_total (cSin x) (CReal.ofRat 1) with h | h
    · exact h
    · by_cases heq : cSin x = CReal.ofRat 1
      · rw [heq]; exact CReal.le_refl _
      · exfalso
        rw [CReal.ofRat_one] at h heq
        have hgt : 1 < cSin x := ⟨h, Ne.symm heq⟩
        have h1 := CReal.mul_lt_mul_of_pos_left hgt (show (0 : CReal) < cSin x by grind)
        have h2 := CReal.mul_lt_mul_of_pos_right hgt CReal.zero_lt_one; grind

public theorem rt_cCos_bounds (hR : RealRefSpec) (x : CReal) :
    CReal.ofRat (-1) ≤ cCos x ∧ cCos x ≤ CReal.ofRat 1 := by
  have hsq : cCos x * cCos x ≤ 1 := by
    have := rt_cSin_sq_add_cCos_sq hR x; have := CReal.sq_nonneg (cSin x); grind
  constructor
  · rcases CReal.le_total (CReal.ofRat (-1)) (cCos x) with h | h
    · exact h
    · by_cases heq : cCos x = CReal.ofRat (-1)
      · rw [heq]; exact CReal.le_refl _
      · exfalso
        rw [CReal.ofRat_neg, CReal.ofRat_one] at h heq
        have hgt : 1 < -cCos x := ⟨by grind, fun h0 => heq (by grind)⟩
        have h1 := CReal.mul_lt_mul_of_pos_left hgt (show (0 : CReal) < -cCos x by grind)
        have h2 := CReal.mul_lt_mul_of_pos_right hgt CReal.zero_lt_one
        have hsq2 : (-cCos x) * (-cCos x) = cCos x * cCos x := by grind
        rw [hsq2] at h1; grind
  · rcases CReal.le_total (cCos x) (CReal.ofRat 1) with h | h
    · exact h
    · by_cases heq : cCos x = CReal.ofRat 1
      · rw [heq]; exact CReal.le_refl _
      · exfalso
        rw [CReal.ofRat_one] at h heq
        have hgt : 1 < cCos x := ⟨h, Ne.symm heq⟩
        have h1 := CReal.mul_lt_mul_of_pos_left hgt (show (0 : CReal) < cCos x by grind)
        have h2 := CReal.mul_lt_mul_of_pos_right hgt CReal.zero_lt_one; grind

public theorem rt_cSin_nonneg_le_self_unit (hR : RealRefSpec) {x : CReal}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ cSin x ∧ cSin x ≤ x := by
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hrat : ∀ q : Rat, 0 ≤ q → q ≤ 1 → (0 : CReal) ≤ cSin (CReal.ofRat q) ∧
      cSin (CReal.ofRat q) ≤ CReal.ofRat q := by
    intro q hq0 hq1
    have happrox : ∀ N, CReal.ofRat (rtSinSum q N - M * twoPowInv N) ≤ cSin (CReal.ofRat q) ∧
        cSin (CReal.ofRat q) ≤ CReal.ofRat (rtSinSum q N + M * twoPowInv N) := fun N => by
      rw [hMdef]; exact hR.cSin_ofRat_approx (B := 1) (Nat.le_refl 1)
        (by rwa [Rat.abs_of_nonneg hq0]) N
    have hleib : ∀ N, 0 ≤ rtSinSum q N ∧ rtSinSum q N ≤ q := fun N => by
      have hnn_term : ∀ i : Nat, 0 ≤ q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat) := fun i => by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
          (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos _)))
      have h := rt_leibniz_ratSum_zero_bounds
        (fun i => q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))
        (rt_sin_term_anti hq0 hq1) hnn_term N
      have heq : rtSinSum q N = ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) N :=
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
      have ha0 : q ^ (2 * 0 + 1) / (natFact (2 * 0 + 1) : Rat) = q := by
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, natFact, Nat.mul_one, h1]; grind
      rw [heq]; rw [ha0] at h; exact h
    exact ⟨rt_ge_of_ratSum_ge hMnn happrox (N := 0) (L := 0) (fun N _ => (hleib N).1),
           rt_le_of_ratSum_le hMnn happrox (N := 0) (U := q) (fun N _ => (hleib N).2)⟩
  have hSlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat 0 ≤ a → a ≤ CReal.ofRat 1 →
      CReal.ofRat 0 ≤ b → b ≤ CReal.ofRat 1 →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cSin a - cSin b ∧ cSin a - cSin b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ ⟨by rw [h1]; grind, by rw [h1]; exact ha2⟩
      ⟨by rw [h1]; grind, by rw [h1]; exact hb2⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  constructor
  · exact rt_creal_le_of_rat_le_box (f := fun _ => 0) (g := cSin) (lo := 0) (hi := 1)
      (Lf := 0) (Lg := M) Rat.le_refl hMnn
      (fun _ _ _ _ _ _ _ _ _ => by simp [CReal.sub_self]; exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩)
      hSlip (fun q h1 h2 => (hrat q h1 h2).1) hx0 hx1
  · exact rt_creal_le_of_rat_le_box (f := cSin) (g := id) (lo := 0) (hi := 1)
      (Lf := M) (Lg := 1) hMnn (by decide) hSlip
      (fun _ _ _ _ _ _ _ _ hxy => by simpa [Rat.one_mul] using hxy)
      (fun q h1 h2 => (hrat q h1 h2).2) hx0 hx1

public theorem rt_cSin_abs_le (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) :
    -x ≤ cSin x ∧ cSin x ≤ x := by
  rcases CReal.le_total x 1 with hle | hge
  · have h := rt_cSin_nonneg_le_self_unit hR hx hle
    exact ⟨by grind, h.2⟩
  · have h := rt_cSin_bounds hR x; exact ⟨by grind, by grind⟩

public theorem rt_cSin_cCos_basic (hR : RealRefSpec) (x : CReal) :
    cSin 0 = 0 ∧ cCos 0 = 1 ∧ cSin (-x) = -cSin x ∧ cCos (-x) = cCos x ∧
    (0 ≤ x → -x ≤ cSin x ∧ cSin x ≤ x) :=
  ⟨rt_cSin_zero hR, rt_cCos_zero hR, rt_cSin_neg hR x, rt_cCos_neg hR x, rt_cSin_abs_le hR⟩

public theorem rt_cCos_ge_half_unit (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-1) ≤ x) (hx2 : x ≤ 1) : CReal.ofRat (1 / 2) ≤ cCos x := by
  have hhalf : cCos x = 1 - CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) *
      cSin (CReal.ofRat (1 / 2) * x)) := by
    have h := (rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * x) (CReal.ofRat (1 / 2) * x)).2
    have hsq := rt_cSin_sq_add_cCos_sq hR (CReal.ofRat (1 / 2) * x)
    have hx : CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by grind
    rw [hx] at h; grind
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
  have hsin_le : -(CReal.ofRat (1 / 2)) ≤ cSin (CReal.ofRat (1 / 2) * x) ∧
      cSin (CReal.ofRat (1 / 2) * x) ≤ CReal.ofRat (1 / 2) := by
    rcases CReal.le_total 0 x with hge | hle
    · have h1 := rt_cSin_abs_le hR (CReal.mul_nonneg hhalf_nn hge)
      have h2 := CReal.mul_le_mul_of_nonneg_left hx2 hhalf_nn
      rw [CReal.mul_one] at h2; exact ⟨by grind, by grind⟩
    · have hnx : 0 ≤ -x := by grind
      have h1 := rt_cSin_abs_le hR (CReal.mul_nonneg hhalf_nn hnx)
      rw [CReal.mul_neg, rt_cSin_neg hR] at h1
      have h2 := CReal.mul_le_mul_of_nonneg_left (show -x ≤ 1 by grind) hhalf_nn
      rw [CReal.mul_one] at h2; exact ⟨by grind, by grind⟩
  have hsq_le := rt_creal_mul_abs_bound hsin_le hsin_le
  rw [hhalf]
  have h14 : CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) = CReal.ofRat (1 / 4) := by
    rw [← CReal.ofRat_mul]; congr 1; grind
  rw [h14] at hsq_le
  have h24 : CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) * cSin (CReal.ofRat (1 / 2) * x)) ≤
      CReal.ofRat (1 / 2) := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hsq_le.2 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    rw [← CReal.ofRat_mul] at h1
    have : (2 : Rat) * (1 / 4) = 1 / 2 := by grind
    rwa [this] at h1
  have h1m : (1 : CReal) - CReal.ofRat (1 / 2) = CReal.ofRat (1 / 2) := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_sub]; congr 1; grind
  grind

public theorem rt_cSin_pos_unit (hR : RealRefSpec) {x : CReal}
    (hx0 : (0 : CReal) < x) (hx1 : x ≤ 1) : (0 : CReal) < cSin x := by
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hge_rat : ∀ q : Rat, 0 ≤ q → q ≤ 1 →
      CReal.ofRat (q - q ^ 3 / 6) ≤ cSin (CReal.ofRat q) := by
    intro q hq0 hq1
    have happrox : ∀ N, CReal.ofRat (rtSinSum q N - M * twoPowInv N) ≤ cSin (CReal.ofRat q) ∧
        cSin (CReal.ofRat q) ≤ CReal.ofRat (rtSinSum q N + M * twoPowInv N) := fun N => by
      rw [hMdef]; exact hR.cSin_ofRat_approx (B := 1) (Nat.le_refl 1)
        (by rwa [Rat.abs_of_nonneg hq0]) N
    apply rt_ge_of_ratSum_ge hMnn happrox (N := 2)
    intro N hN2
    have hnn_term : ∀ i : Nat, 0 ≤ q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat) := fun i => by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
        (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos _)))
    have hle := rt_leibniz_ratSum_even_ge (fun i => q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))
      (rt_sin_term_anti hq0 hq1) hnn_term (k := 2) (by decide) hN2
    have heq : ∀ n : Nat,
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * i + 1) /
          (natFact (2 * i + 1) : Rat)) n =
        ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) n := fun n =>
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
    have h2 : ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
        (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) 2 = q - q ^ 3 / 6 := by
      change (0 + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 1 / (natFact 1 : Rat))) +
        (if 1 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 3 / (natFact 3 : Rat)) = q - q ^ 3 / 6
      have h1 : (natFact 1 : Rat) = 1 := rfl
      have h6 : (natFact 3 : Rat) = 6 := by decide
      rw [h1, h6, Rat.pow_one]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind
    rw [heq N]; rwa [h2] at hle
  have hge_56 : CReal.ofRat (5 / 6) * x ≤ cSin x := by
    have hrat : ∀ q : Rat, 0 ≤ q → q ≤ 1 →
        CReal.ofRat (5 / 6) * CReal.ofRat q ≤ cSin (CReal.ofRat q) := by
      intro q hq0 hq1
      have hq2 : q ^ 3 ≤ q := by
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
        have h1 := Rat.mul_le_mul_of_nonneg_left hq1 hq0
        have h2 := Rat.mul_le_mul_of_nonneg_left hq1 (Rat.mul_nonneg hq0 hq0); grind
      have hle : (5 / 6 : Rat) * q ≤ q - q ^ 3 / 6 := by rw [Rat.div_def]; grind
      exact CReal.le_trans (by rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hle)
        (hge_rat q hq0 hq1)
    have h56_nn : (0 : CReal) ≤ CReal.ofRat (5 / 6) :=
      (CReal.ofRat_le_iff 0 (5 / 6)).mpr (by grind)
    exact rt_creal_le_of_rat_le_box (f := fun t => CReal.ofRat (5 / 6) * t) (g := cSin)
      (lo := 0) (hi := 1) (Lf := 5 / 6) (Lg := M) (by grind) hMnn
      (fun a b δ _ _ _ _ _ hxy => by
        have h1 := CReal.mul_le_mul_of_nonneg_left hxy.1 h56_nn
        have h2 := CReal.mul_le_mul_of_nonneg_left hxy.2 h56_nn
        rw [← CReal.ofRat_mul] at h1 h2
        have hneg : (5 / 6 : Rat) * -δ = -((5 / 6 : Rat) * δ) := by grind
        rw [hneg] at h1
        have hsub : CReal.ofRat (5 / 6) * a - CReal.ofRat (5 / 6) * b =
            CReal.ofRat (5 / 6) * (a - b) := by grind
        rw [hsub]; exact ⟨h1, h2⟩)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ ⟨by rw [h1]; grind, by rw [h1]; exact ha2⟩
          ⟨by rw [h1]; grind, by rw [h1]; exact hb2⟩ hxy
        dsimp only at h; rwa [← hMdef] at h)
      hrat hx0.1 hx1
  have hpos : (0 : CReal) < CReal.ofRat (5 / 6) * x := by
    have := CReal.mul_lt_mul_of_pos_left hx0 ((CReal.ofRat_lt_iff 0 (5 / 6)).mpr (by grind))
    rwa [CReal.mul_zero] at this
  grind

public theorem rt_cCos_sub_one_quad (hR : RealRefSpec) (x : CReal) :
    -(x * x) ≤ cCos x - 1 ∧ cCos x - 1 ≤ x * x := by
  have hhalf : 1 - cCos x = CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) *
      cSin (CReal.ofRat (1 / 2) * x)) := by
    have h := (rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * x) (CReal.ofRat (1 / 2) * x)).2
    have hsq := rt_cSin_sq_add_cCos_sq hR (CReal.ofRat (1 / 2) * x)
    have hx : CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by grind
    rw [hx] at h; grind
  have hsin_abs : ∀ t : CReal, cSin t * cSin t ≤ t * t := fun t => by
    rcases CReal.le_total 0 t with hge | hle
    · have h := rt_cSin_abs_le hR hge
      exact (rt_creal_mul_abs_bound h h).2
    · have h := rt_cSin_abs_le hR (show 0 ≤ -t by grind)
      rw [rt_cSin_neg hR] at h
      have hm := rt_creal_mul_abs_bound (u := cSin t) (v := cSin t) (Bu := -t) (Bv := -t)
        ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
      have hsq : (-t) * (-t) = t * t := by grind
      exact (hsq ▸ hm).2
  have hle := hsin_abs (CReal.ofRat (1 / 2) * x)
  have hnn : 0 ≤ 1 - cCos x := by
    rw [hhalf]
    exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) (CReal.sq_nonneg _)
  have hup : 1 - cCos x ≤ x * x := by
    rw [hhalf]
    have h1 := CReal.mul_le_mul_of_nonneg_left hle ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    have h2 : CReal.ofRat 2 * ((CReal.ofRat (1 / 2) * x) * (CReal.ofRat (1 / 2) * x)) =
        CReal.ofRat (1 / 2) * (x * x) := by grind
    rw [h2] at h1
    have hhalf1 : CReal.ofRat (1 / 2) ≤ 1 := (CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind)
    have h3 := CReal.mul_le_mul_of_nonneg_right hhalf1 (CReal.sq_nonneg x)
    rw [CReal.one_mul] at h3; exact CReal.le_trans h1 h3
  exact ⟨by grind, by grind⟩

public theorem rt_cSin_sub_self_quad (hR : RealRefSpec) (x : CReal) :
    -(CReal.ofRat 2 * (x * x)) ≤ cSin x - x ∧ cSin x - x ≤ CReal.ofRat 2 * (x * x) := by
  have hunit : ∀ t : CReal, 0 ≤ t → t ≤ 1 →
      -(t * t) ≤ cSin t - t ∧ cSin t - t ≤ t * t := by
    intro t ht0 ht1
    obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := ⟨_, rfl⟩
    have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
    have hle_t := (rt_cSin_nonneg_le_self_unit hR ht0 ht1).2
    have hge_rat : ∀ q : Rat, 0 ≤ q → q ≤ 1 →
        CReal.ofRat (q - q * q) ≤ cSin (CReal.ofRat q) := by
      intro q hq0 hq1
      have happrox : ∀ N, CReal.ofRat (rtSinSum q N - M * twoPowInv N) ≤ cSin (CReal.ofRat q) ∧
          cSin (CReal.ofRat q) ≤ CReal.ofRat (rtSinSum q N + M * twoPowInv N) := fun N => by
        rw [hMdef]; exact hR.cSin_ofRat_approx (B := 1) (Nat.le_refl 1)
          (by rwa [Rat.abs_of_nonneg hq0]) N
      apply rt_ge_of_ratSum_ge hMnn happrox (N := 2)
      intro N hN2
      have hnn_term : ∀ i : Nat, 0 ≤ q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat) := fun i => by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
          (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos _)))
      have hle := rt_leibniz_ratSum_even_ge (fun i => q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))
        (rt_sin_term_anti hq0 hq1) hnn_term (k := 2) (by decide) hN2
      have heq : ∀ n : Nat,
          ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * i + 1) /
            (natFact (2 * i + 1) : Rat)) n =
          ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
            (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) n := fun n =>
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def]; grind
      have h2 : ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) 2 = q - q ^ 3 / 6 := by
        change (0 + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 1 / (natFact 1 : Rat))) +
          (if 1 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 3 / (natFact 3 : Rat)) = q - q ^ 3 / 6
        have h1 : (natFact 1 : Rat) = 1 := rfl
        have h6 : (natFact 3 : Rat) = 6 := by decide
        rw [h1, h6, Rat.pow_one]; simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]; grind
      rw [heq N]; rw [h2] at hle
      have hq3 : q ^ 3 / 6 ≤ q * q := by
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
        have h1 := Rat.mul_le_mul_of_nonneg_left hq1 (Rat.mul_nonneg hq0 hq0)
        rw [Rat.mul_one] at h1
        have h2 := rt_rat_div_le_div_left (a := q * q * q)
          (Rat.mul_nonneg (Rat.mul_nonneg hq0 hq0) hq0)
          (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) ≤ 6)
        grind
      grind
    have hge_t : t - t * t ≤ cSin t :=
      rt_creal_le_of_rat_le_box (f := fun s => s - s * s) (g := cSin) (lo := 0) (hi := 1)
        (Lf := 3) (Lg := M) (by decide) hMnn
        (fun a b δ _ ha1 ha2 hb1 hb2 hxy => by
          have hfac : (a - a * a) - (b - b * b) = (a - b) * (1 - (a + b)) := by grind
          rw [hfac]
          have hm := rt_creal_mul_abs_bound (u := a - b) (v := 1 - (a + b))
            (Bu := CReal.ofRat δ) (Bv := CReal.ofRat 3)
            ⟨by rw [← CReal.ofRat_neg]; exact hxy.1, hxy.2⟩ ⟨by grind, by grind⟩
          have heq : CReal.ofRat δ * CReal.ofRat 3 = CReal.ofRat (3 * δ) := by
            rw [← CReal.ofRat_mul]; congr 1; grind
          rw [heq] at hm; exact ⟨by rw [CReal.ofRat_neg]; exact hm.1, hm.2⟩)
        (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
          have h1 : ((1 : Nat) : Rat) = 1 := rfl
          have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ ⟨by rw [h1]; grind, by rw [h1]; exact ha2⟩
            ⟨by rw [h1]; grind, by rw [h1]; exact hb2⟩ hxy
          dsimp only at h; rwa [← hMdef] at h)
        (fun q h1 h2 => by
          have h := hge_rat q h1 h2; rw [CReal.ofRat_sub, CReal.ofRat_mul] at h; exact h)
        ht0 ht1
    have hsq := CReal.sq_nonneg t
    exact ⟨by grind, by grind⟩
  have h2x2 : ∀ t : CReal, t * t ≤ CReal.ofRat 2 * (t * t) := fun t => by
    have h := CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff 1 2).mpr (by decide))
      (CReal.sq_nonneg t)
    rwa [CReal.ofRat_one, CReal.one_mul] at h
  rcases CReal.le_total 0 x with hge | hle
  · rcases CReal.le_total x 1 with h1 | h1
    · have h := hunit x hge h1; have h2 := h2x2 x; exact ⟨by grind, by grind⟩
    · have hb := rt_cSin_bounds hR x
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
      have hx2 : x ≤ x * x := by
        have := CReal.mul_le_mul_of_nonneg_left h1 hge; rwa [CReal.mul_one] at this
      have h2 := h2x2 x
      have h1x : 1 ≤ x * x := CReal.le_trans h1 hx2
      have hsum : 1 + x ≤ CReal.ofRat 2 * (x * x) := by
        have : CReal.ofRat 2 * (x * x) = x * x + x * x := by grind
        grind
      exact ⟨by grind, by grind⟩
  · have hnx : 0 ≤ -x := by grind
    rcases CReal.le_total (-x) 1 with h1 | h1
    · have h := hunit (-x) hnx h1
      rw [rt_cSin_neg hR] at h
      have hsq : (-x) * (-x) = x * x := by grind
      rw [hsq] at h; have h2 := h2x2 x; exact ⟨by grind, by grind⟩
    · have hb := rt_cSin_bounds hR x
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
      have hx2 : -x ≤ x * x := by
        have := CReal.mul_le_mul_of_nonneg_left h1 hnx
        rw [CReal.mul_one, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at this; exact this
      have h1x : 1 ≤ x * x := CReal.le_trans h1 hx2
      have hsum : 1 + -x ≤ CReal.ofRat 2 * (x * x) := by
        have : CReal.ofRat 2 * (x * x) = x * x + x * x := by grind
        grind
      exact ⟨by grind, by grind⟩

#assert_std3 rt_cSin_zero
#assert_std3 rt_cCos_zero
#assert_std3 rt_cSin_neg
#assert_std3 rt_cCos_neg
#assert_std3 rt_cSin_ofRat_tail
#assert_std3 rt_cCos_ofRat_tail
#assert_std3 rt_cSin_cCos_add
#assert_std3 rt_cSin_sq_add_cCos_sq
#assert_std3 rt_cSin_cCos_basic
#assert_std3 rt_cCos_ge_half_unit
#assert_std3 rt_cSin_pos_unit
#assert_std3 rt_cCos_sub_one_quad
#assert_std3 rt_cSin_sub_self_quad

end LeanQbe.T.Examples.Flint.Proofs
