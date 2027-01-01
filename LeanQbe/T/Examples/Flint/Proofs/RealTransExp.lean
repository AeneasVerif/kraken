/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.RealTransBase
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Elementary Analysis for `cExp` (`Flint/Proofs/RealTransExp.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) proofs of all real exponential laws over `Ref/Real.lean`:
* `rt_cExp_zero`: `cExp 0 = 1`
* `rt_cExp_ofRat_tail`: `|cExp u - ∑_{i<j} u^i/i!| ≤ 2 * |u|^j / j!` (`|u| < 1`, `j ≥ 1`)
* `rt_cExp_one_le_three`: `cExp 1 ≤ 3`
* `rt_cExp_ofRat_sub_one_le_geom`: `0 ≤ r < 1 → cExp r - 1 ≤ r / (1 - r)`
* `rt_one_add_le_cExp_of_nonneg`: `0 ≤ x → 1 + x ≤ cExp x`
* `rt_cExp_add`: Cauchy-product proof of `cExp (x + y) = cExp x * cExp y`
* `rt_cExp_pos`, `rt_cExp_mul_neg`, `rt_cExp_neg`, `rt_cExp_mono`, `rt_cExp_strictMono`,
  `rt_cExp_inj`, `rt_cExp_nat_mul`, `rt_cExp_quad_err`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem cr_ofRat_le_sub_of_sub {m d : Rat} {x : CReal}
    (h : CReal.ofRat (m - d) ≤ x) : -CReal.ofRat d ≤ x - CReal.ofRat m := by
  rw [CReal.ofRat_sub, CReal.sub_eq_add_neg] at h
  have h1 := CReal.add_le_add_right (-CReal.ofRat m) h
  rwa [show CReal.ofRat m + -CReal.ofRat d + -CReal.ofRat m =
        -CReal.ofRat d + (CReal.ofRat m + -CReal.ofRat m) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1

private theorem cr_sub_le_of_le_ofRat_add {m d : Rat} {x : CReal}
    (h : x ≤ CReal.ofRat (m + d)) : x - CReal.ofRat m ≤ CReal.ofRat d := by
  rw [CReal.ofRat_add] at h
  exact cr_sub_le_of_le_add h

private theorem cr_sym_sub_of_ball {m d : Rat} {x : CReal}
    (h : CReal.ofRat (m - d) ≤ x ∧ x ≤ CReal.ofRat (m + d)) :
    -CReal.ofRat d ≤ CReal.ofRat m - x ∧ CReal.ofRat m - x ≤ CReal.ofRat d := by
  have h1 := CReal.neg_le_neg (cr_sub_le_of_le_ofRat_add h.2)
  have h2 := CReal.neg_le_neg (cr_ofRat_le_sub_of_sub h.1)
  rw [cr_neg_sub] at h1 h2; rw [CReal.neg_neg] at h2
  exact ⟨h1, h2⟩

private theorem cr_sub_of_ball {m d : Rat} {x : CReal}
    (h : CReal.ofRat (m - d) ≤ x ∧ x ≤ CReal.ofRat (m + d)) :
    -CReal.ofRat d ≤ x - CReal.ofRat m ∧ x - CReal.ofRat m ≤ CReal.ofRat d :=
  ⟨cr_ofRat_le_sub_of_sub h.1, cr_sub_le_of_le_ofRat_add h.2⟩

private theorem cr_neg_ofRat_le {d : Rat} {x : CReal} (h : CReal.ofRat (-d) ≤ x) :
    -CReal.ofRat d ≤ x := by
  rwa [CReal.ofRat_neg] at h

private theorem cr_ofRat_neg_le {d : Rat} {x : CReal} (h : -CReal.ofRat d ≤ x) :
    CReal.ofRat (-d) ≤ x := by
  rwa [← CReal.ofRat_neg] at h

private theorem cr_neg_add3 (a b c : CReal) : -(a + b + c) = -a + -b + -c := by
  rw [CReal.neg_add, CReal.neg_add]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_add_eq (a b c : Rat) : a + b - c = (a - c) + b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl

private theorem cr_add_sub_add (a b c : CReal) : (a + c) - (b + c) = a - b := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add,
    show a + c + (-b + -c) = (a + -b) + (c + -c) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]

private theorem cr_add_sub_add_left (a b c : CReal) : (c + a) - (c + b) = a - b := by
  rw [CReal.add_comm c a, CReal.add_comm c b, cr_add_sub_add]

private theorem cr_sub_eq_add_neg_sub (a b c d : CReal) :
    (a - (1 + b)) - (c - (1 + d)) = (a - c) + -(b - d) := by
  simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
  rw [show a + (-1 + -b) + (-c + (1 + d)) = (a + -c) + (-b + d) + (-1 + 1) by ac_rfl,
    CReal.neg_add_cancel, CReal.add_zero]

private theorem cr_box_widen {Bu B : Nat} {a : CReal} (h : Bu ≤ B)
    (h1 : CReal.ofRat (-(Bu : Rat)) ≤ a) (h2 : a ≤ CReal.ofRat (Bu : Rat)) :
    CReal.ofRat (-(B : Rat)) ≤ a ∧ a ≤ CReal.ofRat (B : Rat) := by
  have hle : (Bu : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr h
  exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg hle)) h1,
    CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hle)⟩

public theorem rt_creal_mul_limit {x y z : CReal} {fx fy fz : Nat → Rat} {M : Rat} (hM : 0 ≤ M)
    (hx : ∀ N, CReal.ofRat (fx N - M * twoPowInv N) ≤ x ∧
      x ≤ CReal.ofRat (fx N + M * twoPowInv N))
    (hy : ∀ N, CReal.ofRat (fy N - M * twoPowInv N) ≤ y ∧
      y ≤ CReal.ofRat (fy N + M * twoPowInv N))
    (hz : ∀ N, CReal.ofRat (fz N - M * twoPowInv N) ≤ z ∧
      z ≤ CReal.ofRat (fz N + M * twoPowInv N))
    (hfx : ∀ N, (fx N).abs ≤ M)
    (hyB : -CReal.ofRat M ≤ y ∧ y ≤ CReal.ofRat M)
    (hprod : ∀ N, (fx N * fy N - fz N).abs ≤ M * twoPowInv N) :
    z = x * y := by
  have hdiffN : ∀ N : Nat,
      -(CReal.ofRat ((2 * M * M + 2 * M) * twoPowInv N)) ≤ z - x * y ∧
      z - x * y ≤ CReal.ofRat ((2 * M * M + 2 * M) * twoPowInv N) := fun N => by
    have hmul := rt_creal_mul_sub_lip
      (a1 := CReal.ofRat (fx N)) (a2 := x) (b1 := CReal.ofRat (fy N)) (b2 := y)
      (A := CReal.ofRat M) (B := CReal.ofRat M)
      ⟨(by
          rw [← CReal.ofRat_neg]
          exact (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp (hfx N)).1),
       (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp (hfx N)).2⟩
      hyB
      (da := CReal.ofRat (M * twoPowInv N)) (db := CReal.ofRat (M * twoPowInv N))
      (cr_sym_sub_of_ball (hx N)) (cr_sym_sub_of_ball (hy N))
    have hc := rt_rat_abs_le_iff.mp (hprod N)
    have hsplit : z - x * y = (z - CReal.ofRat (fz N)) +
        (CReal.ofRat (fz N) - CReal.ofRat (fx N) * CReal.ofRat (fy N)) +
        (CReal.ofRat (fx N) * CReal.ofRat (fy N) - x * y) := by
      simp only [CReal.sub_eq_add_neg]
      rw [show (z + -CReal.ofRat (fz N)) +
            (CReal.ofRat (fz N) + -(CReal.ofRat (fx N) * CReal.ofRat (fy N))) +
            (CReal.ofRat (fx N) * CReal.ofRat (fy N) + -(x * y)) =
            z + -(x * y) + (-CReal.ofRat (fz N) + CReal.ofRat (fz N)) +
            (-(CReal.ofRat (fx N) * CReal.ofRat (fy N)) +
              CReal.ofRat (fx N) * CReal.ofRat (fy N)) by ac_rfl,
        CReal.neg_add_cancel, CReal.neg_add_cancel, CReal.add_zero, CReal.add_zero]
    rw [hsplit]
    have ht1 := cr_sub_of_ball (hz N)
    have ht2 : -(CReal.ofRat (M * twoPowInv N)) ≤
        CReal.ofRat (fz N) - CReal.ofRat (fx N) * CReal.ofRat (fy N) ∧
        CReal.ofRat (fz N) - CReal.ofRat (fx N) * CReal.ofRat (fy N) ≤
        CReal.ofRat (M * twoPowInv N) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_sub, ← CReal.ofRat_neg]
      have h1 := Rat.neg_le_neg hc.2; rw [r_neg_sub] at h1
      have h2 := Rat.neg_le_neg hc.1; rw [Rat.neg_neg, r_neg_sub] at h2
      exact ⟨(CReal.ofRat_le_iff _ _).mpr h1, (CReal.ofRat_le_iff _ _).mpr h2⟩
    have hsum : CReal.ofRat (M * twoPowInv N) + CReal.ofRat (M * twoPowInv N) +
        (CReal.ofRat M * CReal.ofRat (M * twoPowInv N) +
          CReal.ofRat M * CReal.ofRat (M * twoPowInv N)) =
        CReal.ofRat ((2 * M * M + 2 * M) * twoPowInv N) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]
      congr 1
      rw [← r_two_mul, ← r_two_mul, Rat.add_mul,
        show 2 * M * M * twoPowInv N = 2 * (M * (M * twoPowInv N)) by ac_rfl,
        show 2 * M * twoPowInv N = 2 * (M * twoPowInv N) by ac_rfl, Rat.add_comm]
    rw [← hsum]
    exact ⟨by rw [cr_neg_add3]; exact cr_add_le (cr_add_le ht1.1 ht2.1) hmul.1,
           cr_add_le (cr_add_le ht1.2 ht2.2) hmul.2⟩
  have hCnn : 0 ≤ 2 * M * M + 2 * M :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hM) hM)
      (Rat.mul_nonneg (by decide) hM)
  exact CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv hCnn fun N => cr_le_add_of_sub_le (hdiffN N).2)
    (CReal.le_of_forall_add_twoPowInv hCnn fun N => cr_le_add_of_neg_le_sub (hdiffN N).1)

public theorem rt_cExp_zero (hR : RealRefSpec) : cExp 0 = 1 := by
  have happrox := hR.cExp_ofRat_approx (q := 0) (B := 1) (Nat.le_refl 1) (by decide)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hsum : ∀ M : Nat, 1 ≤ M → ratSum (fun k => (0 : Rat) ^ k / (natFact k : Rat)) M = 1 := by
    intro M hM1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM1
    clear hM1
    induction d with
    | zero =>
      change (0 : Rat) + (0 : Rat) ^ 0 / (natFact 0 : Rat) = 1
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      simp only [Rat.pow_zero, natFact, h1, r_div_one, Rat.zero_add]
    | succ k ih =>
      rw [Nat.add_succ, ratSum, ih]
      have h0 : (0 : Rat) ^ (1 + k) = 0 := by
        rw [Nat.add_comm 1 k, Rat.pow_succ, Rat.mul_zero]
      rw [h0, Rat.div_def, Rat.zero_mul, Rat.add_zero]
  have hball := rt_inBall_of_ratSum_tail hM happrox (N := 1) (mid := 1) (r := 0) fun M hM1 => by
    rw [hsum M hM1, Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl
  rw [r_sub_zero, Rat.add_zero, CReal.ofRat_one] at hball
  exact CReal.le_antisymm hball.2 hball.1

public theorem rt_cExp_ofRat_tail (hR : RealRefSpec) {u : Rat} (hu : u.abs < 1)
    {j : Nat} (hj : 1 ≤ j) :
    let tail := 2 * (u.abs ^ j / (natFact j : Rat))
    CReal.ofRat (rtExpSum u j - tail) ≤ cExp (CReal.ofRat u) ∧
    cExp (CReal.ofRat u) ≤ CReal.ofRat (rtExpSum u j + tail) := by
  dsimp only
  have happrox := hR.cExp_ofRat_approx (q := u) (B := 1) (Nat.le_refl 1) (Rat.le_of_lt hu)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hbase : 0 ≤ u.abs ^ j / (natFact j : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg Rat.abs_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos j)))
  apply rt_inBall_of_ratSum_tail hM happrox (N := j)
  intro M hMj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hMj
  have hterm : ∀ d : Nat,
      (u ^ (j + d) / (natFact (j + d) : Rat)).abs ≤
        (u.abs ^ j / (natFact j : Rat)) * twoPowInv d := by
    intro d
    rw [rt_rat_abs_div_pos (rt_natFact_rat_pos _), rt_rat_abs_pow]
    induction d with
    | zero => rw [Nat.add_zero, rt_twoPowInv_zero, Rat.mul_one]; exact Rat.le_refl
    | succ k ih =>
      rw [Nat.add_succ, Rat.pow_succ, natFact, Rat.natCast_mul]
      have hstep : u.abs ^ (j + k) * u.abs / (((j + k + 1 : Nat) : Rat) * (natFact (j + k) : Rat)) =
          (u.abs ^ (j + k) / (natFact (j + k) : Rat)) * (u.abs / ((j + k + 1 : Nat) : Rat)) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; ac_rfl
      rw [hstep]
      have hpos : (0 : Rat) < ((j + k + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
      have hratio : u.abs / ((j + k + 1 : Nat) : Rat) ≤ (1 / 2 : Rat) := by
        have h2le : (2 : Rat) ≤ ((j + k + 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.le_add_right_of_le hj))
        have h1 : u.abs / ((j + k + 1 : Nat) : Rat) ≤ 1 / ((j + k + 1 : Nat) : Rat) :=
          rt_rat_div_le_div_right (Rat.le_of_lt hu) (Rat.le_of_lt hpos)
        have h2 : (1 : Rat) / ((j + k + 1 : Nat) : Rat) ≤ 1 / 2 :=
          rt_rat_div_le_div_left (by decide) (by decide) h2le
        exact Rat.le_trans h1 h2
      have hdivnn : 0 ≤ u.abs / ((j + k + 1 : Nat) : Rat) := by
        rw [Rat.div_def]; exact Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
      have hmul := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right ih hdivnn)
        (Rat.mul_le_mul_of_nonneg_left hratio
          (Rat.mul_nonneg hbase (rt_twoPowInv_nonneg k)))
      have h2k : twoPowInv k * (1 / 2 : Rat) = twoPowInv (k + 1) := by
        rw [rt_twoPowInv_succ, Rat.div_def, Rat.div_def, Rat.one_mul]
      rw [Rat.mul_assoc, h2k] at hmul; exact hmul
  have hshift : ratSum (fun k => u ^ k / (natFact k : Rat)) (j + m) -
      ratSum (fun k => u ^ k / (natFact k : Rat)) j =
      ratSum (fun d => u ^ (j + d) / (natFact (j + d) : Rat)) m := by
    clear hMj; induction m with
    | zero => rw [Nat.add_zero, Rat.sub_self]; rfl
    | succ k ih => rw [Nat.add_succ, ratSum, ratSum, ← ih, r_sub_add_eq]
  change (ratSum (fun k => u ^ k / (natFact k : Rat)) (j + m) -
    ratSum (fun k => u ^ k / (natFact k : Rat)) j).abs ≤ _
  rw [hshift]
  have habs := rt_ratSum_abs_le _ (fun d => (u.abs ^ j / (natFact j : Rat)) * twoPowInv d) m
    (fun d _ => hterm d)
  rw [rt_ratSum_scale] at habs
  have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv m) hbase
  rw [Rat.mul_comm _ (2 : Rat)] at h2
  exact Rat.le_trans habs h2

public theorem rt_cExp_one_le_three (hR : RealRefSpec) : cExp 1 ≤ CReal.ofRat 3 := by
  have happrox := hR.cExp_ofRat_approx (q := 1) (B := 1) (Nat.le_refl 1) (by decide)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  apply rt_le_of_ratSum_le hM happrox (N := 1)
  intro M hM1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM1
  have h1p : ∀ n : Nat, (1 : Rat) ^ n = 1 := by
    intro n; induction n with | zero => rfl | succ k ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  have hsplit : ratSum (fun k => (1 : Rat) ^ k / (natFact k : Rat)) (1 + m) =
      1 + ratSum (fun k => (1 : Rat) / (natFact (k + 1) : Rat)) m := by
    clear hM1; induction m with
    | zero =>
      change (0 : Rat) + (1 : Rat) ^ 0 / (natFact 0 : Rat) = 1 + 0
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      simp only [Rat.pow_zero, natFact, h1, r_div_one, Rat.zero_add, Rat.add_zero]
    | succ k ih =>
      rw [Nat.add_succ, ratSum, ratSum, ih, h1p, Nat.add_comm 1 k, Rat.add_assoc]
  rw [hsplit]
  have hle : ratSum (fun k => (1 : Rat) / (natFact (k + 1) : Rat)) m ≤
      ratSum (fun k => twoPowInv k) m := by
    apply rt_ratSum_le_ratSum; intro k _
    unfold twoPowInv
    have hpow : (2 : Rat) ^ k ≤ (natFact (k + 1) : Rat) := by
      have h := Rat.natCast_le_natCast.mpr (rt_two_pow_le_natFact_succ k)
      rwa [Rat.natCast_pow] at h
    exact rt_rat_div_le_div_left (by decide) (Rat.pow_pos (by decide)) hpow
  have h2 := Rat.add_le_add_left (c := (1 : Rat)).mpr (Rat.le_trans hle (rt_ratSum_twoPowInv m))
  rwa [r_nadd 1 2 3 rfl] at h2

public theorem rt_cExp_ofRat_sub_one_le_geom (hR : RealRefSpec) {r : Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cExp (CReal.ofRat r) - 1 ≤ CReal.ofRat (r / (1 - r)) := by
  have happrox := hR.cExp_ofRat_approx (q := r) (B := 1) (Nat.le_refl 1) (by
    rw [Rat.abs_of_nonneg hr0]; exact Rat.le_of_lt hr1)
  have hM : (0 : Rat) ≤ ((4 * (2 * 1) ^ (2 * 1) : Nat) : Rat) := Rat.natCast_nonneg
  have hle : cExp (CReal.ofRat r) ≤ CReal.ofRat (1 + r / (1 - r)) := by
    apply rt_le_of_ratSum_le hM happrox (N := 1)
    intro M hM1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM1
    have hsplit : ratSum (fun k => r ^ k / (natFact k : Rat)) (1 + m) =
        1 + ratSum (fun k => r ^ (k + 1) / (natFact (k + 1) : Rat)) m := by
      clear hM1; induction m with
      | zero =>
        change (0 : Rat) + r ^ 0 / (natFact 0 : Rat) = 1 + 0
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Rat.pow_zero, natFact, h1, r_div_one, Rat.zero_add, Rat.add_zero]
      | succ k ih =>
        rw [Nat.add_succ, ratSum, ratSum, ih, Nat.add_comm 1 k, Rat.add_assoc]
    rw [hsplit]
    have hsum_le : ratSum (fun k => r ^ (k + 1) / (natFact (k + 1) : Rat)) m ≤
        r * ratSum (fun k => r ^ k) m := by
      rw [← rt_ratSum_scale]
      apply rt_ratSum_le_ratSum; intro k _
      have h1 : r ^ (k + 1) / (natFact (k + 1) : Rat) ≤ r ^ (k + 1) / 1 :=
        rt_rat_div_le_div_left (Rat.pow_nonneg hr0) (by decide)
          (Rat.natCast_le_natCast.mpr (rt_natFact_pos (k + 1)))
      rw [r_div_one, Rat.pow_succ, Rat.mul_comm] at h1
      rwa [Rat.pow_succ, Rat.mul_comm]
    have hgeom : r * ratSum (fun k => r ^ k) m ≤ r / (1 - r) := by
      have hg := rt_ratSum_geom r m
      have hpos : 0 < 1 - r := r_sub_pos hr1
      have hne : 1 - r ≠ 0 := Rat.ne_of_gt hpos
      have hrm : 0 ≤ r ^ m := Rat.pow_nonneg hr0
      have h1 : ratSum (fun k => r ^ k) m = (1 - r ^ m) / (1 - r) := by
        have h := congrArg ((1 - r)⁻¹ * ·) hg
        rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_comm,
          ← Rat.div_def] at h
      rw [h1]
      have h2 := rt_rat_div_le_div_right (r_sub_le_self (a := (1 : Rat)) hrm) (Rat.le_of_lt hpos)
      have h3 := Rat.mul_le_mul_of_nonneg_left h2 hr0
      rwa [Rat.div_def, Rat.div_def, Rat.one_mul, ← Rat.div_def] at h3
    exact Rat.add_le_add_left (c := (1 : Rat)).mpr (Rat.le_trans hsum_le hgeom)
  rw [CReal.ofRat_add, CReal.ofRat_one] at hle
  exact cr_sub_le_of_le_add hle

public theorem rt_one_add_le_cExp_of_nonneg (hR : RealRefSpec) {x : CReal} (hx : 0 ≤ x) :
    1 + x ≤ cExp x := by
  obtain ⟨B, hB, _, hxhi⟩ := rt_creal_exists_nat_bound x
  have hrat : ∀ q : Rat, 0 ≤ q → q ≤ (B : Rat) → 1 + CReal.ofRat q ≤ cExp (CReal.ofRat q) := by
    intro q hq0 hqB
    have happrox := hR.cExp_ofRat_approx (q := q) (B := B) hB (by rwa [Rat.abs_of_nonneg hq0])
    have hM : (0 : Rat) ≤ ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := Rat.natCast_nonneg
    have hge : CReal.ofRat (1 + q) ≤ cExp (CReal.ofRat q) := by
      apply rt_ge_of_ratSum_ge hM happrox (N := 2)
      intro M hM2
      have h2 : ratSum (fun k => q ^ k / (natFact k : Rat)) 2 = 1 + q := by
        change ((0 : Rat) + q ^ 0 / (natFact 0 : Rat)) + q ^ 1 / (natFact 1 : Rat) = 1 + q
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Rat.pow_zero, Rat.pow_one, natFact, h1, r_div_one, Rat.zero_add]
      have hmono := rt_ratSum_mono_index (f := fun k => q ^ k / (natFact k : Rat))
        (fun k => by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (Rat.pow_nonneg hq0)
            (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos k)))) hM2
      rwa [h2] at hmono
    rwa [CReal.ofRat_add, CReal.ofRat_one] at hge
  let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
  have hMnn : 0 ≤ M := Rat.natCast_nonneg
  have hnegB : CReal.ofRat (-(B : Rat)) ≤ 0 :=
    (CReal.ofRat_le_iff _ 0).mpr (r_neg_le_of_nonneg Rat.le_refl Rat.natCast_nonneg)
  exact rt_creal_le_of_rat_le_box (f := fun t => 1 + t) (g := cExp) (lo := 0) (hi := (B : Rat))
    (Lf := 1) (Lg := M) (by decide) hMnn
    (fun a b δ _ _ _ _ _ hxy => by
      rw [Rat.one_mul, cr_add_sub_add_left]; exact hxy)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy =>
      hR.cExp_lip B hB hδ
        ⟨CReal.le_trans hnegB ha1, ha2⟩ ⟨CReal.le_trans hnegB hb1, hb2⟩ hxy)
    hrat hx hxhi

private theorem rt_cExp_add_rat (hR : RealRefSpec) (p q : Rat) :
    cExp (CReal.ofRat (p + q)) = cExp (CReal.ofRat p) * cExp (CReal.ofRat q) := by
  let B : Nat := p.num.natAbs + q.num.natAbs + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
  have hp_num := rt_rat_abs_le_natAbs_num p
  have hq_num := rt_rat_abs_le_natAbs_num q
  have hBcast : (B : Rat) = (p.num.natAbs : Rat) + (q.num.natAbs : Rat) + 1 := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
  have habsB : p.abs + q.abs ≤ (B : Rat) := by
    rw [hBcast]
    exact Rat.le_trans (r_add_le hp_num hq_num) (r_self_le_add (by decide))
  have hpB : p.abs ≤ (B : Rat) := Rat.le_trans (r_self_le_add Rat.abs_nonneg) habsB
  have hqB : q.abs ≤ (B : Rat) :=
    Rat.le_trans (Rat.add_comm p.abs q.abs ▸ r_self_le_add Rat.abs_nonneg) habsB
  have hpqB : (p + q).abs ≤ (B : Rat) := Rat.le_trans (rt_rat_abs_add_le p q) habsB
  have hE1 := hR.cExp_ofRat_approx hB hpB
  have hE2 := hR.cExp_ofRat_approx hB hqB
  have hE3 := hR.cExp_ofRat_approx hB hpqB
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hM4 : M = 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) := by
    rw [hMdef, Rat.natCast_mul]; rfl
  have hE1' : ∀ N, CReal.ofRat (ratSum (fun k => p ^ k / (natFact k : Rat)) N - M * twoPowInv N) ≤
      cExp (CReal.ofRat p) ∧ cExp (CReal.ofRat p) ≤
      CReal.ofRat (ratSum (fun k => p ^ k / (natFact k : Rat)) N + M * twoPowInv N) := fun N => by
    rw [hMdef]; exact hE1 N
  have hE2' : ∀ N, CReal.ofRat (ratSum (fun k => q ^ k / (natFact k : Rat)) N - M * twoPowInv N) ≤
      cExp (CReal.ofRat q) ∧ cExp (CReal.ofRat q) ≤
      CReal.ofRat (ratSum (fun k => q ^ k / (natFact k : Rat)) N + M * twoPowInv N) := fun N => by
    rw [hMdef]; exact hE2 N
  have hE3' : ∀ N, CReal.ofRat (ratSum (fun k => (p + q) ^ k / (natFact k : Rat)) N -
      M * twoPowInv N) ≤ cExp (CReal.ofRat (p + q)) ∧ cExp (CReal.ofRat (p + q)) ≤
      CReal.ofRat (ratSum (fun k => (p + q) ^ k / (natFact k : Rat)) N + M * twoPowInv N) :=
    fun N => by rw [hMdef]; exact hE3 N
  have hEqB : -CReal.ofRat M ≤ cExp (CReal.ofRat q) ∧ cExp (CReal.ofRat q) ≤ CReal.ofRat M := by
    have h0 := hE2' 0
    have hs0 : ratSum (fun k => q ^ k / (natFact k : Rat)) 0 = 0 := rfl
    rw [hs0, rt_twoPowInv_zero, Rat.mul_one, r_zero_sub, Rat.zero_add, CReal.ofRat_neg] at h0
    exact h0
  have hSpB : ∀ N : Nat, (ratSum (fun k => p ^ k / (natFact k : Rat)) N).abs ≤ M := fun N => by
    have h1 := rt_ratSum_abs_le (fun i => p ^ i / (natFact i : Rat))
      (fun i => (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv i) N fun i _ => by
        rw [rt_rat_abs_div_pos (rt_natFact_rat_pos i), rt_rat_abs_pow]
        exact Rat.le_trans
          (rt_rat_div_le_div_right (rt_rat_pow_le_pow Rat.abs_nonneg hpB i) Rat.natCast_nonneg)
          (rt_pow_div_fact_le B hB i)
    rw [rt_ratSum_scale] at h1
    have hnn : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) := Rat.natCast_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv N) hnn
    have h24 : (((2 * B) ^ (2 * B) : Nat) : Rat) * 2 ≤ 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) := by
      rw [Rat.mul_comm _ (2 : Rat)]
      exact Rat.mul_le_mul_of_nonneg_right (r_nle 2 4 rfl) hnn
    rw [hM4]; exact Rat.le_trans h1 (Rat.le_trans h2 h24)
  have hprod : ∀ N : Nat,
      (ratSum (fun k => p ^ k / (natFact k : Rat)) N *
        ratSum (fun k => q ^ k / (natFact k : Rat)) N -
        ratSum (fun k => (p + q) ^ k / (natFact k : Rat)) N).abs ≤ M * twoPowInv N := fun N => by
    have htri_pq : ratSum (fun k => (p + q) ^ k / (natFact k : Rat)) N =
        rtCauchyTri (fun i => p ^ i / (natFact i : Rat))
          (fun j => q ^ j / (natFact j : Rat)) N := by
      unfold rtCauchyTri; apply rt_ratSum_congr; intro n _; exact rt_binom_fact p q n
    have htri_abs : ∀ K : Nat, ratSum (fun k => (p.abs + q.abs) ^ k / (natFact k : Rat)) K =
        rtCauchyTri (fun i => p.abs ^ i / (natFact i : Rat))
          (fun j => q.abs ^ j / (natFact j : Rat)) K := fun K => by
      unfold rtCauchyTri; apply rt_ratSum_congr; intro n _; exact rt_binom_fact p.abs q.abs n
    rw [htri_pq]
    have hcb := rt_cauchy_prod_bound
      (a := fun i => p ^ i / (natFact i : Rat))
      (b := fun j => q ^ j / (natFact j : Rat))
      (A := fun i => p.abs ^ i / (natFact i : Rat))
      (B := fun j => q.abs ^ j / (natFact j : Rat))
      (fun i => by
        rw [rt_rat_abs_div_pos (rt_natFact_rat_pos i), rt_rat_abs_pow]; exact Rat.le_refl)
      (fun j => by
        rw [rt_rat_abs_div_pos (rt_natFact_rat_pos j), rt_rat_abs_pow]; exact Rat.le_refl) N
    rw [← htri_abs (2 * N), ← htri_abs N] at hcb
    have hN2N : N ≤ 2 * N := Nat.le_mul_of_pos_left N (by decide)
    have htail : ratSum (fun k => (p.abs + q.abs) ^ k / (natFact k : Rat)) (2 * N) -
        ratSum (fun k => (p.abs + q.abs) ^ k / (natFact k : Rat)) N ≤ M * twoPowInv N := by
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
            rw [r_two_mul, rt_twoPowInv_add_self]
          have hnn1 : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) := Rat.natCast_nonneg
          have hnn2 := rt_twoPowInv_nonneg (k + 1)
          have hnn12 : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) :=
            Rat.mul_nonneg hnn1 hnn2
          have hmul24 : (2 : Rat) * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) ≤
              4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) :=
            Rat.mul_le_mul_of_nonneg_right (by decide) hnn12
          rw [h2k] at h1; rw [hM4]
          have heq1 : (((2 * B) ^ (2 * B) : Nat) : Rat) * (2 * twoPowInv (k + 1)) =
              2 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := by ac_rfl
          have heq2 : 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) =
              4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := Rat.mul_assoc ..
          rw [heq1] at h1; rw [heq2]; exact Rat.le_trans h1 hmul24)
        hN2N
      rw [rt_ratSum_scale, rt_ratSum_scale] at hsum
      have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv_tail hN2N) hMnn
      have h3 := (rt_rat_abs_le_iff.mp hsum).2
      rw [← r_mul_sub] at h3
      exact Rat.le_trans h3 h2
    exact Rat.le_trans hcb htail
  exact rt_creal_mul_limit hMnn hE1' hE2' hE3' hSpB hEqB hprod

public theorem rt_cExp_add (hR : RealRefSpec) (x y : CReal) :
    cExp (x + y) = cExp x * cExp y := by
  have hright_rat : ∀ (u : CReal) (q : Rat),
      cExp (u + CReal.ofRat q) = cExp u * cExp (CReal.ofRat q) := by
    intro u q
    obtain ⟨Bu, _, hu1, hu2⟩ := rt_creal_exists_nat_bound u
    let B : Nat := Bu + q.num.natAbs + 1
    have hB : 1 ≤ B := Nat.le_add_left 1 _
    have hq_abs := rt_rat_abs_le_natAbs_num q
    have hBcast : (B : Rat) = (Bu : Rat) + (q.num.natAbs : Rat) + 1 := by
      dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
    obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
    have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
    have hqB : q.abs ≤ (B : Rat) := by
      rw [hBcast]
      have h1 : (q.num.natAbs : Rat) ≤ (Bu : Rat) + (q.num.natAbs : Rat) :=
        Rat.add_comm (Bu : Rat) _ ▸ r_self_le_add Rat.natCast_nonneg
      exact Rat.le_trans hq_abs (Rat.le_trans h1 (r_self_le_add (by decide)))
    have hEqB : -CReal.ofRat M ≤ cExp (CReal.ofRat q) ∧
        cExp (CReal.ofRat q) ≤ CReal.ofRat M := by
      have h0 := hR.cExp_ofRat_approx (q := q) hB hqB 0
      dsimp only at h0
      have hs0 : ratSum (fun k => q ^ k / (natFact k : Rat)) 0 = 0 := rfl
      rw [hs0, rt_twoPowInv_zero, Rat.mul_one, ← hMdef, r_zero_sub, Rat.zero_add,
        CReal.ofRat_neg] at h0
      exact h0
    have hBu_le_B : Bu ≤ B := Nat.le_trans (Nat.le_add_right Bu _) (Nat.le_add_right _ 1)
    have hsumB : (Bu : Rat) + (q.num.natAbs : Rat) ≤ (B : Rat) := by
      rw [hBcast]; exact r_self_le_add (by decide)
    have hqloR : -CReal.ofRat (q.num.natAbs : Rat) ≤ CReal.ofRat q := by
      rw [← CReal.ofRat_neg]
      exact (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).1
    have hqhiR : CReal.ofRat q ≤ CReal.ofRat (q.num.natAbs : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).2
    have hbox_add : ∀ t : CReal, CReal.ofRat (-(Bu : Rat)) ≤ t → t ≤ CReal.ofRat (Bu : Rat) →
        CReal.ofRat (-(B : Rat)) ≤ t + CReal.ofRat q ∧
        t + CReal.ofRat q ≤ CReal.ofRat (B : Rat) := fun t ht1 ht2 => by
      have hlo := cr_add_le ht1 hqloR
      rw [CReal.ofRat_neg, ← CReal.neg_add, ← CReal.ofRat_add, ← CReal.ofRat_neg] at hlo
      have hhi := cr_add_le ht2 hqhiR
      rw [← CReal.ofRat_add] at hhi
      exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg hsumB)) hlo,
        CReal.le_trans hhi ((CReal.ofRat_le_iff _ _).mpr hsumB)⟩
    exact rt_creal_eq_of_rat_eq_box (f := fun t => cExp (t + CReal.ofRat q))
      (g := fun t => cExp t * cExp (CReal.ofRat q))
      (lo := -(Bu : Rat)) (hi := (Bu : Rat)) (Lf := M) (Lg := M * M)
      hMnn (Rat.mul_nonneg hMnn hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cExp_lip B hB hδ (hbox_add a ha1 ha2) (hbox_add b hb1 hb2)
          (by rw [cr_add_sub_add]; exact hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have hl := hR.cExp_lip B hB hδ (cr_box_widen hBu_le_B ha1 ha2)
          (cr_box_widen hBu_le_B hb1 hb2) hxy
        dsimp only at hl; rw [← hMdef] at hl
        have hprod := rt_creal_mul_abs_bound (u := cExp a - cExp b) (v := cExp (CReal.ofRat q))
          (Bu := CReal.ofRat (M * δ)) (Bv := CReal.ofRat M)
          ⟨cr_neg_ofRat_le hl.1, hl.2⟩ hEqB
        rw [CReal.sub_mul, ← CReal.ofRat_mul,
          show M * δ * M = M * M * δ by ac_rfl] at hprod
        exact ⟨cr_ofRat_neg_le hprod.1, hprod.2⟩)
      (fun p _ _ => by rw [← CReal.ofRat_add]; exact rt_cExp_add_rat hR p q)
      hu1 hu2
  obtain ⟨Bx, _, hx1, hx2⟩ := rt_creal_exists_nat_bound x
  obtain ⟨By, _, hy1, hy2⟩ := rt_creal_exists_nat_bound y
  let B : Nat := Bx + By + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  obtain ⟨Ke, _, hEx1', hEx2⟩ := rt_creal_exists_nat_bound (cExp x)
  obtain ⟨K, hKdef⟩ : ∃ K : Rat, K = (Ke : Rat) := ⟨_, rfl⟩
  have hKnn : 0 ≤ K := by rw [hKdef]; exact Rat.natCast_nonneg
  have hEx1 : -CReal.ofRat K ≤ cExp x := by rw [hKdef, ← CReal.ofRat_neg]; exact hEx1'
  have hEx2' : cExp x ≤ CReal.ofRat K := by rw [hKdef]; exact hEx2
  have hBy_le_B : By ≤ B := Nat.le_trans (Nat.le_add_left By Bx) (Nat.le_add_right _ 1)
  have hsumB : (Bx : Rat) + (By : Rat) ≤ (B : Rat) := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; exact r_self_le_add (by decide)
  have hbox_xadd : ∀ t : CReal, CReal.ofRat (-(By : Rat)) ≤ t → t ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ x + t ∧ x + t ≤ CReal.ofRat (B : Rat) := fun t ht1 ht2 => by
    have hlo := cr_add_le hx1 ht1
    rw [CReal.ofRat_neg, CReal.ofRat_neg, ← CReal.neg_add, ← CReal.ofRat_add,
      ← CReal.ofRat_neg] at hlo
    have hhi := cr_add_le hx2 ht2
    rw [← CReal.ofRat_add] at hhi
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr (Rat.neg_le_neg hsumB)) hlo,
      CReal.le_trans hhi ((CReal.ofRat_le_iff _ _).mpr hsumB)⟩
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cExp (x + t)) (g := fun t => cExp x * cExp t)
    (lo := -(By : Rat)) (hi := (By : Rat)) (Lf := M) (Lg := K * M)
    hMnn (Rat.mul_nonneg hKnn hMnn)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cExp_lip B hB hδ (hbox_xadd a ha1 ha2) (hbox_xadd b hb1 hb2)
        (by rw [cr_add_sub_add_left]; exact hxy)
      dsimp only at h; rwa [← hMdef] at h)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have hl := hR.cExp_lip B hB hδ (cr_box_widen hBy_le_B ha1 ha2)
        (cr_box_widen hBy_le_B hb1 hb2) hxy
      dsimp only at hl; rw [← hMdef] at hl
      have hprod := rt_creal_mul_abs_bound (u := cExp x) (v := cExp a - cExp b)
        (Bu := CReal.ofRat K) (Bv := CReal.ofRat (M * δ))
        ⟨hEx1, hEx2'⟩ ⟨cr_neg_ofRat_le hl.1, hl.2⟩
      rw [CReal.mul_sub, ← CReal.ofRat_mul, ← Rat.mul_assoc] at hprod
      exact ⟨cr_ofRat_neg_le hprod.1, hprod.2⟩)
    (fun q _ _ => hright_rat x q)
    hy1 hy2

public theorem rt_cExp_mul_neg (hR : RealRefSpec) (x : CReal) : cExp x * cExp (-x) = 1 := by
  rw [← rt_cExp_add hR, CReal.add_neg_cancel, rt_cExp_zero hR]

public theorem rt_cExp_pos (hR : RealRefSpec) (x : CReal) : (0 : CReal) < cExp x := by
  have hsq : cExp x = cExp (CReal.ofRat (1 / 2) * x) * cExp (CReal.ofRat (1 / 2) * x) := by
    rw [← rt_cExp_add hR, cr_half_add_half]
  have hnn : 0 ≤ cExp x := by rw [hsq]; exact CReal.sq_nonneg _
  refine ⟨hnn, fun h0 => ?_⟩
  have h1 := rt_cExp_mul_neg hR x
  rw [← h0, CReal.zero_mul] at h1
  exact CReal.one_ne_zero h1.symm

public theorem rt_cExp_neg (hR : RealRefSpec) (x : CReal) : cExp (-x) = (cExp x)⁻¹ := by
  have h1 := rt_cExp_mul_neg hR x
  have hne : cExp x ≠ 0 := (rt_cExp_pos hR x).2.symm
  have h2 := congrArg ((cExp x)⁻¹ * ·) h1
  rwa [← CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.one_mul, CReal.mul_one] at h2

public theorem rt_cExp_mono (hR : RealRefSpec) {x y : CReal} (h : x ≤ y) : cExp x ≤ cExp y := by
  have hnn : 0 ≤ y - x := CReal.sub_nonneg_iff.mpr h
  have hge : 1 ≤ cExp (y - x) :=
    CReal.le_trans (cr_self_le_add hnn) (rt_one_add_le_cExp_of_nonneg hR hnn)
  have heq : cExp y = cExp x * cExp (y - x) := by
    rw [← rt_cExp_add hR, CReal.add_comm, cr_sub_add_cancel]
  rw [heq]
  have := CReal.mul_le_mul_of_nonneg_left hge (rt_cExp_pos hR x).1
  rwa [CReal.mul_one] at this

public theorem rt_cExp_strictMono (hR : RealRefSpec) {x y : CReal} (h : x < y) :
    cExp x < cExp y := by
  have hpos : (0 : CReal) < y - x := cr_sub_pos h
  have h1lt : (1 : CReal) < 1 + (y - x) := by
    have h1 := cr_add_lt_add_left (1 : CReal) hpos; rwa [CReal.add_zero] at h1
  have hgt : 1 < cExp (y - x) := cr_lt_of_lt_of_le h1lt (rt_one_add_le_cExp_of_nonneg hR hpos.1)
  have heq : cExp y = cExp x * cExp (y - x) := by
    rw [← rt_cExp_add hR, CReal.add_comm, cr_sub_add_cancel]
  rw [heq]
  have := CReal.mul_lt_mul_of_pos_left hgt (rt_cExp_pos hR x)
  rwa [CReal.mul_one] at this

public theorem rt_cExp_inj (hR : RealRefSpec) {x y : CReal} (h : cExp x = cExp y) : x = y := by
  rcases CReal.le_total x y with hle | hge
  · by_cases heq : x = y; · exact heq
    · exact absurd h (rt_cExp_strictMono hR ⟨hle, heq⟩).2
  · by_cases heq : y = x; · exact heq.symm
    · exact absurd h.symm (rt_cExp_strictMono hR ⟨hge, heq⟩).2

public theorem rt_cExp_nat_mul (hR : RealRefSpec) (n : Nat) (x : CReal) :
    cExp (CReal.ofRat (n : Rat) * x) = (cExp x) ^ n := by
  induction n with
  | zero =>
    change cExp (CReal.ofRat 0 * x) = 1
    rw [CReal.ofRat_zero, CReal.zero_mul, rt_cExp_zero hR]
  | succ k ih =>
    have heq : CReal.ofRat ((k + 1 : Nat) : Rat) * x = x + CReal.ofRat (k : Rat) * x := by
      rw [Rat.natCast_add, CReal.ofRat_add, CReal.add_mul,
        show CReal.ofRat ((1 : Nat) : Rat) = 1 from rfl, CReal.one_mul, CReal.add_comm]
    have hpow : (cExp x) ^ (k + 1) = cExp x * (cExp x) ^ k := rfl
    rw [heq, rt_cExp_add hR, ih, hpow]

public theorem rt_cExp_nat_le_pow3 (hR : RealRefSpec) (B : Nat) :
    cExp (CReal.ofRat (B : Rat)) ≤ CReal.ofRat ((3 : Rat) ^ B) := by
  have heq : cExp (CReal.ofRat (B : Rat)) = (cExp 1) ^ B := by
    simpa [CReal.mul_one] using rt_cExp_nat_mul hR B 1
  rw [heq, CReal.ofRat_pow_grind]
  clear heq
  induction B with
  | zero => exact CReal.le_refl 1
  | succ k ih =>
    have h1 : (cExp 1) ^ (k + 1) = cExp 1 * (cExp 1) ^ k := rfl
    have h2 : (CReal.ofRat 3) ^ (k + 1) = CReal.ofRat 3 * (CReal.ofRat 3) ^ k := rfl
    rw [h1, h2]
    have hpow_nn : 0 ≤ (cExp 1) ^ k := by
      rw [← rt_cExp_nat_mul hR k 1]; exact (rt_cExp_pos hR _).1
    exact CReal.le_trans
      (CReal.mul_le_mul_of_nonneg_right (rt_cExp_one_le_three hR) hpow_nn)
      (CReal.mul_le_mul_of_nonneg_left ih ((CReal.ofRat_le_iff 0 3).mpr (by decide)))

public theorem rt_cExp_quad_err (hR : RealRefSpec) {B : Nat} (hB : 1 ≤ B)
    {x : CReal} (hx : CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat)) :
    -(CReal.ofRat ((3 : Rat) ^ B) * (x * x)) ≤ cExp x - (1 + x) ∧
    cExp x - (1 + x) ≤ CReal.ofRat ((3 : Rat) ^ B) * (x * x) := by
  obtain ⟨K, hKdef⟩ : ∃ K : Rat, K = (3 : Rat) ^ B := ⟨_, rfl⟩
  have hKnn : 0 ≤ K := by rw [hKdef]; exact Rat.pow_nonneg (by decide)
  obtain ⟨M, hMdef⟩ : ∃ M : Rat, M = ((4 * (2 * B) ^ (2 * B) : Nat) : Rat) := ⟨_, rfl⟩
  have hMnn : 0 ≤ M := by rw [hMdef]; exact Rat.natCast_nonneg
  have hM1nn : 0 ≤ M + 1 := Rat.add_nonneg hMnn (by decide)
  rw [← hKdef]
  have hrat : ∀ q : Rat, -(B : Rat) ≤ q → q ≤ (B : Rat) →
      CReal.ofRat (-(K * (q * q))) ≤ cExp (CReal.ofRat q) - (1 + CReal.ofRat q) ∧
      cExp (CReal.ofRat q) - (1 + CReal.ofRat q) ≤ CReal.ofRat (K * (q * q)) := by
    intro q hq1 hq2
    have hqB : q.abs ≤ (B : Rat) := rt_rat_abs_le_iff.mpr ⟨hq1, hq2⟩
    have happrox : ∀ N, CReal.ofRat (ratSum (fun k => q ^ k / (natFact k : Rat)) N -
        M * twoPowInv N) ≤ cExp (CReal.ofRat q) ∧ cExp (CReal.ofRat q) ≤
        CReal.ofRat (ratSum (fun k => q ^ k / (natFact k : Rat)) N + M * twoPowInv N) :=
      fun N => by rw [hMdef]; exact hR.cExp_ofRat_approx hB hqB N
    have hsumB : ∀ m : Nat, ratSum (fun i => (B : Rat) ^ i / (natFact i : Rat)) m ≤ K := fun m => by
      have hBapprox : ∀ N, CReal.ofRat (ratSum (fun k => (B : Rat) ^ k / (natFact k : Rat)) N -
          M * twoPowInv N) ≤ cExp (CReal.ofRat (B : Rat)) ∧ cExp (CReal.ofRat (B : Rat)) ≤
          CReal.ofRat (ratSum (fun k => (B : Rat) ^ k / (natFact k : Rat)) N + M * twoPowInv N) :=
        fun N => by
          rw [hMdef]
          exact hR.cExp_ofRat_approx (q := (B : Rat)) hB
            (by rw [Rat.abs_of_nonneg Rat.natCast_nonneg]; exact Rat.le_refl) N
      have hge : CReal.ofRat (ratSum (fun i => (B : Rat) ^ i / (natFact i : Rat)) m) ≤
          cExp (CReal.ofRat (B : Rat)) :=
        rt_ge_of_ratSum_ge hMnn hBapprox (N := m) fun N hNm =>
          rt_ratSum_mono_index (fun i => by
            rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
              (Rat.le_of_lt (Rat.inv_pos.mpr (rt_natFact_rat_pos i)))) hNm
      have hle3 : cExp (CReal.ofRat (B : Rat)) ≤ CReal.ofRat K := by
        rw [hKdef]; exact rt_cExp_nat_le_pow3 hR B
      exact (CReal.ofRat_le_iff _ _).mp (CReal.le_trans hge hle3)
    have hball := rt_inBall_of_ratSum_tail hMnn happrox (N := 2) (mid := 1 + q) (r := K * (q * q))
      fun M0 hM2 => by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM2
        have hshift : ratSum (fun k => q ^ k / (natFact k : Rat)) (2 + m) - (1 + q) =
            ratSum (fun j => q ^ (2 + j) / (natFact (2 + j) : Rat)) m := by
          clear hM2; induction m with
          | zero =>
            change ((0 : Rat) + q ^ 0 / (natFact 0 : Rat)) + q ^ 1 / (natFact 1 : Rat) - (1 + q) = 0
            have h1 : ((1 : Nat) : Rat) = 1 := rfl
            simp only [Rat.pow_zero, Rat.pow_one, natFact, h1, r_div_one, Rat.zero_add,
              Rat.sub_self]
          | succ k ih => rw [Nat.add_succ, ratSum, ratSum, ← ih, r_sub_add_eq]
        rw [hshift]
        have hq2nn : 0 ≤ q * q := r_sq_nn q
        have habs := rt_ratSum_abs_le (fun j => q ^ (2 + j) / (natFact (2 + j) : Rat))
          (fun j => (q * q) * ((B : Rat) ^ j / (natFact j : Rat))) m
          fun j _ => by
            rw [rt_rat_abs_div_pos (rt_natFact_rat_pos _), rt_rat_abs_pow, rt_rat_pow_add]
            have hq2 : q.abs ^ 2 = q * q := by
              rw [Rat.pow_succ, Rat.pow_one, ← rt_rat_abs_mul, Rat.abs_of_nonneg hq2nn]
            rw [hq2]
            have hfact : natFact j ≤ natFact (2 + j) := by
              rw [show 2 + j = (j + 1) + 1 from Nat.add_comm 2 j, natFact, natFact]
              have h1 : natFact j ≤ (j + 1) * natFact j :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            have h1 := rt_rat_div_le_div_left (a := q.abs ^ j) (Rat.pow_nonneg Rat.abs_nonneg)
              (rt_natFact_rat_pos j) (Rat.natCast_le_natCast.mpr hfact)
            have h2 := rt_rat_div_le_div_right (c := (natFact j : Rat))
              (rt_rat_pow_le_pow Rat.abs_nonneg hqB j) Rat.natCast_nonneg
            have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 h2) hq2nn
            rwa [Rat.div_def, Rat.div_def, ← Rat.mul_assoc] at hmul
        rw [rt_ratSum_scale] at habs
        have h3 := Rat.mul_le_mul_of_nonneg_left (hsumB m) hq2nn
        rw [Rat.mul_comm _ K] at h3
        exact Rat.le_trans habs h3
    have hb := cr_sub_of_ball hball
    rw [CReal.ofRat_add, CReal.ofRat_one] at hb
    exact ⟨cr_ofRat_neg_le hb.1, hb.2⟩
  have hsq_lip : ∀ (c : Rat), 0 ≤ c → ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(B : Rat)) ≤ a → a ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ b → b ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(c * (2 * (B : Rat)) * δ)) ≤ CReal.ofRat c * (a * a) - CReal.ofRat c * (b * b) ∧
      CReal.ofRat c * (a * a) - CReal.ofRat c * (b * b) ≤
        CReal.ofRat (c * (2 * (B : Rat)) * δ) := by
    intro c hc a b δ _ ha1 ha2 hb1 hb2 hxy
    have hfac : CReal.ofRat c * (a * a) - CReal.ofRat c * (b * b) =
        CReal.ofRat c * ((a + b) * (a - b)) := by
      rw [← CReal.mul_sub]; congr 1
      rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.sub_eq_add_neg,
        show a * a + -(a * b) + (b * a + -(b * b)) =
          a * a + -(b * b) + (-(a * b) + a * b) by ac_rfl,
        CReal.neg_add_cancel, CReal.add_zero]
    rw [hfac]
    have hab : -CReal.ofRat (2 * (B : Rat)) ≤ a + b ∧ a + b ≤ CReal.ofRat (2 * (B : Rat)) := by
      have h2B : CReal.ofRat (2 * (B : Rat)) = CReal.ofRat (B : Rat) + CReal.ofRat (B : Rat) := by
        rw [← CReal.ofRat_add, r_two_mul]
      have hn2B : -CReal.ofRat (2 * (B : Rat)) =
          CReal.ofRat (-(B : Rat)) + CReal.ofRat (-(B : Rat)) := by
        rw [h2B, CReal.neg_add, CReal.ofRat_neg]
      exact ⟨hn2B ▸ cr_add_le ha1 hb1, h2B ▸ cr_add_le ha2 hb2⟩
    have hm1 := rt_creal_mul_abs_bound hab ⟨cr_neg_ofRat_le hxy.1, hxy.2⟩
    have hcnn : (0 : CReal) ≤ CReal.ofRat c := (CReal.ofRat_le_iff 0 c).mpr hc
    have h1 := CReal.mul_le_mul_of_nonneg_left hm1.1 hcnn
    have h2 := CReal.mul_le_mul_of_nonneg_left hm1.2 hcnn
    have hprod : CReal.ofRat c * (CReal.ofRat (2 * (B : Rat)) * CReal.ofRat δ) =
        CReal.ofRat (c * (2 * (B : Rat)) * δ) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; congr 1; ac_rfl
    rw [CReal.mul_neg, hprod, ← CReal.ofRat_neg] at h1
    rw [hprod] at h2
    exact ⟨h1, h2⟩
  have hdiff_lip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(B : Rat)) ≤ a → a ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ b → b ≤ CReal.ofRat (B : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-((M + 1) * δ)) ≤ (cExp a - (1 + a)) - (cExp b - (1 + b)) ∧
      (cExp a - (1 + a)) - (cExp b - (1 + b)) ≤ CReal.ofRat ((M + 1) * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have h := hR.cExp_lip B hB hδ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hxy
    dsimp only at h; rw [← hMdef] at h
    have hlo : CReal.ofRat (-((M + 1) * δ)) = CReal.ofRat (-(M * δ)) + CReal.ofRat (-δ) := by
      rw [← CReal.ofRat_add]; congr 1
      rw [Rat.add_mul, Rat.one_mul, Rat.neg_add]
    have hhi : CReal.ofRat ((M + 1) * δ) = CReal.ofRat (M * δ) + CReal.ofRat δ := by
      rw [← CReal.ofRat_add]; congr 1
      rw [Rat.add_mul, Rat.one_mul]
    have hneg1 : CReal.ofRat (-δ) ≤ -(a - b) := by
      have := CReal.neg_le_neg hxy.2; rwa [← CReal.ofRat_neg] at this
    have hneg2 : -(a - b) ≤ CReal.ofRat δ := by
      have := CReal.neg_le_neg hxy.1; rwa [← CReal.ofRat_neg, Rat.neg_neg] at this
    rw [cr_sub_eq_add_neg_sub, hlo, hhi]
    exact ⟨cr_add_le h.1 hneg1, cr_add_le h.2 hneg2⟩
  constructor
  · exact rt_creal_le_of_rat_le_box (f := fun t => -(CReal.ofRat K * (t * t)))
      (g := fun t => cExp t - (1 + t)) (lo := -(B : Rat)) (hi := (B : Rat))
      (Lf := K * (2 * (B : Rat))) (Lg := M + 1)
      (Rat.mul_nonneg hKnn (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) hM1nn
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hsq_lip K hKnn a b δ hδ ha1 ha2 hb1 hb2 hxy
        have hsp : -(CReal.ofRat K * (a * a)) - -(CReal.ofRat K * (b * b)) =
            -(CReal.ofRat K * (a * a) - CReal.ofRat K * (b * b)) := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add]
        rw [hsp]
        exact ⟨by have := CReal.neg_le_neg h.2; rwa [← CReal.ofRat_neg] at this,
               by have := CReal.neg_le_neg h.1; rwa [← CReal.ofRat_neg, Rat.neg_neg] at this⟩)
      hdiff_lip
      (fun q h1 h2 => by
        have h := (hrat q h1 h2).1
        rw [CReal.ofRat_neg, CReal.ofRat_mul, CReal.ofRat_mul] at h; exact h) hx.1 hx.2
  · exact rt_creal_le_of_rat_le_box (f := fun t => cExp t - (1 + t))
      (g := fun t => CReal.ofRat K * (t * t)) (lo := -(B : Rat)) (hi := (B : Rat))
      (Lf := M + 1) (Lg := K * (2 * (B : Rat)))
      hM1nn (Rat.mul_nonneg hKnn (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
      hdiff_lip
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => hsq_lip K hKnn a b δ hδ ha1 ha2 hb1 hb2 hxy)
      (fun q h1 h2 => by
        have h := (hrat q h1 h2).2
        rw [CReal.ofRat_mul, CReal.ofRat_mul] at h; exact h) hx.1 hx.2

#assert_std3 rt_cExp_zero
#assert_std3 rt_cExp_ofRat_tail
#assert_std3 rt_cExp_one_le_three
#assert_std3 rt_cExp_ofRat_sub_one_le_geom
#assert_std3 rt_one_add_le_cExp_of_nonneg
#assert_std3 rt_cExp_add
#assert_std3 rt_cExp_pos
#assert_std3 rt_cExp_quad_err

end LeanQbe.T.Examples.Flint.Proofs
