/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsPolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# IVT, Bisection-Derivative Uniqueness, Sturm's Theorem, & Root-Merge Math (`QqbarRootsMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) analytic & combinatorial theorems for
`Flint/Src/QqbarRoots.lean`:
1. Real polynomial Lipschitz continuity (`evalZPolyC_real_lipschitz`) and constructive IVT on
   `CReal` and `Rat` (`zPoly_ivt_creal`, `zPoly_ivt_real`) via `creal_cauchy_complete`.
2. Bisection + derivative-nonzero uniqueness (`zPoly_bisect_cert_sound`), handling both IVT
   sign-change brackets and exact midpoint rational roots uniformly.
3. Sturm's theorem (`sturm_var_diff_eq_card_roots`, `sturm_roots_complete`) via finite critical
   point decomposition and local sign-variation invariance.
4. Pigeonhole real+complex root-merge distinctness (`qqbar_roots_merge_cert`), linear-root
   certification (`linear_realRootCert`), and permutation invariance (`complexRootsCert_of_perm`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

public section

/-! ## 1. Polynomial Lipschitz Continuity & Constructive IVT on `CReal` -/

private theorem cReal_mul_pos {x y : CReal} (hx : (0 : CReal) < x) (hy : (0 : CReal) < y) :
    (0 : CReal) < x * y := by
  have h := CReal.mul_lt_mul_of_pos_right hx hy; rwa [CReal.zero_mul] at h

private theorem cRealAbs_le_of_bounds {x B : CReal} (h1 : -B ≤ x) (h2 : x ≤ B) :
    cRealAbs x ≤ B := by
  unfold cRealAbs; split
  · exact h2
  · grind

private noncomputable def cRealMin (a b : CReal) : CReal :=
  haveI := Classical.propDecidable; if a < b then a else b

private noncomputable def cRealMax (a b : CReal) : CReal :=
  haveI := Classical.propDecidable; if a < b then b else a

private theorem cRealMin_spec (a b : CReal) :
    cRealMin a b ≤ a ∧ cRealMin a b ≤ b ∧ (cRealMin a b = a ∨ cRealMin a b = b) := by
  unfold cRealMin; split
  · exact ⟨CReal.le_refl a, by grind, Or.inl rfl⟩
  · exact ⟨by grind, CReal.le_refl b, Or.inr rfl⟩

private theorem cRealMax_spec (a b : CReal) :
    a ≤ cRealMax a b ∧ b ≤ cRealMax a b ∧ (cRealMax a b = a ∨ cRealMax a b = b) := by
  unfold cRealMax; split
  · exact ⟨by grind, CReal.le_refl b, Or.inr rfl⟩
  · exact ⟨CReal.le_refl a, by grind, Or.inl rfl⟩

private theorem cReal_half_between {a b : CReal} (hab : a < b) :
    a < CReal.ofRat (1 / 2) * (a + b) ∧ CReal.ofRat (1 / 2) * (a + b) < b := by
  have h2 : CReal.ofRat (1 / 2) * (2 : CReal) = 1 := by
    rw [show (2 : CReal) = CReal.ofRat 2 from rfl, ← CReal.ofRat_mul]
    exact congrArg CReal.ofRat (by grind)
  have hp : (0 : CReal) < CReal.ofRat (1 / 2) := (CReal.ofRat_lt_iff 0 _).mpr (by grind)
  have h1 := CReal.mul_lt_mul_of_pos_left (show a + a < a + b by grind) hp
  have h3 := CReal.mul_lt_mul_of_pos_left (show a + b < b + b by grind) hp
  have e1 : CReal.ofRat (1 / 2) * (a + a) = a := by
    have : CReal.ofRat (1 / 2) * (a + a) = (CReal.ofRat (1 / 2) * 2) * a := by grind
    rw [this, h2, CReal.one_mul]
  have e2 : CReal.ofRat (1 / 2) * (b + b) = b := by
    have : CReal.ofRat (1 / 2) * (b + b) = (CReal.ofRat (1 / 2) * 2) * b := by grind
    rw [this, h2, CReal.one_mul]
  exact ⟨by rwa [e1] at h1, by rwa [e2] at h3⟩

private theorem rat_pow_add (q : Rat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem twoPowInv_zero_m : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def]; grind

private theorem twoPowInv_pos_m (n : Nat) : (0 : Rat) < twoPowInv n := by
  unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem twoPowInv_succ_m (n : Nat) : twoPowInv (n + 1) = twoPowInv n / 2 := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind

private theorem twoPowInv_anti_m {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have hs := twoPowInv_succ_m k; have hp := twoPowInv_pos_m k; grind

private theorem twoPowInv_add_m (m n : Nat) : twoPowInv (m + n) = twoPowInv m * twoPowInv n := by
  induction n with
  | zero => rw [Nat.add_zero, twoPowInv_zero_m, Rat.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc, twoPowInv_succ_m, twoPowInv_succ_m, ih]; grind

private theorem exists_two_pow_ge_rat (q : Rat) : ∃ k : Nat, q ≤ ((2 ^ k : Nat) : Rat) := by
  let n : Nat := q.num.natAbs + 1
  refine ⟨n, ?_⟩
  have h1 : q ≤ (q.num.natAbs : Rat) := by
    have hden : (1 : Rat) ≤ (q.den : Rat) := Rat.natCast_le_natCast.mpr q.den_pos
    have hself : (q.num : Rat) / (q.den : Rat) = q := by
      rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hposD : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
    have hnum : (q.num : Rat) ≤ (q.num.natAbs : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega)
    have hmul : q * (q.den : Rat) = (q.num : Rat) := by
      have hdn : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero (by have := q.den_pos; omega)
      conv => lhs; arg 1; rw [← hself]
      exact Rat.div_mul_cancel hdn
    by_cases hq0 : 0 ≤ q
    · have hle := Rat.mul_le_mul_of_nonneg_left hden hq0
      rw [Rat.mul_one, hmul] at hle; exact Rat.le_trans hle hnum
    · have : (0 : Rat) ≤ (q.num.natAbs : Rat) := Rat.natCast_nonneg
      grind
  have h2 : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
    induction t with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
  have h3 : (q.num.natAbs : Rat) ≤ ((2 ^ n : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (by dsimp [n]; omega) (h2 n))
  exact Rat.le_trans h1 h3

private theorem cReal_exists_rat_between {a b : CReal} (h : a < b) :
    ∃ q : Rat, a < CReal.ofRat q ∧ CReal.ofRat q < b := by
  have hne : b - a ≠ 0 := fun h0 => by grind
  obtain ⟨u, hu⟩ := Quotient.exists_rep (b - a)
  have hex : ∃ n : Nat, twoPowInv n + twoPowInv n < (u.approx n).abs := by
    apply Classical.byContradiction; intro hall; apply hne; rw [← hu]
    apply Quotient.sound; intro n
    change (u.approx n - 0).abs ≤ _
    rw [show u.approx n - 0 = u.approx n by grind]
    exact Rat.not_lt.mp fun hlt => hall ⟨n, hlt⟩
  obtain ⟨n, hn⟩ := hex
  have hb : CReal.inBall (b - a) ⟨u.approx n, twoPowInv n, Rat.le_of_lt (twoPowInv_pos_m n)⟩ := by
    rw [← hu]; exact CReal.inBall_of_approx u _ fun k => by rw [Rat.add_comm]; exact u.regular k n
  have hpos_ba : (0 : CReal) < b - a := by grind
  have hge0 : 0 ≤ u.approx n := by
    by_cases h0 : 0 ≤ u.approx n
    · exact h0
    · have habs : (u.approx n).abs = -u.approx n := by unfold Rat.abs; grind
      rw [habs] at hn
      have hneg : u.approx n + twoPowInv n < 0 := by
        have := twoPowInv_pos_m n; grind
      have hlt0 : b - a < 0 := by
        have h1 := hb.2
        have h2 : CReal.ofRat (u.approx n + twoPowInv n) < 0 := (CReal.ofRat_lt_iff _ 0).mpr hneg
        grind
      grind
  have habs : (u.approx n).abs = u.approx n := Rat.abs_of_nonneg hge0
  rw [habs] at hn
  have hba_gt : CReal.ofRat (twoPowInv n) < b - a := by
    have h1 := hb.1
    have h2 : twoPowInv n < u.approx n - twoPowInv n := by grind
    have h3 : CReal.ofRat (twoPowInv n) < CReal.ofRat (u.approx n - twoPowInv n) :=
      (CReal.ofRat_lt_iff _ _).mpr h2
    grind
  obtain ⟨qa, hqa1, hqa2⟩ := creal_approx_rat a (n + 2)
  let q : Rat := qa + twoPowInv (n + 1)
  have h1 : twoPowInv (n + 2) < twoPowInv (n + 1) := by
    rw [twoPowInv_succ_m (n + 1)]; have := twoPowInv_pos_m (n + 1); grind
  have h2 : twoPowInv (n + 2) + twoPowInv (n + 1) < twoPowInv n := by
    rw [twoPowInv_succ_m (n + 1), twoPowInv_succ_m n]; have := twoPowInv_pos_m n; grind
  have h1C : CReal.ofRat (twoPowInv (n + 2)) < CReal.ofRat (twoPowInv (n + 1)) :=
    (CReal.ofRat_lt_iff _ _).mpr h1
  have h2C : CReal.ofRat (twoPowInv (n + 2)) + CReal.ofRat (twoPowInv (n + 1)) <
      CReal.ofRat (twoPowInv n) := by
    rw [← CReal.ofRat_add]; exact (CReal.ofRat_lt_iff _ _).mpr h2
  refine ⟨q, ?_, ?_⟩
  · dsimp [q]; rw [CReal.ofRat_add]; grind
  · dsimp [q]; rw [CReal.ofRat_add]; rw [CReal.ofRat_neg] at hqa1; grind

private theorem evalZPolyC_real_bound_box (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ r : CReal,
      CReal.ofRat (-B) ≤ r → r ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (evalZPolyC P (r, 0)).1 ∧ (evalZPolyC P (r, 0)).1 ≤ CReal.ofRat M := by
  induction P with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ _ _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0; exact ⟨by grind, by grind⟩
  | cons c cs ih =>
    obtain ⟨Ms, hMs, hs⟩ := ih
    let M : Rat := (c.natAbs : Rat) + B * Ms
    have hM0 : 0 ≤ M := Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg hB hMs)
    refine ⟨M, hM0, fun r hlo hhi => ?_⟩
    obtain ⟨hsl, hsu⟩ := hs r hlo hhi
    have hmul : CReal.ofRat (-(B * Ms)) ≤ r * (evalZPolyC cs (r, 0)).1 ∧
        r * (evalZPolyC cs (r, 0)).1 ≤ CReal.ofRat (B * Ms) := by
      have p1 := CReal.mul_nonneg (show 0 ≤ r + CReal.ofRat B by rw [CReal.ofRat_neg] at hlo; grind)
        (show 0 ≤ (evalZPolyC cs (r, 0)).1 + CReal.ofRat Ms by rw [CReal.ofRat_neg] at hsl; grind)
      have p2 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat B - r by grind)
        (show 0 ≤ CReal.ofRat Ms - (evalZPolyC cs (r, 0)).1 by grind)
      have p3 := CReal.mul_nonneg (show 0 ≤ r + CReal.ofRat B by rw [CReal.ofRat_neg] at hlo; grind)
        (show 0 ≤ CReal.ofRat Ms - (evalZPolyC cs (r, 0)).1 by grind)
      have p4 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat B - r by grind)
        (show 0 ≤ (evalZPolyC cs (r, 0)).1 + CReal.ofRat Ms by rw [CReal.ofRat_neg] at hsl; grind)
      rw [CReal.ofRat_neg, CReal.ofRat_mul]; exact ⟨by grind, by grind⟩
    have hc1 : CReal.ofRat (-(c.natAbs : Rat)) ≤ CReal.ofRat (c : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr (by
        rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr (by omega))
    have hc2 : CReal.ofRat (c : Rat) ≤ CReal.ofRat (c.natAbs : Rat) :=
      (CReal.ofRat_le_iff _ _).mpr (by
        rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega))
    unfold evalZPolyC
    change CReal.ofRat (-M) ≤ CReal.ofRat (c : Rat) +
        (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) ∧
      CReal.ofRat (c : Rat) +
        (r * (evalZPolyC cs (r, 0)).1 - 0 * (evalZPolyC cs (r, 0)).2) ≤ CReal.ofRat M
    dsimp only [M]; rw [CReal.ofRat_neg, CReal.ofRat_add]
    rw [CReal.ofRat_neg] at hc1 hmul; exact ⟨by grind, by grind⟩

private theorem evalZPolyC_real_divDiff_bound (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (polyDivDiff P (x, 0) (y, 0)).1 ∧
      (polyDivDiff P (x, 0) (y, 0)).1 ≤ CReal.ofRat M := by
  have hpow : ∀ (r : CReal) (n : Nat),
      CReal.ofRat (-B) ≤ r → r ≤ CReal.ofRat B →
      CReal.ofRat (-(B ^ n)) ≤ ((r, (0 : CReal)) ^ n).1 ∧
      ((r, (0 : CReal)) ^ n).1 ≤ CReal.ofRat (B ^ n) ∧
      ((r, (0 : CReal)) ^ n).2 = 0 := by
    intro r n hlo hhi; induction n with
    | zero =>
      rw [Rat.pow_zero]; change CReal.ofRat (-1) ≤ (1 : CReal) ∧ (1 : CReal) ≤ CReal.ofRat 1 ∧
        (0 : CReal) = 0
      exact ⟨by rw [CReal.ofRat_neg]; have := CReal.zero_lt_one; grind, CReal.le_refl _, rfl⟩
    | succ k ih =>
      obtain ⟨hl, hu, him⟩ := ih
      have hmul : CReal.ofRat (-(B * B ^ k)) ≤ r * ((r, (0 : CReal)) ^ k).1 ∧
          r * ((r, (0 : CReal)) ^ k).1 ≤ CReal.ofRat (B * B ^ k) := by
        have p1 :=
          CReal.mul_nonneg (show 0 ≤ r + CReal.ofRat B by rw [CReal.ofRat_neg] at hlo; grind)
          (show 0 ≤ ((r,
            (0 : CReal)) ^ k).1 + CReal.ofRat (B ^ k) by rw [CReal.ofRat_neg] at hl; grind)
        have p2 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat B - r by grind)
          (show 0 ≤ CReal.ofRat (B ^ k) - ((r, (0 : CReal)) ^ k).1 by grind)
        have p3 :=
          CReal.mul_nonneg (show 0 ≤ r + CReal.ofRat B by rw [CReal.ofRat_neg] at hlo; grind)
          (show 0 ≤ CReal.ofRat (B ^ k) - ((r, (0 : CReal)) ^ k).1 by grind)
        have p4 := CReal.mul_nonneg (show 0 ≤ CReal.ofRat B - r by grind)
          (show 0 ≤ ((r,
            (0 : CReal)) ^ k).1 + CReal.ofRat (B ^ k) by rw [CReal.ofRat_neg] at hl; grind)
        rw [CReal.ofRat_neg, CReal.ofRat_mul]; exact ⟨by grind, by grind⟩
      change CReal.ofRat (-(B ^ (k + 1))) ≤ r * ((r, (0 : CReal)) ^ k).1 - 0 * ((r,
        (0 : CReal)) ^ k).2 ∧
        r * ((r, (0 : CReal)) ^ k).1 - 0 * ((r, (0 : CReal)) ^ k).2 ≤ CReal.ofRat (B ^ (k + 1)) ∧
        r * ((r, (0 : CReal)) ^ k).2 + 0 * ((r, (0 : CReal)) ^ k).1 = 0
      rw [Rat.pow_succ, Rat.mul_comm (B ^ k) B, him]; exact ⟨by grind, by grind, by grind⟩
  have hmono : ∀ (k : Nat) (x y : CReal),
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-((k : Rat) * B ^ (k - 1))) ≤ (monoDivDiff k (x, 0) (y, 0)).1 ∧
      (monoDivDiff k (x, 0) (y, 0)).1 ≤ CReal.ofRat ((k : Rat) * B ^ (k - 1)) := by
    intro k x y hx1 hx2 hy1 hy2
    unfold monoDivDiff
    have hsum : ∀ n : Nat, n ≤ k →
        CReal.ofRat (-((n : Rat) * B ^ (k - 1))) ≤
          (cSum (fun j => (x, (0 : CReal)) ^ j * (y, (0 : CReal)) ^ (k - 1 - j)) n).1 ∧
        (cSum (fun j => (x, (0 : CReal)) ^ j * (y, (0 : CReal)) ^ (k - 1 - j)) n).1 ≤
          CReal.ofRat ((n : Rat) * B ^ (k - 1)) := by
      intro n; induction n with
      | zero =>
        intro _; simp [cSum]; change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0
        exact ⟨by grind, by grind⟩
      | succ m ihm =>
        intro hm
        obtain ⟨hl, hu⟩ := ihm (by omega)
        obtain ⟨px1, px2, pxI⟩ := hpow x m hx1 hx2
        obtain ⟨py1, py2, pyI⟩ := hpow y (k - 1 - m) hy1 hy2
        have hBm : B ^ m * B ^ (k - 1 - m) = B ^ (k - 1) := by
          rw [← rat_pow_add]; congr 1; omega
        have hterm : CReal.ofRat (-(B ^ (k - 1))) ≤
            ((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 ∧
            ((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 ≤
            CReal.ofRat (B ^ (k - 1)) := by
          have p1 := CReal.mul_nonneg
            (show 0 ≤ ((x,
              (0 : CReal)) ^ m).1 + CReal.ofRat (B ^ m) by rw [CReal.ofRat_neg] at px1; grind)
            (show 0 ≤ ((y, (0 : CReal)) ^ (k - 1 - m)).1 + CReal.ofRat (B ^ (k - 1 - m)) by
              rw [CReal.ofRat_neg] at py1; grind)
          have p2 :=
            CReal.mul_nonneg (show 0 ≤ CReal.ofRat (B ^ m) - ((x, (0 : CReal)) ^ m).1 by grind)
            (show 0 ≤ CReal.ofRat (B ^ (k - 1 - m)) - ((y, (0 : CReal)) ^ (k - 1 - m)).1 by grind)
          have p3 := CReal.mul_nonneg
            (show 0 ≤ ((x,
              (0 : CReal)) ^ m).1 + CReal.ofRat (B ^ m) by rw [CReal.ofRat_neg] at px1; grind)
            (show 0 ≤ CReal.ofRat (B ^ (k - 1 - m)) - ((y, (0 : CReal)) ^ (k - 1 - m)).1 by grind)
          have p4 :=
            CReal.mul_nonneg (show 0 ≤ CReal.ofRat (B ^ m) - ((x, (0 : CReal)) ^ m).1 by grind)
            (show 0 ≤ ((y, (0 : CReal)) ^ (k - 1 - m)).1 + CReal.ofRat (B ^ (k - 1 - m)) by
              rw [CReal.ofRat_neg] at py1; grind)
          rw [← hBm, CReal.ofRat_neg, CReal.ofRat_mul]; exact ⟨by grind, by grind⟩
        change CReal.ofRat (-(((m + 1 : Nat) : Rat) * B ^ (k - 1))) ≤
            (cSum _ m).1 + (((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 -
              ((x, (0 : CReal)) ^ m).2 * ((y, (0 : CReal)) ^ (k - 1 - m)).2) ∧
          (cSum _ m).1 + (((x, (0 : CReal)) ^ m).1 * ((y, (0 : CReal)) ^ (k - 1 - m)).1 -
              ((x, (0 : CReal)) ^ m).2 * ((y, (0 : CReal)) ^ (k - 1 - m)).2) ≤
            CReal.ofRat (((m + 1 : Nat) : Rat) * B ^ (k - 1))
        rw [pxI, pyI, Rat.natCast_add, Rat.add_mul,
          show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, CReal.ofRat_neg, CReal.ofRat_add]
        rw [CReal.ofRat_neg] at hl hterm; exact ⟨by grind, by grind⟩
    exact hsum k (Nat.le_refl k)
  have haux : ∀ (Q : FmpzPoly) (k : Nat), ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      CReal.ofRat (-M) ≤ (polyDivDiffAux k Q (x, 0) (y, 0)).1 ∧
      (polyDivDiffAux k Q (x, 0) (y, 0)).1 ≤ CReal.ofRat M := by
    intro Q; induction Q with
    | nil =>
      intro _; refine ⟨0, Rat.le_refl, fun _ _ _ _ _ _ => ?_⟩
      change CReal.ofRat (-0) ≤ (0 : CReal) ∧
        (0 : CReal) ≤ CReal.ofRat 0; exact ⟨by grind, by grind⟩
    | cons c cs ih =>
      intro k
      obtain ⟨M2, hM2, h2⟩ := ih (k + 1)
      let M1 : Rat := (c.natAbs : Rat) * ((k : Rat) * B ^ (k - 1))
      have hM1 : 0 ≤ M1 := Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.mul_nonneg Rat.natCast_nonneg (@Rat.pow_nonneg B (k - 1) hB))
      refine ⟨M1 + M2, Rat.add_nonneg hM1 hM2, fun x y hx1 hx2 hy1 hy2 => ?_⟩
      obtain ⟨ml, mu⟩ := hmono k x y hx1 hx2 hy1 hy2
      obtain ⟨r2l, r2u⟩ := h2 x y hx1 hx2 hy1 hy2
      have hcm : CReal.ofRat (-M1) ≤ CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 ∧
          CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 ≤ CReal.ofRat M1 := by
        have hc1 : CReal.ofRat (-(c.natAbs : Rat)) ≤ CReal.ofRat (c : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (by
            rw [← Rat.intCast_natCast,
              ← Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr (by omega))
        have hc2 : CReal.ofRat (c : Rat) ≤ CReal.ofRat (c.natAbs : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (by
            rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (by omega))
        have p1 :=
          CReal.mul_nonneg (show 0 ≤ CReal.ofRat (c : Rat) + CReal.ofRat (c.natAbs : Rat) by
            rw [CReal.ofRat_neg] at hc1; grind)
          (show 0 ≤ (monoDivDiff k (x, 0) (y, 0)).1 + CReal.ofRat ((k : Rat) * B ^ (k - 1)) by
            rw [CReal.ofRat_neg] at ml; grind)
        have p2 :=
          CReal.mul_nonneg (show 0 ≤ CReal.ofRat (c.natAbs : Rat) - CReal.ofRat (c : Rat) by grind)
          (show 0 ≤ CReal.ofRat ((k : Rat) * B ^ (k - 1)) - (monoDivDiff k (x, 0) (y,
            0)).1 by grind)
        have p3 :=
          CReal.mul_nonneg (show 0 ≤ CReal.ofRat (c : Rat) + CReal.ofRat (c.natAbs : Rat) by
            rw [CReal.ofRat_neg] at hc1; grind)
          (show 0 ≤ CReal.ofRat ((k : Rat) * B ^ (k - 1)) - (monoDivDiff k (x, 0) (y,
            0)).1 by grind)
        have p4 :=
          CReal.mul_nonneg (show 0 ≤ CReal.ofRat (c.natAbs : Rat) - CReal.ofRat (c : Rat) by grind)
          (show 0 ≤ (monoDivDiff k (x, 0) (y, 0)).1 + CReal.ofRat ((k : Rat) * B ^ (k - 1)) by
            rw [CReal.ofRat_neg] at ml; grind)
        dsimp [M1]; rw [CReal.ofRat_neg, CReal.ofRat_mul]; exact ⟨by grind, by grind⟩
      simp only [polyDivDiffAux]
      change CReal.ofRat (-(M1 + M2)) ≤
          (CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 - 0 * (monoDivDiff k (x, 0) (y,
            0)).2) +
            (polyDivDiffAux (k + 1) cs (x, 0) (y, 0)).1 ∧
        (CReal.ofRat (c : Rat) * (monoDivDiff k (x, 0) (y, 0)).1 - 0 * (monoDivDiff k (x, 0) (y,
          0)).2) +
            (polyDivDiffAux (k + 1) cs (x, 0) (y, 0)).1 ≤ CReal.ofRat (M1 + M2)
      rw [CReal.ofRat_neg, CReal.ofRat_add]
      rw [CReal.ofRat_neg] at hcm r2l; exact ⟨by grind, by grind⟩
  cases P with
  | nil =>
    refine ⟨0, Rat.le_refl, fun _ _ _ _ _ _ => ?_⟩
    change CReal.ofRat (-0) ≤ (0 : CReal) ∧ (0 : CReal) ≤ CReal.ofRat 0; exact ⟨by grind, by grind⟩
  | cons _ cs => exact haux cs 1

/-- **Real Polynomial Lipschitz Continuity:** on any bounded interval `[-B, B]`, `P(x)` is
Lipschitz with an explicit rational constant `M ≥ 0`. -/
theorem evalZPolyC_real_lipschitz (P : FmpzPoly) (B : Rat) (hB : 0 ≤ B) :
    ∃ M : Rat, 0 ≤ M ∧ ∀ x y : CReal,
      CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
      cRealAbs ((evalZPolyC P (x, 0)).1 - (evalZPolyC P (y, 0)).1) ≤
        CReal.ofRat M * cRealAbs (x - y) := by
  obtain ⟨M, hM, hbd⟩ := evalZPolyC_real_divDiff_bound P B hB
  refine ⟨M, hM, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P (x, 0) (y, 0)
  have hfst := congrArg Prod.fst hdiff
  rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex] at hfst
  change (evalZPolyC P (x, 0)).1 - (evalZPolyC P (y, 0)).1 =
    (x - y) * (polyDivDiff P (x, 0) (y, 0)).1 - (0 - 0) * (polyDivDiff P (x, 0) (y, 0)).2 at hfst
  have heq : (evalZPolyC P (x, 0)).1 - (evalZPolyC P (y, 0)).1 =
      (x - y) * (polyDivDiff P (x, 0) (y, 0)).1 := by grind
  rw [heq]
  obtain ⟨hl, hu⟩ := hbd x y hx1 hx2 hy1 hy2
  rw [CReal.ofRat_neg] at hl
  have h1 : -(CReal.ofRat M * cRealAbs (x - y)) ≤ (x - y) * (polyDivDiff P (x, 0) (y, 0)).1 ∧
      (x - y) * (polyDivDiff P (x, 0) (y, 0)).1 ≤ CReal.ofRat M * cRealAbs (x - y) := by
    rcases CReal.le_total 0 (x - y) with hxy | hxy
    · rw [cRealAbs_eq_of_nonneg hxy]
      have a := CReal.mul_le_mul_of_nonneg_left hl hxy
      have b := CReal.mul_le_mul_of_nonneg_left hu hxy
      exact ⟨by grind, by grind⟩
    · rw [cRealAbs_eq_of_nonpos hxy]
      have hny : 0 ≤ -(x - y) := by grind
      have a := CReal.mul_le_mul_of_nonneg_left hl hny
      have b := CReal.mul_le_mul_of_nonneg_left hu hny
      exact ⟨by grind, by grind⟩
  exact cRealAbs_le_of_bounds h1.1 h1.2

private def bisectRatStep (P : FmpzPoly) (ab : Rat × Rat) : Rat × Rat :=
  let m := (ab.1 + ab.2) / 2
  if evalZPoly P m ≤ 0 then (m, ab.2) else (ab.1, m)

private def bisectRatSeq (P : FmpzPoly) (lo hi : Rat) : Nat → Rat × Rat
  | 0 => (lo, hi)
  | n + 1 => bisectRatStep P (bisectRatSeq P lo hi n)

private theorem zPoly_ivt_rat_pos {P : FmpzPoly} {lo hi : Rat}
    (hlt : lo < hi) (hlo : evalZPoly P lo ≤ 0) (hhi : 0 ≤ evalZPoly P hi) :
    ∃ r : CReal, CReal.ofRat lo ≤ r ∧ r ≤ CReal.ofRat hi ∧ evalZPolyC P (r, 0) = (0, 0) := by
  let s := bisectRatSeq P lo hi
  have hinv : ∀ n : Nat,
      lo ≤ (s n).1 ∧ (s n).1 ≤ (s n).2 ∧ (s n).2 ≤ hi ∧
      (s n).2 - (s n).1 = (hi - lo) * twoPowInv n ∧
      evalZPoly P (s n).1 ≤ 0 ∧ 0 ≤ evalZPoly P (s n).2 := by
    intro n; induction n with
    | zero =>
      dsimp [s, bisectRatSeq]; rw [twoPowInv_zero_m, Rat.mul_one]
      exact ⟨Rat.le_refl, Rat.le_of_lt hlt, Rat.le_refl, rfl, hlo, hhi⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      change lo ≤ (bisectRatStep P (s k)).1 ∧
        (bisectRatStep P (s k)).1 ≤ (bisectRatStep P (s k)).2 ∧
        (bisectRatStep P (s k)).2 ≤ hi ∧
        (bisectRatStep P (s k)).2 - (bisectRatStep P (s k)).1 = (hi - lo) * twoPowInv (k + 1) ∧
        evalZPoly P (bisectRatStep P (s k)).1 ≤ 0 ∧ 0 ≤ evalZPoly P (bisectRatStep P (s k)).2
      unfold bisectRatStep; dsimp only; split
      · rename_i hm
        refine ⟨by grind, by grind, h3, ?_, hm, h6⟩
        rw [twoPowInv_succ_m]; grind
      · rename_i hm
        refine ⟨h1, by grind, by grind, ?_, h5, by grind⟩
        rw [twoPowInv_succ_m]; grind
  have hmono : ∀ m n : Nat, m ≤ n → (s m).1 ≤ (s n).1 ∧ (s n).2 ≤ (s m).2 := by
    intro m n hle; induction hle with
    | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
    | @step k _ ih =>
      obtain ⟨_, h12, _, _, _, _⟩ := hinv k
      change _ ≤ (bisectRatStep P (s k)).1 ∧ (bisectRatStep P (s k)).2 ≤ _
      unfold bisectRatStep; dsimp only; split <;> exact ⟨by grind, by grind⟩
  obtain ⟨K, hK⟩ := exists_two_pow_ge_rat (hi - lo)
  have hlenK : ∀ n : Nat, (s (n + K)).2 - (s (n + K)).1 ≤ twoPowInv n := by
    intro n
    have h4 := (hinv (n + K)).2.2.2.1
    rw [h4, twoPowInv_add_m]
    have h2K : ((2 ^ K : Nat) : Rat) * twoPowInv K = 1 := by
      unfold twoPowInv; rw [Rat.natCast_pow, Rat.div_def, Rat.one_mul]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
    have h1 := Rat.mul_le_mul_of_nonneg_right hK (Rat.le_of_lt (twoPowInv_pos_m K))
    rw [h2K] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (twoPowInv_pos_m n))
    rw [Rat.mul_one] at h2; grind
  have hcauchy : ∀ m n : Nat,
      CReal.ofRat (-(twoPowInv m + twoPowInv n)) ≤
        CReal.ofRat (s (m + K)).1 - CReal.ofRat (s (n + K)).1 ∧
      CReal.ofRat (s (m + K)).1 - CReal.ofRat (s (n + K)).1 ≤
        CReal.ofRat (twoPowInv m + twoPowInv n) := by
    intro m n
    rw [← CReal.ofRat_sub, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
    have hpM := twoPowInv_pos_m m; have hpN := twoPowInv_pos_m n
    rcases Nat.le_total m n with hmn | hnm
    · have hm := hmono (m + K) (n + K) (by omega)
      have hn := (hinv (n + K)).2.1
      have hlen := hlenK m; grind
    · have hm := hmono (n + K) (m + K) (by omega)
      have hn := (hinv (m + K)).2.1
      have hlen := hlenK n; grind
  obtain ⟨L, hL⟩ := creal_cauchy_complete (fun n => CReal.ofRat (s (n + K)).1) hcauchy
  have hL_in : CReal.ofRat lo ≤ L ∧ L ≤ CReal.ofRat hi := by
    constructor
    · apply CReal.le_of_forall_add_twoPowInv (C := 4) (by decide); intro n
      have h1 := (CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).1
      have h2 := (hL n).2; grind
    · apply CReal.le_of_forall_add_twoPowInv (C := 4) (by decide); intro n
      have h1 := (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).2.1 (hinv (n + K)).2.2.1)
      have h2 := (hL n).1; rw [CReal.ofRat_neg] at h2; grind
  let B : Rat := max lo.abs hi.abs + 1
  have hB0 : 0 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hBin : ∀ r : CReal, CReal.ofRat lo ≤ r → r ≤ CReal.ofRat hi →
      CReal.ofRat (-B) ≤ r ∧ r ≤ CReal.ofRat B := fun r h1 h2 => by
    have hloB : -B ≤ lo := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    have hhiB : hi ≤ B := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    exact ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr hloB) h1,
      CReal.le_trans h2 ((CReal.ofRat_le_iff _ _).mpr hhiB)⟩
  have hPL0 : (evalZPolyC P (L, 0)).1 = 0 := by
    apply CReal.le_antisymm
    · apply CReal.le_of_forall_add_twoPowInv (C := M * 4) (Rat.mul_nonneg hM0 (by decide)); intro n
      have haIn : CReal.ofRat lo ≤ CReal.ofRat (s (n + K)).1 ∧
          CReal.ofRat (s (n + K)).1 ≤ CReal.ofRat hi :=
        ⟨(CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).1,
         (CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).2.1 (hinv (n + K)).2.2.1)⟩
      have hlp := hLip L (CReal.ofRat (s (n + K)).1)
        (hBin L hL_in.1 hL_in.2).1 (hBin L hL_in.1 hL_in.2).2
        (hBin _ haIn.1 haIn.2).1 (hBin _ haIn.1 haIn.2).2
      have hdist : cRealAbs (L - CReal.ofRat (s (n + K)).1) ≤ CReal.ofRat (4 * twoPowInv n) := by
        apply cRealAbs_le_of_bounds
        · have := (hL n).2; grind
        · have := (hL n).1; rw [CReal.ofRat_neg] at this; grind
      have hPa : (evalZPolyC P (CReal.ofRat (s (n + K)).1, 0)).1 ≤ 0 := by
        rw [evalZPolyC_ofRat]; exact (CReal.ofRat_le_iff _ 0).mpr (hinv (n + K)).2.2.2.2.1
      have hle1 : (evalZPolyC P (L, 0)).1 - (evalZPolyC P (CReal.ofRat (s (n + K)).1, 0)).1 ≤
          cRealAbs ((evalZPolyC P (L, 0)).1 - (evalZPolyC P (CReal.ofRat (s (n + K)).1, 0)).1) := by
        unfold cRealAbs; split
        · exact CReal.le_refl _
        · have := CReal.le_total 0 ((evalZPolyC P (L, 0)).1 -
            (evalZPolyC P (CReal.ofRat (s (n + K)).1, 0)).1); grind
      have hle2 := CReal.mul_le_mul_of_nonneg_left hdist ((CReal.ofRat_le_iff 0 _).mpr hM0)
      have hmulEq : CReal.ofRat M * CReal.ofRat (4 * twoPowInv n) =
          CReal.ofRat (M * 4 * twoPowInv n) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [hmulEq] at hle2; grind
    · apply CReal.le_of_forall_add_twoPowInv (C := M * 5) (Rat.mul_nonneg hM0 (by decide)); intro n
      have hbIn : CReal.ofRat lo ≤ CReal.ofRat (s (n + K)).2 ∧
          CReal.ofRat (s (n + K)).2 ≤ CReal.ofRat hi :=
        ⟨(CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (hinv (n + K)).1 (hinv (n + K)).2.1),
         (CReal.ofRat_le_iff _ _).mpr (hinv (n + K)).2.2.1⟩
      have hlp := hLip (CReal.ofRat (s (n + K)).2) L
        (hBin _ hbIn.1 hbIn.2).1 (hBin _ hbIn.1 hbIn.2).2
        (hBin L hL_in.1 hL_in.2).1 (hBin L hL_in.1 hL_in.2).2
      have hdist : cRealAbs (CReal.ofRat (s (n + K)).2 - L) ≤ CReal.ofRat (5 * twoPowInv n) := by
        have hba : (0 : CReal) ≤ CReal.ofRat (s (n + K)).2 - CReal.ofRat (s (n + K)).1 ∧
            CReal.ofRat (s (n + K)).2 - CReal.ofRat (s (n + K)).1 ≤ CReal.ofRat (twoPowInv n) := by
          rw [← CReal.ofRat_sub, ← CReal.ofRat_zero, CReal.ofRat_le_iff, CReal.ofRat_le_iff]
          exact ⟨by have := (hinv (n + K)).2.1; grind, hlenK n⟩
        have h4 := hL n
        have h5 : CReal.ofRat (5 * twoPowInv n) =
            CReal.ofRat (4 * twoPowInv n) + CReal.ofRat (twoPowInv n) := by
          rw [← CReal.ofRat_add]; congr 1; grind
        rw [CReal.ofRat_neg] at h4
        apply cRealAbs_le_of_bounds
        · rw [h5]; grind
        · rw [h5]; grind
      have hPb : (0 : CReal) ≤ (evalZPolyC P (CReal.ofRat (s (n + K)).2, 0)).1 := by
        rw [evalZPolyC_ofRat]; exact (CReal.ofRat_le_iff 0 _).mpr (hinv (n + K)).2.2.2.2.2
      have hle1 : (evalZPolyC P (CReal.ofRat (s (n + K)).2, 0)).1 - (evalZPolyC P (L, 0)).1 ≤
          cRealAbs ((evalZPolyC P (CReal.ofRat (s (n + K)).2, 0)).1 - (evalZPolyC P (L, 0)).1) := by
        unfold cRealAbs; split
        · exact CReal.le_refl _
        · have := CReal.le_total 0 ((evalZPolyC P (CReal.ofRat (s (n + K)).2, 0)).1 -
            (evalZPolyC P (L, 0)).1); grind
      have hle2 := CReal.mul_le_mul_of_nonneg_left hdist ((CReal.ofRat_le_iff 0 _).mpr hM0)
      have hmulEq : CReal.ofRat M * CReal.ofRat (5 * twoPowInv n) =
          CReal.ofRat (M * 5 * twoPowInv n) := by
        rw [← CReal.ofRat_mul]; congr 1; grind
      rw [hmulEq] at hle2; grind
  exact ⟨L, hL_in.1, hL_in.2, Prod.ext hPL0 (evalZPolyC_real_im_zero P L)⟩

/-- **Constructive Intermediate Value Theorem on `Rat` endpoints:**
if `lo < hi` and `P(lo) * P(hi) < 0`, then `∃ r ∈ (lo, hi)` with `evalZPolyC P (r, 0) = (0, 0)`. -/
theorem zPoly_ivt_real {P : FmpzPoly} {lo hi : Rat}
    (hlt : lo < hi) (hopp : evalZPoly P lo * evalZPoly P hi < 0) :
    ∃ r : CReal, CReal.ofRat lo < r ∧ r < CReal.ofRat hi ∧ evalZPolyC P (r, 0) = (0, 0) := by
  have hneLo : evalZPoly P lo ≠ 0 := fun h0 => by rw [h0, Rat.zero_mul] at hopp; grind
  have hneHi : evalZPoly P hi ≠ 0 := fun h0 => by rw [h0, Rat.mul_zero] at hopp; grind
  have hex : ∃ r : CReal, CReal.ofRat lo ≤ r ∧ r ≤ CReal.ofRat hi ∧
      evalZPolyC P (r, 0) = (0, 0) := by
    by_cases hneg : evalZPoly P lo ≤ 0
    · have hpos : 0 ≤ evalZPoly P hi := by
        apply Classical.byContradiction; intro hnot
        have a : 0 < -evalZPoly P lo := by grind
        have b : 0 < -evalZPoly P hi := by grind
        have := Rat.mul_pos a b; grind
      exact zPoly_ivt_rat_pos hlt hneg hpos
    · have hposLo : 0 < evalZPoly P lo := by grind
      have hnegHi : evalZPoly P hi < 0 := by
        apply Classical.byContradiction; intro hnot
        have := Rat.mul_pos hposLo (show 0 < evalZPoly P hi by grind); grind
      have hnegEval : ∀ x : Rat, evalZPoly (zPolyNeg P) x = -evalZPoly P x := fun x => by
        have h1 : evalZPolyC (zPolyNeg P) (CReal.ofRat x, 0) =
            -(evalZPolyC P (CReal.ofRat x, 0)) := by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_neg]
        rw [evalZPolyC_ofRat, evalZPolyC_ofRat] at h1
        have h2 := congrArg Prod.fst h1
        change CReal.ofRat (evalZPoly (zPolyNeg P) x) = -CReal.ofRat (evalZPoly P x) at h2
        rw [← CReal.ofRat_neg] at h2; exact CReal.ofRat_inj.mp h2
      obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_rat_pos (P := zPolyNeg P) hlt
        (by rw [hnegEval]; grind) (by rw [hnegEval]; grind)
      refine ⟨r, hr1, hr2, ?_⟩
      rw [evalZPolyC_eq_evalZPolyComplex] at hroot ⊢
      rw [evalZPolyComplex_neg] at hroot
      have h1 : -(evalZPolyComplex P (r, 0)).1 = 0 := congrArg Prod.fst hroot
      have h2 : -(evalZPolyComplex P (r, 0)).2 = 0 := congrArg Prod.snd hroot
      exact Prod.ext (by grind) (by grind)
  obtain ⟨r, hr1, hr2, hroot⟩ := hex
  have hne1 : r ≠ CReal.ofRat lo := fun heq => by
    subst heq; rw [evalZPolyC_ofRat] at hroot
    exact hneLo (CReal.ofRat_inj.mp (congrArg Prod.fst hroot))
  have hne2 : r ≠ CReal.ofRat hi := fun heq => by
    subst heq; rw [evalZPolyC_ofRat] at hroot
    exact hneHi (CReal.ofRat_inj.mp (congrArg Prod.fst hroot))
  exact ⟨r, by grind, by grind, hroot⟩

/-- **Constructive Intermediate Value Theorem on `CReal` endpoints:**
if `a < b` and `P(a)` and `P(b)` have opposite nonzero signs, then `∃ r ∈ (a, b)` with `P(r) = 0`.
-/
theorem zPoly_ivt_creal {P : FmpzPoly} {a b : CReal} (hlt : a < b)
    (hopp : (evalZPolyC P (a, 0)).1 * (evalZPolyC P (b, 0)).1 < 0) :
    ∃ r : CReal, a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0) := by
  obtain ⟨qa0, ha0⟩ := creal_approx_rat a 0
  obtain ⟨qb0, hb0⟩ := creal_approx_rat b 0
  let B : Rat := max (qa0.abs + 2) (qb0.abs + 2)
  have hB0 : 0 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
  have haB : CReal.ofRat (-B) ≤ a ∧ a ≤ CReal.ofRat B := by
    rw [twoPowInv_zero_m, CReal.ofRat_neg] at ha0
    have h1 : -B ≤ qa0 - 1 := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    have h2 : qa0 + 1 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    have c1 := (CReal.ofRat_le_iff _ _).mpr h1; have c2 := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_sub] at c1; rw [CReal.ofRat_add] at c2
    exact ⟨by grind, by grind⟩
  have hbB : CReal.ofRat (-B) ≤ b ∧ b ≤ CReal.ofRat B := by
    rw [twoPowInv_zero_m, CReal.ofRat_neg] at hb0
    have h1 : -B ≤ qb0 - 1 := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    have h2 : qb0 + 1 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> split <;> grind
    have c1 := (CReal.ofRat_le_iff _ _).mpr h1; have c2 := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_sub] at c1; rw [CReal.ofRat_add] at c2
    exact ⟨by grind, by grind⟩
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hnear : ∀ x : CReal, CReal.ofRat (-B) ≤ x → x ≤ CReal.ofRat B →
      (evalZPolyC P (x, 0)).1 ≠ 0 →
      ∃ δ : CReal, 0 < δ ∧ ∀ y : CReal, CReal.ofRat (-B) ≤ y → y ≤ CReal.ofRat B →
        cRealAbs (y - x) < δ →
        (evalZPolyC P (x, 0)).1 * (evalZPolyC P (y, 0)).1 > 0 := by
    intro x hx1 hx2 hnx
    have habsP : (0 : CReal) < cRealAbs (evalZPolyC P (x, 0)).1 := by
      unfold cRealAbs; split
      · grind
      · grind
    let M1 : CReal := CReal.ofRat M + 1
    have hM1 : (0 : CReal) < M1 := by
      have : (0 : CReal) ≤ CReal.ofRat M := (CReal.ofRat_le_iff 0 M).mpr hM0
      have := CReal.zero_lt_one; dsimp [M1]; grind
    refine ⟨cRealAbs (evalZPolyC P (x, 0)).1 * M1⁻¹,
      cReal_mul_pos habsP (by
        have h1 : 0 < M1⁻¹ := by
          apply Classical.byContradiction; intro hnot
          have hle : M1⁻¹ ≤ 0 := by grind
          have := CReal.mul_le_mul_of_nonneg_right hle (by grind : (0 : CReal) ≤ M1)
          rw [CReal.inv_mul_cancel (by grind), CReal.zero_mul] at this
          have := CReal.zero_lt_one; grind
        exact h1),
      fun y hy1 hy2 hd => ?_⟩
    have hlp := hLip y x hy1 hy2 hx1 hx2
    have hMle : CReal.ofRat M * cRealAbs (y - x) < cRealAbs (evalZPolyC P (x, 0)).1 := by
      have h1 : CReal.ofRat M * cRealAbs (y - x) ≤ M1 * cRealAbs (y - x) :=
        CReal.mul_le_mul_of_nonneg_right (by dsimp [M1]; have := CReal.zero_lt_one; grind)
          (cRealAbs_nonneg _)
      have h2 := CReal.mul_lt_mul_of_pos_left hd hM1
      have h3 : M1 * (cRealAbs (evalZPolyC P (x, 0)).1 * M1⁻¹) =
          cRealAbs (evalZPolyC P (x, 0)).1 := by
        have : M1 * (cRealAbs (evalZPolyC P (x, 0)).1 * M1⁻¹) =
            cRealAbs (evalZPolyC P (x, 0)).1 * (M1⁻¹ * M1) := by grind
        rw [this, CReal.inv_mul_cancel (by grind), CReal.mul_one]
      rw [h3] at h2; grind
    have hdiffLt : cRealAbs ((evalZPolyC P (y, 0)).1 - (evalZPolyC P (x, 0)).1) <
        cRealAbs (evalZPolyC P (x, 0)).1 := by grind
    rcases CReal.le_total 0 (evalZPolyC P (x, 0)).1 with hpx | hpx
    · have hpxp : 0 < (evalZPolyC P (x, 0)).1 := by grind
      have h1 : cRealAbs (evalZPolyC P (x, 0)).1 = (evalZPolyC P (x, 0)).1 :=
        cRealAbs_eq_of_nonneg hpx
      rw [h1] at hdiffLt
      have hpyp : 0 < (evalZPolyC P (y, 0)).1 := by
        unfold cRealAbs at hdiffLt; split at hdiffLt <;> grind
      exact cReal_mul_pos hpxp hpyp
    · have hpxn : 0 < -(evalZPolyC P (x, 0)).1 := by grind
      have h1 : cRealAbs (evalZPolyC P (x, 0)).1 = -(evalZPolyC P (x, 0)).1 :=
        cRealAbs_eq_of_nonpos hpx
      rw [h1] at hdiffLt
      have hpyn : 0 < -(evalZPolyC P (y, 0)).1 := by
        unfold cRealAbs at hdiffLt; split at hdiffLt <;> grind
      have := cReal_mul_pos hpxn hpyn; grind
  have hna : (evalZPolyC P (a, 0)).1 ≠ 0 := fun h0 => by rw [h0, CReal.zero_mul] at hopp; grind
  have hnb : (evalZPolyC P (b, 0)).1 ≠ 0 := fun h0 => by rw [h0, CReal.mul_zero] at hopp; grind
  obtain ⟨δa, hδa, hnaSpec⟩ := hnear a haB.1 haB.2 hna
  obtain ⟨δb, hδb, hnbSpec⟩ := hnear b hbB.1 hbB.2 hnb
  let mid : CReal := CReal.ofRat (1 / 2) * (a + b)
  have hamid : a < mid ∧ mid < b := cReal_half_between hlt
  let a' := cRealMin mid (a + δa)
  let b' := cRealMax mid (b - δb)
  have ha' : a < a' ∧ a' ≤ mid ∧ a' ≤ a + δa := by
    obtain ⟨h1, h2, h3⟩ := cRealMin_spec mid (a + δa)
    refine ⟨?_, h1, h2⟩; dsimp only [a']; rcases h3 with h3 | h3 <;> rw [h3] <;> grind
  have hb' : b' < b ∧ mid ≤ b' ∧ b - δb ≤ b' := by
    obtain ⟨h1, h2, h3⟩ := cRealMax_spec mid (b - δb)
    refine ⟨?_, h1, h2⟩; dsimp only [b']; rcases h3 with h3 | h3 <;> rw [h3] <;> grind
  obtain ⟨qa, hqa1, hqa2⟩ := cReal_exists_rat_between ha'.1
  obtain ⟨qb, hqb1, hqb2⟩ := cReal_exists_rat_between hb'.1
  have hqa_lt_qb : qa < qb := (CReal.ofRat_lt_iff qa qb).mp (by grind)
  have hqa_in : CReal.ofRat (-B) ≤ CReal.ofRat qa ∧ CReal.ofRat qa ≤ CReal.ofRat B :=
    ⟨by grind, by grind⟩
  have hqb_in : CReal.ofRat (-B) ≤ CReal.ofRat qb ∧ CReal.ofRat qb ≤ CReal.ofRat B :=
    ⟨by grind, by grind⟩
  have hsameA := hnaSpec (CReal.ofRat qa) hqa_in.1 hqa_in.2
    (by rw [cRealAbs_eq_of_nonneg (by grind)]; grind)
  have hsameB := hnbSpec (CReal.ofRat qb) hqb_in.1 hqb_in.2
    (by rw [cRealAbs_eq_of_nonpos (by grind)]; grind)
  have hoppQ : evalZPoly P qa * evalZPoly P qb < 0 := by
    rw [← CReal.ofRat_lt_iff, CReal.ofRat_mul, CReal.ofRat_zero]
    rw [evalZPolyC_ofRat] at hsameA hsameB
    dsimp only at hsameA hsameB
    have hprod : ((evalZPolyC P (a, 0)).1 * CReal.ofRat (evalZPoly P qa)) *
        ((evalZPolyC P (b, 0)).1 * CReal.ofRat (evalZPoly P qb)) > 0 :=
      cReal_mul_pos hsameA hsameB
    have hrearr : ((evalZPolyC P (a, 0)).1 * CReal.ofRat (evalZPoly P qa)) *
        ((evalZPolyC P (b, 0)).1 * CReal.ofRat (evalZPoly P qb)) =
        ((evalZPolyC P (a, 0)).1 * (evalZPolyC P (b, 0)).1) *
        (CReal.ofRat (evalZPoly P qa) * CReal.ofRat (evalZPoly P qb)) := by grind
    rw [hrearr] at hprod
    by_cases hle : 0 ≤ CReal.ofRat (evalZPoly P qa) * CReal.ofRat (evalZPoly P qb)
    · have :=
        CReal.mul_nonneg (show 0 ≤ -((evalZPolyC P (a, 0)).1 * (evalZPolyC P (b,
        0)).1) by grind) hle
      grind
    · grind
  obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_real hqa_lt_qb hoppQ
  exact ⟨r, by grind, by grind, hroot⟩

/-! ## 2. Bisection + Derivative-Nonzero Uniqueness (`zPoly_bisect_cert_sound`) -/

private theorem arbVal_contains_between {v : ArbVal} {x y z : CReal}
    (hx : v.contains x) (hy : v.contains y) (h1 : x ≤ z) (h2 : z ≤ y) : v.contains z := by
  cases v with
  | indet => trivial
  | ball b => exact ⟨CReal.le_trans hx.1 h1, CReal.le_trans h2 hy.2⟩

/-- **Bisection Certification Soundness (`qqbar_bisect_refine_real`):**
handles BOTH IVT sign-change brackets (`P(lo) * P(hi) < 0`) and exact midpoint roots
(`P((lo + hi) / 2) = 0`) uniformly when `0 ∉ P'(hull([lo], [hi]) × {0})`:
proves `P ≠ []`, `P(lo) * P(hi) < 0`, and unique root `(r, 0)` in both `[lo, hi]` and `zw`! -/
theorem zPoly_bisect_cert_sound {P : FmpzPoly} {lo hi : Rat} {hullRe : ArbVal} {D : AcbVal}
    (hlt : lo < hi)
    (hbr : evalZPoly P lo * evalZPoly P hi < 0 ∨ evalZPoly P ((lo + hi) / 2) = 0)
    (hloIn : hullRe.contains (CReal.ofRat lo))
    (hhiIn : hullRe.contains (CReal.ofRat hi))
    (hD : ∀ u : CComplex, AcbVal.contains u (hullRe, .ball (RatBall.point 0)) →
      D.contains (evalZPolyC (zPolyDeriv P) u))
    (hD0 : ¬ D.contains (0, 0)) :
    let zw : AcbVal := (hullRe, .ball (RatBall.point 0))
    P ≠ [] ∧ evalZPoly P lo * evalZPoly P hi < 0 ∧
    ∃ r : CReal,
      CReal.ofRat lo < r ∧ r < CReal.ofRat hi ∧
      evalZPolyC P (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat lo ≤ r2 → r2 ≤ CReal.ofRat hi →
        evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
      zw.contains (r, 0) ∧
      (∀ w : CComplex, zw.contains w → evalZPolyC P w = (0, 0) → w = (r, 0)) := by
  intro zw
  have hD' : ∀ u : CComplex, zw.contains u → D.contains (evalZPolyComplex (zPolyDeriv P) u) := by
    intro u hu; rw [← evalZPolyC_eq_evalZPolyComplex]; exact hD u hu
  have huniqZw := qqbar_unique_root_of_any_deriv_encl hD' hD0
  have h0in : ArbVal.contains (0 : CReal) (.ball (RatBall.point 0)) := ArbVal.contains_point 0
  have hzwIn : ∀ r : CReal, CReal.ofRat lo ≤ r → r ≤ CReal.ofRat hi → zw.contains (r, 0) :=
    fun r h1 h2 => ⟨arbVal_contains_between hloIn hhiIn h1 h2, h0in⟩
  have hPne : P ≠ [] := by
    intro h0; subst h0
    have hDlo := hD (CReal.ofRat lo, 0) ⟨hloIn, h0in⟩
    exact hD0 hDlo
  have hD1nz : ¬ D.1.contains 0 := by
    intro h0
    have hDlo := hD (CReal.ofRat lo, 0) ⟨hloIn, h0in⟩
    have him0 : (evalZPolyC (zPolyDeriv P) (CReal.ofRat lo, 0)).2 = 0 :=
      evalZPolyC_real_im_zero _ _
    have hD20 : D.2.contains 0 := him0 ▸ hDlo.2
    exact hD0 ⟨h0, hD20⟩
  have hDsign : (∀ d : CReal, D.1.contains d → (0 : CReal) < d) ∨
      (∀ d : CReal, D.1.contains d → d < (0 : CReal)) := by
    cases hD1 : D.1 with
    | indet => rw [hD1] at hD1nz; exact absurd trivial hD1nz
    | ball b =>
      rw [hD1] at hD1nz
      have hnot : ¬ (b.mid - b.rad ≤ 0 ∧ 0 ≤ b.mid + b.rad) := fun ⟨h1, h2⟩ =>
        hD1nz ⟨(CReal.ofRat_le_iff _ 0).mpr h1, (CReal.ofRat_le_iff 0 _).mpr h2⟩
      by_cases hpos : 0 < b.mid - b.rad
      · left; intro d hd
        have h1 : (0 : CReal) < CReal.ofRat (b.mid - b.rad) := (CReal.ofRat_lt_iff 0 _).mpr hpos
        have h2 := hd.1; grind
      · right; intro d hd
        have hneg : b.mid + b.rad < 0 := by have := b.rad_nonneg; grind
        have h1 : CReal.ofRat (b.mid + b.rad) < 0 := (CReal.ofRat_lt_iff _ 0).mpr hneg
        have h2 := hd.2; grind
  have hstrictMono : ∀ (x y : Rat), lo ≤ x → x < y → y ≤ hi →
      (evalZPoly P x < evalZPoly P y ∧ ∀ d, D.1.contains d → (0 : CReal) < d) ∨
      (evalZPoly P y < evalZPoly P x ∧ ∀ d, D.1.contains d → d < (0 : CReal)) := by
    intro x y hx hxy hy
    have hdiv := any_deriv_encl_contains_divDiff P
      (hzwIn (CReal.ofRat y) ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans hx (Rat.le_of_lt hxy)))
        ((CReal.ofRat_le_iff _ _).mpr hy))
      (hzwIn (CReal.ofRat x) ((CReal.ofRat_le_iff _ _).mpr hx)
        ((CReal.ofRat_le_iff _ _).mpr (Rat.le_trans (Rat.le_of_lt hxy) hy))) hD'
    have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P (CReal.ofRat y, 0) (CReal.ofRat x, 0)
    have hfst := congrArg Prod.fst hdiff
    rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex,
      evalZPolyC_ofRat, evalZPolyC_ofRat] at hfst
    change CReal.ofRat (evalZPoly P y) - CReal.ofRat (evalZPoly P x) =
      (CReal.ofRat y - CReal.ofRat x) * (polyDivDiff P (CReal.ofRat y, 0) (CReal.ofRat x, 0)).1 -
      (0 - 0) * _ at hfst
    have hyx : (0 : CReal) < CReal.ofRat y - CReal.ofRat x := by
      have := (CReal.ofRat_lt_iff x y).mpr hxy; grind
    rcases hDsign with hpos | hneg
    · left; refine ⟨?_, hpos⟩
      have hdPos := hpos _ hdiv.1
      have hmulPos := cReal_mul_pos hyx hdPos
      have hltC : CReal.ofRat (evalZPoly P x) < CReal.ofRat (evalZPoly P y) := by grind
      exact (CReal.ofRat_lt_iff _ _).mp hltC
    · right; refine ⟨?_, hneg⟩
      have hdNeg := hneg _ hdiv.1
      have hmulNeg := cReal_mul_pos hyx (show 0 < -(polyDivDiff P (CReal.ofRat y, 0)
        (CReal.ofRat x, 0)).1 by grind)
      have hltC : CReal.ofRat (evalZPoly P y) < CReal.ofRat (evalZPoly P x) := by grind
      exact (CReal.ofRat_lt_iff _ _).mp hltC
  have hopp : evalZPoly P lo * evalZPoly P hi < 0 := by
    rcases hbr with h1 | hm0
    · exact h1
    · let m := (lo + hi) / 2
      have hm := rat_mid_strict_between hlt
      rcases hstrictMono lo m Rat.le_refl hm.1 (Rat.le_of_lt hm.2) with ⟨h1, hpos⟩ | ⟨h1, hneg⟩
      · rcases hstrictMono m hi (Rat.le_of_lt hm.1) hm.2 Rat.le_refl with ⟨h2, _⟩ | ⟨_, hneg⟩
        · rw [hm0] at h1 h2
          have := Rat.mul_pos (show 0 < -evalZPoly P lo by grind) h2; grind
        · have hdiv := any_deriv_encl_contains_divDiff P
            (hzwIn (CReal.ofRat hi) ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt))
              (CReal.le_refl _))
            (hzwIn (CReal.ofRat lo) (CReal.le_refl _)
              ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt))) hD'
          have := hpos _ hdiv.1; have := hneg _ hdiv.1; grind
      · rcases hstrictMono m hi (Rat.le_of_lt hm.1) hm.2 Rat.le_refl with ⟨_, hpos⟩ | ⟨h2, _⟩
        · have hdiv := any_deriv_encl_contains_divDiff P
            (hzwIn (CReal.ofRat hi) ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt))
              (CReal.le_refl _))
            (hzwIn (CReal.ofRat lo) (CReal.le_refl _)
              ((CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt hlt))) hD'
          have := hpos _ hdiv.1; have := hneg _ hdiv.1; grind
        · rw [hm0] at h1 h2
          have := Rat.mul_pos h1 (show 0 < -evalZPoly P hi by grind); grind
  obtain ⟨r, hr1, hr2, hroot⟩ := zPoly_ivt_real hlt hopp
  refine ⟨hPne, hopp, r, hr1, hr2, hroot, ?_, hzwIn r (by grind) (by grind), ?_⟩
  · intro r2 h1 h2 hr20
    have heq := huniqZw (r2, 0) (r, 0) (hzwIn r2 h1 h2) (hzwIn r (by grind) (by grind))
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])
    exact congrArg Prod.fst heq
  · intro w hw hpw
    exact huniqZw w (r, 0) hw (hzwIn r (by grind) (by grind))
      (by rwa [← evalZPolyC_eq_evalZPolyComplex]) (by rwa [← evalZPolyC_eq_evalZPolyComplex])

/-! ## 3. Sturm's Theorem (`sturm_var_diff_ge_card_roots`, `sturm_roots_complete`) -/

private noncomputable def zPolySgnReal (P : FmpzPoly) (x : CReal) : Int :=
  haveI := Classical.propDecidable
  let v := (evalZPolyC P (x, 0)).1
  if v < 0 then -1 else if 0 < v then 1 else 0

private noncomputable def sturmVarReal (S : List FmpzPoly) (x : CReal) : Nat :=
  sturmVarAux 0 (S.map fun P => zPolySgnReal P x)

private theorem zPolySgnReal_ofRat (P : FmpzPoly) (x : Rat) :
    zPolySgnReal P (CReal.ofRat x) = zPolySgnRat P x := by
  unfold zPolySgnReal zPolySgnRat
  rw [evalZPolyC_ofRat]; dsimp only
  by_cases h1 : evalZPoly P x < 0
  · have c1 : CReal.ofRat (evalZPoly P x) < 0 := (CReal.ofRat_lt_iff _ 0).mpr h1
    simp [h1, c1]
  · have c1 : ¬ CReal.ofRat (evalZPoly P x) < 0 := fun h => h1 ((CReal.ofRat_lt_iff _ 0).mp h)
    by_cases h2 : 0 < evalZPoly P x
    · have c2 : 0 < CReal.ofRat (evalZPoly P x) := (CReal.ofRat_lt_iff 0 _).mpr h2
      simp [h1, c1, h2, c2]
    · have c2 : ¬ 0 < CReal.ofRat (evalZPoly P x) := fun h => h2 ((CReal.ofRat_lt_iff 0 _).mp h)
      simp [h1, c1, h2, c2]

private theorem sturmVarReal_ofRat (S : List FmpzPoly) (x : Rat) :
    sturmVarReal S (CReal.ofRat x) = sturmVarList S x := by
  unfold sturmVarReal sturmVarList
  congr 1; apply List.map_congr_left; intro P _; exact zPolySgnReal_ofRat P x

private theorem sturmChain_no_common_and_last_nz {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (r : CReal) :
    (∀ (k : Nat) (hk : k + 1 < S.length),
      ¬ (evalZPolyC (S[k]'(by omega)) (r, 0) = (0, 0) ∧
         evalZPolyC (S[k + 1]'hk) (r, 0) = (0, 0))) ∧
    (∀ (hLast : S.length - 1 < S.length), evalZPolyC (S[S.length - 1]'hLast) (r, 0) ≠ (0, 0)) := by
  obtain ⟨hS2, hS0, hS1, hNorm, hStep, hTerm⟩ := hS
  have hnoAdj : ∀ (k : Nat) (hk : k + 1 < S.length),
      ¬ (evalZPolyC (S[k]'(by omega)) (r, 0) = (0, 0) ∧
         evalZPolyC (S[k + 1]'hk) (r, 0) = (0, 0)) := by
    intro k; induction k with
    | zero =>
      intro hk ⟨h0, h1⟩
      have heq0 : S[0]'(by omega) = P := by
        have := List.getElem?_eq_getElem (by omega : 0 < S.length) (l := S)
        rw [hS0] at this; exact Option.some.inj this.symm
      have heq1 : S[1]'hk = zPolyDeriv P := by
        have := List.getElem?_eq_getElem hk (l := S)
        rw [hS1] at this; exact Option.some.inj this.symm
      rw [heq0] at h0; rw [heq1] at h1
      exact hSimp (r, 0) h0 h1
    | succ j ih =>
      intro hk ⟨h1, h2⟩
      obtain ⟨Q, c, hc, hrel⟩ := hStep j hk
      have hev := congrArg (fun p => evalQPolyC p (r, 0)) hrel
      rw [evalQPolyC_ofZPoly_one, evalQPolyC_sub, evalQPolyC_mul, evalQPolyC_scale,
        evalQPolyC_ofZPoly_one, evalQPolyC_ofZPoly_one, h1, h2] at hev
      have h0 : evalZPolyC (S[j]'(by omega)) (r, 0) = (0, 0) := by
        have hre := congrArg Prod.fst hev; have him := congrArg Prod.snd hev
        change (evalZPolyC (S[j]'(by omega)) (r, 0)).1 =
          ((evalQPolyC Q (r, 0)).1 * 0 - (evalQPolyC Q (r, 0)).2 * 0) -
          (CReal.ofRat c * 0 - 0 * 0) at hre
        change (evalZPolyC (S[j]'(by omega)) (r, 0)).2 =
          ((evalQPolyC Q (r, 0)).1 * 0 + (evalQPolyC Q (r, 0)).2 * 0) -
          (CReal.ofRat c * 0 + 0 * 0) at him
        exact Prod.ext (by grind) (by grind)
      exact ih (by omega) ⟨h0, h1⟩
  refine ⟨hnoAdj, fun hLast hlast0 => ?_⟩
  have hPrev : S.length - 2 < S.length := by omega
  rcases hTerm hLast hPrev with hlen1 | hdvd
  · have hmem : S[S.length - 1]'hLast ∈ S := List.getElem_mem hLast
    obtain ⟨hnL, hneL⟩ := hNorm _ hmem
    cases hEqL : S[S.length - 1]'hLast with
    | nil => exact hneL hEqL
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hEqL] at hlen1; simp at hlen1
      | nil =>
        have hcnz : c ≠ 0 := by
          have := zPolyIsNormal_last_ne_zero hnL hneL; simpa [hEqL] using this
        rw [hEqL] at hlast0; unfold evalZPolyC at hlast0
        have h1 : CReal.ofRat (c : Rat) = 0 := by
          have := congrArg Prod.fst hlast0
          change CReal.ofRat (c : Rat) + (r * 0 - 0 * 0) = 0 at this; grind
        exact hcnz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1))
  · obtain ⟨Q, hQ⟩ := hdvd
    have hev := congrArg (fun p => evalQPolyC p (r, 0)) hQ
    rw [evalQPolyC_eq_evalQPolyComplex, evalQPolyComplex_normalise,
      ← evalQPolyC_eq_evalQPolyComplex, evalQPolyC_ofZPoly_one,
      evalQPolyC_mul, evalQPolyC_ofZPoly_one, hlast0] at hev
    have hprev0 : evalZPolyC (S[S.length - 2]'hPrev) (r, 0) = (0, 0) := by
      have hre := congrArg Prod.fst hev; have him := congrArg Prod.snd hev
      change (evalZPolyC (S[S.length - 2]'hPrev) (r, 0)).1 =
        (evalQPolyC Q (r, 0)).1 * 0 - (evalQPolyC Q (r, 0)).2 * 0 at hre
      change (evalZPolyC (S[S.length - 2]'hPrev) (r, 0)).2 =
        (evalQPolyC Q (r, 0)).1 * 0 + (evalQPolyC Q (r, 0)).2 * 0 at him
      exact Prod.ext (by grind) (by grind)
    have hidx : S.length - 2 + 1 = S.length - 1 := by omega
    exact hnoAdj (S.length - 2) (by omega) ⟨hprev0, by simpa [hidx] using hlast0⟩

private theorem sturmVarAux_change_sign_middle (last a b : Int) (x y : Int)
    (ha : a = -1 ∨ a = 1) (hb : b = -a)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) (rest : List Int) :
    sturmVarAux last (a :: x :: b :: rest) = sturmVarAux last (a :: y :: b :: rest) := by
  subst hb
  rcases ha with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [sturmVarAux] <;> omega

private theorem list_nodup_card_le {α : Type _} :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro l2 hnd hsub
    obtain ⟨hxNot, hxsNd⟩ := List.nodup_cons.mp hnd
    let p : α → Bool := fun y => haveI := Classical.propDecidable; !decide (y = x)
    let l2' := l2.filter p
    have hlt : l2'.length < l2.length := by
      have hxIn : x ∈ l2 := hsub x (List.mem_cons_self ..)
      clear ih hsub hnd hxNot hxsNd
      induction l2 with
      | nil => simp at hxIn
      | cons a as iha =>
        dsimp only [l2'] at iha ⊢
        rcases List.mem_cons.mp hxIn with rfl | hm
        · have hp : p x = false := by simp [p]
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have := List.length_filter_le p as; omega
        · have hsub' := iha hm
          simp only [List.filter_cons, List.length_cons]
          cases hpa : p a
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.length_cons]; omega
    have hsub' : ∀ y ∈ xs, y ∈ l2' := by
      intro y hy; dsimp [l2']; rw [List.mem_filter]
      have hne : y ≠ x := fun h => hxNot (h ▸ hy)
      exact ⟨hsub y (List.mem_cons_of_mem x hy), by simp [p, hne]⟩
    have := ih l2' hxsNd hsub'; simp only [List.length_cons]; omega

private theorem nodup_getElem_inj {α : Type _} :
    ∀ {l : List α} (_hnd : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j := by
  intro l; induction l with
  | nil => intro _ _ _ hi; simp at hi
  | cons a as ih =>
    intro hnd i j hi hj heq
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega : j' < as.length)) ha
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < as.length)) ha
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih has (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem sturmVarAux_congr_opp :
    ∀ (n : Nat) (last : Int) (xs ys : List Int),
      xs.length ≤ n → (hlen : xs.length = ys.length) →
      (∀ x ∈ xs, x = -1 ∨ x = 0 ∨ x = 1) →
      (∀ y ∈ ys, y = -1 ∨ y = 0 ∨ y = 1) →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length),
        xs[i]'h1 = ys[i]'h2 ∨
        ∃ (_ : 0 < i) (_ : i + 1 < xs.length) (a : Int), (a = -1 ∨ a = 1) ∧
          xs[i - 1]'(by omega) = a ∧ ys[i - 1]'(by omega) = a ∧
          xs[i + 1]'(by omega) = -a ∧ ys[i + 1]'(by omega) = -a) →
      sturmVarAux last xs = sturmVarAux last ys := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro last xs ys hle hlen hxs hys hcond
    cases xs with
    | nil =>
      cases ys with | nil => rfl | cons _ _ => simp at hlen
    | cons x0 xr =>
      cases ys with
      | nil => simp at hlen
      | cons y0 yr =>
        have h0 : x0 = y0 := by
          rcases hcond 0 (by simp) (by simp) with heq | ⟨hpos, _⟩
          · exact heq
          · omega
        subst h0
        cases xr with
        | nil =>
          cases yr with | nil => rfl | cons _ _ => simp at hlen
        | cons x1 xr2 =>
          cases yr with
          | nil => simp at hlen
          | cons y1 yr2 =>
            rcases hcond 1 (by simp) (by simp) with h1eq | ⟨_, hlt2, a, ha, ha0, _, ha2, hb2⟩
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1eq; subst h1eq
              unfold sturmVarAux
              have hxs' : ∀ x ∈ x1 :: xr2, x = -1 ∨ x = 0 ∨ x = 1 :=
                fun x hx => hxs x (List.mem_cons_of_mem _ hx)
              have hys' : ∀ y ∈ x1 :: yr2, y = -1 ∨ y = 0 ∨ y = 1 :=
                fun y hy => hys y (List.mem_cons_of_mem _ hy)
              by_cases hx0 : x0 = 0
              · simp only [hx0, ↓reduceIte]
                apply ih (x1 :: xr2).length (by simp at hle ⊢; omega) last (x1 :: xr2) (x1 :: yr2)
                  (Nat.le_refl _) (by simp at hlen ⊢; omega) hxs' hys'
                intro i hi1 hi2
                rcases hcond (i + 1) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) with
                  heq | ⟨_, h2, b, hb, h1', h2', h3', h4'⟩
                · exact Or.inl heq
                · cases i with
                  | zero => exact Or.inl rfl
                  | succ j =>
                    exact Or.inr ⟨by omega, by simp at h2 ⊢; omega, b, hb, h1', h2', h3', h4'⟩
              · simp only [hx0, ↓reduceIte]; congr 1
                apply ih (x1 :: xr2).length (by simp at hle ⊢; omega) x0 (x1 :: xr2) (x1 :: yr2)
                  (Nat.le_refl _) (by simp at hlen ⊢; omega) hxs' hys'
                intro i hi1 hi2
                rcases hcond (i + 1) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) with
                  heq | ⟨_, h2, b, hb, h1', h2', h3', h4'⟩
                · exact Or.inl heq
                · cases i with
                  | zero => exact Or.inl rfl
                  | succ j =>
                    exact Or.inr ⟨by omega, by simp at h2 ⊢; omega, b, hb, h1', h2', h3', h4'⟩
            · cases xr2 with
              | nil => simp at hlt2
              | cons x2 xr3 =>
                cases yr2 with
                | nil => simp at hlen
                | cons y2 yr3 =>
                  simp only [Nat.sub_self, List.getElem_cons_zero,
                    List.getElem_cons_succ] at ha0 ha2 hb2
                  have hx1S : x1 = -1 ∨ x1 = 0 ∨ x1 = 1 := hxs x1 (by simp)
                  have hy1S : y1 = -1 ∨ y1 = 0 ∨ y1 = 1 := hys y1 (by simp)
                  rw [ha0, ha2, hb2]
                  rw [sturmVarAux_change_sign_middle last a (-a) x1 0 ha rfl hx1S
                    (Or.inr (Or.inl rfl)) xr3,
                      sturmVarAux_change_sign_middle last a (-a) y1 0 ha rfl hy1S
                        (Or.inr (Or.inl rfl)) yr3]
                  have han : a ≠ 0 := by rcases ha with rfl | rfl <;> omega
                  simp only [sturmVarAux, han, ↓reduceIte]; congr 1
                  have hxs3 : ∀ x ∈ (-a) :: xr3, x = -1 ∨ x = 0 ∨ x = 1 := by
                    intro x hx; rcases List.mem_cons.mp hx with rfl | hm
                    · rcases ha with rfl | rfl <;> simp
                    · exact hxs x (by simp [hm])
                  have hys3 : ∀ y ∈ (-a) :: yr3, y = -1 ∨ y = 0 ∨ y = 1 := by
                    intro y hy; rcases List.mem_cons.mp hy with rfl | hm
                    · rcases ha with rfl | rfl <;> simp
                    · exact hys y (by simp [hm])
                  apply ih ((-a) :: xr3).length (by simp at hle ⊢; omega) a ((-a) :: xr3)
                    ((-a) :: yr3)
                    (Nat.le_refl _) (by simp at hlen ⊢; omega) hxs3 hys3
                  intro i hi1 hi2
                  cases i with
                  | zero => exact Or.inl rfl
                  | succ j =>
                    rcases hcond (j + 3) (by simp at hi1 ⊢; omega) (by simp at hi2 ⊢; omega) with
                      heq | ⟨_, h2, b, hb, h1', h2', h3', h4'⟩
                    · exact Or.inl heq
                    · refine Or.inr ⟨by omega, by simp at h2 ⊢; omega, b, hb, ?_, ?_, h3', h4'⟩
                      · cases j with
                        | zero =>
                          have h1'' : x2 = b := h1'
                          change -a = b; rw [← ha2, h1'']
                        | succ j' => exact h1'
                      · cases j with
                        | zero =>
                          have h2'' : y2 = b := h2'
                          change -a = b; rw [← hb2, h2'']
                        | succ j' => exact h2'

private theorem exists_all_real_roots_in (P : FmpzPoly) (hn : zPolyIsNormal P) (hne : P ≠ [])
    (a b : CReal) :
    ∃ rs : List CReal, rs.Nodup ∧
      ∀ r : CReal, r ∈ rs ↔ a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0) := by
  have hbound : ∀ l : List CReal, l.Nodup →
      (∀ r ∈ l, a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ P.length - 1 := by
    intro l hnd hl
    let zs : List CComplex := l.map fun r => (r, 0)
    have hznd : zs.Nodup := by
      dsimp [zs]
      clear hl; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
          have hxy : y = x := congrArg Prod.fst heq
          exact hx (hxy ▸ hy), ih hxs⟩
    have hzr : ∀ z ∈ zs, evalZPolyC P z = (0, 0) := by
      intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz; exact (hl r hr).2.2
    have hle := evalZPolyC_root_count_le_deg hn hne hznd hzr
    simpa [zs] using hle
  suffices h : ∀ n : Nat,
      (∀ l : List CReal, l.Nodup →
        (∀ r ∈ l, a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ n) →
      ∃ rs : List CReal, rs.Nodup ∧
        ∀ r : CReal, r ∈ rs ↔ a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0) from
    h (P.length - 1) hbound
  intro n; induction n with
  | zero =>
    intro h0; refine ⟨[], List.nodup_nil, fun r => ⟨fun h => absurd h (by simp), fun hr => ?_⟩⟩
    have := h0 [r] (by simp) (by intro x hx; simp at hx; subst hx; exact hr)
    simp at this
  | succ k ih =>
    intro hk
    by_cases hex : ∃ l : List CReal, l.Nodup ∧
        (∀ r ∈ l, a < r ∧ r < b ∧ evalZPolyC P (r, 0) = (0, 0)) ∧ l.length = k + 1
    · obtain ⟨l, hnd, hl, hlen⟩ := hex
      refine ⟨l, hnd, fun r => ⟨hl r, fun hr => ?_⟩⟩
      apply Classical.byContradiction; intro hnot
      have hnd' : (r :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hl' : ∀ x ∈ r :: l, a < x ∧ x < b ∧ evalZPolyC P (x, 0) = (0, 0) := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hm
        · exact hr
        · exact hl x hm
      have hle := hk (r :: l) hnd' hl'
      simp only [List.length_cons, hlen] at hle; omega
    · apply ih; intro l hnd hl
      have hle := hk l hnd hl
      have hne : l.length ≠ k + 1 := fun heq => hex ⟨l, hnd, hl, heq⟩
      omega

private noncomputable def cRealInsert (x : CReal) : List CReal → List CReal
  | [] => [x]
  | y :: ys =>
    haveI := Classical.propDecidable
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: cRealInsert x ys

private noncomputable def cRealSortDedup : List CReal → List CReal
  | [] => []
  | x :: xs => cRealInsert x (cRealSortDedup xs)

private def cRealStrictlySorted : List CReal → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ cRealStrictlySorted (b :: rest)

private theorem cRealInsert_mem (x z : CReal) (l : List CReal) :
    z ∈ cRealInsert x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [cRealInsert]
  | cons y ys ih =>
    unfold cRealInsert; split
    · simp [List.mem_cons]
    · split
      · rename_i hEq; subst hEq; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; grind

private theorem cRealInsert_sorted (x : CReal) (l : List CReal) (hl : cRealStrictlySorted l) :
    cRealStrictlySorted (cRealInsert x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold cRealInsert; split
    · rename_i hlt; exact ⟨hlt, hl⟩
    · split
      · exact hl
      · rename_i hnotLt hne
        have hyx : y < x := by grind
        cases ys with
        | nil => exact ⟨hyx, trivial⟩
        | cons y2 ys2 =>
          obtain ⟨hyy2, hrest⟩ := hl
          have ih' := ih hrest
          unfold cRealInsert at ih' ⊢
          by_cases h1 : x < y2
          · simp only [h1, ↓reduceIte] at ih' ⊢; exact ⟨hyx, ih'⟩
          · simp only [h1, ↓reduceIte] at ih' ⊢
            by_cases h2 : x = y2
            · simp only [h2, ↓reduceIte] at ih' ⊢; exact ⟨hyy2, ih'⟩
            · simp only [h2, ↓reduceIte] at ih' ⊢; exact ⟨hyy2, ih'⟩

private theorem cRealSortDedup_spec (l : List CReal) :
    cRealStrictlySorted (cRealSortDedup l) ∧ ∀ x : CReal, x ∈ cRealSortDedup l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨trivial, fun _ => Iff.rfl⟩
  | cons a as ih =>
    refine ⟨cRealInsert_sorted a _ ih.1, fun x => ?_⟩
    rw [cRealSortDedup, cRealInsert_mem, ih.2, List.mem_cons]

private theorem zPolySgnReal_const_of_no_root {P : FmpzPoly} {u v : CReal} (huv : u < v)
    (hno : ∀ r : CReal, u ≤ r → r ≤ v → evalZPolyC P (r, 0) ≠ (0, 0)) :
    zPolySgnReal P u = zPolySgnReal P v := by
  have hu : (evalZPolyC P (u, 0)).1 ≠ 0 := fun h0 =>
    hno u (CReal.le_refl u) (by grind) (Prod.ext h0 (evalZPolyC_real_im_zero P u))
  have hv : (evalZPolyC P (v, 0)).1 ≠ 0 := fun h0 =>
    hno v (by grind) (CReal.le_refl v) (Prod.ext h0 (evalZPolyC_real_im_zero P v))
  have hsame : ¬ ((evalZPolyC P (u, 0)).1 * (evalZPolyC P (v, 0)).1 < 0) := fun hopp => by
    obtain ⟨r, hr1, hr2, hr0⟩ := zPoly_ivt_creal huv hopp
    exact hno r (by grind) (by grind) hr0
  unfold zPolySgnReal; dsimp only
  rcases CReal.le_total 0 (evalZPolyC P (u, 0)).1 with hu0 | hu0 <;>
  rcases CReal.le_total 0 (evalZPolyC P (v, 0)).1 with hv0 | hv0
  · have hu' : 0 < (evalZPolyC P (u, 0)).1 := by grind
    have hv' : 0 < (evalZPolyC P (v, 0)).1 := by grind
    have huN : ¬ (evalZPolyC P (u, 0)).1 < 0 := by grind
    have hvN : ¬ (evalZPolyC P (v, 0)).1 < 0 := by grind
    simp [hu', hv', huN, hvN]
  · have hu' : 0 < (evalZPolyC P (u, 0)).1 := by grind
    have hv' : 0 < -(evalZPolyC P (v, 0)).1 := by grind
    have hmul := cReal_mul_pos hu' hv'; exact absurd (by grind) hsame
  · have hu' : 0 < -(evalZPolyC P (u, 0)).1 := by grind
    have hv' : 0 < (evalZPolyC P (v, 0)).1 := by grind
    have hmul := cReal_mul_pos hu' hv'; exact absurd (by grind) hsame
  · have hu' : (evalZPolyC P (u, 0)).1 < 0 := by grind
    have hv' : (evalZPolyC P (v, 0)).1 < 0 := by grind
    simp [hu', hv']

private theorem zPolySgnReal_values (P : FmpzPoly) (x : CReal) :
    zPolySgnReal P x = -1 ∨ zPolySgnReal P x = 0 ∨ zPolySgnReal P x = 1 := by
  unfold zPolySgnReal; dsimp only; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private theorem evalZPolyC_real_near_nonzero {P : FmpzPoly} {t : CReal}
    (hnz : evalZPolyC P (t, 0) ≠ (0, 0)) :
    ∃ δ : CReal, 0 < δ ∧ ∀ x : CReal, t - δ < x → x < t + δ →
      zPolySgnReal P x = zPolySgnReal P t := by
  obtain ⟨qt0, ht0⟩ := creal_approx_rat t 0
  let B : Rat := qt0.abs + 3
  have hB0 : 0 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> grind
  have htB : CReal.ofRat (-(B - 1)) ≤ t ∧ t ≤ CReal.ofRat (B - 1) := by
    rw [twoPowInv_zero_m, CReal.ofRat_neg] at ht0
    have h1 : -(B - 1) ≤ qt0 - 1 := by dsimp [B]; unfold Rat.abs; split <;> grind
    have h2 : qt0 + 1 ≤ B - 1 := by dsimp [B]; unfold Rat.abs; split <;> grind
    have c1 := (CReal.ofRat_le_iff _ _).mpr h1; have c2 := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_sub] at c1; rw [CReal.ofRat_add] at c2
    exact ⟨by grind, by grind⟩
  obtain ⟨M, hM0, hLip⟩ := evalZPolyC_real_lipschitz P B hB0
  have hfst : (evalZPolyC P (t, 0)).1 ≠ 0 := fun h0 =>
    hnz (Prod.ext h0 (evalZPolyC_real_im_zero P t))
  have habsP : (0 : CReal) < cRealAbs (evalZPolyC P (t, 0)).1 := by unfold cRealAbs; split <;> grind
  let M1 : CReal := CReal.ofRat M + 1
  have hM1 : (0 : CReal) < M1 := by
    have : (0 : CReal) ≤ CReal.ofRat M := (CReal.ofRat_le_iff 0 M).mpr hM0
    have := CReal.zero_lt_one; dsimp [M1]; grind
  have hM1inv : (0 : CReal) < M1⁻¹ := by
    apply Classical.byContradiction; intro hnot
    have := CReal.mul_le_mul_of_nonneg_right (show M1⁻¹ ≤ 0 by grind) (by grind : (0 : CReal) ≤ M1)
    rw [CReal.inv_mul_cancel (by grind), CReal.zero_mul] at this
    have := CReal.zero_lt_one; grind
  let δ0 := cRealAbs (evalZPolyC P (t, 0)).1 * M1⁻¹
  have hδ0 : 0 < δ0 := cReal_mul_pos habsP hM1inv
  let δ := cRealMin δ0 1
  obtain ⟨hδle0, hδle1, hδEq⟩ := cRealMin_spec δ0 1
  have hδPos : 0 < δ := by
    dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδ0; exact CReal.zero_lt_one
  refine ⟨δ, hδPos, fun x hx1 hx2 => ?_⟩
  have hxB : CReal.ofRat (-B) ≤ x ∧ x ≤ CReal.ofRat B := by
    rw [CReal.ofRat_neg, CReal.ofRat_sub] at htB; rw [CReal.ofRat_neg]
    exact ⟨by grind, by grind⟩
  have htB' : CReal.ofRat (-B) ≤ t ∧ t ≤ CReal.ofRat B := by
    rw [CReal.ofRat_neg, CReal.ofRat_sub] at htB; rw [CReal.ofRat_neg]
    exact ⟨by grind, by grind⟩
  have hlp := hLip x t hxB.1 hxB.2 htB'.1 htB'.2
  have hxt : cRealAbs (x - t) < δ0 := by
    have h1 : cRealAbs (x - t) < δ := by unfold cRealAbs; split <;> grind
    grind
  have hMlt : CReal.ofRat M * cRealAbs (x - t) < cRealAbs (evalZPolyC P (t, 0)).1 := by
    have h1 := CReal.mul_le_mul_of_nonneg_right
      (show CReal.ofRat M ≤ M1 by dsimp [M1]; have := CReal.zero_lt_one; grind)
      (cRealAbs_nonneg (x - t))
    have h2 := CReal.mul_lt_mul_of_pos_left hxt hM1
    have h3 : M1 * δ0 = cRealAbs (evalZPolyC P (t, 0)).1 := by
      dsimp [δ0]
      have : M1 * (cRealAbs (evalZPolyC P (t, 0)).1 * M1⁻¹) =
          cRealAbs (evalZPolyC P (t, 0)).1 * (M1⁻¹ * M1) := by grind
      rw [this, CReal.inv_mul_cancel (by grind), CReal.mul_one]
    rw [h3] at h2; grind
  have hdiffLt : cRealAbs ((evalZPolyC P (x, 0)).1 - (evalZPolyC P (t, 0)).1) <
      cRealAbs (evalZPolyC P (t, 0)).1 := by grind
  unfold zPolySgnReal; dsimp only
  rcases CReal.le_total 0 (evalZPolyC P (t, 0)).1 with htP | htP
  · have htp : 0 < (evalZPolyC P (t, 0)).1 := by grind
    rw [cRealAbs_eq_of_nonneg htP] at hdiffLt
    have hxp : 0 < (evalZPolyC P (x, 0)).1 := by
      unfold cRealAbs at hdiffLt; split at hdiffLt <;> grind
    have htN : ¬ (evalZPolyC P (t, 0)).1 < 0 := by grind
    have hxN : ¬ (evalZPolyC P (x, 0)).1 < 0 := by grind
    simp [htp, hxp, htN, hxN]
  · have htn : (evalZPolyC P (t, 0)).1 < 0 := by grind
    rw [cRealAbs_eq_of_nonpos htP] at hdiffLt
    have hxn : (evalZPolyC P (x, 0)).1 < 0 := by
      unfold cRealAbs at hdiffLt; split at hdiffLt <;> grind
    simp [htn, hxn]

private theorem evalZPolyC_real_near_simple_root {P : FmpzPoly} {t : CReal}
    (hroot : evalZPolyC P (t, 0) = (0, 0))
    (hderiv : evalZPolyC (zPolyDeriv P) (t, 0) ≠ (0, 0)) :
    ∃ δ : CReal, 0 < δ ∧ ∀ x : CReal, t - δ < x → x < t + δ →
      (x < t → zPolySgnReal P x = -zPolySgnReal (zPolyDeriv P) t) ∧
      (t < x → zPolySgnReal P x = zPolySgnReal (zPolyDeriv P) t) := by
  obtain ⟨qt0, ht0⟩ := creal_approx_rat t 0
  let B : Rat := qt0.abs + 3
  have hB0 : 0 ≤ B := by dsimp [B]; unfold Rat.abs; split <;> grind
  have htB : CReal.ofRat (-(B - 1)) ≤ t ∧ t ≤ CReal.ofRat (B - 1) := by
    rw [twoPowInv_zero_m, CReal.ofRat_neg] at ht0
    have h1 : -(B - 1) ≤ qt0 - 1 := by dsimp [B]; unfold Rat.abs; split <;> grind
    have h2 : qt0 + 1 ≤ B - 1 := by dsimp [B]; unfold Rat.abs; split <;> grind
    have c1 := (CReal.ofRat_le_iff _ _).mpr h1; have c2 := (CReal.ofRat_le_iff _ _).mpr h2
    rw [CReal.ofRat_sub] at c1; rw [CReal.ofRat_add] at c2
    exact ⟨by grind, by grind⟩
  obtain ⟨M, hM0, hLipD⟩ := evalZPolyC_real_lipschitz (zPolyDeriv P) B hB0
  have hdNe : (evalZPolyC (zPolyDeriv P) (t, 0)).1 ≠ 0 := fun h0 =>
    hderiv (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
  have habsD : (0 : CReal) < cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by
    unfold cRealAbs; split <;> grind
  let M1 : CReal := CReal.ofRat M + 1
  have hM1 : (0 : CReal) < M1 := by
    have : (0 : CReal) ≤ CReal.ofRat M := (CReal.ofRat_le_iff 0 M).mpr hM0
    have := CReal.zero_lt_one; dsimp [M1]; grind
  have hM1inv : (0 : CReal) < M1⁻¹ := by
    apply Classical.byContradiction; intro hnot
    have := CReal.mul_le_mul_of_nonneg_right (show M1⁻¹ ≤ 0 by grind) (by grind : (0 : CReal) ≤ M1)
    rw [CReal.inv_mul_cancel (by grind), CReal.zero_mul] at this
    have := CReal.zero_lt_one; grind
  let δ0 := cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 * M1⁻¹
  have hδ0 : 0 < δ0 := cReal_mul_pos habsD hM1inv
  let δ := cRealMin δ0 1
  obtain ⟨hδle0, hδle1, hδEq⟩ := cRealMin_spec δ0 1
  have hδPos : 0 < δ := by
    dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδ0; exact CReal.zero_lt_one
  refine ⟨δ, hδPos, fun x hx1 hx2 => ?_⟩
  have hdivSign :
      (0 < (evalZPolyC (zPolyDeriv P) (t, 0)).1 → 0 < (polyDivDiff P (x, 0) (t, 0)).1) ∧
      ((evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 → (polyDivDiff P (x, 0) (t, 0)).1 < 0) := by
    have hxt : cRealAbs (x - t) < δ0 := by
      have : cRealAbs (x - t) < δ := by unfold cRealAbs; split <;> grind
      grind
    let δ' : CReal := CReal.ofRat (1 / 2) * (cRealAbs (x - t) + δ0)
    have hxt_lt : cRealAbs (x - t) < δ' ∧ δ' < δ0 := cReal_half_between hxt
    let δ'' := cRealMin δ' 1
    obtain ⟨hδ''le', hδ''le1, hδ''Eq⟩ := cRealMin_spec δ' 1
    have hδ'' : cRealAbs (x - t) < δ'' ∧ δ'' ≤ 1 ∧ δ'' < δ0 := by
      have hxt1 : cRealAbs (x - t) < 1 := by
        have : cRealAbs (x - t) < δ := by unfold cRealAbs; split <;> grind
        grind
      refine ⟨?_, hδ''le1, by grind⟩
      dsimp only [δ'']; rcases hδ''Eq with h | h <;> rw [h]; exact hxt_lt.1; exact hxt1
    let radD' : CReal := CReal.ofRat M * δ''
    have hradLt' : radD' < cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by
      have h1 := CReal.mul_le_mul_of_nonneg_right
        (show CReal.ofRat M ≤ M1 by dsimp [M1]; have := CReal.zero_lt_one; grind)
        (by have := cRealAbs_nonneg (x - t); grind : (0 : CReal) ≤ δ'')
      have h2 := CReal.mul_lt_mul_of_pos_left hδ''.2.2 hM1
      have h3 : M1 * δ0 = cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by
        dsimp [δ0]
        have : M1 * (cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 * M1⁻¹) =
            cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 * (M1⁻¹ * M1) := by grind
        rw [this, CReal.inv_mul_cancel (by grind), CReal.mul_one]
      dsimp [radD']; rw [h3] at h2; grind
    obtain ⟨qL2, hqL2a, hqL2b⟩ :=
      cReal_exists_rat_between (show (evalZPolyC (zPolyDeriv P) (t, 0)).1 -
        cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 <
        (evalZPolyC (zPolyDeriv P) (t, 0)).1 - radD' by grind)
    obtain ⟨qH2, hqH2a, hqH2b⟩ :=
      cReal_exists_rat_between (show (evalZPolyC (zPolyDeriv P) (t, 0)).1 +
        radD' < (evalZPolyC (zPolyDeriv P) (t, 0)).1 +
        cRealAbs (evalZPolyC (zPolyDeriv P) (t, 0)).1 by grind)
    have hq2Lt : qL2 < qH2 := (CReal.ofRat_lt_iff _ _).mp (by
      have := CReal.mul_nonneg ((CReal.ofRat_le_iff 0 M).mpr hM0)
        (by have := cRealAbs_nonneg (x - t); grind : (0 : CReal) ≤ δ'')
      dsimp [radD'] at hqL2b hqH2a; grind)
    let bD2 : RatBall := ⟨(qL2 + qH2) / 2, (qH2 - qL2) / 2, by grind⟩
    let D2 : AcbVal := (.ball bD2, .ball (RatBall.point 0))
    let loXT := cRealMin x t
    let hiXT := cRealMax x t
    obtain ⟨hloX, hloT, hloEq⟩ := cRealMin_spec x t
    obtain ⟨hhiX, hhiT, hhiEq⟩ := cRealMax_spec x t
    have hMinLt : t - δ'' < loXT := by
      dsimp only [loXT]; rcases hloEq with h | h <;> rw [h]
      · unfold cRealAbs at hδ''; split at hδ'' <;> grind
      · have := cRealAbs_nonneg (x - t); grind
    have hMaxLt : hiXT < t + δ'' := by
      dsimp only [hiXT]; rcases hhiEq with h | h <;> rw [h]
      · unfold cRealAbs at hδ''; split at hδ'' <;> grind
      · have := cRealAbs_nonneg (x - t); grind
    obtain ⟨aQ, haQ1, haQ2⟩ := cReal_exists_rat_between hMinLt
    obtain ⟨bQ, hbQ1, hbQ2⟩ := cReal_exists_rat_between hMaxLt
    have habQ : aQ < bQ := (CReal.ofRat_lt_iff _ _).mp (by grind)
    let box : AcbVal := (.ball ⟨(aQ + bQ) / 2, (bQ - aQ) / 2, by grind⟩, .ball (RatBall.point 0))
    have hboxD : ∀ u : CComplex, box.contains u → D2.contains (evalZPolyComplex (zPolyDeriv P) u) :=
      by
      intro u hu
      have hu2 : u.2 = 0 := by
        have h1 := hu.2.1; have h2 := hu.2.2
        change CReal.ofRat (0 - 0) ≤ u.2 at h1; change u.2 ≤ CReal.ofRat (0 + 0) at h2; grind
      have huEq : u = (u.1, 0) := Prod.ext rfl hu2
      rw [huEq, ← evalZPolyC_eq_evalZPolyComplex]
      have hu1Lo : CReal.ofRat aQ ≤ u.1 := by
        have h1 := hu.1.1; dsimp [box] at h1
        have heq : (aQ + bQ) / 2 - (bQ - aQ) / 2 = aQ := by grind
        rwa [heq] at h1
      have hu1Hi : u.1 ≤ CReal.ofRat bQ := by
        have h2 := hu.1.2; dsimp [box] at h2
        have heq : (aQ + bQ) / 2 + (bQ - aQ) / 2 = bQ := by grind
        rwa [heq] at h2
      have huB : CReal.ofRat (-B) ≤ u.1 ∧ u.1 ≤ CReal.ofRat B := by
        rw [CReal.ofRat_neg, CReal.ofRat_sub] at htB; rw [CReal.ofRat_neg]; exact ⟨by grind,
          by grind⟩
      have htB' : CReal.ofRat (-B) ≤ t ∧ t ≤ CReal.ofRat B := by
        rw [CReal.ofRat_neg, CReal.ofRat_sub] at htB; rw [CReal.ofRat_neg]; exact ⟨by grind,
          by grind⟩
      have hlp := hLipD u.1 t huB.1 huB.2 htB'.1 htB'.2
      have hut : cRealAbs (u.1 - t) ≤ δ'' := by unfold cRealAbs; split <;> grind
      have hMle := CReal.mul_le_mul_of_nonneg_left hut ((CReal.ofRat_le_iff 0 M).mpr hM0)
      have hbd : cRealAbs ((evalZPolyC (zPolyDeriv P) (u.1, 0)).1 -
          (evalZPolyC (zPolyDeriv P) (t, 0)).1) ≤ radD' := CReal.le_trans hlp hMle
      constructor
      · dsimp [D2, bD2]
        have e1 : (qL2 + qH2) / 2 - (qH2 - qL2) / 2 = qL2 := by grind
        have e2 : (qL2 + qH2) / 2 + (qH2 - qL2) / 2 = qH2 := by grind
        constructor
        · rw [e1]; unfold cRealAbs at hbd; split at hbd <;> grind
        · rw [e2]; unfold cRealAbs at hbd; split at hbd <;> grind
      · rw [evalZPolyC_real_im_zero]; exact ArbVal.contains_point 0
    have hxIn : box.contains (x, 0) := by
      refine ⟨⟨?_, ?_⟩, ArbVal.contains_point 0⟩ <;> dsimp [box]
      · rw [show (aQ + bQ) / 2 - (bQ - aQ) / 2 = aQ by grind]; grind
      · rw [show (aQ + bQ) / 2 + (bQ - aQ) / 2 = bQ by grind]; grind
    have htIn : box.contains (t, 0) := by
      refine ⟨⟨?_, ?_⟩, ArbVal.contains_point 0⟩ <;> dsimp [box]
      · rw [show (aQ + bQ) / 2 - (bQ - aQ) / 2 = aQ by grind]; grind
      · rw [show (aQ + bQ) / 2 + (bQ - aQ) / 2 = bQ by grind]; grind
    have hdivIn := any_deriv_encl_contains_divDiff P hxIn htIn hboxD
    have hdivLo := hdivIn.1.1; have hdivHi := hdivIn.1.2
    dsimp [D2, bD2] at hdivLo hdivHi
    rw [show (qL2 + qH2) / 2 - (qH2 - qL2) / 2 = qL2 by grind] at hdivLo
    rw [show (qL2 + qH2) / 2 + (qH2 - qL2) / 2 = qH2 by grind] at hdivHi
    constructor
    · intro hpos
      have habsEq :=
        cRealAbs_eq_of_nonneg (by grind : (0 : CReal) ≤ (evalZPolyC (zPolyDeriv P) (t, 0)).1)
      rw [habsEq] at hqL2a; grind
    · intro hneg
      have habsEq := cRealAbs_eq_of_nonpos (by grind : (evalZPolyC (zPolyDeriv P) (t, 0)).1 ≤ 0)
      rw [habsEq] at hqH2b; grind
  have hdiff := evalZPolyComplex_sub_eq_mul_divDiff P (x, 0) (t, 0)
  have hfst := congrArg Prod.fst hdiff
  rw [← evalZPolyC_eq_evalZPolyComplex, ← evalZPolyC_eq_evalZPolyComplex, hroot] at hfst
  change (evalZPolyC P (x, 0)).1 - 0 =
    (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 - (0 - 0) * _ at hfst
  have hPx : (evalZPolyC P (x, 0)).1 = (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 := by grind
  constructor
  · intro hxt
    unfold zPolySgnReal; dsimp only; rw [hPx]
    rcases CReal.le_total 0 (evalZPolyC (zPolyDeriv P) (t, 0)).1 with hd | hd
    · have hdp : 0 < (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by grind
      have hdivP := hdivSign.1 hdp
      have hnegP : (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 < 0 := by
        have := cReal_mul_pos (show 0 < t - x by grind) hdivP; grind
      have hdn : ¬ (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
      simp [hdp, hdn, hnegP]
    · have hdn : (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
      have hdivN := hdivSign.2 hdn
      have hposP : 0 < (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 := by
        have :=
          cReal_mul_pos (show 0 < t - x by grind) (show 0 < -(polyDivDiff P (x, 0) (t,
          0)).1 by grind)
        grind
      have hnotN : ¬ (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 < 0 := by grind
      simp [hdn, hposP, hnotN]
  · intro htx
    unfold zPolySgnReal; dsimp only; rw [hPx]
    rcases CReal.le_total 0 (evalZPolyC (zPolyDeriv P) (t, 0)).1 with hd | hd
    · have hdp : 0 < (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by grind
      have hdivP := hdivSign.1 hdp
      have hposP : 0 < (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 :=
        cReal_mul_pos (show 0 < x - t by grind) hdivP
      have hdn : ¬ (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
      have hnotN : ¬ (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 < 0 := by grind
      simp [hdp, hdn, hposP, hnotN]
    · have hdn : (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
      have hdivN := hdivSign.2 hdn
      have hnegP : (x - t) * (polyDivDiff P (x, 0) (t, 0)).1 < 0 := by
        have :=
          cReal_mul_pos (show 0 < x - t by grind) (show 0 < -(polyDivDiff P (x, 0) (t,
          0)).1 by grind)
        grind
      simp [hdn, hnegP]

private theorem sturm_local_jump {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (t : CReal) :
    ∃ δ : CReal, 0 < δ ∧
      ∀ x y : CReal, t - δ < x → x < t → t < y → y < t + δ →
        (evalZPolyC P (t, 0) ≠ (0, 0) →
          sturmVarReal S x = sturmVarReal S t ∧ sturmVarReal S y = sturmVarReal S t) ∧
        (evalZPolyC P (t, 0) = (0, 0) →
          sturmVarReal S x = sturmVarReal S y + 1) := by
  have ⟨hnoAdj, hlastNz⟩ := sturmChain_no_common_and_last_nz hS hSimp t
  obtain ⟨hS2, hS0, hS1, _, hStep, _⟩ := hS
  have heq0 : S[0]'(by omega) = P := by
    have := List.getElem?_eq_getElem (by omega : 0 < S.length) (l := S)
    rw [hS0] at this; exact Option.some.inj this.symm
  have heq1 : S[1]'(by omega) = zPolyDeriv P := by
    have := List.getElem?_eq_getElem (by omega : 1 < S.length) (l := S)
    rw [hS1] at this; exact Option.some.inj this.symm
  have hexAll : ∀ (L : List FmpzPoly),
      ∃ δ : CReal, 0 < δ ∧ ∀ Q ∈ L, evalZPolyC Q (t, 0) ≠ (0, 0) →
        ∀ u : CReal, t - δ < u → u < t + δ → zPolySgnReal Q u = zPolySgnReal Q t := by
    intro L; induction L with
    | nil => exact ⟨1, CReal.zero_lt_one, fun _ h => absurd h (by simp)⟩
    | cons Q Qs ih =>
      obtain ⟨δ1, hδ1, h1⟩ := ih
      by_cases hQ : evalZPolyC Q (t, 0) = (0, 0)
      · refine ⟨δ1, hδ1, fun R hR hRnz u hu1 hu2 => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · exact absurd hQ hRnz
        · exact h1 R hmem hRnz u hu1 hu2
      · obtain ⟨δ2, hδ2, h2⟩ := evalZPolyC_real_near_nonzero hQ
        let δ := cRealMin δ1 δ2
        obtain ⟨hle1, hle2, hδEq⟩ := cRealMin_spec δ1 δ2
        have hδ : 0 < δ := by
          dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδ1; exact hδ2
        refine ⟨δ, hδ, fun R hR hRnz u hu1 hu2 => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · exact h2 u (by grind) (by grind)
        · exact h1 R hmem hRnz u (by grind) (by grind)
  obtain ⟨δA, hδA, hA⟩ := hexAll S
  have hexRoot : ∃ δB : CReal, 0 < δB ∧ (evalZPolyC P (t, 0) = (0, 0) →
      ∀ u : CReal, t - δB < u → u < t + δB →
        (u < t → zPolySgnReal P u = -zPolySgnReal (zPolyDeriv P) t) ∧
        (t < u → zPolySgnReal P u = zPolySgnReal (zPolyDeriv P) t)) := by
    by_cases hr : evalZPolyC P (t, 0) = (0, 0)
    · obtain ⟨δB, hδB, hB⟩ := evalZPolyC_real_near_simple_root hr (hSimp (t, 0) hr)
      exact ⟨δB, hδB, fun _ => hB⟩
    · exact ⟨1, CReal.zero_lt_one, fun h => absurd h hr⟩
  obtain ⟨δB, hδB, hB⟩ := hexRoot
  let δ := cRealMin δA δB
  obtain ⟨hδleA, hδleB, hδEq⟩ := cRealMin_spec δA δB
  have hδ : 0 < δ := by dsimp only [δ]; rcases hδEq with h | h <;> rw [h]; exact hδA; exact hδB
  refine ⟨δ, hδ, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have hoppAt : ∀ (k : Nat) (hk : k < S.length),
      (hpos : 0 < k) → evalZPolyC (S[k]'hk) (t, 0) = (0, 0) →
      ∃ hltL : k + 1 < S.length,
      ∃ a : Int, (a = -1 ∨ a = 1) ∧
        zPolySgnReal (S[k - 1]'(by omega)) t = a ∧
        zPolySgnReal (S[k + 1]'hltL) t = -a ∧
        evalZPolyC (S[k - 1]'(by omega)) (t, 0) ≠ (0, 0) ∧
        evalZPolyC (S[k + 1]'hltL) (t, 0) ≠ (0, 0) := by
    intro k hk hpos hk0
    have hltL : k + 1 < S.length := by
      by_cases heq : k = S.length - 1
      · subst heq; exact absurd hk0 (hlastNz hk)
      · omega
    have hprevNz : evalZPolyC (S[k - 1]'(by omega)) (t, 0) ≠ (0, 0) := fun hp0 =>
      hnoAdj (k - 1) (by omega) ⟨hp0, by simpa [show k - 1 + 1 = k by omega] using hk0⟩
    have hnextNz : evalZPolyC (S[k + 1]'hltL) (t, 0) ≠ (0, 0) := fun hn0 =>
      hnoAdj k hltL ⟨hk0, hn0⟩
    obtain ⟨Q, c, hc, hrel⟩ := hStep (k - 1) (by omega)
    have hev := congrArg (fun p => evalQPolyC p (t, 0)) hrel
    rw [evalQPolyC_ofZPoly_one, evalQPolyC_sub, evalQPolyC_mul, evalQPolyC_scale,
      evalQPolyC_ofZPoly_one, evalQPolyC_ofZPoly_one] at hev
    have hi1 : k - 1 + 1 = k := by omega
    have hi2 : k - 1 + 2 = k + 1 := by omega
    simp only [hi1, hi2] at hev
    rw [hk0] at hev
    have hfst := congrArg Prod.fst hev
    change (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 =
      ((evalQPolyC Q (t, 0)).1 * 0 - (evalQPolyC Q (t, 0)).2 * 0) -
      (CReal.ofRat c * (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 - 0 * _) at hfst
    have hrelR : (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 =
        -(CReal.ofRat c * (evalZPolyC (S[k + 1]'hltL) (t, 0)).1) := by grind
    have hprevR : (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 ≠ 0 := fun h0 =>
      hprevNz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
    have hcPos : (0 : CReal) < CReal.ofRat c := (CReal.ofRat_lt_iff 0 c).mpr hc
    refine ⟨hltL, zPolySgnReal (S[k - 1]'(by omega)) t, ?_, rfl, ?_, hprevNz, hnextNz⟩
    · unfold zPolySgnReal; dsimp only
      rcases CReal.le_total 0 (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 with h | h
      · have hp : 0 < (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 := by grind
        have hn : ¬ (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 < 0 := by grind
        simp [hp, hn]
      · have hn : (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 < 0 := by grind
        simp [hn]
    · unfold zPolySgnReal; dsimp only
      rcases CReal.le_total 0 (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 with h | h
      · have hnextR : (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 ≠ 0 := fun h0 =>
          hnextNz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
        have hp : 0 < (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 := by grind
        have hprevNeg : (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 < 0 := by
          have := cReal_mul_pos hcPos hp; grind
        have hnotN : ¬ (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 < 0 := by grind
        simp [hp, hnotN, hprevNeg]
      · have hnextR : (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 ≠ 0 := fun h0 =>
          hnextNz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
        have hn : (evalZPolyC (S[k + 1]'hltL) (t, 0)).1 < 0 := by grind
        have hprevPos : 0 < (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 := by
          have :=
            cReal_mul_pos hcPos (show 0 < -(evalZPolyC (S[k + 1]'hltL) (t, 0)).1 by grind); grind
        have hnotP : ¬ (evalZPolyC (S[k - 1]'(by omega)) (t, 0)).1 < 0 := by grind
        simp [hn, hprevPos, hnotP]
  constructor
  · intro hpNz
    have hmatch : ∀ u : CReal, t - δ < u → u < t + δ → sturmVarReal S u = sturmVarReal S t := by
      intro u hu1 hu2
      unfold sturmVarReal
      apply sturmVarAux_congr_opp S.length 0 _ _ (by simp) (by simp)
        (fun _ hv => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hv; exact zPolySgnReal_values Q u)
        (fun _ hv => by obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hv; exact zPolySgnReal_values Q t)
      intro i hi1 hi2
      simp only [List.length_map] at hi1 hi2
      simp only [List.getElem_map]
      by_cases hi0 : evalZPolyC (S[i]'hi1) (t, 0) = (0, 0)
      · have hpos : 0 < i := by
          by_cases iz : i = 0
          · subst iz; rw [heq0] at hi0; exact absurd hi0 hpNz
          · omega
        obtain ⟨hltL, a, ha, haL, haR, hprevNz, hnextNz⟩ := hoppAt i hi1 hpos hi0
        have hpU := hA (S[i - 1]'(by omega)) (List.getElem_mem _) hprevNz u (by grind) (by grind)
        have hnU := hA (S[i + 1]'hltL) (List.getElem_mem _) hnextNz u (by grind) (by grind)
        exact Or.inr ⟨hpos, by simp [hltL], a, ha, by simp [hpU, haL], by simp [haL],
          by simp [hnU, haR], by simp [haR]⟩
      · exact Or.inl (hA (S[i]'hi1) (List.getElem_mem _) hi0 u (by grind) (by grind))
    exact ⟨hmatch x hx1 (by grind), hmatch y (by grind) hy2⟩
  · intro hp0
    have hScons : ∃ sr2 : List FmpzPoly, S = P :: zPolyDeriv P :: sr2 := by
      cases hSc : S with
      | nil => rw [hSc] at hS2; simp at hS2
      | cons s0 sr =>
        cases sr with
        | nil => rw [hSc] at hS2; simp at hS2
        | cons s1 sr2 =>
          have hs0 : s0 = P := by
            have h0 : S[0]? = some s0 := by rw [hSc]; rfl
            exact Option.some.inj (h0.symm.trans hS0)
          have hs1 : s1 = zPolyDeriv P := by
            have h1 : S[1]? = some s1 := by rw [hSc]; rfl
            exact Option.some.inj (h1.symm.trans hS1)
          exact ⟨sr2, by rw [hs0, hs1]⟩
    obtain ⟨sr2, hSc⟩ := hScons
    have hgetSr : ∀ (k : Nat) (hk : k < sr2.length) (hkS : k + 2 < S.length),
        S[k + 2]'hkS = sr2[k]'hk := by
      intro k hk hkS
      have h1 : S[k + 2]? = some (S[k + 2]'hkS) := List.getElem?_eq_getElem hkS
      have h2 : S[k + 2]? = sr2[k]? := by rw [hSc]; rfl
      have h3 : sr2[k]? = some (sr2[k]'hk) := List.getElem?_eq_getElem hk
      exact Option.some.inj (h1.symm.trans (h2.trans h3))
    have hpx : zPolySgnReal P x = -zPolySgnReal (zPolyDeriv P) t :=
      (hB hp0 x (by grind) (by grind)).1 hx2
    have hpy : zPolySgnReal P y = zPolySgnReal (zPolyDeriv P) t :=
      (hB hp0 y (by grind) (by grind)).2 hy1
    have hdNz : evalZPolyC (zPolyDeriv P) (t, 0) ≠ (0, 0) := hSimp (t, 0) hp0
    have hdx : zPolySgnReal (zPolyDeriv P) x = zPolySgnReal (zPolyDeriv P) t :=
      hA (zPolyDeriv P) (by rw [hSc]; simp) hdNz x (by grind) (by grind)
    have hdy : zPolySgnReal (zPolyDeriv P) y = zPolySgnReal (zPolyDeriv P) t :=
      hA (zPolyDeriv P) (by rw [hSc]; simp) hdNz y (by grind) (by grind)
    have hdSgn : zPolySgnReal (zPolyDeriv P) t = -1 ∨ zPolySgnReal (zPolyDeriv P) t = 1 := by
      have hdR : (evalZPolyC (zPolyDeriv P) (t, 0)).1 ≠ 0 := fun h0 =>
        hdNz (Prod.ext h0 (evalZPolyC_real_im_zero _ t))
      unfold zPolySgnReal; dsimp only
      rcases CReal.le_total 0 (evalZPolyC (zPolyDeriv P) (t, 0)).1 with h | h
      · have hp : 0 < (evalZPolyC (zPolyDeriv P) (t, 0)).1 := by grind
        have hn : ¬ (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
        simp [hp, hn]
      · have hn : (evalZPolyC (zPolyDeriv P) (t, 0)).1 < 0 := by grind
        simp [hn]
    let sgnD := zPolySgnReal (zPolyDeriv P) t
    have hsgnNz : sgnD ≠ 0 := by rcases hdSgn with h | h <;> dsimp [sgnD] <;> omega
    have hnsgnNz : -sgnD ≠ 0 := by omega
    have hneOpp : sgnD ≠ -sgnD := by omega
    unfold sturmVarReal
    rw [hSc]
    simp only [List.map_cons, hpx, hpy, hdx, hdy]
    change sturmVarAux 0 ((-sgnD) :: sgnD :: sr2.map fun Q => zPolySgnReal Q x) =
      sturmVarAux 0 (sgnD :: sgnD :: sr2.map fun Q => zPolySgnReal Q y) + 1
    simp only [sturmVarAux, hsgnNz, hnsgnNz, hneOpp, ↓reduceIte, ne_eq, not_false_eq_true,
      and_self, not_true_eq_false, and_false, Nat.zero_add]
    have htailEq : sturmVarAux sgnD (sr2.map fun Q => zPolySgnReal Q x) =
        sturmVarAux sgnD (sr2.map fun Q => zPolySgnReal Q y) := by
      have hbig : sturmVarAux 0 (sgnD :: sr2.map fun Q => zPolySgnReal Q x) =
          sturmVarAux 0 (sgnD :: sr2.map fun Q => zPolySgnReal Q y) := by
        apply sturmVarAux_congr_opp (sr2.length + 1) 0 _ _ (by simp) (by simp)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hm
            · rcases hdSgn with h | h <;> dsimp [sgnD] <;> simp [h]
            · obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hm; exact zPolySgnReal_values Q x)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hm
            · rcases hdSgn with h | h <;> dsimp [sgnD] <;> simp [h]
            · obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hm; exact zPolySgnReal_values Q y)
        intro i hi1 hi2
        simp only [List.length_cons, List.length_map] at hi1 hi2
        cases i with
        | zero => exact Or.inl rfl
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_map]
          have hjS : j + 2 < S.length := by rw [hSc]; simp; omega
          have hjEq : S[j + 2]'hjS = sr2[j]'(by omega) := hgetSr j (by omega) hjS
          by_cases hj0 : evalZPolyC (sr2[j]'(by omega)) (t, 0) = (0, 0)
          · obtain ⟨hltL, a, ha, haL, haR, hprevNz, hnextNz⟩ :=
              hoppAt (j + 2) hjS (by omega) (hjEq ▸ hj0)
            have hpX :=
              hA (S[j + 1]'(by omega)) (List.getElem_mem _) hprevNz x (by grind) (by grind)
            have hpY :=
              hA (S[j + 1]'(by omega)) (List.getElem_mem _) hprevNz y (by grind) (by grind)
            have hnX := hA (S[j + 3]'hltL) (List.getElem_mem _) hnextNz x (by grind) (by grind)
            have hnY := hA (S[j + 3]'hltL) (List.getElem_mem _) hnextNz y (by grind) (by grind)
            have hj3 : j + 1 < sr2.length := by rw [hSc] at hltL; simp at hltL; omega
            have hnextEq : S[j + 3]'hltL = sr2[j + 1]'hj3 := hgetSr (j + 1) hj3 hltL
            refine Or.inr ⟨by omega, by simp; omega, a, ha, ?_, ?_, ?_, ?_⟩
            · cases j with
              | zero =>
                have : S[1]'(by omega) = zPolyDeriv P := heq1
                rw [this] at haL; exact haL
              | succ j' =>
                have hprevEq : S[j' + 2]'(by omega) = sr2[j']'(by omega) :=
                  hgetSr j' (by omega) (by omega)
                simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map]
                rw [← hprevEq]; exact hpX.trans haL
            · cases j with
              | zero =>
                have : S[1]'(by omega) = zPolyDeriv P := heq1
                rw [this] at haL; exact haL
              | succ j' =>
                have hprevEq : S[j' + 2]'(by omega) = sr2[j']'(by omega) :=
                  hgetSr j' (by omega) (by omega)
                simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map]
                rw [← hprevEq]; exact hpY.trans haL
            · change zPolySgnReal (sr2[j + 1]'hj3) x = -a
              rw [← hnextEq]; exact hnX.trans haR
            · change zPolySgnReal (sr2[j + 1]'hj3) y = -a
              rw [← hnextEq]; exact hnY.trans haR
          · have hxEq :=
              hA (sr2[j]'(by omega)) (by rw [hSc]; simp [List.getElem_mem]) hj0 x (by grind)
              (by grind)
            have hyEq :=
              hA (sr2[j]'(by omega)) (by rw [hSc]; simp [List.getElem_mem]) hj0 y (by grind)
              (by grind)
            exact Or.inl (hxEq.trans hyEq.symm)
      simp only [sturmVarAux, hsgnNz, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
        Nat.zero_add] at hbig
      exact hbig
    rw [htailEq]; omega

private theorem sturm_var_const_no_zeros {S : List FmpzPoly} {u v : CReal} (huv : u < v)
    (hno : ∀ Q ∈ S, ∀ r : CReal, u ≤ r → r ≤ v → evalZPolyC Q (r, 0) ≠ (0, 0)) :
    sturmVarReal S u = sturmVarReal S v := by
  unfold sturmVarReal; congr 1
  apply List.map_congr_left; intro Q hQ
  exact zPolySgnReal_const_of_no_root huv (hno Q hQ)

private theorem sturm_var_step_between {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {u v : CReal} (huv : u < v)
    (hno : ∀ Q ∈ S, ∀ r : CReal, u < r → r < v → evalZPolyC Q (r, 0) ≠ (0, 0))
    (huP : evalZPolyC P (u, 0) ≠ (0, 0)) (hvP : evalZPolyC P (v, 0) ≠ (0, 0)) :
    sturmVarReal S u = sturmVarReal S v := by
  obtain ⟨δu, hδu, hLu⟩ := sturm_local_jump hS hSimp u
  obtain ⟨δv, hδv, hLv⟩ := sturm_local_jump hS hSimp v
  let m : CReal := CReal.ofRat (1 / 2) * (u + v)
  have hm : u < m ∧ m < v := cReal_half_between huv
  let uCap := cRealMin m (u + δu)
  let vCap := cRealMax m (v - δv)
  obtain ⟨huC1, huC2, huCEq⟩ := cRealMin_spec m (u + δu)
  obtain ⟨hvC1, hvC2, hvCEq⟩ := cRealMax_spec m (v - δv)
  let u1 := CReal.ofRat (1 / 2) * (u + uCap)
  let v1 := CReal.ofRat (1 / 2) * (vCap + v)
  have hu1 : u < u1 ∧ u1 < m ∧ u1 < u + δu := by
    have hlt : u < uCap := by dsimp only [uCap]; rcases huCEq with h | h <;> rw [h] <;> grind
    have h := cReal_half_between hlt; exact ⟨h.1, by grind, by grind⟩
  have hv1 : m < v1 ∧ v1 < v ∧ v - δv < v1 := by
    have hlt : vCap < v := by dsimp only [vCap]; rcases hvCEq with h | h <;> rw [h] <;> grind
    have h := cReal_half_between hlt; exact ⟨by grind, h.2, by grind⟩
  have huL := cReal_half_between (show u - δu < u by grind)
  have hvR := cReal_half_between (show v < v + δv by grind)
  have h1 : sturmVarReal S u1 = sturmVarReal S u :=
    ((hLu (CReal.ofRat (1 / 2) * ((u - δu) + u)) u1 huL.1 huL.2 hu1.1 hu1.2.2).1 huP).2
  have h2 : sturmVarReal S v1 = sturmVarReal S v :=
    ((hLv v1 (CReal.ofRat (1 / 2) * (v + (v + δv))) hv1.2.2 hv1.2.1 hvR.1 hvR.2).1 hvP).1
  have h3 : sturmVarReal S u1 = sturmVarReal S v1 :=
    sturm_var_const_no_zeros (by grind) fun Q hQ r hr1 hr2 => hno Q hQ r (by grind) (by grind)
  omega

/-- **Sturm's Exact Root-Counting Theorem:** for any valid Sturm chain `S` of a simple-root
polynomial `P` and any `a < b` with `P(a) ≠ 0`, `P(b) ≠ 0`, there exists a `Nodup` list `rs`
containing precisely the real roots of `P` in `(a, b)`, and `V(a) = V(b) + rs.length`. -/
theorem sturm_var_exact_roots {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0) :
    ∃ rs : List CReal, rs.Nodup ∧
      (∀ r : CReal, r ∈ rs ↔ CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ evalZPolyC P (r, 0) = (0, 0)) ∧
      sturmVarList S a = sturmVarList S b + rs.length := by
  have haC : evalZPolyC P (CReal.ofRat a, 0) ≠ (0, 0) := fun h0 => by
    rw [evalZPolyC_ofRat] at h0; exact ha (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hbC : evalZPolyC P (CReal.ofRat b, 0) ≠ (0, 0) := fun h0 => by
    rw [evalZPolyC_ofRat] at h0; exact hb (CReal.ofRat_inj.mp (congrArg Prod.fst h0))
  have hexCrit : ∀ L : List FmpzPoly, (∀ Q ∈ L, zPolyIsNormal Q ∧ Q ≠ []) →
      ∃ cs : List CReal, ∀ r : CReal, r ∈ cs ↔
        CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ ∃ Q ∈ L, evalZPolyC Q (r, 0) = (0, 0) := by
    intro L; induction L with
    | nil => exact fun _ =>
        ⟨[], fun r => ⟨fun h => absurd h (by simp), fun ⟨_, _, Q, hQ, _⟩ => absurd hQ (by simp)⟩⟩
    | cons Q Qs ih =>
      intro hL
      obtain ⟨hQn, hQne⟩ := hL Q (List.mem_cons_self ..)
      obtain ⟨rQ, _, hrQ⟩ := exists_all_real_roots_in Q hQn hQne (CReal.ofRat a) (CReal.ofRat b)
      obtain ⟨rQs, hrQs⟩ := ih fun R hR => hL R (List.mem_cons_of_mem Q hR)
      refine ⟨rQ ++ rQs, fun r => ?_⟩
      rw [List.mem_append, hrQ, hrQs]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, R, hR, h3⟩)
        · exact ⟨h1, h2, Q, List.mem_cons_self .., h3⟩
        · exact ⟨h1, h2, R, List.mem_cons_of_mem Q hR, h3⟩
      · rintro ⟨h1, h2, R, hR, h3⟩
        rcases List.mem_cons.mp hR with rfl | hmem
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, R, hmem, h3⟩
  obtain ⟨csRaw, hcsRaw⟩ := hexCrit S hS.2.2.2.1
  let ts := cRealSortDedup csRaw
  have htsSort : cRealStrictlySorted ts := (cRealSortDedup_spec csRaw).1
  have htsMem : ∀ r : CReal, r ∈ ts ↔
      CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ ∃ Q ∈ S, evalZPolyC Q (r, 0) = (0, 0) := fun r =>
    ((cRealSortDedup_spec csRaw).2 r).trans (hcsRaw r)
  have hPmemS : P ∈ S := by
    have h0 : 0 < S.length := by have := hS.1; omega
    have heq : S[0]'h0 = P := by
      have := List.getElem?_eq_getElem h0 (l := S); rw [hS.2.1] at this
      exact Option.some.inj this.symm
    exact heq ▸ List.getElem_mem h0
  let countP : List CReal → Nat := fun l =>
    haveI := Classical.propDecidable
    (l.filter fun r => decide (evalZPolyC P (r, 0) = (0, 0))).length
  have htele : ∀ (ts : List CReal) (u v : CReal),
      u < v → cRealStrictlySorted ts →
      (∀ r ∈ ts, u < r ∧ r < v) →
      (∀ Q ∈ S, ∀ r : CReal, u < r → r < v → evalZPolyC Q (r, 0) = (0, 0) → r ∈ ts) →
      evalZPolyC P (u, 0) ≠ (0, 0) → evalZPolyC P (v, 0) ≠ (0, 0) →
      sturmVarReal S u = sturmVarReal S v + countP ts := by
    intro ts; induction ts with
    | nil =>
      intro u v huv _ _ hall huP hvP
      have h0 : countP [] = 0 := rfl
      rw [h0, Nat.add_zero]
      exact sturm_var_step_between hS hSimp huv
        (fun Q hQ r h1 h2 hr0 => by have := hall Q hQ r h1 h2 hr0; simp at this) huP hvP
    | cons t rest ih =>
      intro u v huv hsort hbounds hall huP hvP
      have htB : u < t ∧ t < v := hbounds t (List.mem_cons_self ..)
      have hgtAll : ∀ (a0 : CReal) (l0 : List CReal),
          cRealStrictlySorted (a0 :: l0) → ∀ r ∈ l0, a0 < r := by
        intro a0 l0; induction l0 generalizing a0 with
        | nil => intro _ _ h; simp at h
        | cons r0 rs ihr =>
          intro hs r hr
          obtain ⟨har0, hrs⟩ := hs
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact har0
          · have := ihr r0 hrs r hmem; grind
      have hrestGt : ∀ r ∈ rest, t < r := hgtAll t rest hsort
      let upper : CReal := rest.headD v
      have htu : t < upper ∧ upper ≤ v := by
        cases rest with
        | nil => exact ⟨htB.2, CReal.le_refl v⟩
        | cons t2 rs2 =>
          exact ⟨hsort.1, by have := (hbounds t2 (by simp)).2; grind⟩
      have hrestGeUpper : ∀ r ∈ rest, upper ≤ r := by
        cases rest with
        | nil => intro _ h; simp at h
        | cons t2 rs2 =>
          intro r hr; rcases List.mem_cons.mp hr with rfl | hm
          · exact CReal.le_refl _
          · have := hgtAll t2 rs2 hsort.2 r hm; grind
      obtain ⟨δt, hδt, hLt⟩ := sturm_local_jump hS hSimp t
      let lCap := cRealMax u (t - δt)
      let rCap := cRealMin (t + δt) upper
      obtain ⟨hl1, hl2, hlEq⟩ := cRealMax_spec u (t - δt)
      obtain ⟨hr1, hr2, hrEq⟩ := cRealMin_spec (t + δt) upper
      let xL := CReal.ofRat (1 / 2) * (lCap + t)
      let xR := CReal.ofRat (1 / 2) * (t + rCap)
      have hxL : u < xL ∧ t - δt < xL ∧ xL < t := by
        have hlt : lCap < t := by dsimp only [lCap]; rcases hlEq with h | h <;> rw [h] <;> grind
        have h := cReal_half_between hlt; exact ⟨by grind, by grind, h.2⟩
      have hxR : t < xR ∧ xR < upper ∧ xR < t + δt := by
        have hlt : t < rCap := by dsimp only [rCap]; rcases hrEq with h | h <;> rw [h] <;> grind
        have h := cReal_half_between hlt; exact ⟨h.1, by grind, by grind⟩
      have hnoU : ∀ Q ∈ S, ∀ r : CReal, u < r → r < xL → evalZPolyC Q (r, 0) ≠ (0, 0) := by
        intro Q hQ r hr1 hr2 hr0
        have hmem := hall Q hQ r hr1 (by grind) hr0
        rcases List.mem_cons.mp hmem with rfl | hmr
        · grind
        · have := hrestGt r hmr; grind
      have hnoX : ∀ Q ∈ S, evalZPolyC Q (xL, 0) ≠ (0, 0) ∧ evalZPolyC Q (xR, 0) ≠ (0, 0) := by
        intro Q hQ; constructor
        · intro hr0
          rcases List.mem_cons.mp (hall Q hQ xL hxL.1 (by grind) hr0) with heq | hmr
          · grind
          · have := hrestGt xL hmr; grind
        · intro hr0
          rcases List.mem_cons.mp (hall Q hQ xR (by grind) (by grind) hr0) with heq | hmr
          · grind
          · have := hrestGeUpper xR hmr; grind
      have hstepL : sturmVarReal S u = sturmVarReal S xL :=
        sturm_var_step_between hS hSimp hxL.1 hnoU huP (hnoX P hPmemS).1
      have hrestSort : cRealStrictlySorted rest := by
        cases hrc : rest with | nil => trivial | cons _ _ => rw [hrc] at hsort; exact hsort.2
      have hrestBounds : ∀ r ∈ rest, xR < r ∧ r < v := fun r hr =>
        ⟨by have := hrestGeUpper r hr; grind, (hbounds r (List.mem_cons_of_mem t hr)).2⟩
      have hrestAll : ∀ Q ∈ S, ∀ r : CReal, xR < r → r < v →
          evalZPolyC Q (r, 0) = (0, 0) → r ∈ rest := by
        intro Q hQ r hr1 hr2 hr0
        rcases List.mem_cons.mp (hall Q hQ r (by grind) hr2 hr0) with rfl | hmr
        · grind
        · exact hmr
      have hstepR := ih xR v (by grind) hrestSort hrestBounds hrestAll (hnoX P hPmemS).2 hvP
      have hjump := hLt xL xR hxL.2.1 hxL.2.2 hxR.1 hxR.2.2
      by_cases htP : evalZPolyC P (t, 0) = (0, 0)
      · have hJ := hjump.2 htP
        have hcEq : countP (t :: rest) = countP rest + 1 := by
          dsimp [countP]; simp [htP]
        rw [hstepL, hJ, hstepR, hcEq]; omega
      · have hJ := hjump.1 htP
        have hcEq : countP (t :: rest) = countP rest := by
          dsimp [countP]; simp [htP]
        rw [hstepL, hJ.1, ← hJ.2, hstepR, hcEq]
  have heqTotal := htele ts (CReal.ofRat a) (CReal.ofRat b)
    ((CReal.ofRat_lt_iff a b).mpr hab) htsSort
    (fun r hr => ⟨(htsMem r).mp hr |>.1, (htsMem r).mp hr |>.2.1⟩)
    (fun Q hQ r h1 h2 h0 => (htsMem r).mpr ⟨h1, h2, Q, hQ, h0⟩) haC hbC
  rw [sturmVarReal_ofRat, sturmVarReal_ofRat] at heqTotal
  let rootsP : List CReal :=
    haveI := Classical.propDecidable
    ts.filter fun r => decide (evalZPolyC P (r, 0) = (0, 0))
  have htsNd : ts.Nodup := by
    have haux : ∀ l : List CReal, cRealStrictlySorted l → l.Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hs
        have hgt : ∀ y ∈ xs, x < y := by
          clear ih; induction xs generalizing x with
          | nil => intro _ h; simp at h
          | cons z zs ihz =>
            intro y hy; obtain ⟨hxz, hzs⟩ := hs
            rcases List.mem_cons.mp hy with rfl | hm
            · exact hxz
            · have := ihz z hzs y hm; grind
        refine List.nodup_cons.mpr ⟨fun hm => by have := hgt x hm; grind, ?_⟩
        cases hxs : xs with
        | nil => exact List.nodup_nil
        | cons _ _ => rw [hxs] at hs; exact hxs ▸ ih (hxs.symm ▸ hs.2)
    exact haux ts htsSort
  have hndP : rootsP.Nodup := by
    have hfilt : ∀ (p : CReal → Bool) (l : List CReal), l.Nodup → (l.filter p).Nodup := by
      intro p l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
        simp only [List.filter_cons]
        cases p x with
        | false => exact ih hxs
        | true => exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
    exact hfilt _ ts htsNd
  refine ⟨rootsP, hndP, fun r => ?_, heqTotal⟩
  dsimp [rootsP]; rw [List.mem_filter]
  constructor
  · rintro ⟨hrTs, hrDec⟩
    have hr0 : evalZPolyC P (r, 0) = (0, 0) := by simpa using hrDec
    exact ⟨(htsMem r).mp hrTs |>.1, (htsMem r).mp hrTs |>.2.1, hr0⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(htsMem r).mpr ⟨h1, h2, P, hPmemS, h3⟩, by simp [h3]⟩

/-- **Sturm's Theorem (Upper Bound Form):** every `Nodup` list of real roots of `P` in `(a, b)`
has length `≤ V(a) - V(b)`. -/
theorem sturm_var_diff_ge_card_roots {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0)
    {rs : List CReal} (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, CReal.ofRat a < r ∧ r < CReal.ofRat b ∧ evalZPolyC P (r, 0) = (0, 0)) :
    rs.length ≤ sturmVarList S a - sturmVarList S b := by
  obtain ⟨rootsP, _, hmem, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  have hle : rs.length ≤ rootsP.length := list_nodup_card_le rs rootsP hnd
    (fun r hr => (hmem r).mpr (hroots r hr))
  omega

/-- **Sturm Variation Monotonicity:** for `a < b` with `P(a) ≠ 0`, `P(b) ≠ 0`, `V(b) ≤ V(a)`. -/
theorem sturm_var_mono {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P)
    {a b : Rat} (hab : a < b)
    (ha : evalZPoly P a ≠ 0) (hb : evalZPoly P b ≠ 0) :
    sturmVarList S b ≤ sturmVarList S a := by
  obtain ⟨_, _, _, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  omega

private theorem exists_all_real_roots (P : FmpzPoly) (hn : zPolyIsNormal P) (hne : P ≠ []) :
    ∃ rs : List CReal, rs.Nodup ∧
      ∀ r : CReal, r ∈ rs ↔ evalZPolyC P (r, 0) = (0, 0) := by
  have hbound : ∀ l : List CReal, l.Nodup →
      (∀ r ∈ l, evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ P.length - 1 := by
    intro l hnd hl
    let zs : List CComplex := l.map fun r => (r, 0)
    have hznd : zs.Nodup := by
      dsimp [zs]; clear hl; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
          have hxy : y = x := congrArg Prod.fst heq
          exact hx (hxy ▸ hy), ih hxs⟩
    have hzr : ∀ z ∈ zs, evalZPolyC P z = (0, 0) := by
      intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz; exact hl r hr
    simpa [zs] using evalZPolyC_root_count_le_deg hn hne hznd hzr
  suffices h : ∀ n : Nat,
      (∀ l : List CReal, l.Nodup → (∀ r ∈ l, evalZPolyC P (r, 0) = (0, 0)) → l.length ≤ n) →
      ∃ rs : List CReal, rs.Nodup ∧ ∀ r : CReal, r ∈ rs ↔ evalZPolyC P (r, 0) = (0, 0) from
    h (P.length - 1) hbound
  intro n; induction n with
  | zero =>
    intro h0; refine ⟨[], List.nodup_nil, fun r => ⟨fun h => absurd h (by simp), fun hr => ?_⟩⟩
    have := h0 [r] (by simp) (by intro x hx; simp at hx; subst hx; exact hr)
    simp at this
  | succ k ih =>
    intro hk
    by_cases hex : ∃ l : List CReal, l.Nodup ∧
        (∀ r ∈ l, evalZPolyC P (r, 0) = (0, 0)) ∧ l.length = k + 1
    · obtain ⟨l, hnd, hl, hlen⟩ := hex
      refine ⟨l, hnd, fun r => ⟨hl r, fun hr => ?_⟩⟩
      apply Classical.byContradiction; intro hnot
      have hle := hk (r :: l) (List.nodup_cons.mpr ⟨hnot, hnd⟩) (by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hl x hm)
      simp only [List.length_cons, hlen] at hle; omega
    · apply ih; intro l hnd hl
      have hle := hk l hnd hl
      have hneL : l.length ≠ k + 1 := fun heq => hex ⟨l, hnd, hl, heq⟩
      omega

private theorem exists_rat_gap_of_list : ∀ (rs : List CReal),
    ∃ δ : Rat, 0 < δ ∧ ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 < r2 → CReal.ofRat δ < r2 - r1
  | [] => ⟨1, by decide, fun _ h => absurd h (by simp)⟩
  | r :: rest => by
    obtain ⟨δ0, hδ0, hrest⟩ := exists_rat_gap_of_list rest
    have hexOne : ∀ (l : List CReal),
        ∃ d : Rat, 0 < d ∧ ∀ x ∈ l, (r < x → CReal.ofRat d < x - r) ∧
          (x < r → CReal.ofRat d < r - x) := by
      intro l; induction l with
      | nil => exact ⟨1, by decide, fun _ h => absurd h (by simp)⟩
      | cons y ys ih =>
        obtain ⟨dy, hdy, hys⟩ := ih
        by_cases hry : r < y
        · obtain ⟨q, hq1, hq2⟩ := cReal_exists_rat_between (show (0 : CReal) < y - r by grind)
          have hqPos : 0 < q :=
            (CReal.ofRat_lt_iff 0 q).mp (by change (0 : CReal) < CReal.ofRat q; exact hq1)
          let d1 : Rat := if q ≤ dy then q else dy
          refine ⟨d1, by dsimp [d1]; split <;> grind, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxm
          · refine ⟨fun _ => ?_, fun h => by grind⟩
            have hdle : d1 ≤ q := by dsimp [d1]; split <;> grind
            have hof : CReal.ofRat d1 ≤ CReal.ofRat q := (CReal.ofRat_le_iff _ _).mpr hdle
            grind
          · have hdle : d1 ≤ dy := by dsimp [d1]; split <;> grind
            have hof : CReal.ofRat d1 ≤ CReal.ofRat dy := (CReal.ofRat_le_iff _ _).mpr hdle
            exact ⟨fun h => by have := (hys x hxm).1 h; grind,
              fun h => by have := (hys x hxm).2 h; grind⟩
        · by_cases hyr : y < r
          · obtain ⟨q, hq1, hq2⟩ := cReal_exists_rat_between (show (0 : CReal) < r - y by grind)
            have hqPos : 0 < q :=
              (CReal.ofRat_lt_iff 0 q).mp (by change (0 : CReal) < CReal.ofRat q; exact hq1)
            let d1 : Rat := if q ≤ dy then q else dy
            refine ⟨d1, by dsimp [d1]; split <;> grind, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxm
            · refine ⟨fun h => by grind, fun _ => ?_⟩
              have hdle : d1 ≤ q := by dsimp [d1]; split <;> grind
              have hof : CReal.ofRat d1 ≤ CReal.ofRat q := (CReal.ofRat_le_iff _ _).mpr hdle
              grind
            · have hdle : d1 ≤ dy := by dsimp [d1]; split <;> grind
              have hof : CReal.ofRat d1 ≤ CReal.ofRat dy := (CReal.ofRat_le_iff _ _).mpr hdle
              exact ⟨fun h => by have := (hys x hxm).1 h; grind,
                fun h => by have := (hys x hxm).2 h; grind⟩
          · refine ⟨dy, hdy, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxm
            · exact ⟨fun h => absurd h hry, fun h => absurd h hyr⟩
            · exact hys x hxm
    obtain ⟨d1, hd1, hr1⟩ := hexOne rest
    let δ : Rat := if δ0 ≤ d1 then δ0 else d1
    have hδPos : 0 < δ := by dsimp [δ]; split <;> grind
    have hle0 : CReal.ofRat δ ≤ CReal.ofRat δ0 :=
      (CReal.ofRat_le_iff _ _).mpr (by dsimp [δ]; split <;> grind)
    have hle1 : CReal.ofRat δ ≤ CReal.ofRat d1 :=
      (CReal.ofRat_le_iff _ _).mpr (by dsimp [δ]; split <;> grind)
    refine ⟨δ, hδPos, fun a ha b hb hab => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · grind
    · have := (hr1 b hb').1 hab; grind
    · have := (hr1 a ha').2 hab; grind
    · have := hrest a ha' b hb' hab; grind

/-- **Sturm Minimum-Gap Theorem:** every squarefree polynomial `P` with Sturm chain `S` has a
positive rational lower bound `δ > 0` on the width of any interval `(a, b)` containing `≥ 2`
real roots (`2 ≤ V(a) - V(b)`). -/
theorem sturm_var_diff_ge_two_gap {S : List FmpzPoly} {P : FmpzPoly}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) :
    ∃ δ : Rat, 0 < δ ∧
      ∀ a b : Rat, a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
        2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a := by
  have hPmem : P ∈ S := by
    have h0 : 0 < S.length := by have := hS.1; omega
    have heq : S[0]'h0 = P := by
      have := List.getElem?_eq_getElem h0 (l := S); rw [hS.2.1] at this
      exact Option.some.inj this.symm
    exact heq ▸ List.getElem_mem h0
  obtain ⟨hPn, hPne⟩ := hS.2.2.2.1 P hPmem
  obtain ⟨allR, _, hallMem⟩ := exists_all_real_roots P hPn hPne
  obtain ⟨δ, hδ, hgap⟩ := exists_rat_gap_of_list allR
  refine ⟨δ, hδ, fun a b hab ha hb hge2 => ?_⟩
  obtain ⟨rs, hnd, hrsMem, heq⟩ := sturm_var_exact_roots hS hSimp hab ha hb
  have hlen2 : 2 ≤ rs.length := by omega
  match hrs : rs with
  | [] | [_] => simp at hlen2
  | r1 :: r2 :: _ =>
    have hne : r1 ≠ r2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hr1 := (hrsMem r1).mp (by simp)
    have hr2 := (hrsMem r2).mp (by simp)
    have h12 : CReal.ofRat δ < CReal.ofRat (b - a) := by
      rw [CReal.ofRat_sub]
      rcases CReal.le_total r1 r2 with hle | hle
      · have hlt : r1 < r2 := by grind
        have := hgap r1 ((hallMem r1).mpr hr1.2.2) r2 ((hallMem r2).mpr hr2.2.2) hlt
        grind
      · have hlt : r2 < r1 := by grind
        have := hgap r2 ((hallMem r2).mpr hr2.2.2) r1 ((hallMem r1).mpr hr1.2.2) hlt
        grind
    exact (CReal.ofRat_lt_iff δ (b - a)).mp h12

private theorem exists_rat_halving_bound (δ : Rat) (hδ : 0 < δ) (w : Rat) :
    ∃ n : Nat, w ≤ δ * ((2 ^ n : Nat) : Rat) := by
  obtain ⟨n, hn⟩ := exists_two_pow_ge_rat (w / δ)
  refine ⟨n, ?_⟩
  have h1 := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt hδ)
  have hne : δ ≠ 0 := fun h0 => by rw [h0] at hδ; exact Rat.lt_irrefl hδ
  have h2 : δ * (w / δ) = w := by rw [Rat.mul_comm, Rat.div_mul_cancel hne]
  rw [h2] at h1; exact h1

private theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt; exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

/-- Minimum number of halvings needed to shrink rational width `w` to `≤ δ`. -/
noncomputable def ratHalvingSteps (δ : Rat) (hδ : 0 < δ) (w : Rat) : Nat :=
  Classical.choose (nat_exists_min (fun n => w ≤ δ * ((2 ^ n : Nat) : Rat))
    (exists_rat_halving_bound δ hδ w))

private theorem ratHalvingSteps_spec (δ : Rat) (hδ : 0 < δ) (w : Rat) :
    w ≤ δ * ((2 ^ ratHalvingSteps δ hδ w : Nat) : Rat) ∧
    ∀ k, k < ratHalvingSteps δ hδ w → ¬ (w ≤ δ * ((2 ^ k : Nat) : Rat)) :=
  Classical.choose_spec (nat_exists_min (fun n => w ≤ δ * ((2 ^ n : Nat) : Rat))
    (exists_rat_halving_bound δ hδ w))

theorem ratHalvingSteps_mono (δ : Rat) (hδ : 0 < δ) {w1 w2 : Rat} (h : w1 ≤ w2) :
    ratHalvingSteps δ hδ w1 ≤ ratHalvingSteps δ hδ w2 := by
  apply Classical.byContradiction; intro hgt
  have hlt : ratHalvingSteps δ hδ w2 < ratHalvingSteps δ hδ w1 := by omega
  exact (ratHalvingSteps_spec δ hδ w1).2 _ hlt (Rat.le_trans h (ratHalvingSteps_spec δ hδ w2).1)

theorem ratHalvingSteps_half_lt (δ : Rat) (hδ : 0 < δ) {w1 w2 : Rat}
    (hgt : δ < w2) (hhalf : w1 ≤ w2 / 2) :
    ratHalvingSteps δ hδ w1 < ratHalvingSteps δ hδ w2 := by
  have hspec := (ratHalvingSteps_spec δ hδ w2).1
  cases hk : ratHalvingSteps δ hδ w2 with
  | zero =>
    rw [hk, show ((2 ^ 0 : Nat) : Rat) = 1 from rfl, Rat.mul_one] at hspec; grind
  | succ k' =>
    rw [hk] at hspec
    have hpow : ((2 ^ (k' + 1) : Nat) : Rat) = 2 * ((2 ^ k' : Nat) : Rat) := by
      rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
    rw [hpow] at hspec
    have hle1 : w1 ≤ δ * ((2 ^ k' : Nat) : Rat) := by grind
    apply Classical.byContradiction; intro hge
    have hlt : k' < ratHalvingSteps δ hδ w1 := by omega
    exact (ratHalvingSteps_spec δ hδ w1).2 k' hlt hle1

/-- **Sturm Real-Root Completeness Corollary:** if `found = V(-B) - V(B)` distinct real roots of
squarefree `P` have been isolated inside a Cauchy bound `B`, then EVERY real root of `P` is in
that list! -/
theorem sturm_roots_complete {S : List FmpzPoly} {P : FmpzPoly} {B : Int}
    (hS : IsSturmChain S P) (hSimp : ZPolySimpleRoots P) (hCauchy : IsCauchyBound P B)
    {rs : List CReal} (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, evalZPolyC P (r, 0) = (0, 0))
    (hlen : rs.length = sturmVarList S ((-B : Int) : Rat) - sturmVarList S (B : Rat)) :
    ∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) → r ∈ rs := by
  intro r hr
  have hltB : ((-B : Int) : Rat) < (B : Rat) :=
    Rat.intCast_lt_intCast.mpr (by have := hCauchy.1; omega)
  have hneNeg : evalZPoly P ((-B : Int) : Rat) ≠ 0 := fun h0 => by
    have hC : evalZPolyC P (CReal.ofRat ((-B : Int) : Rat), 0) = (0, 0) := by
      rw [evalZPolyC_ofRat, h0]; rfl
    have := (hCauchy.2 _ hC).1; grind
  have hnePos : evalZPoly P (B : Rat) ≠ 0 := fun h0 => by
    have hC : evalZPolyC P (CReal.ofRat (B : Rat), 0) = (0, 0) := by
      rw [evalZPolyC_ofRat, h0]; rfl
    have := (hCauchy.2 _ hC).2; grind
  apply Classical.byContradiction; intro hnot
  have hnd' : (r :: rs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hr' : ∀ x ∈ r :: rs, CReal.ofRat ((-B : Int) : Rat) < x ∧ x < CReal.ofRat (B : Rat) ∧
      evalZPolyC P (x, 0) = (0, 0) := by
    intro x hx
    have hx0 : evalZPolyC P (x, 0) = (0, 0) := by
      rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hroots x hm
    exact ⟨(hCauchy.2 x hx0).1, (hCauchy.2 x hx0).2, hx0⟩
  have hle := sturm_var_diff_ge_card_roots hS hSimp hltB hneNeg hnePos hnd' hr'
  simp only [List.length_cons, hlen] at hle; omega

/-! ## 4. Pigeonhole Root-Merge, Linear Real-Root Cert, & Permutation Preservation -/

/-- **Pigeonhole Real+Complex Merge Distinctness (`qqbar_roots_fmpq_poly`):**
combining a complete `Nodup` list of `nr` real roots with the `d - nr` kept entries of a complete
`Nodup` list of all `d` complex roots (where every dropped entry is certified real) yields `d`
pairwise-distinct complex roots exhausting all complex roots of `P`! -/
theorem qqbar_roots_merge_cert {P : FmpqPoly} {Psf : FmpzPoly}
    (hNorm : zPolyIsNormal Psf) (hNe : Psf ≠ [])
    (hEquiv : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    {realRoots allRoots keptRoots : List CComplex}
    (hRealNd : realRoots.Nodup)
    (hRealMem : ∀ z ∈ realRoots, evalQPolyC P z = (0, 0) ∧ z.2 = 0)
    (hRealComp : ∀ r : CReal, evalQPolyC P (r, 0) = (0, 0) → (r, 0) ∈ realRoots)
    (hAllNd : allRoots.Nodup) (hAllLen : allRoots.length = Psf.length - 1)
    (hAllMem : ∀ z ∈ allRoots, evalZPolyC Psf z = (0, 0))
    (hKeptSub : ∃ dropped : List CComplex,
      List.Perm allRoots (dropped ++ keptRoots) ∧
      ∀ z ∈ dropped, z.2 = 0)
    (hTotal : realRoots.length + keptRoots.length = Psf.length - 1) :
    (realRoots ++ keptRoots).Nodup ∧
    (realRoots ++ keptRoots).length = Psf.length - 1 ∧
    (∀ z ∈ realRoots ++ keptRoots, evalQPolyC P z = (0, 0)) ∧
    (∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots ++ keptRoots) := by
  obtain ⟨dropped, hPerm, hDropReal⟩ := hKeptSub
  have hPermLen : allRoots.length = dropped.length + keptRoots.length := by
    have := hPerm.length_eq; rwa [List.length_append] at this
  have hDropLen : dropped.length = realRoots.length := by omega
  have hBothNd : (dropped ++ keptRoots).Nodup := hPerm.nodup_iff.mp hAllNd
  have hDropNd : dropped.Nodup := (List.nodup_append.mp hBothNd).1
  have hKeptNd : keptRoots.Nodup := (List.nodup_append.mp hBothNd).2.1
  have hDisjDK : ∀ z ∈ dropped, z ∉ keptRoots := fun z hz hk =>
    (List.nodup_append.mp hBothNd).2.2 z hz z hk rfl
  have hDropInReal : ∀ z ∈ dropped, z ∈ realRoots := by
    intro z hz
    have hzAll : z ∈ allRoots := hPerm.symm.subset (List.mem_append_left _ hz)
    have hzP : evalQPolyC P z = (0, 0) := (hEquiv z).mp (hAllMem z hzAll)
    have hz2 : z.2 = 0 := hDropReal z hz
    have hpair : z = (z.1, 0) := Prod.ext rfl hz2
    rw [hpair]; exact hRealComp z.1 (hpair ▸ hzP)
  have hRealInDrop : ∀ z ∈ realRoots, z ∈ dropped := by
    intro z hz
    apply Classical.byContradiction; intro hnot
    have hle :=
      list_nodup_card_le (z :: dropped) realRoots (List.nodup_cons.mpr ⟨hnot, hDropNd⟩) (by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hm
      · exact hz
      · exact hDropInReal w hm)
    simp only [List.length_cons, hDropLen] at hle; omega
  have hDisjRK : ∀ z ∈ realRoots, ∀ w ∈ keptRoots, z ≠ w :=
    fun z hz w hw heq => hDisjDK z (hRealInDrop z hz) (heq ▸ hw)
  have hNdAll : (realRoots ++ keptRoots).Nodup := List.nodup_append.mpr ⟨hRealNd, hKeptNd, hDisjRK⟩
  have hLenAll : (realRoots ++ keptRoots).length = Psf.length - 1 := by
    rw [List.length_append, hTotal]
  have hMemAll : ∀ z ∈ realRoots ++ keptRoots, evalQPolyC P z = (0, 0) := by
    intro z hz; rcases List.mem_append.mp hz with h1 | h2
    · exact (hRealMem z h1).1
    · exact (hEquiv z).mp (hAllMem z (hPerm.symm.subset (List.mem_append_right _ h2)))
  have hCompAll : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ realRoots ++ keptRoots := by
    intro z hz
    exact evalZPolyC_roots_complete_of_deg hNorm hNe hNdAll hLenAll
      (fun w hw => (hEquiv w).mpr (hMemAll w hw)) z ((hEquiv z).mpr hz)
  exact ⟨hNdAll, hLenAll, hMemAll, hCompAll⟩

/-- Helper turning `Nodup` into indexed distinctness for `ComplexRootsCert`. -/
theorem complexRootsCert_of_nodup {P : FmpqPoly} {roots : List (FmpzPoly × CComplex)}
    (hlen : roots.length ≤ P.length - 1)
    (hmem : ∀ r ∈ roots, evalQPolyC P r.2 = (0, 0))
    (hnd : (roots.map Prod.snd).Nodup)
    (hcomp : ∀ z : CComplex, evalQPolyC P z = (0, 0) → z ∈ roots.map Prod.snd) :
    ComplexRootsCert P roots := by
  refine ⟨hlen, hmem, ?_, ?_⟩
  · intro i j hi hj hne heq
    have h1 : i < (roots.map Prod.snd).length := by simp [hi]
    have h2 : j < (roots.map Prod.snd).length := by simp [hj]
    have heq' : (roots.map Prod.snd)[i]'h1 = (roots.map Prod.snd)[j]'h2 := by
      simp only [List.getElem_map]; exact heq
    exact hne (nodup_getElem_inj hnd h1 h2 heq')
  · intro z hz
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hcomp z hz)
    simp only [List.length_map] at hi
    simp only [List.getElem_map] at heq
    exact ⟨i, hi, heq⟩

/-- Permutation preserves `ComplexRootsCert` (used by insertion sort in `qqbar_roots_fmpq_poly`). -/
theorem complexRootsCert_of_perm {P : FmpqPoly} {r1 r2 : List (FmpzPoly × CComplex)}
    (hPerm : List.Perm r1 r2) (h : ComplexRootsCert P r1) : ComplexRootsCert P r2 := by
  obtain ⟨hlen, hmem, hdist, hcomp⟩ := h
  have hnd1 : (r1.map Prod.snd).Nodup := by
    have haux : ∀ (l : List (FmpzPoly × CComplex)),
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → (l[i]'hi).2 ≠ (l[j]'hj).2) →
        (l.map Prod.snd).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun i j hi hj hne =>
          hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact hd 0 (k + 1) (by simp) (by simp; omega) (by omega) heq.symm
    exact haux r1 hdist
  have hPermS : List.Perm (r1.map Prod.snd) (r2.map Prod.snd) := hPerm.map Prod.snd
  exact complexRootsCert_of_nodup (hPerm.length_eq ▸ hlen)
    (fun r hr => hmem r (hPerm.symm.subset hr))
    (hPermS.nodup_iff.mp hnd1)
    (fun z hz => by
      obtain ⟨i, hi, heq⟩ := hcomp z hz
      exact hPermS.subset (heq ▸ List.mem_map_of_mem (List.getElem_mem hi)))

/-- Linear `deg = 1` real-root certification (`qqbar_roots_fmpq_poly_real_cert` fast path). -/
theorem linear_realRootCert {P : FmpqPoly} {c0 c1 : Int} {Pr : FmpzPoly}
    (hc1 : 0 < c1) (hLenP : 2 ≤ P.length)
    (hEquiv : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ evalQPolyC P z = (0, 0)) :
    let r : Rat := (-c0 : Rat) / (c1 : Rat)
    RealRootCert P [(r - 1, r + 1)] [(Pr, (CReal.ofRat r, 0))] := by
  intro r
  have hc1ne : c1 ≠ 0 := by omega
  have hNorm : zPolyIsNormal [c0, c1] := by
    change [c0, c1] = match (if c1 = 0 then [] else [c1]) with | [] => _ | cs' => c0 :: cs'
    simp [hc1ne]
  have hSimp : ZPolySimpleRoots [c0, c1] := by
    intro z _ hd
    have hD : zPolyDeriv [c0, c1] = [c1] := by
      change (if (1 : Int) * c1 = 0 then [] else [(1 : Int) * c1]) = [c1]; simp [hc1ne]
    rw [hD] at hd; unfold evalZPolyC at hd
    have h1 : CReal.ofRat (c1 : Rat) = 0 := by
      have := congrArg Prod.fst hd
      change CReal.ofRat (c1 : Rat) + (z.1 * 0 - z.2 * 0) = 0 at this; grind
    exact hc1ne (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1))
  have hEvR : evalZPoly [c0, c1] r = 0 := by
    change (c0 : Rat) + r * ((c1 : Rat) + r * 0) = 0; dsimp [r]
    have hc1r : (c1 : Rat) ≠ 0 := rat_intCast_ne_zero hc1ne
    rw [Rat.mul_zero, Rat.add_zero, Rat.div_mul_cancel hc1r]; grind
  have hEvLo : evalZPoly [c0, c1] (r - 1) = -(c1 : Rat) := by
    change (c0 : Rat) + (r - 1) * ((c1 : Rat) + (r - 1) * 0) = -(c1 : Rat); dsimp [r]
    have hc1r : (c1 : Rat) ≠ 0 := rat_intCast_ne_zero hc1ne
    have hm : (-c0 : Rat) / (c1 : Rat) * (c1 : Rat) = (-c0 : Rat) := Rat.div_mul_cancel hc1r
    grind
  have hEvHi : evalZPoly [c0, c1] (r + 1) = (c1 : Rat) := by
    change (c0 : Rat) + (r + 1) * ((c1 : Rat) + (r + 1) * 0) = (c1 : Rat); dsimp [r]
    have hc1r : (c1 : Rat) ≠ 0 := rat_intCast_ne_zero hc1ne
    have hm : (-c0 : Rat) / (c1 : Rat) * (c1 : Rat) = (-c0 : Rat) := Rat.div_mul_cancel hc1r
    grind
  have hRootLin : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ z = (CReal.ofRat r, 0) := by
    intro z
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hc1ne z]
  refine ⟨[c0, c1], by simp, hNorm, by simp; omega, hSimp, hEquiv, rfl, by simp; omega, ?_, ?_, ?_,
    ?_⟩
  · intro i hr hi
    have hi0 : i = 0 := by simp at hr; omega
    subst hi0; dsimp only [List.getElem_cons_zero]
    have hc1pos : (0 : Rat) < (c1 : Rat) := Rat.intCast_pos.mpr hc1
    refine ⟨by grind, ?_, (hEquiv _).mp ((hRootLin _).mpr rfl), rfl,
      (CReal.ofRat_lt_iff _ _).mpr (by grind), (CReal.ofRat_lt_iff _ _).mpr (by grind),
      fun r2 _ _ hr2 => congrArg Prod.fst ((hRootLin (r2, 0)).mp ((hEquiv _).mpr hr2))⟩
    rw [hEvLo, hEvHi]; have := Rat.mul_pos hc1pos hc1pos; grind
  · intro i j hi hj hlt; simp at hi hj; omega
  · intro i j hi hj hne; simp at hi hj; omega
  · intro r0 hr0
    exact ⟨0, by simp, (hRootLin (r0, 0)).mp ((hEquiv _).mpr hr0) |>.symm⟩

#assert_std3 zPoly_ivt_real
#assert_std3 zPoly_bisect_cert_sound
#assert_std3 sturm_var_exact_roots
#assert_std3 sturm_var_diff_ge_card_roots
#assert_std3 sturm_var_mono
#assert_std3 sturm_var_diff_ge_two_gap
#assert_std3 ratHalvingSteps_mono
#assert_std3 ratHalvingSteps_half_lt
#assert_std3 sturm_roots_complete
#assert_std3 qqbar_roots_merge_cert
#assert_std3 linear_realRootCert

end

end LeanQbe.T.Examples.Flint.Proofs
