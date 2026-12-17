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

/-! ## 0. Private Pure-Kernel `Rat` & `CReal` Micro-Kit -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CReal) (· + ·) := ⟨CReal.add_assoc⟩
private local instance : Std.Commutative (α := CReal) (· + ·) := ⟨CReal.add_comm⟩
private local instance : Std.Associative (α := CReal) (· * ·) := ⟨CReal.mul_assoc⟩
private local instance : Std.Commutative (α := CReal) (· * ·) := ⟨CReal.mul_comm⟩

private theorem r_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
private theorem r_div_one (a : Rat) : a / 1 = a := by rw [Rat.div_def, r_inv_one, Rat.mul_one]
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_self_le_add {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (a := 0) (b := b) (c := a) |>.mpr hb; rwa [Rat.add_zero] at h
private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := Rat.neg_zero ▸ Rat.neg_le_neg h
private theorem r_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl
private theorem r_sub_sub_sub (a b c d : Rat) : (a - b) - (c - d) = (a - c) + -(b - d) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
private theorem r_half_pos : (0 : Rat) < 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (by decide)
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt r_half_pos
private theorem r_half_lt_one : (1 / 2 : Rat) < 1 := by
  have h := Rat.mul_lt_mul_of_pos_right (by decide : (1 : Rat) < 2)
    (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
  rwa [← Rat.div_def, Rat.mul_inv_cancel (2 : Rat) (by decide)] at h
private theorem r_half_add_half : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 := by
  rw [← r_two_mul, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel (2 : Rat) (by decide)]
private theorem r_half_mul_half : (1 / 2 : Rat) * (1 / 2 : Rat) = 1 / 4 := by
  simp only [Rat.div_def, Rat.one_mul]; rw [← Rat.inv_mul_rev, r_nmul 2 2 4 rfl]
private theorem r_two_mul_quarter : (2 : Rat) * (1 / 4 : Rat) = 1 / 2 := by
  rw [← r_half_mul_half, ← Rat.mul_assoc, Rat.div_def, Rat.one_mul,
    Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.one_mul]
private theorem r_one_sub_half : (1 : Rat) - 1 / 2 = 1 / 2 := by
  conv => lhs; arg 1; rw [← r_half_add_half]
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_56_pos : (0 : Rat) < 5 / 6 := by
  rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by decide))
private theorem r_56_add_16 : (5 / 6 : Rat) + 1 / 6 = 1 := by
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, r_nadd 5 1 6 rfl,
    Rat.mul_inv_cancel (6 : Rat) (by decide)]
private theorem cr_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
private theorem cr_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; exact cr_add_le h1 (CReal.neg_le_neg h2)
private theorem cr_neg_sub (a b : CReal) : -(a - b) = b - a := by
  rw [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg]
private theorem cr_neg_nonneg {a : CReal} (h : a ≤ 0) : 0 ≤ -a :=
  CReal.neg_zero ▸ CReal.neg_le_neg h
private theorem cr_neg_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : -b ≤ a :=
  CReal.le_trans (CReal.neg_zero ▸ CReal.neg_le_neg hb) ha
private theorem cr_le_add_of_sub_le {a b c : CReal} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := CReal.add_le_add_left b h
  rwa [CReal.sub_eq_add_neg, show b + (a + -b) = a + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cr_le_add_of_neg_le_sub {a b c : CReal} (h : -c ≤ a - b) : b ≤ a + c := by
  have h1 := CReal.neg_le_neg h; rw [CReal.neg_neg, cr_neg_sub] at h1
  exact cr_le_add_of_sub_le h1
private theorem cr_sub_le_of_le_add {a b c : CReal} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := CReal.add_le_add_right (-b) h
  rwa [← CReal.sub_eq_add_neg, show b + c + -b = c + (b + -b) by ac_rfl,
    CReal.add_neg_cancel, CReal.add_zero] at h1
private theorem cr_le_of_add_nonneg {a b c : CReal} (h : a + b = c) (hb : 0 ≤ b) : a ≤ c := by
  have h1 := CReal.add_le_add_left a hb; rwa [CReal.add_zero, h] at h1
private theorem cr_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩
private theorem cr_lt_trans {a b c : CReal} (h1 : a < b) (h2 : b < c) : a < c :=
  cr_lt_of_lt_of_le h1 h2.1
private theorem cr_two_mul (x : CReal) : CReal.ofRat 2 * x = x + x := by
  rw [← r_nadd 1 1 2 rfl, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
private theorem cr_half_add_half (x : CReal) :
    CReal.ofRat (1 / 2) * x + CReal.ofRat (1 / 2) * x = x := by
  rw [← CReal.add_mul, ← CReal.ofRat_add, r_half_add_half, CReal.ofRat_one, CReal.one_mul]
private theorem cr_ofRat_ball_sub {x : CReal} {m r : Rat}
    (h1 : CReal.ofRat (m - r) ≤ x) (h2 : x ≤ CReal.ofRat (m + r)) :
    -(CReal.ofRat r) ≤ CReal.ofRat m - x ∧ CReal.ofRat m - x ≤ CReal.ofRat r := by
  rw [CReal.ofRat_sub] at h1; rw [CReal.ofRat_add] at h2
  refine ⟨?_, ?_⟩
  · have h := CReal.neg_le_neg (cr_sub_le_of_le_add h2); rwa [cr_neg_sub] at h
  · have h := CReal.add_le_add_right (-x) h1
    have h' := CReal.add_le_add_right (CReal.ofRat r) h
    rwa [CReal.sub_eq_add_neg (CReal.ofRat m), CReal.add_neg_cancel, CReal.zero_add,
      show CReal.ofRat m + -CReal.ofRat r + -x + CReal.ofRat r =
        CReal.ofRat m - x + (-CReal.ofRat r + CReal.ofRat r) by
        rw [CReal.sub_eq_add_neg]; ac_rfl,
      CReal.neg_add_cancel, CReal.add_zero] at h'
private theorem cr_sym_neg_arg {a : CReal} {B : Rat}
    (ha : CReal.ofRat (-B) ≤ a ∧ a ≤ CReal.ofRat B) :
    CReal.ofRat (-B) ≤ -a ∧ -a ≤ CReal.ofRat B :=
  ⟨by rw [CReal.ofRat_neg]; exact CReal.neg_le_neg ha.2,
   by have h := CReal.neg_le_neg ha.1; rwa [CReal.ofRat_neg, CReal.neg_neg] at h⟩
private theorem cr_eq_zero_of_sym_twoPowInv {a b : CReal} {C : Rat} (hC : 0 ≤ C)
    (h : ∀ N : Nat, -(CReal.ofRat (C * twoPowInv N)) ≤ a - b ∧
      a - b ≤ CReal.ofRat (C * twoPowInv N)) : a = b :=
  CReal.le_antisymm
    (CReal.le_of_forall_add_twoPowInv hC fun N => cr_le_add_of_sub_le (h N).2)
    (CReal.le_of_forall_add_twoPowInv hC fun N => cr_le_add_of_neg_le_sub (h N).1)
private theorem nat_mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  cases hm : n % 2 with
  | zero => exact .inl rfl
  | succ k =>
    cases k with
    | zero => exact .inr rfl
    | succ j => exact absurd (hm ▸ hlt) (Nat.not_lt_of_ge (Nat.le_add_left 2 j))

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
      rw [ih, Rat.pow_succ, Rat.mul_zero, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero]
  have hball := rt_inBall_of_ratSum_tail hM happrox (N := 0) (mid := 0) (r := 0) fun M _ => by
    change (rtSinSum 0 M - 0).abs ≤ 0
    rw [hsum M, Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl
  rw [r_sub_zero, Rat.add_zero, CReal.ofRat_zero] at hball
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
      simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.pow_zero, natFact, h1,
        Rat.one_mul, r_div_one, Rat.zero_add]
    | succ k ih =>
      change rtCosSum 0 (1 + k) + (if (1 + k) % 2 = 1 then (-1 : Rat) else 1) *
        (0 : Rat) ^ (2 * (1 + k)) / (natFact (2 * (1 + k)) : Rat) = 1
      rw [ih]
      have h0 : (0 : Rat) ^ (2 * (1 + k)) = 0 := by
        rw [show 2 * (1 + k) = (2 * k + 1) + 1 by
          rw [Nat.mul_add, Nat.mul_one, show (2 : Nat) = 1 + 1 from rfl]; ac_rfl,
          Rat.pow_succ, Rat.mul_zero]
      rw [h0, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero]
  have hball := rt_inBall_of_ratSum_tail hM happrox (N := 1) (mid := 1) (r := 0) fun M hM1 => by
    change (rtCosSum 0 M - 1).abs ≤ 0
    rw [hsum M hM1, Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl
  rw [r_sub_zero, Rat.add_zero, CReal.ofRat_one] at hball
  exact CReal.le_antisymm hball.2 hball.1

private theorem rt_rat_neg_pow_odd (q : Rat) (k : Nat) :
    (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Rat.pow_one, Rat.pow_one]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by rw [Nat.mul_add],
      rt_rat_pow_add (-q) (2 * j + 1) 2, rt_rat_pow_add q (2 * j + 1) 2, ih,
      Rat.pow_succ (-q) 1, Rat.pow_one, Rat.pow_succ q 1, Rat.pow_one,
      Rat.neg_mul q (-q), Rat.mul_neg q q, Rat.neg_neg, Rat.neg_mul]

private theorem rt_rat_neg_pow_even (q : Rat) (k : Nat) : (-q) ^ (2 * k) = q ^ (2 * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by rw [Nat.mul_add],
      rt_rat_pow_add (-q) (2 * j) 2, rt_rat_pow_add q (2 * j) 2, ih,
      Rat.pow_succ (-q) 1, Rat.pow_one, Rat.pow_succ q 1, Rat.pow_one,
      Rat.neg_mul q (-q), Rat.mul_neg q q, Rat.neg_neg]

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
      rw [rt_rat_neg_pow_odd, Rat.div_def, Rat.div_def, Rat.mul_neg, Rat.neg_mul]
    have hdiffN : ∀ N : Nat,
        -(CReal.ofRat (2 * M * twoPowInv N)) ≤ cSin (CReal.ofRat (-q)) - -cSin (CReal.ofRat q) ∧
        cSin (CReal.ofRat (-q)) - -cSin (CReal.ofRat q) ≤
          CReal.ofRat (2 * M * twoPowInv N) := fun N => by
      have ha := h1 N; have hb := h2 N
      dsimp only at ha hb; rw [← hMdef] at ha hb
      have hs := hsum_neg N; unfold rtSinSum at hs; rw [hs] at hb
      have hlo : -(CReal.ofRat (2 * M * twoPowInv N)) ≤
          CReal.ofRat (-rtSinSum q N - M * twoPowInv N) +
          CReal.ofRat (rtSinSum q N - M * twoPowInv N) := by
        rw [← CReal.ofRat_neg, ← CReal.ofRat_add]
        apply (CReal.ofRat_le_iff _ _).mpr
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          show -rtSinSum q N + -(M * twoPowInv N) + (rtSinSum q N + -(M * twoPowInv N)) =
            -(M * twoPowInv N + M * twoPowInv N) + (-rtSinSum q N + rtSinSum q N) by
            rw [Rat.neg_add]; ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero, ← r_two_mul, ← Rat.mul_assoc]; exact Rat.le_refl
      have hhi : CReal.ofRat (-rtSinSum q N + M * twoPowInv N) +
          CReal.ofRat (rtSinSum q N + M * twoPowInv N) ≤ CReal.ofRat (2 * M * twoPowInv N) := by
        rw [← CReal.ofRat_add]
        apply (CReal.ofRat_le_iff _ _).mpr
        rw [show -rtSinSum q N + M * twoPowInv N + (rtSinSum q N + M * twoPowInv N) =
            (M * twoPowInv N + M * twoPowInv N) + (-rtSinSum q N + rtSinSum q N) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero, ← r_two_mul, ← Rat.mul_assoc]; exact Rat.le_refl
      rw [CReal.sub_eq_add_neg, CReal.neg_neg]
      exact ⟨CReal.le_trans hlo (cr_add_le hb.1 ha.1), CReal.le_trans (cr_add_le hb.2 ha.2) hhi⟩
    exact cr_eq_zero_of_sym_twoPowInv (Rat.mul_nonneg (by decide) hMnn) hdiffN
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cSin (-t)) (g := fun t => -cSin t)
    (lo := -(B : Rat)) (hi := (B : Rat)) (Lf := M) (Lg := M) hMnn hMnn
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have hsub : -a - -b = -(a - b) := by
        rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg,
          ← cr_neg_sub]
      have h := hR.cSin_lip B hB hδ (x := -a) (y := -b)
        (cr_sym_neg_arg ⟨ha1, ha2⟩) (cr_sym_neg_arg ⟨hb1, hb2⟩) (hsub ▸ cr_sym_neg_arg hxy)
      dsimp only at h; rwa [← hMdef] at h)
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have h := hR.cSin_lip B hB hδ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hxy
      dsimp only at h; rw [← hMdef] at h
      have hsub : -cSin a - -cSin b = -(cSin a - cSin b) := by
        rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg,
          ← cr_neg_sub]
      exact hsub ▸ cr_sym_neg_arg h)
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
        -(CReal.ofRat (2 * M * twoPowInv N)) ≤ cCos (CReal.ofRat (-q)) - cCos (CReal.ofRat q) ∧
        cCos (CReal.ofRat (-q)) - cCos (CReal.ofRat q) ≤
          CReal.ofRat (2 * M * twoPowInv N) := fun N => by
      have ha := h1 N; have hb := h2 N
      dsimp only at ha hb; rw [← hMdef] at ha hb
      have hs := hsum_eq N; unfold rtCosSum at hs; rw [hs] at hb
      have hlo : -(CReal.ofRat (2 * M * twoPowInv N)) ≤
          CReal.ofRat (rtCosSum q N - M * twoPowInv N) -
          CReal.ofRat (rtCosSum q N + M * twoPowInv N) := by
        rw [← CReal.ofRat_neg, ← CReal.ofRat_sub]
        apply (CReal.ofRat_le_iff _ _).mpr
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
          show rtCosSum q N + -(M * twoPowInv N) + (-rtCosSum q N + -(M * twoPowInv N)) =
            -(M * twoPowInv N + M * twoPowInv N) + (rtCosSum q N + -rtCosSum q N) by
            rw [Rat.neg_add]; ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, ← r_two_mul, ← Rat.mul_assoc]; exact Rat.le_refl
      have hhi : CReal.ofRat (rtCosSum q N + M * twoPowInv N) -
          CReal.ofRat (rtCosSum q N - M * twoPowInv N) ≤ CReal.ofRat (2 * M * twoPowInv N) := by
        rw [← CReal.ofRat_sub]
        apply (CReal.ofRat_le_iff _ _).mpr
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
          show rtCosSum q N + M * twoPowInv N + (-rtCosSum q N + M * twoPowInv N) =
            (M * twoPowInv N + M * twoPowInv N) + (rtCosSum q N + -rtCosSum q N) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero, ← r_two_mul, ← Rat.mul_assoc]; exact Rat.le_refl
      exact ⟨CReal.le_trans hlo (cr_sub_le_sub hb.1 ha.2),
             CReal.le_trans (cr_sub_le_sub hb.2 ha.1) hhi⟩
    exact cr_eq_zero_of_sym_twoPowInv (Rat.mul_nonneg (by decide) hMnn) hdiffN
  exact rt_creal_eq_of_rat_eq_box (f := fun t => cCos (-t)) (g := cCos)
    (lo := -(B : Rat)) (hi := (B : Rat)) (Lf := M) (Lg := M) hMnn hMnn
    (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
      have hsub : -a - -b = -(a - b) := by
        rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg,
          ← cr_neg_sub]
      have h := hR.cCos_lip B hB hδ (x := -a) (y := -b)
        (cr_sym_neg_arg ⟨ha1, ha2⟩) (cr_sym_neg_arg ⟨hb1, hb2⟩) (hsub ▸ cr_sym_neg_arg hxy)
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
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hu1 hu0) (by rwa [Rat.mul_one])
  have hnum : u ^ (2 * (k + 1) + 1) ≤ u ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by rw [Nat.mul_add], rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k + 1)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : natFact (2 * k + 1) ≤ natFact (2 * (k + 1) + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by rw [Nat.mul_add], natFact, natFact]
    have h1 : natFact (2 * k + 1) ≤ (2 * k + 2) * natFact (2 * k + 1) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (natFact (2 * k + 1))
        (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 (2 * k)))
    have h2 : (2 * k + 2) * natFact (2 * k + 1) ≤
        (2 * k + 3) * ((2 * k + 2) * natFact (2 * k + 1)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right ((2 * k + 2) * natFact (2 * k + 1))
        (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 (2 * k)))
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
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hu1 hu0) (by rwa [Rat.mul_one])
  have hnum : u ^ (2 * (k + 1)) ≤ u ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by rw [Nat.mul_add, Nat.mul_one], rt_rat_pow_add]
    have := Rat.mul_le_mul_of_nonneg_left (c := u ^ (2 * k)) hu2 (Rat.pow_nonneg hu0)
    rwa [Rat.mul_one] at this
  have hden : natFact (2 * k) ≤ natFact (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by rw [Nat.mul_add], natFact, natFact]
    have h1 : natFact (2 * k) ≤ (2 * k + 1) * natFact (2 * k) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (natFact (2 * k)) (Nat.succ_pos (2 * k))
    have h2 : (2 * k + 1) * natFact (2 * k) ≤ (2 * k + 2) * ((2 * k + 1) * natFact (2 * k)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right ((2 * k + 1) * natFact (2 * k))
        (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 (2 * k)))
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
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    change (ratSum _ M - ratSum _ j).abs ≤ _
    rw [heq M, heq j]; exact hleib
  by_cases hu0 : 0 ≤ u
  · rw [Rat.abs_of_nonneg hu0]
    exact hnonneg u hu0 (Rat.le_of_lt (by rwa [Rat.abs_of_nonneg hu0] at hu))
  · have hu_le : u ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hu0)
    have hnu0 : 0 ≤ -u := r_neg_nonneg hu_le
    have habs : u.abs = -u := Rat.abs_of_nonpos hu_le
    have hnu1 : -u ≤ 1 := habs ▸ Rat.le_of_lt hu
    have h := hnonneg (-u) hnu0 hnu1
    have hsum_neg : rtSinSum (-u) j = -rtSinSum u j := by
      unfold rtSinSum; rw [← rt_ratSum_neg]
      apply rt_ratSum_congr; intro i _
      rw [rt_rat_neg_pow_odd, Rat.div_def, Rat.div_def, Rat.mul_neg, Rat.neg_mul]
    rw [CReal.ofRat_neg, rt_cSin_neg hR, hsum_neg] at h
    rw [habs]
    refine ⟨?_, ?_⟩
    · have h1 := CReal.neg_le_neg h.2
      rwa [CReal.neg_neg, ← CReal.ofRat_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.sub_eq_add_neg] at h1
    · have h1 := CReal.neg_le_neg h.1
      rwa [CReal.neg_neg, ← CReal.ofRat_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.neg_neg, Rat.neg_neg] at h1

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
    · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h0)), rt_rat_neg_pow_even]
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
    rt_ratSum_congr fun i _ => by rw [hu2_eq i, Rat.div_def, Rat.div_def, Rat.mul_assoc]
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
  | zero =>
    simp only [Nat.add_zero, rtIPow, Rat.mul_one, Rat.mul_zero, r_sub_zero, Rat.zero_add, and_self]
  | succ k ih =>
    rw [Nat.add_succ, rtIPow, rtIPow]; dsimp only; rw [ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · rw [Rat.neg_add, Rat.mul_neg, Rat.sub_eq_add_neg, Rat.add_comm]
    · rw [Rat.sub_eq_add_neg, Rat.mul_neg, Rat.add_comm]

private theorem rtIPow_even_odd (k : Nat) :
    rtIPow (2 * k) = (if k % 2 = 1 then -1 else 1, 0) ∧
    rtIPow (2 * k + 1) = (0, if k % 2 = 1 then -1 else 1) := by
  induction k with
  | zero => simp [rtIPow]
  | succ j ih =>
    have hpar : (j + 1) % 2 = 1 ↔ ¬ j % 2 = 1 := by
      rw [Nat.add_mod]; rcases nat_mod2_cases j with hj | hj <;> rw [hj] <;> decide
    have h1 : rtIPow (2 * (j + 1)) = (-((rtIPow (2 * j + 1)).2), (rtIPow (2 * j + 1)).1) := rfl
    have h2 : rtIPow (2 * (j + 1) + 1) =
        (-((rtIPow (2 * (j + 1))).2), (rtIPow (2 * (j + 1))).1) := rfl
    rw [h1, ih.2]
    by_cases hj : j % 2 = 1
    · have h1' : (if (j + 1) % 2 = 1 then (-1 : Rat) else 1) = 1 := by simp [hpar, hj]
      simp only [hj, ↓reduceIte, h1', Rat.neg_neg]
      refine ⟨trivial, ?_⟩
      rw [h2, h1, ih.2]; simp only [hj, ↓reduceIte, Rat.neg_neg]; rfl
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
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by rw [Nat.mul_add], ratSum, ratSum, ih]
    unfold rtCTerm rtCosSum
    rw [ratSum, (rtIPow_even_odd k).1, (rtIPow_even_odd k).2]
    dsimp only; rw [Rat.zero_mul, Rat.add_zero, Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rt_ratSum_sTerm_two (q : Rat) (N : Nat) :
    ratSum (rtSTerm q) (2 * N) = rtSinSum q N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by rw [Nat.mul_add], ratSum, ratSum, ih]
    unfold rtSTerm rtSinSum
    rw [ratSum, (rtIPow_even_odd k).1, (rtIPow_even_odd k).2]
    dsimp only; rw [Rat.zero_mul, Rat.add_zero, Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rt_cSin_cCos_add_rat (hR : RealRefSpec) (p q : Rat) :
    cSin (CReal.ofRat (p + q)) =
      cSin (CReal.ofRat p) * cCos (CReal.ofRat q) + cCos (CReal.ofRat p) * cSin (CReal.ofRat q) ∧
    cCos (CReal.ofRat (p + q)) =
      cCos (CReal.ofRat p) * cCos (CReal.ofRat q) -
        cSin (CReal.ofRat p) * cSin (CReal.ofRat q) := by
  let B : Nat := p.num.natAbs + q.num.natAbs + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
  have hp_num := rt_rat_abs_le_natAbs_num p
  have hq_num := rt_rat_abs_le_natAbs_num q
  have hBcast : (B : Rat) = (p.num.natAbs : Rat) + (q.num.natAbs : Rat) + 1 := by
    dsimp only [B]; rw [Rat.natCast_add, Rat.natCast_add]; rfl
  have habsB : p.abs + q.abs ≤ (B : Rat) := by
    rw [hBcast]; exact Rat.le_trans (r_add_le hp_num hq_num) (r_self_le_add (by decide))
  have hpB : p.abs ≤ (B : Rat) := Rat.le_trans (r_self_le_add Rat.abs_nonneg) habsB
  have hqB : q.abs ≤ (B : Rat) :=
    Rat.le_trans (Rat.add_comm q.abs p.abs ▸ r_self_le_add Rat.abs_nonneg) habsB
  have hpqB : (p + q).abs ≤ (B : Rat) := Rat.le_trans (rt_rat_abs_add_le p q) habsB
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
    have h2N : 2 * N ≤ 2 * (2 * N) := Nat.le_mul_of_pos_left (2 * N) (by decide : 0 < 2)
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
        have hnn12 : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) :=
          Rat.mul_nonneg Rat.natCast_nonneg (rt_twoPowInv_nonneg (k + 1))
        have hmul24 : (2 : Rat) * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) ≤
            4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) :=
          Rat.mul_le_mul_of_nonneg_right (by decide) hnn12
        rw [h2k] at h1; rw [hM4]
        have heq1 : (((2 * B) ^ (2 * B) : Nat) : Rat) * (2 * twoPowInv (k + 1)) =
            2 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := by ac_rfl
        have heq2 : 4 * (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1) =
            4 * ((((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (k + 1)) := Rat.mul_assoc ..
        rw [heq1] at h1; rw [heq2]; exact Rat.le_trans h1 hmul24)
      h2N
    rw [rt_ratSum_scale, rt_ratSum_scale,
      ← show M * (ratSum (fun k => twoPowInv (k + 1)) (2 * (2 * N)) -
          ratSum (fun k => twoPowInv (k + 1)) (2 * N)) =
        M * ratSum (fun k => twoPowInv (k + 1)) (2 * (2 * N)) -
          M * ratSum (fun k => twoPowInv (k + 1)) (2 * N) by
        rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]] at hsum
    have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv_tail h2N) hMnn
    have hanti := Rat.mul_le_mul_of_nonneg_left
      (rt_twoPowInv_anti (Nat.le_mul_of_pos_left N (by decide : 0 < 2))) hMnn
    exact Rat.le_trans (rt_rat_abs_le_iff.mp hsum).2 (Rat.le_trans h2 hanti)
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
      have hidx : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
      have hI := (rtIPow_add i (n - i)).2; rw [hidx] at hI
      unfold rtCTerm; rw [hI, Rat.add_mul, Rat.add_comm]; congr 1 <;> ac_rfl
    · apply rt_ratSum_congr; intro n _
      rw [← rt_ratSum_sub]; unfold rtCTerm
      rw [rt_binom_fact p q n, ← rt_ratSum_scale]
      apply rt_ratSum_congr; intro i hi
      have hidx : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
      have hI := (rtIPow_add i (n - i)).1; rw [hidx] at hI
      unfold rtSTerm
      rw [hI, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
      congr 1 <;> ac_rfl
  have hSumBnd : ∀ (f : Nat → Rat), (∀ k, (f k).abs ≤ p.abs ^ k / (natFact k : Rat)) →
      ∀ K : Nat, (ratSum f K).abs ≤ M := by
    intro f hf K
    have h1 := rt_ratSum_abs_le f (fun k => (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv k) K
      fun k _ => Rat.le_trans (hf k)
        (Rat.le_trans (rt_rat_div_le_div_right (rt_rat_pow_le_pow Rat.abs_nonneg hpB k)
          Rat.natCast_nonneg) (rt_pow_div_fact_le B hB k))
    rw [rt_ratSum_scale] at h1
    have hnn : (0 : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) := Rat.natCast_nonneg
    have h2 := Rat.mul_le_mul_of_nonneg_left (rt_ratSum_twoPowInv K) hnn
    have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) hnn
    rw [Rat.mul_comm 2] at h3; rw [hM4]
    exact Rat.le_trans (Rat.le_trans h1 h2) (Rat.mul_comm _ 4 ▸ h3)
  have hSinBnd : ∀ (u : Rat), u.abs ≤ (B : Rat) →
      -CReal.ofRat M ≤ cSin (CReal.ofRat u) ∧ cSin (CReal.ofRat u) ≤ CReal.ofRat M := by
    intro u hu
    have h0 := hR.cSin_ofRat_approx hB hu 0; dsimp only at h0
    have hs0 : rtSinSum u 0 = 0 := rfl
    unfold rtSinSum at hs0
    rw [hs0, rt_twoPowInv_zero, Rat.mul_one, ← hMdef, r_zero_sub, Rat.zero_add,
      CReal.ofRat_neg] at h0; exact h0
  have hCosBnd : ∀ (u : Rat), u.abs ≤ (B : Rat) →
      -CReal.ofRat M ≤ cCos (CReal.ofRat u) ∧ cCos (CReal.ofRat u) ≤ CReal.ofRat M := by
    intro u hu
    have h0 := hR.cCos_ofRat_approx hB hu 0; dsimp only at h0
    have hs0 : rtCosSum u 0 = 0 := rfl
    unfold rtCosSum at hs0
    rw [hs0, rt_twoPowInv_zero, Rat.mul_one, ← hMdef, r_zero_sub, Rat.zero_add,
      CReal.ofRat_neg] at h0; exact h0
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
      (cr_ofRat_ball_sub hx.1 hx.2) (cr_ofRat_ball_sub hy.1 hy.2)
    have heq : CReal.ofRat M * CReal.ofRat (M * twoPowInv N) +
        CReal.ofRat M * CReal.ofRat (M * twoPowInv N) =
        CReal.ofRat (2 * M * M * twoPowInv N) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1
      rw [← r_two_mul]; ac_rfl
    rw [heq, ← CReal.ofRat_mul] at hm; exact hm
  have hSumB : ∀ N : Nat, CReal.ofRat (M * twoPowInv N) + CReal.ofRat (2 * M * twoPowInv N) +
      CReal.ofRat (2 * M * M * twoPowInv N) + CReal.ofRat (2 * M * M * twoPowInv N) =
      CReal.ofRat ((4 * M * M + 3 * M) * twoPowInv N) := fun N => by
    rw [← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add]; congr 1
    rw [Rat.add_mul, ← r_nadd 2 2 4 rfl, ← r_nadd 1 2 3 rfl, Rat.add_mul (OfNat.ofNat 2),
      Rat.add_mul (OfNat.ofNat 1), Rat.one_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl
  have hKnn : 0 ≤ 4 * M * M + 3 * M :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hMnn) hMnn)
      (Rat.mul_nonneg (by decide) hMnn)
  constructor
  · apply cr_eq_zero_of_sym_twoPowInv hKnn; intro N
    have hsc := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).2)
      (fun j => (hTermBound q hqB j).1) (2 * N)
    have hcs := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).1)
      (fun j => (hTermBound q hqB j).2) (2 * N)
    rw [rt_ratSum_sTerm_two, rt_ratSum_cTerm_two] at hsc
    rw [rt_ratSum_cTerm_two, rt_ratSum_sTerm_two] at hcs
    have hrat_err : (rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
        rtSinSum (p + q) N).abs ≤ 2 * M * twoPowInv N := by
      rw [(hTriId N).1, r_add_sub_add]
      have h := Rat.le_trans (rt_rat_abs_add_le _ _)
        (r_add_le (Rat.le_trans hsc (hExpTail N)) (Rat.le_trans hcs (hExpTail N)))
      rwa [← r_two_mul, ← Rat.mul_assoc] at h
    have hm1 := hMulErr _ _ (rtSinSum p) (rtCosSum q) N (hAppS p hpB N) (hAppC q hqB N)
      (hSpB N) (hCosBnd q hqB)
    have hm2 := hMulErr _ _ (rtCosSum p) (rtSinSum q) N (hAppC p hpB N) (hAppS q hqB N)
      (hCpB N) (hSinBnd q hqB)
    have hpq := cr_ofRat_ball_sub (hAppS (p + q) hpqB N).1 (hAppS (p + q) hpqB N).2
    have hpq' : -(CReal.ofRat (M * twoPowInv N)) ≤
        cSin (CReal.ofRat (p + q)) - CReal.ofRat (rtSinSum (p + q) N) ∧
        cSin (CReal.ofRat (p + q)) - CReal.ofRat (rtSinSum (p + q) N) ≤
        CReal.ofRat (M * twoPowInv N) :=
      ⟨by have h := CReal.neg_le_neg hpq.2; rwa [cr_neg_sub] at h,
       by have h := CReal.neg_le_neg hpq.1; rwa [CReal.neg_neg, cr_neg_sub] at h⟩
    have hr1 : -(CReal.ofRat (2 * M * twoPowInv N)) ≤
        CReal.ofRat (rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
          rtSinSum (p + q) N) :=
      CReal.ofRat_neg _ ▸ (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).1
    have hr2 : CReal.ofRat (rtSinSum p N * rtCosSum q N + rtCosSum p N * rtSinSum q N -
          rtSinSum (p + q) N) ≤ CReal.ofRat (2 * M * twoPowInv N) :=
      (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).2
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
      rw [CReal.ofRat_sub, CReal.ofRat_add (rtSinSum p N * rtCosSum q N)]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      rw [show cSin (CReal.ofRat (p + q)) + -CReal.ofRat (rtSinSum (p + q) N) +
          (-(CReal.ofRat (rtSinSum p N * rtCosSum q N)) +
            -(CReal.ofRat (rtCosSum p N * rtSinSum q N)) +
            CReal.ofRat (rtSinSum (p + q) N)) +
          (CReal.ofRat (rtSinSum p N * rtCosSum q N) +
            -(cSin (CReal.ofRat p) * cCos (CReal.ofRat q))) +
          (CReal.ofRat (rtCosSum p N * rtSinSum q N) +
            -(cCos (CReal.ofRat p) * cSin (CReal.ofRat q))) =
          cSin (CReal.ofRat (p + q)) + (-(cSin (CReal.ofRat p) * cCos (CReal.ofRat q)) +
            -(cCos (CReal.ofRat p) * cSin (CReal.ofRat q))) +
          ((-CReal.ofRat (rtSinSum (p + q) N) + CReal.ofRat (rtSinSum (p + q) N)) +
            ((-CReal.ofRat (rtSinSum p N * rtCosSum q N) +
              CReal.ofRat (rtSinSum p N * rtCosSum q N)) +
            (-CReal.ofRat (rtCosSum p N * rtSinSum q N) +
              CReal.ofRat (rtCosSum p N * rtSinSum q N)))) by ac_rfl,
        CReal.neg_add_cancel, CReal.neg_add_cancel, CReal.neg_add_cancel,
        CReal.add_zero, CReal.add_zero, CReal.add_zero]
    rw [hrew, ← hSumB N]
    refine ⟨?_, ?_⟩
    · rw [CReal.neg_add, CReal.neg_add, CReal.neg_add, CReal.sub_eq_add_neg]
      exact cr_add_le (cr_add_le (cr_add_le hpq'.1 (CReal.neg_le_neg hr2)) hm1.1) hm2.1
    · rw [CReal.sub_eq_add_neg]
      exact cr_add_le (cr_add_le (cr_add_le hpq'.2
        (by have h := CReal.neg_le_neg hr1; rwa [CReal.neg_neg] at h)) hm1.2) hm2.2
  · apply cr_eq_zero_of_sym_twoPowInv hKnn; intro N
    have hcc := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).1)
      (fun j => (hTermBound q hqB j).1) (2 * N)
    have hss := rt_cauchy_prod_bound (fun i => (hTermBound p hpB i).2)
      (fun j => (hTermBound q hqB j).2) (2 * N)
    rw [rt_ratSum_cTerm_two, rt_ratSum_cTerm_two] at hcc
    rw [rt_ratSum_sTerm_two, rt_ratSum_sTerm_two] at hss
    have hrat_err : (rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
        rtCosSum (p + q) N).abs ≤ 2 * M * twoPowInv N := by
      rw [(hTriId N).2, r_sub_sub_sub]
      have h := Rat.le_trans (rt_rat_abs_add_le _ _)
        (r_add_le (Rat.le_trans hcc (hExpTail N))
          (by rw [Rat.abs_neg]; exact Rat.le_trans hss (hExpTail N)))
      rwa [← r_two_mul, ← Rat.mul_assoc] at h
    have hm1 := hMulErr _ _ (rtCosSum p) (rtCosSum q) N (hAppC p hpB N) (hAppC q hqB N)
      (hCpB N) (hCosBnd q hqB)
    have hm2 := hMulErr _ _ (rtSinSum p) (rtSinSum q) N (hAppS p hpB N) (hAppS q hqB N)
      (hSpB N) (hSinBnd q hqB)
    have hpq := cr_ofRat_ball_sub (hAppC (p + q) hpqB N).1 (hAppC (p + q) hpqB N).2
    have hpq' : -(CReal.ofRat (M * twoPowInv N)) ≤
        cCos (CReal.ofRat (p + q)) - CReal.ofRat (rtCosSum (p + q) N) ∧
        cCos (CReal.ofRat (p + q)) - CReal.ofRat (rtCosSum (p + q) N) ≤
        CReal.ofRat (M * twoPowInv N) :=
      ⟨by have h := CReal.neg_le_neg hpq.2; rwa [cr_neg_sub] at h,
       by have h := CReal.neg_le_neg hpq.1; rwa [CReal.neg_neg, cr_neg_sub] at h⟩
    have hr1 : -(CReal.ofRat (2 * M * twoPowInv N)) ≤
        CReal.ofRat (rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
          rtCosSum (p + q) N) :=
      CReal.ofRat_neg _ ▸ (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).1
    have hr2 : CReal.ofRat (rtCosSum p N * rtCosSum q N - rtSinSum p N * rtSinSum q N -
          rtCosSum (p + q) N) ≤ CReal.ofRat (2 * M * twoPowInv N) :=
      (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hrat_err).2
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
      rw [CReal.ofRat_sub, CReal.ofRat_sub]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      rw [show cCos (CReal.ofRat (p + q)) + -CReal.ofRat (rtCosSum (p + q) N) +
          (-(CReal.ofRat (rtCosSum p N * rtCosSum q N)) +
            CReal.ofRat (rtSinSum p N * rtSinSum q N) +
            CReal.ofRat (rtCosSum (p + q) N)) +
          (CReal.ofRat (rtCosSum p N * rtCosSum q N) +
            -(cCos (CReal.ofRat p) * cCos (CReal.ofRat q))) +
          (-(CReal.ofRat (rtSinSum p N * rtSinSum q N)) +
            cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) =
          cCos (CReal.ofRat (p + q)) + (-(cCos (CReal.ofRat p) * cCos (CReal.ofRat q)) +
            cSin (CReal.ofRat p) * cSin (CReal.ofRat q)) +
          ((-CReal.ofRat (rtCosSum (p + q) N) + CReal.ofRat (rtCosSum (p + q) N)) +
            ((-CReal.ofRat (rtCosSum p N * rtCosSum q N) +
              CReal.ofRat (rtCosSum p N * rtCosSum q N)) +
            (CReal.ofRat (rtSinSum p N * rtSinSum q N) +
              -(CReal.ofRat (rtSinSum p N * rtSinSum q N))))) by ac_rfl,
        CReal.neg_add_cancel, CReal.neg_add_cancel, CReal.add_neg_cancel,
        CReal.add_zero, CReal.add_zero, CReal.add_zero]
    rw [hrew, ← hSumB N]
    refine ⟨?_, ?_⟩
    · rw [CReal.neg_add, CReal.neg_add, CReal.neg_add, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact cr_add_le (cr_add_le (cr_add_le hpq'.1 (CReal.neg_le_neg hr2)) hm1.1)
        (CReal.neg_le_neg hm2.2)
    · rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
      exact cr_add_le (cr_add_le (cr_add_le hpq'.2
        (by have h := CReal.neg_le_neg hr1; rwa [CReal.neg_neg] at h)) hm1.2)
        (by have h := CReal.neg_le_neg hm2.1; rwa [CReal.neg_neg] at h)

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
      (f a - f b) * c1 + (g a - g b) * c2 := by
    rw [CReal.sub_mul, CReal.sub_mul, CReal.sub_eq_add_neg, CReal.neg_add,
      CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]; ac_rfl
  have hsum : CReal.ofRat (M * δ) * CReal.ofRat K + CReal.ofRat (M * δ) * CReal.ofRat K =
      CReal.ofRat (2 * K * M * δ) := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; congr 1
    rw [← r_two_mul]; ac_rfl
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · rw [CReal.ofRat_neg, ← hsum, CReal.neg_add]; exact cr_add_le hm1.1 hm2.1
  · rw [← hsum]; exact cr_add_le hm1.2 hm2.2

private theorem rt_cSin_cCos_add_right_rat (hR : RealRefSpec) (u : CReal) (q : Rat) :
    cSin (u + CReal.ofRat q) = cSin u * cCos (CReal.ofRat q) + cCos u * cSin (CReal.ofRat q) ∧
    cCos (u + CReal.ofRat q) = cCos u * cCos (CReal.ofRat q) - cSin u * cSin (CReal.ofRat q) := by
  obtain ⟨Bu, hBu, hu1, hu2⟩ := rt_creal_exists_nat_bound u
  let B : Nat := Bu + q.num.natAbs + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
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
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K1 : Rat))).mpr (Rat.neg_le_neg hle)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hc1', CReal.le_trans hc2' hcr⟩
  have hsB : -CReal.ofRat K ≤ cSin (CReal.ofRat q) ∧ cSin (CReal.ofRat q) ≤ CReal.ofRat K := by
    have hle : (K2 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K2 : Rat))).mpr (Rat.neg_le_neg hle)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hs1', CReal.le_trans hs2' hcr⟩
  have hBu_le : (Bu : Rat) ≤ (B : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_add_right Bu _) (Nat.le_succ _))
  have hSlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(Bu : Rat)) ≤ a → a ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-(Bu : Rat)) ≤ b → b ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cSin a - cSin b ∧ cSin a - cSin b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBu_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(Bu : Rat))).mpr (Rat.neg_le_neg hBu_le)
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
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(Bu : Rat))).mpr (Rat.neg_le_neg hBu_le)
    have h := hR.cCos_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hshift_in : ∀ t : CReal, CReal.ofRat (-(Bu : Rat)) ≤ t → t ≤ CReal.ofRat (Bu : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ t + CReal.ofRat q ∧ t + CReal.ofRat q ≤ CReal.ofRat (B : Rat) := by
    intro t ht1 ht2
    have hq1 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).1
    have hq2 := (CReal.ofRat_le_iff _ _).mpr (rt_rat_abs_le_iff.mp hq_abs).2
    have hsum1 := cr_add_le ht1 hq1; rw [← CReal.ofRat_add] at hsum1
    have hsum2 := cr_add_le ht2 hq2; rw [← CReal.ofRat_add] at hsum2
    refine ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr ?_) hsum1,
            CReal.le_trans hsum2 ((CReal.ofRat_le_iff _ _).mpr ?_)⟩
    · rw [hBcast, Rat.neg_add, Rat.neg_add, ← Rat.sub_eq_add_neg]
      exact Rat.le_trans (r_sub_le_sub Rat.le_refl (by decide : (0 : Rat) ≤ 1))
        (by rw [r_sub_zero]; exact Rat.le_refl)
    · rw [hBcast]; exact r_self_le_add (by decide)
  have hsub_q : ∀ a b : CReal, (a + CReal.ofRat q) - (b + CReal.ofRat q) = a - b := fun a b => by
    rw [CReal.sub_eq_add_neg, CReal.neg_add, show a + CReal.ofRat q + (-b + -CReal.ofRat q) =
      a + -b + (CReal.ofRat q + -CReal.ofRat q) by ac_rfl,
      CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
  constructor
  · exact rt_creal_eq_of_rat_eq_box (f := fun t => cSin (t + CReal.ofRat q))
      (g := fun t => cSin t * cCos (CReal.ofRat q) + cCos t * cSin (CReal.ofRat q))
      (lo := -(Bu : Rat)) (hi := (Bu : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cSin_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (hsub_q a b ▸ hxy)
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
          (hsub_q a b ▸ hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cCos (CReal.ofRat q)) (-cSin (CReal.ofRat q)) Bu hBu K M hKnn hMnn
        hcB ⟨CReal.neg_le_neg hsB.2,
          by have h1 := CReal.neg_le_neg hsB.1; rwa [CReal.neg_neg] at h1⟩
        hClip hSlip)
      (fun p _ _ => by
        rw [← CReal.ofRat_add, (rt_cSin_cCos_add_rat hR p q).2, CReal.mul_neg,
          ← CReal.sub_eq_add_neg])
      hu1 hu2
    rwa [CReal.mul_neg, ← CReal.sub_eq_add_neg] at h

public theorem rt_cSin_cCos_add (hR : RealRefSpec) (x y : CReal) :
    cSin (x + y) = cSin x * cCos y + cCos x * cSin y ∧
    cCos (x + y) = cCos x * cCos y - cSin x * cSin y := by
  obtain ⟨Bx, hBx, hx1, hx2⟩ := rt_creal_exists_nat_bound x
  obtain ⟨By, hBy, hy1, hy2⟩ := rt_creal_exists_nat_bound y
  let B : Nat := Bx + By + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 _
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
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K1 : Rat))).mpr (Rat.neg_le_neg hle)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hc1', CReal.le_trans hc2' hcr⟩
  have hsB : -CReal.ofRat K ≤ cSin x ∧ cSin x ≤ CReal.ofRat K := by
    have hle : (K2 : Rat) ≤ K := by
      rw [hKdef]; exact Rat.natCast_le_natCast.mpr (Nat.le_max_right _ _)
    have hcr := (CReal.ofRat_le_iff _ _).mpr hle
    have hcr2 := (CReal.ofRat_le_iff (-K) (-(K2 : Rat))).mpr (Rat.neg_le_neg hle)
    rw [CReal.ofRat_neg] at hcr2
    exact ⟨CReal.le_trans hcr2 hs1', CReal.le_trans hs2' hcr⟩
  have hBy_le : (By : Rat) ≤ (B : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_add_left By _) (Nat.le_succ _))
  have hSlip : ∀ a b : CReal, ∀ δ : Rat, 0 ≤ δ →
      CReal.ofRat (-(By : Rat)) ≤ a → a ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(By : Rat)) ≤ b → b ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-δ) ≤ a - b ∧ a - b ≤ CReal.ofRat δ →
      CReal.ofRat (-(M * δ)) ≤ cSin a - cSin b ∧ cSin a - cSin b ≤ CReal.ofRat (M * δ) := by
    intro a b δ hδ ha1 ha2 hb1 hb2 hxy
    have hle1 := (CReal.ofRat_le_iff _ _).mpr hBy_le
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(By : Rat))).mpr (Rat.neg_le_neg hBy_le)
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
    have hle2 := (CReal.ofRat_le_iff (-(B : Rat)) (-(By : Rat))).mpr (Rat.neg_le_neg hBy_le)
    have h := hR.cCos_lip B hB hδ ⟨CReal.le_trans hle2 ha1, CReal.le_trans ha2 hle1⟩
      ⟨CReal.le_trans hle2 hb1, CReal.le_trans hb2 hle1⟩ hxy
    dsimp only at h; rwa [← hMdef] at h
  have hshift_in : ∀ t : CReal, CReal.ofRat (-(By : Rat)) ≤ t → t ≤ CReal.ofRat (By : Rat) →
      CReal.ofRat (-(B : Rat)) ≤ x + t ∧ x + t ≤ CReal.ofRat (B : Rat) := fun t ht1 ht2 => by
    have hsum1 := cr_add_le hx1 ht1; rw [← CReal.ofRat_add] at hsum1
    have hsum2 := cr_add_le hx2 ht2; rw [← CReal.ofRat_add] at hsum2
    refine ⟨CReal.le_trans ((CReal.ofRat_le_iff _ _).mpr ?_) hsum1,
            CReal.le_trans hsum2 ((CReal.ofRat_le_iff _ _).mpr ?_)⟩
    · rw [hBcast, Rat.neg_add, Rat.neg_add, ← Rat.sub_eq_add_neg]
      exact Rat.le_trans (r_sub_le_sub Rat.le_refl (by decide : (0 : Rat) ≤ 1))
        (by rw [r_sub_zero]; exact Rat.le_refl)
    · rw [hBcast]; exact r_self_le_add (by decide)
  have hsub_x : ∀ a b : CReal, (x + a) - (x + b) = a - b := fun a b => by
    rw [CReal.sub_eq_add_neg, CReal.neg_add, show x + a + (-x + -b) =
      a + -b + (x + -x) by ac_rfl, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
  constructor
  · have h := rt_creal_eq_of_rat_eq_box (f := fun t => cSin (x + t))
      (g := fun t => cCos t * cSin x + cSin t * cCos x)
      (lo := -(By : Rat)) (hi := (By : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cSin_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (hsub_x a b ▸ hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cSin x) (cCos x) By hBy K M hKnn hMnn hsB hcB hClip hSlip)
      (fun q _ _ => by rw [(rt_cSin_cCos_add_right_rat hR x q).1]; ac_rfl)
      hy1 hy2
    rw [h]; ac_rfl
  · have h := rt_creal_eq_of_rat_eq_box (f := fun t => cCos (x + t))
      (g := fun t => cCos t * cCos x + cSin t * (-cSin x))
      (lo := -(By : Rat)) (hi := (By : Rat)) (Lf := M) (Lg := 2 * K * M) hMnn
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hKnn) hMnn)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h := hR.cCos_lip B hB hδ (hshift_in a ha1 ha2) (hshift_in b hb1 hb2)
          (hsub_x a b ▸ hxy)
        dsimp only at h; rwa [← hMdef] at h)
      (rt_lin_lip cCos cSin (cCos x) (-cSin x) By hBy K M hKnn hMnn
        hcB ⟨CReal.neg_le_neg hsB.2,
          by have h1 := CReal.neg_le_neg hsB.1; rwa [CReal.neg_neg] at h1⟩
        hClip hSlip)
      (fun q _ _ => by
        rw [(rt_cSin_cCos_add_right_rat hR x q).2, CReal.mul_neg, ← CReal.sub_eq_add_neg,
          CReal.mul_comm (cCos (CReal.ofRat q)), CReal.mul_comm (cSin (CReal.ofRat q))])
      hy1 hy2
    rwa [CReal.mul_neg, ← CReal.sub_eq_add_neg, CReal.mul_comm (cCos y),
      CReal.mul_comm (cSin y)] at h

/-! ## 3. Derived `cSin` / `cCos` Identities, Bounds, & Quadratic Error Lemmas -/

public theorem rt_cSin_sq_add_cCos_sq (hR : RealRefSpec) (x : CReal) :
    cSin x * cSin x + cCos x * cCos x = 1 := by
  have h := (rt_cSin_cCos_add hR x (-x)).2
  rw [CReal.add_neg_cancel, rt_cCos_zero hR, rt_cSin_neg hR, rt_cCos_neg hR,
    CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm] at h
  exact h.symm

private theorem rt_bounds_of_sq_le_one {t : CReal} (hsq : t * t ≤ 1) :
    CReal.ofRat (-1) ≤ t ∧ t ≤ CReal.ofRat 1 := by
  have hle1 : ∀ u : CReal, u * u ≤ 1 → u ≤ 1 := fun u hu => by
    rcases CReal.le_total u 1 with h | h
    · exact h
    · by_cases heq : u = 1
      · rw [heq]; exact CReal.le_refl 1
      · exfalso
        have hgt : 1 < u := ⟨h, Ne.symm heq⟩
        have hupos : (0 : CReal) < u := cr_lt_trans CReal.zero_lt_one hgt
        have h1 := CReal.mul_lt_mul_of_pos_left hgt hupos
        rw [CReal.mul_one] at h1
        have h2 := cr_lt_trans hgt h1
        exact h2.2 (CReal.le_antisymm h2.1 hu)
  have hp := hle1 t hsq
  have hn := hle1 (-t) (by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]; exact hsq)
  have hlo := CReal.neg_le_neg hn
  rw [CReal.neg_neg, ← CReal.ofRat_one, ← CReal.ofRat_neg] at hlo
  exact ⟨hlo, by rwa [CReal.ofRat_one]⟩

public theorem rt_cSin_bounds (hR : RealRefSpec) (x : CReal) :
    CReal.ofRat (-1) ≤ cSin x ∧ cSin x ≤ CReal.ofRat 1 :=
  rt_bounds_of_sq_le_one (cr_le_of_add_nonneg (rt_cSin_sq_add_cCos_sq hR x) (CReal.sq_nonneg _))

public theorem rt_cCos_bounds (hR : RealRefSpec) (x : CReal) :
    CReal.ofRat (-1) ≤ cCos x ∧ cCos x ≤ CReal.ofRat 1 :=
  rt_bounds_of_sq_le_one (cr_le_of_add_nonneg
    (CReal.add_comm _ _ ▸ rt_cSin_sq_add_cCos_sq hR x) (CReal.sq_nonneg _))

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
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have ha0 : q ^ (2 * 0 + 1) / (natFact (2 * 0 + 1) : Rat) = q := by
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        simp only [Nat.mul_zero, Nat.zero_add, Rat.pow_one, natFact, Nat.mul_one, h1, r_div_one]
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
    have hn1 : CReal.ofRat (-1) ≤ CReal.ofRat 0 := (CReal.ofRat_le_iff _ _).mpr (by decide)
    have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ
      ⟨by rw [h1]; exact CReal.le_trans hn1 ha1, by rw [h1]; exact ha2⟩
      ⟨by rw [h1]; exact CReal.le_trans hn1 hb1, by rw [h1]; exact hb2⟩ hxy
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
    exact ⟨cr_neg_le_of_nonneg h.1 hx, h.2⟩
  · have h := rt_cSin_bounds hR x
    rw [CReal.ofRat_neg, CReal.ofRat_one] at h
    exact ⟨CReal.le_trans (CReal.neg_le_neg hge) h.1, CReal.le_trans h.2 hge⟩

public theorem rt_cSin_cCos_basic (hR : RealRefSpec) (x : CReal) :
    cSin 0 = 0 ∧ cCos 0 = 1 ∧ cSin (-x) = -cSin x ∧ cCos (-x) = cCos x ∧
    (0 ≤ x → -x ≤ cSin x ∧ cSin x ≤ x) :=
  ⟨rt_cSin_zero hR, rt_cCos_zero hR, rt_cSin_neg hR x, rt_cCos_neg hR x, rt_cSin_abs_le hR⟩

private theorem rt_cCos_double_sin (hR : RealRefSpec) (x : CReal) :
    cCos x = 1 - CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) *
      cSin (CReal.ofRat (1 / 2) * x)) := by
  have h := (rt_cSin_cCos_add hR (CReal.ofRat (1 / 2) * x) (CReal.ofRat (1 / 2) * x)).2
  have hsq := rt_cSin_sq_add_cCos_sq hR (CReal.ofRat (1 / 2) * x)
  rw [cr_half_add_half] at h
  have hcsq : cCos (CReal.ofRat (1 / 2) * x) * cCos (CReal.ofRat (1 / 2) * x) =
      1 - cSin (CReal.ofRat (1 / 2) * x) * cSin (CReal.ofRat (1 / 2) * x) := by
    have h1 := congrArg (· + -(cSin (CReal.ofRat (1 / 2) * x) * cSin (CReal.ofRat (1 / 2) * x))) hsq
    rwa [CReal.add_comm (cSin _ * _), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      ← CReal.sub_eq_add_neg] at h1
  rw [h, hcsq, cr_two_mul, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    CReal.neg_add, CReal.add_assoc]

public theorem rt_cCos_ge_half_unit (hR : RealRefSpec) {x : CReal}
    (hx1 : CReal.ofRat (-1) ≤ x) (hx2 : x ≤ 1) : CReal.ofRat (1 / 2) ≤ cCos x := by
  have hhalf := rt_cCos_double_sin hR x
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr r_half_nn
  have hsin_le : -(CReal.ofRat (1 / 2)) ≤ cSin (CReal.ofRat (1 / 2) * x) ∧
      cSin (CReal.ofRat (1 / 2) * x) ≤ CReal.ofRat (1 / 2) := by
    rcases CReal.le_total 0 x with hge | hle
    · have h1 := rt_cSin_abs_le hR (CReal.mul_nonneg hhalf_nn hge)
      have h2 := CReal.mul_le_mul_of_nonneg_left hx2 hhalf_nn; rw [CReal.mul_one] at h2
      exact ⟨CReal.le_trans (CReal.neg_le_neg h2) h1.1, CReal.le_trans h1.2 h2⟩
    · have hnx : 0 ≤ -x := cr_neg_nonneg hle
      have h1 := rt_cSin_abs_le hR (CReal.mul_nonneg hhalf_nn hnx)
      rw [CReal.mul_neg, rt_cSin_neg hR] at h1
      have hnx1 : -x ≤ 1 := by
        have h := CReal.neg_le_neg hx1; rwa [CReal.ofRat_neg, CReal.ofRat_one, CReal.neg_neg] at h
      have h2 := CReal.mul_le_mul_of_nonneg_left hnx1 hhalf_nn
      rw [CReal.mul_one, CReal.mul_neg] at h2
      refine ⟨?_, ?_⟩
      · have h := CReal.neg_le_neg (CReal.le_trans h1.2 h2); rwa [CReal.neg_neg] at h
      · have h := CReal.neg_le_neg (CReal.le_trans (CReal.neg_le_neg h2) h1.1)
        rwa [CReal.neg_neg, CReal.neg_neg] at h
  have hsq_le := rt_creal_mul_abs_bound hsin_le hsin_le
  rw [hhalf]
  have h14 : CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) = CReal.ofRat (1 / 4) := by
    rw [← CReal.ofRat_mul, r_half_mul_half]
  rw [h14] at hsq_le
  have h24 : CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) * cSin (CReal.ofRat (1 / 2) * x)) ≤
      CReal.ofRat (1 / 2) := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hsq_le.2 ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    rwa [← CReal.ofRat_mul, r_two_mul_quarter] at h1
  have h1m : (1 : CReal) - CReal.ofRat (1 / 2) = CReal.ofRat (1 / 2) := by
    rw [← CReal.ofRat_one, ← CReal.ofRat_sub, r_one_sub_half]
  conv => lhs; rw [← h1m]
  exact cr_sub_le_sub (CReal.le_refl 1) h24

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
      rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    have h2 : ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
        (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) 2 = q - q ^ 3 / 6 := by
      change (0 + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 1 / (natFact 1 : Rat))) +
        (if 1 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 3 / (natFact 3 : Rat)) = q - q ^ 3 / 6
      have h1 : (natFact 1 : Rat) = 1 := rfl
      have h6 : (natFact 3 : Rat) = 6 := by decide
      rw [h1, h6, Rat.pow_one]
      simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, r_div_one, Rat.zero_add,
        Nat.one_mod, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    rw [heq N]; rwa [h2] at hle
  have hge_56 : CReal.ofRat (5 / 6) * x ≤ cSin x := by
    have hrat : ∀ q : Rat, 0 ≤ q → q ≤ 1 →
        CReal.ofRat (5 / 6) * CReal.ofRat q ≤ cSin (CReal.ofRat q) := by
      intro q hq0 hq1
      have hq2 : q ^ 3 ≤ q := by
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
        have h1 := Rat.mul_le_mul_of_nonneg_left hq1 hq0; rw [Rat.mul_one] at h1
        have h2 := Rat.mul_le_mul_of_nonneg_left hq1 (Rat.mul_nonneg hq0 hq0)
        rw [Rat.mul_one] at h2; exact Rat.le_trans h2 h1
      have hle : (5 / 6 : Rat) * q ≤ q - q ^ 3 / 6 := by
        have h1 := rt_rat_div_le_div_right hq2 (by decide : (0 : Rat) ≤ 6)
        have h2 := r_sub_le_sub (Rat.le_refl (a := q)) h1
        have h3 : (5 / 6 : Rat) * q = q - q / 6 := by
          have hq1 : q = (5 / 6 : Rat) * q + (1 / 6 : Rat) * q := by
            rw [← Rat.add_mul, r_56_add_16, Rat.one_mul]
          conv => rhs; arg 1; rw [hq1]
          rw [Rat.div_def (1 : Rat), Rat.div_def q, Rat.one_mul, Rat.mul_comm q, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        rwa [← h3] at h2
      exact CReal.le_trans (by rw [← CReal.ofRat_mul]; exact (CReal.ofRat_le_iff _ _).mpr hle)
        (hge_rat q hq0 hq1)
    have h56_nn : (0 : CReal) ≤ CReal.ofRat (5 / 6) :=
      (CReal.ofRat_le_iff 0 (5 / 6)).mpr (Rat.le_of_lt r_56_pos)
    exact rt_creal_le_of_rat_le_box (f := fun t => CReal.ofRat (5 / 6) * t) (g := cSin)
      (lo := 0) (hi := 1) (Lf := 5 / 6) (Lg := M) (Rat.le_of_lt r_56_pos) hMnn
      (fun a b δ _ _ _ _ _ hxy => by
        have h1 := CReal.mul_le_mul_of_nonneg_left hxy.1 h56_nn
        have h2 := CReal.mul_le_mul_of_nonneg_left hxy.2 h56_nn
        rw [← CReal.ofRat_mul, Rat.mul_neg] at h1
        rw [← CReal.ofRat_mul] at h2
        rw [← CReal.mul_sub]; exact ⟨h1, h2⟩)
      (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        have hn1 : CReal.ofRat (-1) ≤ CReal.ofRat 0 := (CReal.ofRat_le_iff _ _).mpr (by decide)
        have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ
          ⟨by rw [h1]; exact CReal.le_trans hn1 ha1, by rw [h1]; exact ha2⟩
          ⟨by rw [h1]; exact CReal.le_trans hn1 hb1, by rw [h1]; exact hb2⟩ hxy
        dsimp only at h; rwa [← hMdef] at h)
      hrat hx0.1 hx1
  have hpos : (0 : CReal) < CReal.ofRat (5 / 6) * x := by
    have := CReal.mul_lt_mul_of_pos_left hx0 ((CReal.ofRat_lt_iff 0 (5 / 6)).mpr r_56_pos)
    rwa [CReal.mul_zero] at this
  exact cr_lt_of_lt_of_le hpos hge_56

public theorem rt_cCos_sub_one_quad (hR : RealRefSpec) (x : CReal) :
    -(x * x) ≤ cCos x - 1 ∧ cCos x - 1 ≤ x * x := by
  have hhalf : 1 - cCos x = CReal.ofRat 2 * (cSin (CReal.ofRat (1 / 2) * x) *
      cSin (CReal.ofRat (1 / 2) * x)) := by
    have h := congrArg (1 - ·) (rt_cCos_double_sin hR x)
    rwa [CReal.sub_eq_add_neg 1, CReal.sub_eq_add_neg 1, CReal.sub_eq_add_neg 1, CReal.neg_add,
      CReal.neg_neg, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add,
      ← CReal.sub_eq_add_neg] at h
  have hsin_abs : ∀ t : CReal, cSin t * cSin t ≤ t * t := fun t => by
    rcases CReal.le_total 0 t with hge | hle
    · have h := rt_cSin_abs_le hR hge
      exact (rt_creal_mul_abs_bound h h).2
    · have h := rt_cSin_abs_le hR (cr_neg_nonneg hle)
      rw [rt_cSin_neg hR] at h
      have hsym : -(-t) ≤ cSin t ∧ cSin t ≤ -t :=
        ⟨by have h1 := CReal.neg_le_neg h.2; rwa [CReal.neg_neg (cSin t)] at h1,
         by have h1 := CReal.neg_le_neg h.1; rwa [CReal.neg_neg, CReal.neg_neg] at h1⟩
      have hm := rt_creal_mul_abs_bound hsym hsym
      have hsq : (-t) * (-t) = t * t := by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
      exact (hsq ▸ hm).2
  have hle := hsin_abs (CReal.ofRat (1 / 2) * x)
  have hnn : 0 ≤ 1 - cCos x := by
    rw [hhalf]
    exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) (CReal.sq_nonneg _)
  have hup : 1 - cCos x ≤ x * x := by
    rw [hhalf]
    have h1 := CReal.mul_le_mul_of_nonneg_left hle ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    have h2 : CReal.ofRat 2 * ((CReal.ofRat (1 / 2) * x) * (CReal.ofRat (1 / 2) * x)) =
        CReal.ofRat (1 / 2) * (x * x) := by
      rw [show CReal.ofRat 2 * ((CReal.ofRat (1 / 2) * x) * (CReal.ofRat (1 / 2) * x)) =
          (CReal.ofRat 2 * (CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2))) * (x * x) by ac_rfl,
        ← CReal.ofRat_mul, r_half_mul_half, ← CReal.ofRat_mul, r_two_mul_quarter]
    rw [h2] at h1
    have hhalf1 : CReal.ofRat (1 / 2) ≤ 1 :=
      (CReal.ofRat_le_iff (1 / 2) 1).mpr (Rat.le_of_lt r_half_lt_one)
    have h3 := CReal.mul_le_mul_of_nonneg_right hhalf1 (CReal.sq_nonneg x)
    rw [CReal.one_mul] at h3; exact CReal.le_trans h1 h3
  refine ⟨by have h := CReal.neg_le_neg hup; rwa [cr_neg_sub] at h, ?_⟩
  have h := CReal.neg_le_neg hnn; rw [cr_neg_sub, CReal.neg_zero] at h
  exact CReal.le_trans h (CReal.sq_nonneg x)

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
        rt_ratSum_congr fun i _ => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have h2 : ratSum (fun i => (if i % 2 = 1 then (-1 : Rat) else 1) *
          (q ^ (2 * i + 1) / (natFact (2 * i + 1) : Rat))) 2 = q - q ^ 3 / 6 := by
        change (0 + (if 0 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 1 / (natFact 1 : Rat))) +
          (if 1 % 2 = 1 then (-1 : Rat) else 1) * (q ^ 3 / (natFact 3 : Rat)) = q - q ^ 3 / 6
        have h1 : (natFact 1 : Rat) = 1 := rfl
        have h6 : (natFact 3 : Rat) = 6 := by decide
        rw [h1, h6, Rat.pow_one]
        simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte, Rat.one_mul, r_div_one, Rat.zero_add,
          Nat.one_mod, Rat.neg_mul, ← Rat.sub_eq_add_neg]
      rw [heq N]; rw [h2] at hle
      have hq3 : q ^ 3 / 6 ≤ q * q := by
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
        have h1 := Rat.mul_le_mul_of_nonneg_left hq1 (Rat.mul_nonneg hq0 hq0)
        rw [Rat.mul_one] at h1
        have h2 := rt_rat_div_le_div_left (a := q * q * q)
          (Rat.mul_nonneg (Rat.mul_nonneg hq0 hq0) hq0)
          (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) ≤ 6)
        rw [r_div_one] at h2
        exact Rat.le_trans h2 h1
      exact Rat.le_trans (r_sub_le_sub Rat.le_refl hq3) hle
    have hge_t : t - t * t ≤ cSin t :=
      rt_creal_le_of_rat_le_box (f := fun s => s - s * s) (g := cSin) (lo := 0) (hi := 1)
        (Lf := 3) (Lg := M) (by decide) hMnn
        (fun a b δ _ ha1 ha2 hb1 hb2 hxy => by
          have hfac : (a - a * a) - (b - b * b) = (a - b) * (1 - (a + b)) := by
            rw [CReal.mul_sub, CReal.mul_one, CReal.sub_mul, CReal.mul_add, CReal.mul_add,
              CReal.mul_comm b a]
            simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
            rw [show a + -b + (-(a * a) + -(a * b) + (a * b + b * b)) =
                a + -(a * a) + (-b + b * b) + (-(a * b) + a * b) by ac_rfl,
              CReal.neg_add_cancel, CReal.add_zero]
          rw [hfac]
          have h1ab_lo : -CReal.ofRat 3 ≤ 1 - (a + b) := by
            have hsum := cr_add_le ha2 hb2; rw [← CReal.ofRat_add, r_nadd 1 1 2 rfl] at hsum
            have h1 := cr_sub_le_sub (CReal.le_refl (1 : CReal)) hsum
            have h12 : (1 : Rat) - 2 = -1 := by
              rw [← r_nadd 1 1 2 rfl, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
                Rat.add_neg_cancel, Rat.zero_add]
            rw [← CReal.ofRat_one, ← CReal.ofRat_sub, h12] at h1
            exact CReal.le_trans ((CReal.ofRat_le_iff (-3) (-1)).mpr (by decide) |>
              (CReal.ofRat_neg 3 ▸ ·)) h1
          have h1ab_hi : 1 - (a + b) ≤ CReal.ofRat 3 := by
            have hsum := cr_add_le ha1 hb1; rw [CReal.ofRat_zero, CReal.add_zero] at hsum
            have h1 := cr_sub_le_sub (CReal.le_refl (1 : CReal)) hsum
            rw [CReal.sub_zero, ← CReal.ofRat_one] at h1
            exact CReal.le_trans h1 ((CReal.ofRat_le_iff 1 3).mpr (by decide))
          have hm := rt_creal_mul_abs_bound (u := a - b) (v := 1 - (a + b))
            (Bu := CReal.ofRat δ) (Bv := CReal.ofRat 3)
            ⟨by rw [← CReal.ofRat_neg]; exact hxy.1, hxy.2⟩ ⟨h1ab_lo, h1ab_hi⟩
          have heq : CReal.ofRat δ * CReal.ofRat 3 = CReal.ofRat (3 * δ) := by
            rw [← CReal.ofRat_mul, Rat.mul_comm]
          rw [heq] at hm; exact ⟨by rw [CReal.ofRat_neg]; exact hm.1, hm.2⟩)
        (fun a b δ hδ ha1 ha2 hb1 hb2 hxy => by
          have h1 : ((1 : Nat) : Rat) = 1 := rfl
          have hn1 : CReal.ofRat (-1) ≤ CReal.ofRat 0 := (CReal.ofRat_le_iff _ _).mpr (by decide)
          have h := hR.cSin_lip 1 (Nat.le_refl 1) hδ
            ⟨by rw [h1]; exact CReal.le_trans hn1 ha1, by rw [h1]; exact ha2⟩
            ⟨by rw [h1]; exact CReal.le_trans hn1 hb1, by rw [h1]; exact hb2⟩ hxy
          dsimp only at h; rwa [← hMdef] at h)
        (fun q h1 h2 => by
          have h := hge_rat q h1 h2; rw [CReal.ofRat_sub, CReal.ofRat_mul] at h; exact h)
        ht0 ht1
    refine ⟨?_, CReal.le_trans (by
        have h := CReal.add_le_add_right (-t) hle_t
        rwa [← CReal.sub_eq_add_neg, CReal.add_neg_cancel] at h) (CReal.sq_nonneg t)⟩
    have h := CReal.add_le_add_right (-t) hge_t
    rwa [CReal.sub_eq_add_neg t, CReal.add_comm t, CReal.add_assoc,
      CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h
  have h2x2 : ∀ t : CReal, t * t ≤ CReal.ofRat 2 * (t * t) := fun t => by
    have h := CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff 1 2).mpr (by decide))
      (CReal.sq_nonneg t)
    rwa [CReal.ofRat_one, CReal.one_mul] at h
  rcases CReal.le_total 0 x with hge | hle
  · rcases CReal.le_total x 1 with h1 | h1
    · have h := hunit x hge h1; have h2 := h2x2 x
      exact ⟨CReal.le_trans (CReal.neg_le_neg h2) h.1, CReal.le_trans h.2 h2⟩
    · have hb := rt_cSin_bounds hR x
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
      have hx2 : x ≤ x * x := by
        have := CReal.mul_le_mul_of_nonneg_left h1 hge; rwa [CReal.mul_one] at this
      have h1x : 1 ≤ x * x := CReal.le_trans h1 hx2
      have hsum : 1 + x ≤ CReal.ofRat 2 * (x * x) := by
        rw [cr_two_mul]; exact cr_add_le h1x hx2
      refine ⟨CReal.le_trans (CReal.neg_le_neg hsum) ?_, CReal.le_trans ?_ hsum⟩
      · rw [CReal.neg_add, CReal.sub_eq_add_neg]
        exact cr_add_le hb.1 (CReal.le_refl _)
      · rw [CReal.sub_eq_add_neg]
        exact cr_add_le hb.2 (cr_neg_le_of_nonneg hge hge)
  · have hnx : 0 ≤ -x := cr_neg_nonneg hle
    rcases CReal.le_total (-x) 1 with h1 | h1
    · have h := hunit (-x) hnx h1
      rw [rt_cSin_neg hR] at h
      have hsq : (-x) * (-x) = x * x := by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
      rw [hsq] at h
      have hrew : -cSin x - -x = -(cSin x - x) := by
        rw [CReal.sub_eq_add_neg, CReal.neg_neg, CReal.add_comm, ← CReal.sub_eq_add_neg,
          ← cr_neg_sub]
      rw [hrew] at h
      have h2 := h2x2 x
      refine ⟨CReal.le_trans (CReal.neg_le_neg h2) ?_, CReal.le_trans ?_ h2⟩
      · have h' := CReal.neg_le_neg h.2; rwa [CReal.neg_neg] at h'
      · have h' := CReal.neg_le_neg h.1; rwa [CReal.neg_neg, CReal.neg_neg] at h'
    · have hb := rt_cSin_bounds hR x
      rw [CReal.ofRat_neg, CReal.ofRat_one] at hb
      have hx2 : -x ≤ x * x := by
        have := CReal.mul_le_mul_of_nonneg_left h1 hnx
        rw [CReal.mul_one, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at this; exact this
      have h1x : 1 ≤ x * x := CReal.le_trans h1 hx2
      have hsum : 1 + -x ≤ CReal.ofRat 2 * (x * x) := by
        rw [cr_two_mul]; exact cr_add_le h1x hx2
      refine ⟨CReal.le_trans (CReal.neg_le_neg hsum) ?_, CReal.le_trans ?_ hsum⟩
      · rw [CReal.neg_add, CReal.neg_neg, CReal.sub_eq_add_neg]
        exact cr_add_le hb.1 (CReal.le_trans hle hnx)
      · rw [CReal.sub_eq_add_neg]
        exact cr_add_le hb.2 (CReal.le_refl _)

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
