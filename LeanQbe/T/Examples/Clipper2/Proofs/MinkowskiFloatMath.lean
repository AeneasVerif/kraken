/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Minkowski
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreF64Math
import LeanQbe.T.Examples.Clipper2.Proofs.MinkowskiMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.MinkowskiFloatMath: Track B (Part 2) machine-checked
  IEEE-754 binary64 (`IsIEEE64Rounding`) `PathD` scaling/unscaling precision bounds for
  `LeanQbe.T.Examples.Clipper2.Ref.Minkowski` (complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.MinkowskiMath`).
  Proves:
  1. `minkowskiD_coord_precision_bound`: universal single-coordinate IEEE-754 binary64
     scaling + `Int64` combine + unscaling error bound
     `≤ (1 + 5 * f64Eps) / 10^p + 8 * f64Eps * (|a| + |b|)` across all `p ∈ [-8, 8]`.
  2. `minkowskiD_quad_precision_bound`: end-to-end quad count and per-vertex binary64 error
     bounds for `minkowskiDQuads` across all `IsIEEE64Rounding rn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat` / `Nat` Micro-Kit -/

private theorem mf_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem mf_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

private theorem mf_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem mf_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  rw [Rat.le_iff_sub_nonneg] at h ⊢
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]; exact h

private theorem mf_mul_le_left {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  rat_mul_le_mul_of_nonneg_left h hc

private theorem mf_mul_le_right {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  rat_mul_le_mul_of_nonneg_right h hc

private theorem mf_div_le_div {a b c : Rat} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))

private theorem mf_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem mf_div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem mf_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm d⁻¹ b⁻¹,
    Rat.mul_assoc a b⁻¹, ← Rat.mul_assoc b⁻¹ c d⁻¹, Rat.mul_comm b⁻¹ c,
    Rat.mul_assoc c b⁻¹ d⁻¹, ← Rat.mul_assoc a c]

private theorem mf_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem mf_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, mf_sub_mul]

private theorem mf_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem mf_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

private theorem mf_ratAbs_sub_le (a b c : Rat) :
    ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    simp only [Rat.sub_eq_add_neg]
    rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]; exact ratAbs_add_le (a - b) (b - c)

private theorem mf_ratAbs_div {a b : Rat} (hb : 0 < b) : ratAbs (a / b) = ratAbs a / b := by
  rw [ratAbs_div, ratAbs_of_nonneg (Rat.le_of_lt hb)]

private theorem mf_natCast_pos_rat {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  simpa only [Rat.intCast_natCast] using Rat.intCast_pos.mpr (Int.ofNat_lt.mpr h)

private theorem mf_rat_div_le_div_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have h1 := rat_div_le_div (a := (a : Int)) (b := (b : Int)) (c := (c : Int)) (d := (d : Int))
    (Int.ofNat_lt.mpr hb) (Int.ofNat_lt.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
  simpa only [Rat.intCast_natCast] using h1

private theorem mf_rat_div_le_nat {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  have h1 := rat_div_le_int (a := (a : Int)) (b := (b : Int)) (c := (c : Int))
    (Int.ofNat_lt.mpr hb) (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
  simpa only [Rat.intCast_natCast] using h1

private theorem mf_frac_nn (a b : Nat) (hb : 0 < b) : (0 : Rat) ≤ (a : Rat) / (b : Rat) :=
  mf_div_nn (rat_natCast_le (Nat.zero_le a)) (mf_natCast_pos_rat hb)

private theorem mf_frac_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) :=
  mf_div_pos (mf_natCast_pos_rat ha) (mf_natCast_pos_rat hb)

private theorem mf_frac_eq (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat) :=
  Rat.le_antisymm (mf_rat_div_le_div_nat hb hd (Nat.le_of_eq h))
    (mf_rat_div_le_div_nat hd hb (Nat.le_of_eq h.symm))

private theorem mf_frac_mul (a b c d : Nat) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) =
      ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) := by
  rw [mf_div_mul_div, Rat.natCast_mul, Rat.natCast_mul]

private theorem mf_frac_add (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a * d + c * b : Nat) : Rat) / ((b * d : Nat) : Rat) := by
  have hbne := rat_ne_zero_of_pos (mf_natCast_pos_rat hb)
  have hdne := rat_ne_zero_of_pos (mf_natCast_pos_rat hd)
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, mf_add_div,
    Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  congr 1
  · rw [← Rat.mul_assoc ((a : Rat) * (d : Rat)), Rat.mul_assoc (a : Rat) (d : Rat),
      Rat.mul_inv_cancel _ hdne, Rat.mul_one]
  · rw [Rat.mul_comm (d : Rat)⁻¹ (b : Rat)⁻¹, ← Rat.mul_assoc ((c : Rat) * (b : Rat)),
      Rat.mul_assoc (c : Rat) (b : Rat), Rat.mul_inv_cancel _ hbne, Rat.mul_one]

private theorem mf_frac_inv (a b : Nat) :
    ((a : Rat) / (b : Rat))⁻¹ = (b : Rat) / (a : Rat) := by
  rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]

private theorem mf_frac_mul_eq (a b c d p q : Nat) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : a * c * q = p * (b * d)) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) = (p : Rat) / (q : Rat) := by
  rw [mf_frac_mul a b c d]
  exact mf_frac_eq (a * c) (b * d) p q (Nat.mul_pos hb hd) hq h

private theorem mf_frac_mul_le (a b c d p q : Nat) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : a * c * q ≤ p * (b * d)) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) ≤ (p : Rat) / (q : Rat) := by
  rw [mf_frac_mul a b c d]
  exact mf_rat_div_le_div_nat (Nat.mul_pos hb hd) hq h

private theorem mf_frac_mul_le_nat (a b c d p : Nat) (hb : 0 < b) (hd : 0 < d)
    (h : a * c ≤ p * (b * d)) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) ≤ (p : Rat) := by
  rw [mf_frac_mul a b c d]
  exact mf_rat_div_le_nat (Nat.mul_pos hb hd) h

private theorem mf_frac_add_eq (a b c d p q : Nat) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : (a * d + c * b) * q = p * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (p : Rat) / (q : Rat) := by
  rw [mf_frac_add a b c d hb hd]
  exact mf_frac_eq (a * d + c * b) (b * d) p q (Nat.mul_pos hb hd) hq h

private theorem mf_frac_add_le (a b c d p q : Nat) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : (a * d + c * b) * q ≤ p * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) ≤ (p : Rat) / (q : Rat) := by
  rw [mf_frac_add a b c d hb hd]
  exact mf_rat_div_le_div_nat (Nat.mul_pos hb hd) hq h

private theorem mf_one_add_frac_eq (a b p q : Nat) (hb : 0 < b) (hq : 0 < q)
    (h : (b + a) * q = p * b) :
    (1 : Rat) + (a : Rat) / (b : Rat) = (p : Rat) / (q : Rat) := by
  have h1 := mf_frac_add_eq 1 1 a b p q (by decide) hb hq (by simpa [Nat.add_comm] using h)
  rwa [show ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 from r_div_one 1] at h1

private theorem mf_frac_add_one_le (a b p q : Nat) (hb : 0 < b) (hq : 0 < q)
    (h : (a + b) * q ≤ p * b) :
    (a : Rat) / (b : Rat) + (1 : Rat) ≤ (p : Rat) / (q : Rat) := by
  rw [Rat.add_comm, mf_one_add_frac_eq a b (a + b) b hb hb (by rw [Nat.add_comm])]
  exact mf_rat_div_le_div_nat hb hq h

private theorem mf_nat_mul_frac_eq (k a b p q : Nat) (hb : 0 < b) (hq : 0 < q)
    (h : k * a * q = p * b) :
    (k : Rat) * ((a : Rat) / (b : Rat)) = (p : Rat) / (q : Rat) := by
  rw [mf_mul_div_assoc, ← Rat.natCast_mul]
  exact mf_frac_eq (k * a) b p q hb hq h

private theorem mf_nat_mul_nat (a b : Nat) : (a : Rat) * (b : Rat) = ((a * b : Nat) : Rat) :=
  (Rat.natCast_mul a b).symm

private theorem mf_nat_add_nat (a b : Nat) : (a : Rat) + (b : Rat) = ((a + b : Nat) : Rat) :=
  (Rat.natCast_add a b).symm

private theorem mf_nat_pow2_le (m n : Nat) (h : m ≤ n) : 2 ^ m ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem mf_nat_pow2_mul_le (a m k n : Nat) (h1 : a ≤ 2 ^ m) (h2 : m + k ≤ n) :
    a * 2 ^ k ≤ 2 ^ n := by
  have h3 : a * 2 ^ k ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
  rw [← Nat.pow_add] at h3
  exact Nat.le_trans h3 (mf_nat_pow2_le (m + k) n h2)

private theorem mf_edge_idx_lt {n k : Nat} {isClosed : Bool} (hn : 0 < n)
    (hk : k < n - (if isClosed then 0 else 1)) :
    let delta := if isClosed then 0 else 1
    let initG := if isClosed then n - 1 else 0
    let i := k + delta
    let g := if k == 0 then initG else i - 1
    i < n ∧ g < n := by
  dsimp only
  cases isClosed
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    have hi : k + 1 < n := by
      have hlt : k + 1 < n - 1 + 1 := Nat.lt_of_le_of_lt hk (Nat.lt_succ_self _)
      rwa [Nat.sub_add_cancel hn] at hlt
    refine ⟨hi, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte]; exact hn
    · rw [ite_eq_right (by rw [beq_false_of_ne hk0]; decide), Nat.add_sub_cancel]
      exact Nat.lt_trans (Nat.lt_succ_self k) hi
  · simp only [↓reduceIte, Nat.sub_zero, Nat.add_zero] at hk ⊢
    refine ⟨hk, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.sub_lt hn (by decide)
    · rw [ite_eq_right (by rw [beq_false_of_ne hk0]; decide)]
      exact Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk

private theorem mf_pat_idx_lt {n j : Nat} (hj : j < n) :
    (if j == 0 then n - 1 else j - 1) < n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  by_cases hj0 : j = 0
  · subst hj0; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.sub_lt hn (by decide)
  · rw [ite_eq_right (by rw [beq_false_of_ne hj0]; decide)]
    exact Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj

private theorem mf_toNat_le_of_int {p : Int} {k : Nat} (hp : p ≤ (k : Int)) : p.toNat ≤ k := by
  by_cases h0 : 0 ≤ p
  · exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg h0]; exact hp)
  · have hlt : p < 0 := Int.not_le.mp h0
    have h0' : p.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hlt)
    rw [h0']; exact Nat.zero_le k

/-! ## 1. `pow10Q` and Binary64 Scaling/Unscaling Error Lemmas -/

private theorem pow10Q_bounds (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) :
    (0 : Rat) < pow10Q p ∧
    (1 : Rat) / ((10^8 : Nat) : Rat) ≤ pow10Q p ∧
    pow10Q p ≤ ((10^8 : Nat) : Rat) := by
  unfold pow10Q
  have h10_pos : ∀ k : Nat, (0 : Rat) < ((10^k : Nat) : Rat) :=
    fun k => mf_natCast_pos_rat (Nat.pow_pos (by decide))
  have h1_le : ∀ k : Nat, (1 : Rat) ≤ ((10^k : Nat) : Rat) :=
    fun k => rat_natCast_le (Nat.one_le_pow k 10 (by decide))
  by_cases hge : p ≥ 0
  · rw [ite_eq_left hge]
    have hle : 10 ^ p.toNat ≤ 10 ^ 8 :=
      Nat.pow_le_pow_right (by decide) (mf_toNat_le_of_int hp.2)
    have hinv_le1 : (1 : Rat) / ((10^8 : Nat) : Rat) ≤ (1 : Rat) :=
      mf_rat_div_le_nat (a := 1) (b := 10^8) (c := 1) (by decide) (by decide)
    exact ⟨h10_pos p.toNat, Rat.le_trans hinv_le1 (h1_le p.toNat), rat_natCast_le hle⟩
  · rw [ite_eq_right hge]
    have hneg_le : -p ≤ 8 := by
      have := Int.neg_le_neg hp.1; rwa [Int.neg_neg] at this
    have hle : 10 ^ (-p).toNat ≤ 10 ^ 8 :=
      Nat.pow_le_pow_right (by decide) (mf_toNat_le_of_int hneg_le)
    have hinv_le : (1 : Rat) / ((10^8 : Nat) : Rat) ≤
        (1 : Rat) / ((10 ^ (-p).toNat : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      exact rat_inv_le_inv (h10_pos (-p).toNat) (rat_natCast_le hle)
    have hle1 : (1 : Rat) / ((10 ^ (-p).toNat : Nat) : Rat) ≤ (1 : Rat) :=
      mf_rat_div_le_nat (a := 1) (b := 10 ^ (-p).toNat) (c := 1)
        (Nat.pow_pos (by decide)) (by simpa using Nat.one_le_pow (-p).toNat 10 (by decide))
    exact ⟨by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (h10_pos (-p).toNat),
      hinv_le, Rat.le_trans hle1 (h1_le 8)⟩

private theorem f64_const_bounds :
    (0 : Rat) < f64Eps ∧
    f64Eps ≤ (1 : Rat) / 1000 ∧
    f64SubnormalHalfUlp ≤ f64Eps * ((1 : Rat) / ((10^10 : Nat) : Rat)) ∧
    ((2^200 : Nat) : Rat) ≤ f64MaxFinite := by
  have h2_53 : (0 : Rat) < ((2^53 : Nat) : Rat) := mf_natCast_pos_rat (Nat.two_pow_pos 53)
  have h1000 : (0 : Rat) < ((1000 : Nat) : Rat) := mf_natCast_pos_rat (by decide)
  have h10_10 : (0 : Rat) < ((10^10 : Nat) : Rat) := mf_natCast_pos_rat (Nat.pow_pos (by decide))
  refine ⟨by unfold f64Eps; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr h2_53, ?_, ?_, ?_⟩
  · unfold f64Eps; rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact rat_inv_le_inv h1000 (rat_natCast_le (by decide))
  · unfold f64SubnormalHalfUlp f64Eps
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      ← Rat.inv_mul_rev]
    have hnat : 10^10 * 2^53 ≤ 2^1075 :=
      mf_nat_pow2_mul_le (10^10) 34 53 1075 (by decide) (by decide)
    have hcast : ((10^10 : Nat) : Rat) * ((2^53 : Nat) : Rat) ≤ ((2^1075 : Nat) : Rat) := by
      simpa only [Rat.natCast_mul] using rat_natCast_le hnat
    exact rat_inv_le_inv (Rat.mul_pos h10_10 h2_53) hcast
  · unfold f64MaxFinite
    have h1 : 2^200 ≤ 2^971 := mf_nat_pow2_le 200 971 (by decide)
    have h2 : 1 ≤ 2^53 - 1 := by decide
    have h3 : 2^200 ≤ (2^53 - 1) * 2^971 := by
      have h4 := Nat.mul_le_mul h2 h1
      rwa [Nat.one_mul] at h4
    simpa only [Rat.natCast_mul] using rat_natCast_le h3

private theorem mf_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]

private theorem mf_ring_p101 (e s : Rat) :
    e * s + e / 100 * s = ((101 : Rat) / 100) * e * s := by
  have h1 : (1 : Rat) + (1 : Rat) / 100 = (101 : Rat) / 100 :=
    mf_one_add_frac_eq 1 100 101 100 (by decide) (by decide) (by decide)
  rw [← h1, Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.div_def 1 100, Rat.one_mul,
    Rat.mul_comm (100 : Rat)⁻¹ e, ← Rat.div_def e 100]

private theorem mf_ring_p99 (s : Rat) :
    -((1 : Rat) / 100 * s) + s = (99 : Rat) / 100 * s ∧
    (1 : Rat) / 100 * s + s = (101 : Rat) / 100 * s := by
  have h101 : (1 : Rat) / 100 + 1 = (101 : Rat) / 100 := by
    rw [Rat.add_comm]; exact mf_one_add_frac_eq 1 100 101 100 (by decide) (by decide) (by decide)
  have h99 : (99 : Rat) / 100 + (1 : Rat) / 100 = 1 :=
    (mf_frac_add_eq 99 100 1 100 1 1 (by decide) (by decide) (by decide) (by decide)).trans
      (r_div_one 1)
  refine ⟨?_, by rw [← h101, Rat.add_mul, Rat.one_mul]⟩
  conv => lhs; arg 2; rw [← Rat.one_mul s, ← h99, Rat.add_mul]
  rw [Rat.add_comm ((99 : Rat) / 100 * s), ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

private theorem mf_ring_invS_L (e inv : Rat) :
    e * ((100 : Rat) / 99 * inv) + (101 : Rat) / 99 * e * inv + e / 100 * inv =
      ((100 : Rat) / 99 + (101 : Rat) / 99 + (1 : Rat) / 100) * (e * inv) := by
  rw [Rat.add_mul, Rat.add_mul, Rat.mul_assoc ((101 : Rat) / 99) e inv,
    ← Rat.mul_assoc e ((100 : Rat) / 99) inv, Rat.mul_comm e ((100 : Rat) / 99),
    Rat.mul_assoc ((100 : Rat) / 99) e inv, Rat.div_def e 100, Rat.div_def 1 100, Rat.one_mul,
    Rat.mul_comm e (100 : Rat)⁻¹, Rat.mul_assoc (100 : Rat)⁻¹ e inv]

private theorem mf_ring_unsc_L2 (e c inv : Rat) :
    e * (c * ((101 : Rat) / 100 * inv)) + c * ((23 : Rat) / 10 * e * inv) =
      ((101 : Rat) / 100 + (23 : Rat) / 10) * (e * (c * inv)) := by
  rw [Rat.add_mul]
  congr 1
  · rw [← Rat.mul_assoc c ((101 : Rat) / 100) inv, Rat.mul_comm c ((101 : Rat) / 100),
      Rat.mul_assoc ((101 : Rat) / 100) c inv, ← Rat.mul_assoc e ((101 : Rat) / 100),
      Rat.mul_comm e ((101 : Rat) / 100), Rat.mul_assoc ((101 : Rat) / 100) e]
  · rw [Rat.mul_assoc ((23 : Rat) / 10) e inv, ← Rat.mul_assoc c ((23 : Rat) / 10),
      Rat.mul_comm c ((23 : Rat) / 10), Rat.mul_assoc ((23 : Rat) / 10) c,
      ← Rat.mul_assoc c e inv, Rat.mul_comm c e, Rat.mul_assoc e c inv]

private theorem mf_ring_unsc_3 (e inv : Rat) :
    e / 100 * inv + (1 : Rat) / 100 * e * inv + (1 : Rat) / 100 * e * inv =
      (3 : Rat) / 100 * (e * inv) := by
  have h12 : (1 : Rat) / 100 + (1 : Rat) / 100 = (2 : Rat) / 100 :=
    mf_frac_add_eq 1 100 1 100 2 100 (by decide) (by decide) (by decide) (by decide)
  have h23 : (2 : Rat) / 100 + (1 : Rat) / 100 = (3 : Rat) / 100 :=
    mf_frac_add_eq 2 100 1 100 3 100 (by decide) (by decide) (by decide) (by decide)
  have h1 : (1 : Rat) / 100 + (1 : Rat) / 100 + (1 : Rat) / 100 = (3 : Rat) / 100 := by
    rw [h12, h23]
  rw [← h1, Rat.add_mul, Rat.add_mul, Rat.mul_assoc ((1 : Rat) / 100) e inv,
    Rat.div_def e 100, Rat.div_def 1 100, Rat.one_mul, Rat.mul_comm e (100 : Rat)⁻¹,
    Rat.mul_assoc (100 : Rat)⁻¹ e inv]

private theorem mf_ring_unsc_stepA (e x : Rat) :
    (335 : Rat) / 100 * e * ((1001 : Rat) / 1000 * x) =
      ((335 : Rat) / 100 * ((1001 : Rat) / 1000)) * (e * x) := by
  rw [Rat.mul_assoc ((335 : Rat) / 100) e, ← Rat.mul_assoc e ((1001 : Rat) / 1000) x,
    Rat.mul_comm e ((1001 : Rat) / 1000), Rat.mul_assoc ((1001 : Rat) / 1000) e x,
    ← Rat.mul_assoc ((335 : Rat) / 100)]

private theorem mf_ring_coord_simp (a b e s u : Rat) :
    (1 : Rat) / 2 + (21 : Rat) / 10 * e * (a * s) + u +
      ((1 : Rat) / 2 + (21 : Rat) / 10 * e * (b * s) + u) =
      1 + (21 : Rat) / 10 * e * ((a + b) * s) + 2 * u := by
  have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 :=
    (mf_frac_add_eq 1 2 1 2 1 1 (by decide) (by decide) (by decide) (by decide)).trans (r_div_one 1)
  have h2u : u + u = 2 * u := by
    rw [show (2 : Rat) = 1 + 1 from Rat.intCast_add 1 1, Rat.add_mul, Rat.one_mul]
  rw [mf_add4 ((1 : Rat) / 2 + _), mf_add4 ((1 : Rat) / 2), hhalf, ← Rat.mul_add,
    ← Rat.add_mul, h2u]

private theorem mf_ring_coord_L (e inv ab : Rat) :
    (45 : Rat) / 10 * e *
        ((1 + (2 : Rat) / 100 * e) * inv + (1 + (21 : Rat) / 10 * e) * ab) +
        (1 : Rat) / 10 * e * inv +
      ((1 + (2 : Rat) / 100 * e) * inv + (21 : Rat) / 10 * e * ab) =
      inv +
        ((45 : Rat) / 10 * (1 + (2 : Rat) / 100 * e) + (1 : Rat) / 10 + (2 : Rat) / 100) *
          (e * inv) +
        ((45 : Rat) / 10 * (1 + (21 : Rat) / 10 * e) + (21 : Rat) / 10) * (e * ab) := by
  have h2 : (1 + (2 : Rat) / 100 * e) * inv = inv + (2 : Rat) / 100 * (e * inv) := by
    rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc ((2 : Rat) / 100) e inv]
  have h1 : ∀ A B : Rat, (45 : Rat) / 10 * e * (A * inv + B * ab) =
      (45 : Rat) / 10 * A * (e * inv) + (45 : Rat) / 10 * B * (e * ab) := fun A B => by
    rw [Rat.mul_add, Rat.mul_assoc ((45 : Rat) / 10) e (A * inv),
      ← Rat.mul_assoc e A inv, Rat.mul_comm e A, Rat.mul_assoc A e inv,
      ← Rat.mul_assoc ((45 : Rat) / 10) A,
      Rat.mul_assoc ((45 : Rat) / 10) e (B * ab),
      ← Rat.mul_assoc e B ab, Rat.mul_comm e B, Rat.mul_assoc B e ab,
      ← Rat.mul_assoc ((45 : Rat) / 10) B]
  rw [h1, h2, Rat.mul_assoc ((1 : Rat) / 10) e inv, Rat.mul_assoc ((21 : Rat) / 10) e ab]
  rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]
  generalize (45 : Rat) / 10 * (1 + (2 : Rat) / 100 * e) * (e * inv) = x1
  generalize (45 : Rat) / 10 * (1 + (21 : Rat) / 10 * e) * (e * ab) = y1
  generalize (1 : Rat) / 10 * (e * inv) = x2
  generalize (2 : Rat) / 100 * (e * inv) = x3
  generalize (21 : Rat) / 10 * (e * ab) = y2
  rw [Rat.add_assoc x1 y1 x2, Rat.add_comm y1 x2, ← Rat.add_assoc x1 x2 y1,
    Rat.add_assoc inv x3 y2, mf_add4 (x1 + x2) y1 inv (x3 + y2),
    Rat.add_comm (x1 + x2) inv, Rat.add_comm y1 (x3 + y2), Rat.add_assoc x3 y2 y1,
    Rat.add_comm y2 y1, ← Rat.add_assoc (inv + (x1 + x2)) x3 (y1 + y2),
    Rat.add_assoc inv (x1 + x2) x3]

private theorem pow10Q_rn_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) :
    let s := pow10Q p
    let sFl := rn s
    let invSFl := fdiv64 rn 1 sFl
    f64SubnormalHalfUlp ≤ (f64Eps / 100) * s ∧
    f64SubnormalHalfUlp ≤ (f64Eps / 100) / s ∧
    ratAbs (sFl - s) ≤ ((101 : Rat) / 100) * f64Eps * s ∧
    ((99 : Rat) / 100) * s ≤ sFl ∧ sFl ≤ ((101 : Rat) / 100) * s ∧ 0 < sFl ∧
    ratAbs (invSFl - (1 : Rat) / s) ≤ ((23 : Rat) / 10) * f64Eps / s := by
  rcases pow10Q_bounds p hp with ⟨hs_pos, hs_lo, hs_hi⟩
  rcases f64_const_bounds with ⟨hu_pos, hu_le, heta_le, hmax_ge⟩
  have hu_nn := Rat.le_of_lt hu_pos; have hs_nn := Rat.le_of_lt hs_pos
  have hs_ne := rat_ne_zero_of_pos hs_pos
  let s := pow10Q p; let sFl := rn s; let invSFl := fdiv64 rn 1 sFl
  have h100_10_8 : (1 : Rat) / 100 * ((1 : Rat) / ((10^8 : Nat) : Rat)) =
      (1 : Rat) / ((10^10 : Nat) : Rat) :=
    mf_frac_mul_eq 1 100 1 (10^8) 1 (10^10) (by decide) (by decide) (by decide) (by decide)
  have heta_s : f64SubnormalHalfUlp ≤ (f64Eps / 100) * s := by
    have h1 := mf_mul_le_left (c := (1 : Rat) / 100) (mf_frac_nn 1 100 (by decide)) hs_lo
    rw [h100_10_8] at h1
    have h2 := mf_mul_le_left hu_nn h1
    have h3 : f64Eps * ((1 : Rat) / 100 * s) = f64Eps / 100 * s := by
      rw [← Rat.mul_assoc, mf_mul_div_assoc, Rat.mul_one]
    exact Rat.le_trans heta_le (by rwa [h3] at h2)
  have heta_divs : f64SubnormalHalfUlp ≤ (f64Eps / 100) / s := by
    have hinv_lo : (1 : Rat) / ((10^8 : Nat) : Rat) ≤ (1 : Rat) / s := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]; exact rat_inv_le_inv hs_pos hs_hi
    have h1 := mf_mul_le_left (c := (1 : Rat) / 100) (mf_frac_nn 1 100 (by decide)) hinv_lo
    rw [h100_10_8] at h1
    have h2 := mf_mul_le_left hu_nn h1
    have h3 : f64Eps * ((1 : Rat) / 100 * ((1 : Rat) / s)) = f64Eps / 100 / s := by
      rw [← Rat.mul_assoc, mf_mul_div_assoc, Rat.mul_one, mf_mul_div_assoc, Rat.mul_one]
    exact Rat.le_trans heta_le (by rwa [h3] at h2)
  have h10_8_le : ((10^8 : Nat) : Rat) ≤ ((2^200 : Nat) : Rat) :=
    rat_natCast_le (Nat.le_trans (by decide : 10^8 ≤ 2^27) (mf_nat_pow2_le 27 200 (by decide)))
  have hsFl_err : ratAbs (sFl - s) ≤ ((101 : Rat) / 100) * f64Eps * s := by
    have hfin : ratAbs s ≤ f64MaxFinite := by
      rw [ratAbs_of_nonneg hs_nn]; exact Rat.le_trans hs_hi (Rat.le_trans h10_8_le hmax_ge)
    have hb := hrn.err_bound s hfin; rw [ratAbs_of_nonneg hs_nn] at hb
    exact Rat.le_trans hb
      (mf_ring_p101 f64Eps s ▸ rat_add_le_add (Rat.le_refl (a := f64Eps * s)) heta_s)
  have hsFl_bounds : ((99 : Rat) / 100) * s ≤ sFl ∧ sFl ≤ ((101 : Rat) / 100) * s := by
    rcases ratAbs_le_iff.mp hsFl_err with ⟨hlo_p, hhi_p⟩
    have h101 : ((101 : Rat) / 100) * f64Eps ≤ (1 : Rat) / 100 :=
      Rat.le_trans (mf_mul_le_left (mf_frac_nn 101 100 (by decide)) hu_le)
        (mf_frac_mul_le 101 100 1 1000 1 100 (by decide) (by decide) (by decide) (by decide))
    have hmul := mf_mul_le_right hs_nn h101
    have hlo_e : -((1 : Rat) / 100 * s) ≤ sFl - s :=
      Rat.le_trans (mf_neg_le_neg hmul) hlo_p
    have hhi_e : sFl - s ≤ (1 : Rat) / 100 * s := Rat.le_trans hhi_p hmul
    constructor
    · have h1 := rat_add_le_add hlo_e (Rat.le_refl (a := s))
      rwa [mf_sub_add_cancel, (mf_ring_p99 s).1] at h1
    · have h1 := rat_add_le_add hhi_e (Rat.le_refl (a := s))
      rwa [mf_sub_add_cancel, (mf_ring_p99 s).2] at h1
  have h99_pos : (0 : Rat) < ((99 : Rat) / 100) * s :=
    Rat.mul_pos (mf_frac_pos 99 100 (by decide) (by decide)) hs_pos
  have hsFl_pos : 0 < sFl := rat_lt_of_lt_of_le h99_pos hsFl_bounds.1
  have hsFl_ne := rat_ne_zero_of_pos hsFl_pos
  have h1_sFl_le : (1 : Rat) / sFl ≤ ((100 : Rat) / 99) / s := by
    have hinv := rat_inv_le_inv h99_pos hsFl_bounds.1
    have h99inv : ((99 : Rat) / 100)⁻¹ = (100 : Rat) / 99 := mf_frac_inv 99 100
    have heq_inv : (((99 : Rat) / 100) * s)⁻¹ = ((100 : Rat) / 99) / s := by
      rw [Rat.inv_mul_rev, Rat.mul_comm s⁻¹, ← Rat.div_def, h99inv]
    rw [Rat.div_def, Rat.one_mul]; rwa [heq_inv] at hinv
  have h1_sFl_fin : ratAbs ((1 : Rat) / sFl) ≤ f64MaxFinite := by
    have hnn1 : (0 : Rat) ≤ (1 : Rat) / sFl := mf_div_nn (by decide) hsFl_pos
    rw [ratAbs_of_nonneg hnn1]
    have hinv_s : (1 : Rat) / s ≤ ((10^8 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.one_mul]
      have hpos : (0 : Rat) < (1 : Rat) / ((10^8 : Nat) : Rat) :=
        mf_frac_pos 1 (10^8) (by decide) (by decide)
      have h1 := rat_inv_le_inv hpos hs_lo
      rwa [Rat.div_def, Rat.one_mul, Rat.inv_inv] at h1
    have h2 : ((100 : Rat) / 99) / s ≤ ((2 * 10^8 : Nat) : Rat) := by
      have hs1 := mf_div_le_div hs_pos (mf_rat_div_le_nat (a := 100) (b := 99) (c := 2)
        (by decide) (by decide))
      have hs2 := mf_mul_le_left (c := (2 : Rat)) (by decide) hinv_s
      have h2cast : (2 : Rat) * ((10^8 : Nat) : Rat) = ((2 * 10^8 : Nat) : Rat) :=
        mf_nat_mul_nat 2 (10^8)
      rw [mf_mul_div_assoc, Rat.mul_one, h2cast] at hs2
      exact Rat.le_trans hs1 hs2
    have hnat : 2 * 10^8 ≤ 2^200 :=
      Nat.le_trans (by decide : 2 * 10^8 ≤ 2^28) (mf_nat_pow2_le 28 200 (by decide))
    exact Rat.le_trans h1_sFl_le (Rat.le_trans h2 (Rat.le_trans (rat_natCast_le hnat) hmax_ge))
  have hdiv_err1 : ratAbs (invSFl - (1 : Rat) / sFl) ≤
      f64Eps * (((100 : Rat) / 99) / s) + f64SubnormalHalfUlp := by
    have hb := hrn.err_bound ((1 : Rat) / sFl) h1_sFl_fin
    rw [ratAbs_of_nonneg (x := (1 : Rat) / sFl) (mf_div_nn (by decide) hsFl_pos)] at hb
    exact Rat.le_trans hb (rat_add_le_add (mf_mul_le_left hu_nn h1_sFl_le) Rat.le_refl)
  have hdiv_err2 : ratAbs ((1 : Rat) / sFl - (1 : Rat) / s) ≤ ((101 : Rat) / 99) * f64Eps / s := by
    have heq : (1 : Rat) / sFl - (1 : Rat) / s = (-(sFl - s)) / (s * sFl) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev,
        Rat.neg_sub, mf_sub_mul, ← Rat.mul_assoc s sFl⁻¹ s⁻¹, Rat.mul_comm s sFl⁻¹,
        Rat.mul_assoc sFl⁻¹ s s⁻¹, Rat.mul_inv_cancel _ hs_ne, Rat.mul_one,
        ← Rat.mul_assoc sFl sFl⁻¹ s⁻¹, Rat.mul_inv_cancel _ hsFl_ne, Rat.one_mul]
    rw [heq, mf_ratAbs_div (Rat.mul_pos hs_pos hsFl_pos), ratAbs_neg]
    have hstep := mf_div_le_div (Rat.mul_pos hs_pos hsFl_pos) hsFl_err
    have hcancel : (((101 : Rat) / 100) * f64Eps * s) / (s * sFl) =
        (((101 : Rat) / 100) * f64Eps) * ((1 : Rat) / sFl) := by
      rw [Rat.div_def _ (s * sFl), Rat.div_def 1 sFl, Rat.one_mul, Rat.inv_mul_rev,
        Rat.mul_assoc (((101 : Rat) / 100) * f64Eps) s (sFl⁻¹ * s⁻¹),
        Rat.mul_comm sFl⁻¹ s⁻¹, ← Rat.mul_assoc s s⁻¹ sFl⁻¹,
        Rat.mul_inv_cancel _ hs_ne, Rat.one_mul]
    rw [hcancel] at hstep
    have hmul := mf_mul_le_left (c := ((101 : Rat) / 100) * f64Eps)
      (Rat.mul_nonneg (mf_frac_nn 101 100 (by decide)) hu_nn) h1_sFl_le
    have hsimp : (101 : Rat) / 100 * f64Eps * ((100 : Rat) / 99 / s) =
        (101 : Rat) / 99 * f64Eps / s := by
      have h101_99 : (101 : Rat) / 100 * ((100 : Rat) / 99) = (101 : Rat) / 99 :=
        mf_frac_mul_eq 101 100 100 99 101 99 (by decide) (by decide) (by decide) (by decide)
      rw [mf_mul_div_assoc, Rat.mul_assoc ((101 : Rat) / 100) f64Eps,
        Rat.mul_comm f64Eps ((100 : Rat) / 99), ← Rat.mul_assoc ((101 : Rat) / 100), h101_99]
    rw [hsimp] at hmul; exact Rat.le_trans hstep hmul
  have hinvS_err : ratAbs (invSFl - (1 : Rat) / s) ≤ ((23 : Rat) / 10) * f64Eps / s := by
    have htri := mf_ratAbs_sub_le invSFl ((1 : Rat) / sFl) ((1 : Rat) / s)
    have hsum := rat_add_le_add hdiv_err1 hdiv_err2
    have hcoef : (100 : Rat) / 99 + (101 : Rat) / 99 + (1 : Rat) / 100 ≤ (23 : Rat) / 10 := by
      have h1 : (100 : Rat) / 99 + (101 : Rat) / 99 = (201 : Rat) / 99 :=
        mf_frac_add_eq 100 99 101 99 201 99 (by decide) (by decide) (by decide) (by decide)
      rw [h1]
      exact mf_frac_add_le 201 99 1 100 23 10 (by decide) (by decide) (by decide) (by decide)
    have hstep2 : f64Eps * ((100 : Rat) / 99 / s) + f64SubnormalHalfUlp +
        (101 : Rat) / 99 * f64Eps / s ≤
        ((100 : Rat) / 99 + (101 : Rat) / 99 + (1 : Rat) / 100) * (f64Eps / s) := by
      have hre : f64Eps * ((100 : Rat) / 99 / s) + f64SubnormalHalfUlp +
          (101 : Rat) / 99 * f64Eps / s =
          f64Eps * ((100 : Rat) / 99 / s) +
            (101 : Rat) / 99 * f64Eps / s + f64SubnormalHalfUlp := by
        rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc]
      rw [hre]
      have h1 := rat_add_le_add
        (Rat.le_refl (a := f64Eps * ((100 : Rat) / 99 / s) + (101 : Rat) / 99 * f64Eps / s))
        heta_divs
      have hL : f64Eps * ((100 : Rat) / 99 / s) + (101 : Rat) / 99 * f64Eps / s + f64Eps / 100 / s =
          ((100 : Rat) / 99 + (101 : Rat) / 99 + (1 : Rat) / 100) * (f64Eps / s) := by
        rw [Rat.div_def ((100 : Rat) / 99) s, Rat.div_def ((101 : Rat) / 99 * f64Eps) s,
          Rat.div_def (f64Eps / 100) s, Rat.div_def f64Eps s]
        exact mf_ring_invS_L f64Eps s⁻¹
      rwa [hL] at h1
    have hfin := mf_mul_le_right (c := f64Eps / s) (mf_div_nn hu_nn hs_pos) hcoef
    rw [mf_mul_div_assoc ((23 : Rat) / 10)] at hfin
    exact Rat.le_trans htri (Rat.le_trans hsum (Rat.le_trans hstep2 hfin))
  exact ⟨heta_s, heta_divs, hsFl_err, hsFl_bounds.1, hsFl_bounds.2, hsFl_pos, hinvS_err⟩

private theorem scale_prod_fin (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) (v : Rat) (hv_fin : ratAbs v ≤ ((2^100 : Nat) : Rat)) :
    ratAbs (v * rn (pow10Q p)) ≤ f64MaxFinite := by
  rcases pow10Q_bounds p hp with ⟨hs_pos, _, hs_hi⟩
  rcases f64_const_bounds with ⟨_, _, _, hmax_ge⟩
  rcases pow10Q_rn_bounds rn hrn p hp with ⟨_, _, _, _, hsFl_hi, hsFl_pos, _⟩
  have hs_nn := Rat.le_of_lt hs_pos
  rw [ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hsFl_pos)]
  have hsFl_le2 : rn (pow10Q p) ≤ ((2 : Nat) : Rat) * ((10^8 : Nat) : Rat) :=
    Rat.le_trans hsFl_hi (Rat.le_trans (mf_mul_le_right hs_nn
        (mf_rat_div_le_nat (a := 101) (b := 100) (c := 2) (by decide) (by decide)))
      (mf_mul_le_left (by decide) hs_hi))
  have hmul1 : ratAbs v * rn (pow10Q p) ≤
      ((2^100 : Nat) : Rat) * (((2 : Nat) : Rat) * ((10^8 : Nat) : Rat)) :=
    Rat.le_trans (mf_mul_le_right (Rat.le_of_lt hsFl_pos) hv_fin)
      (mf_mul_le_left (rat_natCast_le (by decide)) hsFl_le2)
  have hnat : 2^100 * (2 * 10^8) ≤ 2^200 := by
    have h2 : 2^100 * (2 * 10^8) ≤ 2^100 * 2^28 := Nat.mul_le_mul_left _ (by decide)
    have h3 : 2^100 * 2^28 = 2^(100 + 28) := (Nat.pow_add 2 100 28).symm
    exact Nat.le_trans h2 (h3 ▸ mf_nat_pow2_le 128 200 (by decide))
  have hcast : ((2^100 : Nat) : Rat) * (((2 : Nat) : Rat) * ((10^8 : Nat) : Rat)) ≤
      ((2^200 : Nat) : Rat) := by
    simpa only [Rat.natCast_mul] using rat_natCast_le hnat
  exact Rat.le_trans hmul1 (Rat.le_trans hcast hmax_ge)

private theorem scaleCoordDToI64_valid_and_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) (v : Rat) (v64 : Int64)
    (hv_fin : ratAbs v ≤ ((2^100 : Nat) : Rat))
    (hsv : scaleCoordDToI64 rn v (rn (pow10Q p)) = some v64) :
    ValidCoord v64.toInt ∧
    ratAbs ((v64.toInt : Rat) - v * pow10Q p) ≤
      (1 : Rat) / 2 + ((21 : Rat) / 10) * f64Eps * (ratAbs v * pow10Q p) + f64SubnormalHalfUlp := by
  rcases pow10Q_bounds p hp with ⟨hs_pos, _, _⟩
  rcases f64_const_bounds with ⟨hu_pos, _, _, _⟩
  rcases pow10Q_rn_bounds rn hrn p hp with ⟨_, _, hsFl_err, _, hsFl_hi, hsFl_pos, _⟩
  have hu_nn := Rat.le_of_lt hu_pos; have hs_nn := Rat.le_of_lt hs_pos
  let s := pow10Q p; let sFl := rn s
  have hvsFl_fin : ratAbs (v * sFl) ≤ f64MaxFinite := scale_prod_fin rn hrn p hp v hv_fin
  rcases scaleCoordDToI64_sound rn hrn v sFl hvsFl_fin v64 hsv with ⟨hval, hsnd⟩
  refine ⟨hval, ?_⟩
  have herr1 : ratAbs ((v64.toInt : Rat) - v * sFl) ≤
      (1 : Rat) / 2 + ((101 : Rat) / 100) * f64Eps * (ratAbs v * s) + f64SubnormalHalfUlp := by
    rw [ratAbs_mul, ratAbs_of_nonneg (x := sFl) (Rat.le_of_lt hsFl_pos)] at hsnd
    have hmul : f64Eps * (ratAbs v * sFl) ≤ ((101 : Rat) / 100) * f64Eps * (ratAbs v * s) := by
      have h1 := mf_mul_le_left hu_nn (mf_mul_le_left (ratAbs_nonneg v) hsFl_hi)
      have hre : f64Eps * (ratAbs v * ((101 : Rat) / 100 * s)) =
          (101 : Rat) / 100 * f64Eps * (ratAbs v * s) := by
        rw [← Rat.mul_assoc (ratAbs v), Rat.mul_comm (ratAbs v) ((101 : Rat) / 100),
          Rat.mul_assoc ((101 : Rat) / 100), ← Rat.mul_assoc f64Eps,
          Rat.mul_comm f64Eps ((101 : Rat) / 100), Rat.mul_assoc]
      rwa [hre] at h1
    exact Rat.le_trans hsnd (rat_add_le_add (rat_add_le_add Rat.le_refl hmul) Rat.le_refl)
  have herr2 : ratAbs (v * sFl - v * s) ≤ ((101 : Rat) / 100) * f64Eps * (ratAbs v * s) := by
    rw [← mf_mul_sub, ratAbs_mul]
    have h := mf_mul_le_left (ratAbs_nonneg v) hsFl_err
    have hre : ratAbs v * ((101 : Rat) / 100 * f64Eps * s) =
        (101 : Rat) / 100 * f64Eps * (ratAbs v * s) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (ratAbs v), Rat.mul_assoc]
    rwa [hre] at h
  have htri := mf_ratAbs_sub_le (v64.toInt : Rat) (v * sFl) (v * s)
  have hsum := rat_add_le_add herr1 herr2
  have hre : (1 : Rat) / 2 + (101 : Rat) / 100 * f64Eps * (ratAbs v * s) + f64SubnormalHalfUlp +
      (101 : Rat) / 100 * f64Eps * (ratAbs v * s) =
      (1 : Rat) / 2 + ((101 : Rat) / 100 + (101 : Rat) / 100) * (f64Eps * (ratAbs v * s)) +
        f64SubnormalHalfUlp := by
    rw [Rat.add_assoc ((1 : Rat) / 2 + _), Rat.add_comm f64SubnormalHalfUlp,
      ← Rat.add_assoc ((1 : Rat) / 2 + _), Rat.add_assoc ((1 : Rat) / 2),
      Rat.mul_assoc ((101 : Rat) / 100), ← Rat.add_mul]
  rw [hre] at hsum
  have h202 : (101 : Rat) / 100 + (101 : Rat) / 100 ≤ (21 : Rat) / 10 :=
    mf_frac_add_le 101 100 101 100 21 10 (by decide) (by decide) (by decide) (by decide)
  have hcoef := mf_mul_le_right
    (Rat.mul_nonneg hu_nn (Rat.mul_nonneg (ratAbs_nonneg v) hs_nn)) h202
  rw [← Rat.mul_assoc ((21 : Rat) / 10)] at hcoef
  exact Rat.le_trans htri (Rat.le_trans hsum
    (rat_add_le_add (rat_add_le_add Rat.le_refl hcoef) Rat.le_refl))

private theorem mf_ring_unsc_re1 (a b c d e : Rat) :
    a + b + (c + (d + e)) = (a + c) + d + (b + e) := by
  rw [mf_add4 a b c (d + e), Rat.add_comm b (d + e), Rat.add_assoc d e b,
    Rat.add_comm e b, ← Rat.add_assoc (a + c) d (b + e)]

private theorem mf_ring_unsc_re2 (x1 x2 x3 x4 : Rat) :
    (x1 + x2) + x3 + x4 = (x1 + x3) + (x4 + x2) := by
  rw [Rat.add_assoc x1 x2 x3, Rat.add_comm x2 x3, ← Rat.add_assoc x1 x3 x2,
    Rat.add_assoc (x1 + x3) x2 x4, Rat.add_comm x2 x4]

private theorem unscaleCoordI64ToD_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) (c64 : Int64) (hc64_valid : ValidCoord c64.toInt) :
    let s := pow10Q p
    let invSFl := fdiv64 rn 1 (rn s)
    ratAbs (unscaleCoordI64ToD rn c64 invSFl - (c64.toInt : Rat) / s) ≤
      ((45 : Rat) / 10) * f64Eps * (ratAbs (c64.toInt : Rat) / s) +
        ((1 : Rat) / 10) * f64Eps / s := by
  rcases pow10Q_bounds p hp with ⟨hs_pos, hs_lo, _⟩
  rcases f64_const_bounds with ⟨hu_pos, hu_le, heta_le, hmax_ge⟩
  rcases pow10Q_rn_bounds rn hrn p hp with ⟨_, heta_divs, _, _, _, _, hinvS_err⟩
  have hu_nn := Rat.le_of_lt hu_pos
  let s := pow10Q p; let invSFl := fdiv64 rn 1 (rn s); let cFl := rn (c64.toInt : Rat)
  have hc64_abs_le : ratAbs (c64.toInt : Rat) ≤ ((2^61 : Nat) : Rat) := by
    rw [ratAbs_le_iff]
    have hlo : (-((2^61 : Nat) : Int)) ≤ c64.toInt := Int.le_trans (by decide) hc64_valid.1
    have hhi : c64.toInt ≤ ((2^61 : Nat) : Int) := Int.le_trans hc64_valid.2 (by decide)
    have h1 := Rat.intCast_le_intCast.mpr hlo
    have h2 := Rat.intCast_le_intCast.mpr hhi
    rw [Rat.intCast_neg, Rat.intCast_natCast] at h1; rw [Rat.intCast_natCast] at h2
    exact ⟨h1, h2⟩
  have hc64_fin : ratAbs (c64.toInt : Rat) ≤ f64MaxFinite :=
    Rat.le_trans hc64_abs_le
      (Rat.le_trans (rat_natCast_le (mf_nat_pow2_le 61 200 (by decide))) hmax_ge)
  have hcFl_err : ratAbs (cFl - (c64.toInt : Rat)) ≤
      f64Eps * ratAbs (c64.toInt : Rat) + f64SubnormalHalfUlp := hrn.err_bound _ hc64_fin
  have hcFl_abs : ratAbs cFl ≤ (1 + f64Eps) * ratAbs (c64.toInt : Rat) + f64SubnormalHalfUlp := by
    have h1 := ratAbs_add_le (cFl - (c64.toInt : Rat)) (c64.toInt : Rat)
    rw [mf_sub_add_cancel] at h1
    have h2 := rat_add_le_add hcFl_err (Rat.le_refl (a := ratAbs (c64.toInt : Rat)))
    have hre : f64Eps * ratAbs (c64.toInt : Rat) + f64SubnormalHalfUlp + ratAbs (c64.toInt : Rat) =
        (1 + f64Eps) * ratAbs (c64.toInt : Rat) + f64SubnormalHalfUlp := by
      rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc,
        Rat.add_comm (f64Eps * _), Rat.add_mul, Rat.one_mul]
    rw [hre] at h2; exact Rat.le_trans h1 h2
  have hinvS_abs : ratAbs invSFl ≤ (1 + (23 : Rat) / 10 * f64Eps) / s := by
    have h1 := ratAbs_add_le (invSFl - (1 : Rat) / s) ((1 : Rat) / s)
    rw [mf_sub_add_cancel, ratAbs_of_nonneg (x := (1 : Rat) / s) (mf_div_nn (by decide) hs_pos)]
      at h1
    have h2 := rat_add_le_add hinvS_err (Rat.le_refl (a := (1 : Rat) / s))
    have hre : (23 : Rat) / 10 * f64Eps / s + (1 : Rat) / s =
        (1 + (23 : Rat) / 10 * f64Eps) / s := by
      rw [Rat.add_comm, ← mf_add_div]
    rw [hre] at h2; exact Rat.le_trans h1 h2
  have h1_u : 1 + f64Eps ≤ (1001 : Rat) / 1000 := by
    have h := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) hu_le
    have heq : (1 : Rat) + (1 : Rat) / 1000 = (1001 : Rat) / 1000 :=
      mf_one_add_frac_eq 1 1000 1001 1000 (by decide) (by decide) (by decide)
    rwa [heq] at h
  have h1_23u : 1 + (23 : Rat) / 10 * f64Eps ≤ (101 : Rat) / 100 := by
    have h2 : (23 : Rat) / 10 * f64Eps ≤ (1 : Rat) / 100 :=
      Rat.le_trans (mf_mul_le_left (mf_frac_nn 23 10 (by decide)) hu_le)
        (mf_frac_mul_le 23 10 1 1000 1 100 (by decide) (by decide) (by decide) (by decide))
    have h3 := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) h2
    have heq : (1 : Rat) + (1 : Rat) / 100 = (101 : Rat) / 100 :=
      mf_one_add_frac_eq 1 100 101 100 (by decide) (by decide) (by decide)
    rwa [heq] at h3
  have hcFl_invS_fin : ratAbs (cFl * invSFl) ≤ f64MaxFinite := by
    rw [ratAbs_mul]
    have heta1 : f64SubnormalHalfUlp ≤ 1 := by
      have hle1 : (1 : Rat) / ((10^10 : Nat) : Rat) ≤ 1 :=
        mf_rat_div_le_nat (a := 1) (b := 10^10) (c := 1) (by decide) (by decide)
      have h2 := mf_mul_le_left hu_nn hle1
      rw [Rat.mul_one] at h2
      exact Rat.le_trans heta_le (Rat.le_trans h2 (Rat.le_trans hu_le
        (mf_rat_div_le_nat (a := 1) (b := 1000) (c := 1) (by decide) (by decide))))
    have hc1 : ratAbs cFl ≤ ((2^62 : Nat) : Rat) := by
      have hmul := rat_add_le_add
        (Rat.le_trans (mf_mul_le_right (ratAbs_nonneg _)
            (Rat.le_trans h1_u (mf_rat_div_le_div_nat (a := 1001) (b := 1000) (c := 3) (d := 2)
              (by decide) (by decide) (by decide))))
          (mf_mul_le_left (mf_frac_nn 3 2 (by decide)) hc64_abs_le))
        heta1
      have h32 : (3 : Rat) / 2 * ((2^61 : Nat) : Rat) + 1 ≤ ((2^62 : Nat) : Rat) := by
        have h1 : (3 : Rat) / 2 * ((2^61 : Nat) : Rat) = (3 : Rat) * ((2^60 : Nat) : Rat) := by
          have hp : ((2^61 : Nat) : Rat) = (2 : Rat) * ((2^60 : Nat) : Rat) := by
            rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
          have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (mf_natCast_pos_rat (by decide : 0 < 2))
          rw [hp, ← Rat.mul_assoc, Rat.div_def, Rat.mul_assoc (3 : Rat),
            Rat.inv_mul_cancel _ h2ne, Rat.mul_one]
        have h2 : ((2^62 : Nat) : Rat) =
            (3 : Rat) * ((2^60 : Nat) : Rat) + ((2^60 : Nat) : Rat) := by
          have hp : ((2^62 : Nat) : Rat) = (4 : Rat) * ((2^60 : Nat) : Rat) := by
            have : (2^62 : Nat) = 2^2 * 2^60 := (Nat.pow_add 2 2 60).symm
            rw [this, Rat.natCast_mul]; rfl
          have h4 : (4 : Rat) = 3 + 1 := (mf_nat_add_nat 3 1).symm
          rw [hp, h4, Rat.add_mul, Rat.one_mul]
        rw [h1, h2]
        exact rat_add_le_add Rat.le_refl (rat_natCast_le (Nat.one_le_pow 60 2 (by decide)))
      exact Rat.le_trans hcFl_abs (Rat.le_trans hmul h32)
    have hc2 : ratAbs invSFl ≤ ((2 * 10^8 : Nat) : Rat) := by
      have hinv_s : (1 : Rat) / s ≤ ((10^8 : Nat) : Rat) := by
        rw [Rat.div_def, Rat.one_mul]
        have hpos : (0 : Rat) < (1 : Rat) / ((10^8 : Nat) : Rat) :=
          mf_frac_pos 1 (10^8) (by decide) (by decide)
        have h1 := rat_inv_le_inv hpos hs_lo
        rwa [Rat.div_def, Rat.one_mul, Rat.inv_inv] at h1
      have hs1 := mf_div_le_div hs_pos (Rat.le_trans h1_23u
        (mf_rat_div_le_nat (a := 101) (b := 100) (c := 2) (by decide) (by decide)))
      have hs2 := mf_mul_le_left (c := (2 : Rat)) (by decide) hinv_s
      have h2cast : (2 : Rat) * ((10^8 : Nat) : Rat) = ((2 * 10^8 : Nat) : Rat) :=
        mf_nat_mul_nat 2 (10^8)
      rw [mf_mul_div_assoc, Rat.mul_one, h2cast] at hs2
      exact Rat.le_trans hinvS_abs (Rat.le_trans hs1 hs2)
    have hprod := Rat.le_trans (mf_mul_le_right (ratAbs_nonneg _) hc1)
      (mf_mul_le_left (rat_natCast_le (by decide)) hc2)
    have hnat : 2^62 * (2 * 10^8) ≤ 2^200 := by
      have h2 : 2^62 * (2 * 10^8) ≤ 2^62 * 2^28 := Nat.mul_le_mul_left _ (by decide)
      have h3 : 2^62 * 2^28 = 2^(62 + 28) := (Nat.pow_add 2 62 28).symm
      exact Nat.le_trans h2 (h3 ▸ mf_nat_pow2_le 90 200 (by decide))
    have hcast : ((2^62 : Nat) : Rat) * ((2 * 10^8 : Nat) : Rat) ≤ ((2^200 : Nat) : Rat) := by
      simpa only [Rat.natCast_mul] using rat_natCast_le hnat
    exact Rat.le_trans hprod (Rat.le_trans hcast hmax_ge)
  unfold unscaleCoordI64ToD
  change ratAbs (fmul64 rn cFl invSFl - (c64.toInt : Rat) / s) ≤ _
  have ht1 : ratAbs (fmul64 rn cFl invSFl - cFl * invSFl) ≤
      f64Eps * (ratAbs cFl * ratAbs invSFl) + f64SubnormalHalfUlp := by
    have hb := hrn.err_bound (cFl * invSFl) hcFl_invS_fin; rwa [ratAbs_mul] at hb
  have ht2 : ratAbs (cFl * invSFl - cFl / s) ≤ ratAbs cFl * (((23 : Rat) / 10) * f64Eps / s) := by
    have heq : cFl * invSFl - cFl / s = cFl * (invSFl - (1 : Rat) / s) := by
      rw [mf_mul_sub, mf_mul_div_assoc, Rat.mul_one]
    rw [heq, ratAbs_mul]; exact mf_mul_le_left (ratAbs_nonneg cFl) hinvS_err
  have ht3 : ratAbs (cFl / s - (c64.toInt : Rat) / s) ≤
      f64Eps * (ratAbs (c64.toInt : Rat) / s) + f64SubnormalHalfUlp / s := by
    rw [← mf_sub_div, mf_ratAbs_div hs_pos]
    have hd := mf_div_le_div hs_pos hcFl_err
    rwa [mf_add_div, ← mf_mul_div_assoc] at hd
  have htri := Rat.le_trans
    (mf_ratAbs_sub_le (fmul64 rn cFl invSFl) (cFl * invSFl) ((c64.toInt : Rat) / s))
    (rat_add_le_add ht1
      (Rat.le_trans (mf_ratAbs_sub_le (cFl * invSFl) (cFl / s) ((c64.toInt : Rat) / s))
        (rat_add_le_add ht2 ht3)))
  have hcFl_s : ratAbs cFl / s ≤
      ((1001 : Rat) / 1000) * (ratAbs (c64.toInt : Rat) / s) + f64SubnormalHalfUlp / s := by
    have h1 := rat_add_le_add
      (mf_mul_le_right (ratAbs_nonneg (c64.toInt : Rat)) h1_u)
      (Rat.le_refl (a := f64SubnormalHalfUlp))
    have h2 := mf_div_le_div hs_pos (Rat.le_trans hcFl_abs h1)
    rwa [mf_add_div, ← mf_mul_div_assoc] at h2
  have hprod_bound :
      f64Eps * (ratAbs cFl * ratAbs invSFl) + ratAbs cFl * ((23 : Rat) / 10 * f64Eps / s) ≤
      ((335 : Rat) / 100) * f64Eps * (ratAbs cFl / s) := by
    have h1 : f64Eps * (ratAbs cFl * ratAbs invSFl) ≤
        f64Eps * (ratAbs cFl * ((101 : Rat) / 100 / s)) :=
      mf_mul_le_left hu_nn
        (mf_mul_le_left (ratAbs_nonneg cFl)
          (Rat.le_trans hinvS_abs (mf_div_le_div hs_pos h1_23u)))
    have hsum := rat_add_le_add h1 (Rat.le_refl (a := ratAbs cFl * ((23 : Rat) / 10 * f64Eps / s)))
    have hL2 : f64Eps * (ratAbs cFl * ((101 : Rat) / 100 / s)) +
        ratAbs cFl * ((23 : Rat) / 10 * f64Eps / s) =
        ((101 : Rat) / 100 + (23 : Rat) / 10) * (f64Eps * (ratAbs cFl / s)) := by
      rw [Rat.div_def ((101 : Rat) / 100) s, Rat.div_def ((23 : Rat) / 10 * f64Eps) s,
        Rat.div_def (ratAbs cFl) s]
      exact mf_ring_unsc_L2 f64Eps (ratAbs cFl) s⁻¹
    rw [hL2] at hsum
    have h335 : (101 : Rat) / 100 + (23 : Rat) / 10 ≤ (335 : Rat) / 100 :=
      mf_frac_add_le 101 100 23 10 335 100 (by decide) (by decide) (by decide) (by decide)
    have hmul := mf_mul_le_right (c := f64Eps * (ratAbs cFl / s))
      (Rat.mul_nonneg hu_nn (mf_div_nn (ratAbs_nonneg cFl) hs_pos)) h335
    rw [← Rat.mul_assoc ((335 : Rat) / 100)] at hmul
    exact Rat.le_trans hsum hmul
  have hstepA : (335 : Rat) / 100 * f64Eps * (ratAbs cFl / s) ≤
      ((34 : Rat) / 10) * f64Eps * (ratAbs (c64.toInt : Rat) / s) +
      (335 : Rat) / 100 * f64Eps * (f64SubnormalHalfUlp / s) := by
    have h335_nn : (0 : Rat) ≤ (335 : Rat) / 100 := mf_frac_nn 335 100 (by decide)
    have hm1 := mf_mul_le_left (Rat.mul_nonneg h335_nn hu_nn) hcFl_s
    rw [Rat.mul_add, mf_ring_unsc_stepA] at hm1
    have h34 : (335 : Rat) / 100 * ((1001 : Rat) / 1000) ≤ (34 : Rat) / 10 :=
      mf_frac_mul_le 335 100 1001 1000 34 10 (by decide) (by decide) (by decide) (by decide)
    have hm2 := mf_mul_le_right (c := f64Eps * (ratAbs (c64.toInt : Rat) / s))
      (Rat.mul_nonneg hu_nn (mf_div_nn (ratAbs_nonneg _) hs_pos)) h34
    rw [← Rat.mul_assoc ((34 : Rat) / 10)] at hm2
    exact Rat.le_trans hm1 (rat_add_le_add hm2 Rat.le_refl)
  have heta_tot : f64SubnormalHalfUlp + f64SubnormalHalfUlp / s +
      (335 : Rat) / 100 * f64Eps * (f64SubnormalHalfUlp / s) ≤
      ((1 : Rat) / 10) * f64Eps / s := by
    have heta_div_s_le : f64SubnormalHalfUlp / s ≤ ((1 : Rat) / 100) * f64Eps / s := by
      have hsmall : (1 : Rat) / ((10^10 : Nat) : Rat) ≤ (1 : Rat) / 100 :=
        mf_rat_div_le_div_nat (a := 1) (b := 10^10) (c := 1) (d := 100)
          (by decide) (by decide) (by decide)
      have h1 : f64Eps * ((1 : Rat) / ((10^10 : Nat) : Rat)) ≤ ((1 : Rat) / 100) * f64Eps := by
        have hm := mf_mul_le_left hu_nn hsmall
        rwa [Rat.mul_comm f64Eps ((1 : Rat) / 100)] at hm
      exact mf_div_le_div hs_pos (Rat.le_trans heta_le h1)
    have h335_u : (335 : Rat) / 100 * f64Eps ≤ 1 :=
      Rat.le_trans (mf_mul_le_left (mf_frac_nn 335 100 (by decide)) hu_le)
        (mf_frac_mul_le_nat 335 100 1 1000 1 (by decide) (by decide) (by decide))
    have hterm3 : (335 : Rat) / 100 * f64Eps * (f64SubnormalHalfUlp / s) ≤
        ((1 : Rat) / 100) * f64Eps / s := by
      have heta_nn : 0 ≤ f64SubnormalHalfUlp / s := by
        unfold f64SubnormalHalfUlp
        exact mf_div_nn (mf_div_nn (by decide) (mf_natCast_pos_rat (Nat.two_pow_pos 1075))) hs_pos
      exact Rat.le_trans (mf_mul_le_right heta_nn h335_u)
        (by rw [Rat.one_mul]; exact heta_div_s_le)
    have hsum3 := rat_add_le_add (rat_add_le_add heta_divs heta_div_s_le) hterm3
    have h3_10 : (3 : Rat) / 100 ≤ (1 : Rat) / 10 :=
      mf_rat_div_le_div_nat (a := 3) (b := 100) (c := 1) (d := 10)
        (by decide) (by decide) (by decide)
    have hmul3 := mf_mul_le_right (c := f64Eps / s) (mf_div_nn hu_nn hs_pos) h3_10
    have hL : f64Eps / 100 / s + (1 : Rat) / 100 * f64Eps / s + (1 : Rat) / 100 * f64Eps / s =
        (3 : Rat) / 100 * (f64Eps / s) := by
      rw [Rat.div_def (f64Eps / 100) s, Rat.div_def ((1 : Rat) / 100 * f64Eps) s,
        Rat.div_def f64Eps s]
      exact mf_ring_unsc_3 f64Eps s⁻¹
    rw [hL] at hsum3; rw [mf_mul_div_assoc ((1 : Rat) / 10)] at hmul3
    exact Rat.le_trans hsum3 hmul3
  have h34_1 : (34 : Rat) / 10 + 1 ≤ (45 : Rat) / 10 :=
    mf_frac_add_one_le 34 10 45 10 (by decide) (by decide) (by decide)
  have hmul_c := mf_mul_le_right (c := f64Eps * (ratAbs (c64.toInt : Rat) / s))
    (Rat.mul_nonneg hu_nn (mf_div_nn (ratAbs_nonneg _) hs_pos)) h34_1
  rw [Rat.add_mul, Rat.one_mul, ← Rat.mul_assoc ((34 : Rat) / 10),
    ← Rat.mul_assoc ((45 : Rat) / 10)] at hmul_c
  rw [mf_ring_unsc_re1 (f64Eps * (ratAbs cFl * ratAbs invSFl)) f64SubnormalHalfUlp
    (ratAbs cFl * ((23 : Rat) / 10 * f64Eps / s)) (f64Eps * (ratAbs (c64.toInt : Rat) / s))
    (f64SubnormalHalfUlp / s)] at htri
  have hcomb1 := rat_add_le_add (rat_add_le_add (Rat.le_trans hprod_bound hstepA)
    (Rat.le_refl (a := f64Eps * (ratAbs (c64.toInt : Rat) / s))))
    (Rat.le_refl (a := f64SubnormalHalfUlp + f64SubnormalHalfUlp / s))
  rw [mf_ring_unsc_re2 ((34 : Rat) / 10 * f64Eps * (ratAbs (c64.toInt : Rat) / s))
    ((335 : Rat) / 100 * f64Eps * (f64SubnormalHalfUlp / s))
    (f64Eps * (ratAbs (c64.toInt : Rat) / s))
    (f64SubnormalHalfUlp + f64SubnormalHalfUlp / s)] at hcomb1
  exact Rat.le_trans htri (Rat.le_trans hcomb1 (rat_add_le_add hmul_c heta_tot))

private theorem mf_scaleStep_none (rn : Rat → Rat) (sFl : Rat) (ys : List PointQ) :
    ys.foldl (fun (a : Option (Array PointI64)) pt =>
      match a, scalePointDToI64 rn pt sFl with
      | some arr, some p64 => some (arr.push p64)
      | _, _ => none) none = none := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem scalePathDToI64_spec (rn : Rat → Rat) (path : PathQ) (sFl : Rat)
    (out : Array PointI64) (h : scalePathDToI64 rn path sFl = some out) :
    out.size = path.size ∧
    ∀ (i : Nat) (hi1 : i < path.size) (hi2 : i < out.size),
      scalePointDToI64 rn path[i] sFl = some out[i] := by
  have hfold : ∀ (xs : List PointQ) (acc out : Array PointI64),
      xs.foldl (fun a pt =>
        match a, scalePointDToI64 rn pt sFl with
        | some arr, some p64 => some (arr.push p64)
        | _, _ => none) (some acc) = some out →
      out.size = acc.size + xs.length ∧
      (∀ (i : Nat) (hi : i < acc.size) (hi2 : i < out.size), out[i] = acc[i]) ∧
      (∀ (k : Nat) (hk : k < xs.length) (hk2 : acc.size + k < out.size),
        scalePointDToI64 rn xs[k] sFl = some out[acc.size + k]) := by
    intro xs
    induction xs with
    | nil =>
      intro acc out heq
      simp only [List.foldl_nil, Option.some.injEq] at heq; subst heq
      exact ⟨(Nat.add_zero _).symm, fun _ _ _ => rfl, fun k hk _ => by cases hk⟩
    | cons x tl ih =>
      intro acc out heq
      simp only [List.foldl_cons] at heq
      cases hx : scalePointDToI64 rn x sFl with
      | none =>
        rw [hx] at heq; rw [mf_scaleStep_none] at heq; cases heq
      | some p64 =>
        rw [hx] at heq
        rcases ih (acc.push p64) out heq with ⟨hsz, hpref, hsuf⟩
        have hsz' : out.size = acc.size + (x :: tl).length := by
          rw [hsz, Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_comm 1 tl.length]
        refine ⟨hsz', ?_, ?_⟩
        · intro i hi hi2
          have h1 := hpref i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi) hi2
          rw [h1, Array.getElem_push_lt hi]
        · intro k hk hk2
          cases k with
          | zero =>
            have h1 := hpref acc.size (by rw [Array.size_push]; exact Nat.lt_succ_self _)
              (by rwa [Nat.add_zero] at hk2)
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [h1, Array.getElem_push_eq]; exact hx
          | succ k' =>
            have hidx : acc.size + (k' + 1) = (acc.push p64).size + k' := by
              rw [Array.size_push, Nat.add_comm k' 1, ← Nat.add_assoc]
            have h1 := hsuf k' (Nat.lt_of_succ_lt_succ hk) (hidx ▸ hk2)
            simp only [List.getElem_cons_succ]
            have hget : out[acc.size + (k' + 1)] = out[(acc.push p64).size + k']'(hidx ▸ hk2) := by
              congr 1
            rw [hget]; exact h1
  unfold scalePathDToI64 at h
  rw [← Array.foldl_toList] at h
  rcases hfold path.toList #[] out h with ⟨hsz, _, hsuf⟩
  have hsz' : out.size = path.size := by simpa using hsz
  refine ⟨hsz', fun i hi1 hi2 => ?_⟩
  have h1 := hsuf i (by simpa using hi1) (by simpa using hi2)
  simpa only [Array.size_empty, Nat.zero_add, Array.getElem_toList] using h1

private theorem mf_scalePoint_some {rn : Rat → Rat} {pt : PointQ} {sFl : Rat} {p64 : PointI64}
    (h : scalePointDToI64 rn pt sFl = some p64) :
    scaleCoordDToI64 rn pt.x sFl = some p64.x ∧ scaleCoordDToI64 rn pt.y sFl = some p64.y := by
  unfold scalePointDToI64 at h
  cases hx : scaleCoordDToI64 rn pt.x sFl with
  | none => rw [hx] at h; cases h
  | some ix =>
    rw [hx] at h
    cases hy : scaleCoordDToI64 rn pt.y sFl with
    | none => rw [hy] at h; cases h
    | some iy =>
      rw [hy] at h; cases h; exact ⟨rfl, rfl⟩

private theorem scalePathDToI64_valid (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) (path : PathQ) (out : Array PointI64)
    (hfin : ∀ a ∈ path, ratAbs a.x ≤ ((2^100 : Nat) : Rat) ∧ ratAbs a.y ≤ ((2^100 : Nat) : Rat))
    (hsc : scalePathDToI64 rn path (rn (pow10Q p)) = some out) :
    ∀ pt ∈ out, ValidI64 pt := by
  rcases scalePathDToI64_spec rn path _ out hsc with ⟨hsz, hel⟩
  intro pt hpt
  rw [Array.mem_iff_getElem] at hpt
  rcases hpt with ⟨i, hi, rfl⟩
  have hi_path : i < path.size := hsz ▸ hi
  rcases mf_scalePoint_some (hel i hi_path hi) with ⟨hx, hy⟩
  have ha_fin := hfin path[i] (Array.getElem_mem hi_path)
  exact ⟨(scaleCoordDToI64_valid_and_err rn hrn p hp _ _ ha_fin.1 hx).1,
         (scaleCoordDToI64_valid_and_err rn hrn p hp _ _ ha_fin.2 hy).1⟩

private theorem mf_minkQuads_len (pat64 path64 : Array PointI64) (isSum isClosed : Bool)
    (hcb : minkowskiCombinedBoundsI64 pat64 path64 isSum = true) :
    (minkowskiQuadsI64 pat64 path64 isSum isClosed).length =
      if pat64.size == 0 || path64.size == 0 then 0
      else (path64.size - (if isClosed then 0 else 1)) * pat64.size := by
  unfold minkowskiQuadsI64
  by_cases h0 : (pat64.size == 0 || path64.size == 0) = true
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (by rw [hcb]; decide)]
    have hfm : ∀ {α β : Type} (xs : List α) (f : α → List β) (m : Nat),
        (∀ x ∈ xs, (f x).length = m) → (xs.flatMap f).length = xs.length * m := by
      intro α β xs f m hlen
      induction xs with
      | nil => exact (Nat.zero_mul m).symm
      | cons x tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons,
          hlen x (List.mem_cons_self ..), ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)),
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hfm _ _ pat64.size (fun _ _ => by rw [List.length_map, List.length_map, List.length_range]),
      List.length_map, List.length_range]

private theorem mf_forall_minkQuads (pat64 path64 : Array PointI64) (isSum isClosed : Bool)
    (hcb : minkowskiCombinedBoundsI64 pat64 path64 isSum = true)
    (P : Array PointI64 → Prop)
    (hP : ∀ (i g h j : Nat) (_ : i < path64.size) (_ : g < path64.size)
      (_ : h < pat64.size) (_ : j < pat64.size),
      P (orientMinkQuadI64 isSum path64[g] path64[i] pat64[h] pat64[j])) :
    ∀ q64 ∈ minkowskiQuadsI64 pat64 path64 isSum isClosed, P q64 := by
  intro q64 hq; unfold minkowskiQuadsI64 at hq
  by_cases h0 : (pat64.size == 0 || path64.size == 0) = true
  · rw [ite_eq_left h0] at hq; cases hq
  · have hpath_pos : 0 < path64.size := Nat.pos_of_ne_zero fun h => h0 (by rw [h]; simp)
    rw [ite_eq_right h0, ite_eq_right (by rw [hcb]; decide)] at hq
    rcases List.mem_flatMap.mp hq with ⟨e1, he1, hq_in⟩
    rcases List.mem_map.mp he1 with ⟨k, hk_mem, rfl⟩
    rcases List.mem_map.mp hq_in with ⟨e2, he2, rfl⟩
    rcases List.mem_map.mp he2 with ⟨j, hj_mem, rfl⟩
    rcases mf_edge_idx_lt hpath_pos (List.mem_range.mp hk_mem) with ⟨hi_lt, hg_lt⟩
    have hj := List.mem_range.mp hj_mem
    let i := k + (if isClosed then 0 else 1)
    let g := if k == 0 then (if isClosed then path64.size - 1 else 0) else i - 1
    let h := if j == 0 then pat64.size - 1 else j - 1
    have hh_lt : h < pat64.size := mf_pat_idx_lt hj
    dsimp only
    rw [getElem!_pos path64 g hg_lt, getElem!_pos path64 i hi_lt,
      getElem!_pos pat64 h hh_lt, getElem!_pos pat64 j hj]
    exact hP i g h j hi_lt hg_lt hh_lt hj

private theorem mf_orientMinkQuadI64_mem (isSum : Bool) (pg pi qh qj : PointI64) :
    (orientMinkQuadI64 isSum pg pi qh qj).size = 4 ∧
    ∀ pt ∈ orientMinkQuadI64 isSum pg pi qh qj,
      pt = minkCombineI64 isSum pg qh ∨ pt = minkCombineI64 isSum pi qh ∨
      pt = minkCombineI64 isSum pi qj ∨ pt = minkCombineI64 isSum pg qj := by
  unfold orientMinkQuadI64; dsimp only
  have hm4 : ∀ (u0 u1 u2 u3 v : PointI64),
      v ∈ #[u0, u1, u2, u3] → v = u0 ∨ v = u1 ∨ v = u2 ∨ v = u3 := by
    intro u0 u1 u2 u3 v hv
    have hv' : v ∈ [u0, u1, u2, u3] := Array.mem_def.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'; exact hv'
  by_cases hor :
      (if isSum then compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x)
       else -compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x)) < 0
  · rw [ite_eq_left hor]
    refine ⟨rfl, fun pt hpt => ?_⟩
    rcases hm4 _ _ _ _ pt hpt with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rw [ite_eq_right hor]
    exact ⟨rfl, hm4 _ _ _ _⟩

public section

/-! ## 2. Headline IEEE-754 Binary64 Precision Theorems -/

/--
  Single-coordinate IEEE-754 binary64 Minkowski scaling + `Int64` combine + unscaling error bound:
  valid for ANY `rn` with `IsIEEE64Rounding rn`, ANY `decimalPlaces ∈ [-8, 8]`, and ANY finite
  non-overflowing inputs `a, b`.
-/
theorem minkowskiD_coord_precision_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (p : Int) (hp : -8 ≤ p ∧ p ≤ 8) (isSum : Bool)
    (a b : Rat) (ha_fin : ratAbs a ≤ ((2^100 : Nat) : Rat))
    (hb_fin : ratAbs b ≤ ((2^100 : Nat) : Rat))
    (a64 b64 : Int64)
    (hsa : scaleCoordDToI64 rn a (rn (pow10Q p)) = some a64)
    (hsb : scaleCoordDToI64 rn b (rn (pow10Q p)) = some b64)
    (hcomb : ValidCoord (if isSum then a64.toInt + b64.toInt else a64.toInt - b64.toInt)) :
    let s := pow10Q p
    let sFl := rn s
    let invSFl := fdiv64 rn 1 sFl
    let c64 := if isSum then a64 + b64 else a64 - b64
    ValidCoord c64.toInt ∧
    ratAbs (unscaleCoordI64ToD rn c64 invSFl - (if isSum then a + b else a - b)) ≤
      ((1 : Rat) + 5 * f64Eps) / s + 8 * f64Eps * (ratAbs a + ratAbs b) := by
  rcases pow10Q_bounds p hp with ⟨hs_pos, _, _⟩
  rcases f64_const_bounds with ⟨hu_pos, hu_le, heta_le, _⟩
  have hu_nn := Rat.le_of_lt hu_pos; have hs_ne := rat_ne_zero_of_pos hs_pos
  let s := pow10Q p; let invSFl := fdiv64 rn 1 (rn s)
  let c64 := if isSum then a64 + b64 else a64 - b64
  rcases scaleCoordDToI64_valid_and_err rn hrn p hp a a64 ha_fin hsa with ⟨hva, hea⟩
  rcases scaleCoordDToI64_valid_and_err rn hrn p hp b b64 hb_fin hsb with ⟨hvb, heb⟩
  have hc64_eq : c64.toInt = if isSum then a64.toInt + b64.toInt else a64.toInt - b64.toInt := by
    dsimp only [c64]
    cases isSum
    · exact (validCoord_sub_exact hva hvb).2
    · exact (validCoord_add_exact hva hvb).2
  have hc64_valid : ValidCoord c64.toInt := by rw [hc64_eq]; exact hcomb
  refine ⟨hc64_valid, ?_⟩
  let exactAB := if isSum then a + b else a - b
  have hc64_err_scaled :
      ratAbs ((c64.toInt : Rat) - exactAB * s) ≤
        1 + ((21 : Rat) / 10) * f64Eps * ((ratAbs a + ratAbs b) * s) + 2 * f64SubnormalHalfUlp := by
    have hsplit : (c64.toInt : Rat) - exactAB * s =
        if isSum then ((a64.toInt : Rat) - a * s) + ((b64.toInt : Rat) - b * s)
        else ((a64.toInt : Rat) - a * s) + -((b64.toInt : Rat) - b * s) := by
      rw [hc64_eq]; dsimp only [exactAB]
      cases isSum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_sub, Rat.sub_eq_add_neg,
          Rat.add_mul, Rat.neg_mul, Rat.neg_add, Rat.neg_neg]
        rw [Rat.add_assoc (a64.toInt : Rat), Rat.add_left_comm (-(b64.toInt : Rat)) (-(a * s)),
          ← Rat.add_assoc (a64.toInt : Rat)]
      · simp only [↓reduceIte, Rat.intCast_add, Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_add]
        rw [Rat.add_assoc (a64.toInt : Rat), Rat.add_left_comm (b64.toInt : Rat) (-(a * s)),
          ← Rat.add_assoc (a64.toInt : Rat)]
    have hbound_sum : ratAbs ((c64.toInt : Rat) - exactAB * s) ≤
        ratAbs ((a64.toInt : Rat) - a * s) + ratAbs ((b64.toInt : Rat) - b * s) := by
      rw [hsplit]
      cases isSum
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := ratAbs_add_le ((a64.toInt : Rat) - a * s) (-((b64.toInt : Rat) - b * s))
        rwa [ratAbs_neg] at this
      · simp only [↓reduceIte]; exact ratAbs_add_le _ _
    exact Rat.le_trans hbound_sum (mf_ring_coord_simp (ratAbs a) (ratAbs b) f64Eps s
      f64SubnormalHalfUlp ▸ rat_add_le_add hea heb)
  have hc64_div_err :
      ratAbs ((c64.toInt : Rat) / s - exactAB) ≤
        ((1 : Rat) + (2 : Rat) / 100 * f64Eps) / s +
          ((21 : Rat) / 10) * f64Eps * (ratAbs a + ratAbs b) := by
    have heq : (c64.toInt : Rat) / s - exactAB = ((c64.toInt : Rat) - exactAB * s) / s := by
      rw [mf_sub_div, mf_mul_div_cancel hs_ne]
    rw [heq, mf_ratAbs_div hs_pos]
    have hd := mf_div_le_div hs_pos hc64_err_scaled
    have h2eta : 2 * f64SubnormalHalfUlp ≤ ((2 : Rat) / 100) * f64Eps := by
      have hsmall : (1 : Rat) / ((10^10 : Nat) : Rat) ≤ (1 : Rat) / 100 :=
        mf_rat_div_le_div_nat (a := 1) (b := 10^10) (c := 1) (d := 100)
          (by decide) (by decide) (by decide)
      have h1 := Rat.le_trans heta_le (mf_mul_le_left hu_nn hsmall)
      have h2 := mf_mul_le_left (c := (2 : Rat)) (by decide) h1
      have h2f : (2 : Rat) * ((1 : Rat) / 100) = (2 : Rat) / 100 :=
        mf_nat_mul_frac_eq 2 1 100 2 100 (by decide) (by decide) (by decide)
      have hre : (2 : Rat) * (f64Eps * ((1 : Rat) / 100)) = (2 : Rat) / 100 * f64Eps := by
        rw [Rat.mul_comm f64Eps ((1 : Rat) / 100), ← Rat.mul_assoc, h2f]
      rwa [hre] at h2
    have hnum : 1 + (21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s) +
        2 * f64SubnormalHalfUlp ≤
        1 + (2 : Rat) / 100 * f64Eps + (21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s) := by
      have hre : 1 + (21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s) +
          2 * f64SubnormalHalfUlp =
          1 + 2 * f64SubnormalHalfUlp +
            (21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s) := by
        rw [Rat.add_assoc (1 : Rat),
          Rat.add_comm ((21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s)),
          ← Rat.add_assoc (1 : Rat)]
      rw [hre]
      exact rat_add_le_add (rat_add_le_add Rat.le_refl h2eta) Rat.le_refl
    have hd2 := mf_div_le_div hs_pos hnum
    have hsplit2 : (1 + (2 : Rat) / 100 * f64Eps +
        (21 : Rat) / 10 * f64Eps * ((ratAbs a + ratAbs b) * s)) / s =
        (1 + (2 : Rat) / 100 * f64Eps) / s + (21 : Rat) / 10 * f64Eps * (ratAbs a + ratAbs b) := by
      rw [mf_add_div, ← Rat.mul_assoc ((21 : Rat) / 10 * f64Eps), mf_mul_div_cancel hs_ne]
    exact Rat.le_trans hd (by rwa [hsplit2] at hd2)
  have hvOut_err := unscaleCoordI64ToD_err rn hrn p hp c64 hc64_valid
  have hc64_div_abs : ratAbs (c64.toInt : Rat) / s ≤
      ((1 : Rat) + (2 : Rat) / 100 * f64Eps) / s +
      (1 + (21 : Rat) / 10 * f64Eps) * (ratAbs a + ratAbs b) := by
    have h1 := ratAbs_add_le ((c64.toInt : Rat) / s - exactAB) exactAB
    rw [mf_sub_add_cancel, mf_ratAbs_div hs_pos] at h1
    have hab_abs : ratAbs exactAB ≤ ratAbs a + ratAbs b := by
      dsimp only [exactAB]; cases isSum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.sub_eq_add_neg]
        have := ratAbs_add_le a (-b); rwa [ratAbs_neg] at this
      · simp only [↓reduceIte]; exact ratAbs_add_le a b
    have hsum := rat_add_le_add hc64_div_err hab_abs
    have hre : ((1 : Rat) + (2 : Rat) / 100 * f64Eps) / s +
        (21 : Rat) / 10 * f64Eps * (ratAbs a + ratAbs b) + (ratAbs a + ratAbs b) =
        ((1 : Rat) + (2 : Rat) / 100 * f64Eps) / s +
        (1 + (21 : Rat) / 10 * f64Eps) * (ratAbs a + ratAbs b) := by
      rw [Rat.add_assoc (((1 : Rat) + (2 : Rat) / 100 * f64Eps) / s),
        Rat.add_comm ((21 : Rat) / 10 * f64Eps * (ratAbs a + ratAbs b)), Rat.add_mul, Rat.one_mul]
    rw [hre] at hsum; exact Rat.le_trans h1 hsum
  have hvOut_sub := Rat.le_trans hvOut_err
    (rat_add_le_add
      (mf_mul_le_left (Rat.mul_nonneg (mf_frac_nn 45 10 (by decide)) hu_nn) hc64_div_abs)
      Rat.le_refl)
  have hsum_final := Rat.le_trans
    (mf_ratAbs_sub_le (unscaleCoordI64ToD rn c64 invSFl) ((c64.toInt : Rat) / s) exactAB)
    (rat_add_le_add hvOut_sub hc64_div_err)
  have hcoef_s : (45 : Rat) / 10 * (1 + (2 : Rat) / 100 * f64Eps) +
      (1 : Rat) / 10 + (2 : Rat) / 100 ≤ 5 := by
    have h1 : (2 : Rat) / 100 * f64Eps ≤ (1 : Rat) / 100 :=
      Rat.le_trans (mf_mul_le_left (mf_frac_nn 2 100 (by decide)) hu_le)
        (mf_frac_mul_le 2 100 1 1000 1 100 (by decide) (by decide) (by decide) (by decide))
    have h2 := mf_mul_le_left (c := (45 : Rat) / 10) (mf_frac_nn 45 10 (by decide))
      (rat_add_le_add (Rat.le_refl (a := (1 : Rat))) h1)
    have hnum : (45 : Rat) / 10 * (1 + (1 : Rat) / 100) + (1 : Rat) / 10 + (2 : Rat) / 100 ≤ 5 := by
      have h101 : (1 : Rat) + (1 : Rat) / 100 = (101 : Rat) / 100 :=
        mf_one_add_frac_eq 1 100 101 100 (by decide) (by decide) (by decide)
      have hm : (45 : Rat) / 10 * ((101 : Rat) / 100) = (4545 : Rat) / 1000 :=
        mf_frac_mul_eq 45 10 101 100 4545 1000 (by decide) (by decide) (by decide) (by decide)
      have ha1 : (4545 : Rat) / 1000 + (1 : Rat) / 10 = (4645 : Rat) / 1000 :=
        mf_frac_add_eq 4545 1000 1 10 4645 1000 (by decide) (by decide) (by decide) (by decide)
      have ha2 : (4645 : Rat) / 1000 + (2 : Rat) / 100 = (4665 : Rat) / 1000 :=
        mf_frac_add_eq 4645 1000 2 100 4665 1000 (by decide) (by decide) (by decide) (by decide)
      rw [h101, hm, ha1, ha2]
      exact mf_rat_div_le_nat (a := 4665) (b := 1000) (c := 5) (by decide) (by decide)
    exact Rat.le_trans (rat_add_le_add (rat_add_le_add h2 Rat.le_refl) Rat.le_refl) hnum
  have hcoef_ab : (45 : Rat) / 10 * (1 + (21 : Rat) / 10 * f64Eps) + (21 : Rat) / 10 ≤ 8 := by
    have h1 : (21 : Rat) / 10 * f64Eps ≤ (1 : Rat) / 10 :=
      Rat.le_trans (mf_mul_le_left (mf_frac_nn 21 10 (by decide)) hu_le)
        (mf_frac_mul_le 21 10 1 1000 1 10 (by decide) (by decide) (by decide) (by decide))
    have h2 := mf_mul_le_left (c := (45 : Rat) / 10) (mf_frac_nn 45 10 (by decide))
      (rat_add_le_add (Rat.le_refl (a := (1 : Rat))) h1)
    have hnum : (45 : Rat) / 10 * (1 + (1 : Rat) / 10) + (21 : Rat) / 10 ≤ 8 := by
      have h11 : (1 : Rat) + (1 : Rat) / 10 = (11 : Rat) / 10 :=
        mf_one_add_frac_eq 1 10 11 10 (by decide) (by decide) (by decide)
      have hm : (45 : Rat) / 10 * ((11 : Rat) / 10) = (495 : Rat) / 100 :=
        mf_frac_mul_eq 45 10 11 10 495 100 (by decide) (by decide) (by decide) (by decide)
      have ha : (495 : Rat) / 100 + (21 : Rat) / 10 = (705 : Rat) / 100 :=
        mf_frac_add_eq 495 100 21 10 705 100 (by decide) (by decide) (by decide) (by decide)
      rw [h11, hm, ha]
      exact mf_rat_div_le_nat (a := 705) (b := 100) (c := 8) (by decide) (by decide)
    exact Rat.le_trans (rat_add_le_add h2 Rat.le_refl) hnum
  have hs_step := mf_mul_le_right (c := f64Eps / s) (mf_div_nn hu_nn hs_pos) hcoef_s
  have hab_step := mf_mul_le_right
    (Rat.mul_nonneg hu_nn (Rat.add_nonneg (ratAbs_nonneg a) (ratAbs_nonneg b))) hcoef_ab
  have hcombine :
      (45 : Rat) / 10 * f64Eps *
        ((1 + (2 : Rat) / 100 * f64Eps) / s +
         (1 + (21 : Rat) / 10 * f64Eps) * (ratAbs a + ratAbs b)) +
        (1 : Rat) / 10 * f64Eps / s +
      ((1 + (2 : Rat) / 100 * f64Eps) / s + (21 : Rat) / 10 * f64Eps * (ratAbs a + ratAbs b)) ≤
      (1 + 5 * f64Eps) / s + 8 * f64Eps * (ratAbs a + ratAbs b) := by
    have hadd := rat_add_le_add (rat_add_le_add (Rat.le_refl (a := (1 : Rat) / s)) hs_step) hab_step
    have hL : (45 : Rat) / 10 * f64Eps *
        ((1 + (2 : Rat) / 100 * f64Eps) / s +
         (1 + (21 : Rat) / 10 * f64Eps) * (ratAbs a + ratAbs b)) +
        (1 : Rat) / 10 * f64Eps / s +
      ((1 + (2 : Rat) / 100 * f64Eps) / s + (21 : Rat) / 10 * f64Eps * (ratAbs a + ratAbs b)) =
        (1 : Rat) / s +
        ((45 : Rat) / 10 * (1 + (2 : Rat) / 100 * f64Eps) + (1 : Rat) / 10 + (2 : Rat) / 100) *
          (f64Eps / s) +
        ((45 : Rat) / 10 * (1 + (21 : Rat) / 10 * f64Eps) + (21 : Rat) / 10) *
          (f64Eps * (ratAbs a + ratAbs b)) := by
      rw [Rat.div_def (1 + (2 : Rat) / 100 * f64Eps) s, Rat.div_def ((1 : Rat) / 10 * f64Eps) s,
        Rat.div_def 1 s, Rat.one_mul, Rat.div_def f64Eps s]
      exact mf_ring_coord_L f64Eps s⁻¹ (ratAbs a + ratAbs b)
    have hR : (1 : Rat) / s + 5 * (f64Eps / s) + 8 * (f64Eps * (ratAbs a + ratAbs b)) =
        (1 + 5 * f64Eps) / s + 8 * f64Eps * (ratAbs a + ratAbs b) := by
      rw [mf_mul_div_assoc, ← mf_add_div, ← Rat.mul_assoc]
    rw [hL, ← hR]; exact hadd
  exact Rat.le_trans hsum_final hcombine

/--
  **TRACK B HEADLINE THEOREM (`minkowskiD_quad_precision_bound`)**:
  For ANY IEEE-754 binary64 rounding `rn` (`IsIEEE64Rounding rn`), ANY valid precision
  `decimalPlaces ∈ [-8, 8]`, and ANY finite non-overflowing scaled `pattern`/`path` satisfying
  combined `[-MAX_COORD, MAX_COORD]` bounds:
  1. `minkowskiDQuads rn pattern path isSum isClosed decimalPlaces` emits EVERY expected quad
     (`length = pathEdgeCount * pattern.size`);
  2. EVERY emitted quad `qD` has size `4`;
  3. EVERY vertex `v ∈ qD` matches input vertices `a ∈ path, b ∈ pattern` with exact error bound:
     `|v.x - (a.x ± b.x)| ≤ (1 + 5 * f64Eps) / 10^p + 8 * f64Eps * (|a.x| + |b.x|)` and
     `|v.y - (a.y ± b.y)| ≤ (1 + 5 * f64Eps) / 10^p + 8 * f64Eps * (|a.y| + |b.y|)`!
-/
theorem minkowskiD_quad_precision_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (pattern path : PathQ) (isSum isClosed : Bool) (decimalPlaces : Int)
    (hp : -8 ≤ decimalPlaces ∧ decimalPlaces ≤ 8)
    (hpat_fin : ∀ q ∈ pattern,
      ratAbs q.x ≤ ((2^100 : Nat) : Rat) ∧ ratAbs q.y ≤ ((2^100 : Nat) : Rat))
    (hpath_fin : ∀ a ∈ path,
      ratAbs a.x ≤ ((2^100 : Nat) : Rat) ∧ ratAbs a.y ≤ ((2^100 : Nat) : Rat))
    (pat64 path64 : Array PointI64)
    (hpat_sc : scalePathDToI64 rn pattern (rn (pow10Q decimalPlaces)) = some pat64)
    (hpath_sc : scalePathDToI64 rn path (rn (pow10Q decimalPlaces)) = some path64)
    (hcomb : ∀ p ∈ path64, ∀ q ∈ pat64,
      let x := if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt
      let y := if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt
      ValidCoord x ∧ ValidCoord y) :
    let quads := minkowskiDQuads rn pattern path isSum isClosed decimalPlaces
    quads.length =
      (if pattern.size == 0 || path.size == 0 then 0
       else (path.size - (if isClosed then 0 else 1)) * pattern.size) ∧
    ∀ qD ∈ quads, qD.size = 4 ∧
      ∀ v ∈ qD, ∃ a ∈ path, ∃ b ∈ pattern,
        ratAbs (v.x - (if isSum then a.x + b.x else a.x - b.x)) ≤
          ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
            8 * f64Eps * (ratAbs a.x + ratAbs b.x) ∧
        ratAbs (v.y - (if isSum then a.y + b.y else a.y - b.y)) ≤
          ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
            8 * f64Eps * (ratAbs a.y + ratAbs b.y) := by
  have hpr : checkPrecisionRange decimalPlaces 8 = true :=
    (checkPrecisionRange_iff decimalPlaces 8).mpr hp
  have hpat_v : ∀ q ∈ pat64, ValidI64 q :=
    scalePathDToI64_valid rn hrn decimalPlaces hp pattern pat64 hpat_fin hpat_sc
  have hpath_v : ∀ p ∈ path64, ValidI64 p :=
    scalePathDToI64_valid rn hrn decimalPlaces hp path path64 hpath_fin hpath_sc
  have hcb : minkowskiCombinedBoundsI64 pat64 path64 isSum = true :=
    (minkowskiCombinedBoundsI64_iff pat64 path64 isSum).mpr (Or.inr ⟨hpat_v, hpath_v, hcomb⟩)
  rcases scalePathDToI64_spec rn pattern _ pat64 hpat_sc with ⟨hpat_sz, hpat_el⟩
  rcases scalePathDToI64_spec rn path _ path64 hpath_sc with ⟨hpath_sz, hpath_el⟩
  have hunfold : minkowskiDQuads rn pattern path isSum isClosed decimalPlaces =
      (minkowskiQuadsI64 pat64 path64 isSum isClosed).map
        (fun q => q.map fun pt =>
          unscalePointI64ToD rn pt (fdiv64 rn 1 (rn (pow10Q decimalPlaces)))) := by
    unfold minkowskiDQuads
    rw [ite_eq_right (by rw [hpr]; decide)]; dsimp only; rw [hpat_sc, hpath_sc]
  dsimp only; rw [hunfold]
  constructor
  · rw [List.length_map, mf_minkQuads_len pat64 path64 isSum isClosed hcb, hpat_sz, hpath_sz]
  · intro qD hqD
    rcases List.mem_map.mp hqD with ⟨q64, hq64_mem, rfl⟩
    refine mf_forall_minkQuads pat64 path64 isSum isClosed hcb
      (fun q => (q.map fun pt =>
          unscalePointI64ToD rn pt (fdiv64 rn 1 (rn (pow10Q decimalPlaces)))).size = 4 ∧
        ∀ v ∈ q.map (fun pt => unscalePointI64ToD rn pt (fdiv64 rn 1 (rn (pow10Q decimalPlaces)))),
          ∃ a ∈ path, ∃ b ∈ pattern,
            ratAbs (v.x - (if isSum then a.x + b.x else a.x - b.x)) ≤
              ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
                8 * f64Eps * (ratAbs a.x + ratAbs b.x) ∧
            ratAbs (v.y - (if isSum then a.y + b.y else a.y - b.y)) ≤
              ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
                8 * f64Eps * (ratAbs a.y + ratAbs b.y))
      (fun i g h j hi_lt hg_lt hh_lt hj => by
        have hpair_ok : ∀ (idxP : Nat) (hP : idxP < path64.size)
            (idxQ : Nat) (hQ : idxQ < pat64.size),
            ∃ a ∈ path, ∃ b ∈ pattern,
              let v := unscalePointI64ToD rn (minkCombineI64 isSum path64[idxP] pat64[idxQ])
                (fdiv64 rn 1 (rn (pow10Q decimalPlaces)))
              ratAbs (v.x - (if isSum then a.x + b.x else a.x - b.x)) ≤
                ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
                  8 * f64Eps * (ratAbs a.x + ratAbs b.x) ∧
              ratAbs (v.y - (if isSum then a.y + b.y else a.y - b.y)) ≤
                ((1 : Rat) + 5 * f64Eps) / pow10Q decimalPlaces +
                  8 * f64Eps * (ratAbs a.y + ratAbs b.y) := by
          intro idxP hP idxQ hQ
          have hP_path : idxP < path.size := hpath_sz ▸ hP
          have hQ_pat : idxQ < pattern.size := hpat_sz ▸ hQ
          let a := path[idxP]; let b := pattern[idxQ]
          have ha_mem : a ∈ path := Array.getElem_mem hP_path
          have hb_mem : b ∈ pattern := Array.getElem_mem hQ_pat
          rcases mf_scalePoint_some (hpath_el idxP hP_path hP) with ⟨hsAx, hsAy⟩
          rcases mf_scalePoint_some (hpat_el idxQ hQ_pat hQ) with ⟨hsBx, hsBy⟩
          have hc := hcomb path64[idxP] (Array.getElem_mem hP)
            pat64[idxQ] (Array.getElem_mem hQ)
          have hx_bnd := minkowskiD_coord_precision_bound rn hrn decimalPlaces hp isSum
            a.x b.x (hpath_fin a ha_mem).1 (hpat_fin b hb_mem).1 _ _ hsAx hsBx hc.1
          have hy_bnd := minkowskiD_coord_precision_bound rn hrn decimalPlaces hp isSum
            a.y b.y (hpath_fin a ha_mem).2 (hpat_fin b hb_mem).2 _ _ hsAy hsBy hc.2
          refine ⟨a, ha_mem, b, hb_mem, ?_, ?_⟩
          · unfold unscalePointI64ToD minkCombineI64; cases isSum <;> exact hx_bnd.2
          · unfold unscalePointI64ToD minkCombineI64; cases isSum <;> exact hy_bnd.2
        have ho := mf_orientMinkQuadI64_mem isSum path64[g] path64[i] pat64[h] pat64[j]
        refine ⟨by rw [Array.size_map, ho.1], fun v hv => ?_⟩
        rcases Array.mem_map.mp hv with ⟨pt, hpt_mem, rfl⟩
        rcases ho.2 pt hpt_mem with rfl | rfl | rfl | rfl
        · exact hpair_ok g hg_lt h hh_lt
        · exact hpair_ok i hi_lt h hh_lt
        · exact hpair_ok i hi_lt j hj
        · exact hpair_ok g hg_lt j hj) q64 hq64_mem

end

end LeanQbe.T.Examples.Clipper2.Proofs
