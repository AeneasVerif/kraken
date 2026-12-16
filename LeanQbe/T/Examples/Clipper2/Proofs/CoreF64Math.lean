/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreF64Math: Universal IEEE-754 binary64 (`IsIEEE64Rounding`)
  correctness proofs and constructive non-vacuous inhabitation for
  `LeanQbe.T.Examples.Clipper2.Ref.CoreArith`:
  - `isBinary64Val_lt_2p61_le_maxCoord`
  - `getLineIntersectPtF64Fast_agrees_with_exact`
  - `getLineIntersectPtI64Hybrid_exact`
  - `crossProductSignF64Filter_sound`
  - `scaleCoordDToI64_sound`
  - `isIEEE64Rounding_nonempty`
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `native_decide`, zero extra axioms.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Pure-`Init` `Rat` / `ratAbs` / `Int64` Micro-Kit -/

private theorem pow2_le (a b : Nat) (h : a ≤ b) : (2 : Nat)^a ≤ (2 : Nat)^b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h
private theorem rat_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr h)
private theorem rat_lt_of_le_ne {a b : Rat} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  Rat.not_le.mp fun h => h2 (Rat.le_antisymm h1 h)
private theorem rat_add_lt_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  rat_lt_of_lt_of_le (Rat.add_lt_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem rat_add_lt_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  rat_lt_of_le_of_lt (Rat.add_le_add_right.mpr h1) (Rat.add_lt_add_left.mpr h2)
private theorem rat_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1
private theorem rat_neg_neg_of_pos {a : Rat} (h : 0 < a) : -a < 0 := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1
private theorem rat_neg_nonpos_of_nonneg {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem rat_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b,
      Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [show (2 : Rat) = ((1 + 1 : Int) : Rat) from rfl, Rat.intCast_add, Rat.intCast_one]
private theorem rat_one_sub_div {a b : Rat} (hb : b ≠ 0) : 1 - a / b = (b - a) / b := by
  rw [Rat.div_def (b - a), rat_sub_mul, Rat.mul_inv_cancel _ hb, ← Rat.div_def]
private theorem rat_zero_lt_one : (0 : Rat) < 1 := Rat.natCast_pos.mpr Nat.zero_lt_one
private theorem rat_zero_le_two : (0 : Rat) ≤ 2 := Rat.natCast_nonneg (a := 2)
private theorem pow2_rat_ne_zero (k : Nat) : ((2^k : Nat) : Rat) ≠ 0 :=
  rat_ne_zero_of_pos (rat_pow2_pos k)
private theorem pow2_succ_rat {k m : Nat} (h : k + 1 = m) :
    ((2^m : Nat) : Rat) = 2 * ((2^k : Nat) : Rat) := by
  rw [← h, Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
private theorem pow2_mul_rat {a b m : Nat} (h : a + b = m) :
    ((2^m : Nat) : Rat) = ((2^a : Nat) : Rat) * ((2^b : Nat) : Rat) := by
  rw [← h, rat_pow2_mul]
private theorem rat_div_mul_div (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : Rat) / a * ((1 : Rat) / b) = (1 : Rat) / (a * b) := by
  have _ := ha; have _ := hb
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      Rat.inv_mul_rev, Rat.mul_comm]
private theorem rat_div_neg_neg (a b : Rat) : (-a) / (-b) = a / b := by
  by_cases hb : b = 0
  · rw [hb, Rat.neg_zero, Rat.div_def, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
  · have hnb : -b ≠ 0 := fun h => hb (by rw [← Rat.neg_neg b, h, Rat.neg_zero])
    have hinv : (-b)⁻¹ = -(b⁻¹) := by
      have h1 : (-b) * -(b⁻¹) = 1 := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel _ hb]
      have h2 := congrArg ((-b)⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hnb, Rat.one_mul, Rat.mul_one] at h2; exact h2.symm
    rw [Rat.div_def, hinv, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.div_def]
private theorem cf_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a / b := by rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem cf_div_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) < b) :
    (0 : Rat) ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
private theorem rat_mul_lt_left {a b c : Rat} (h : a < b) (hc : (0 : Rat) < c) : c * a < c * b := by
  have hm := Rat.mul_pos hc ((Rat.lt_iff_sub_pos a b).mp h)
  rw [rat_mul_sub] at hm; exact (Rat.lt_iff_sub_pos _ _).mpr hm
private theorem rat_div_le_div_r {a b c : Rat} (hab : a ≤ b) (hc : (0 : Rat) < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))
private theorem rat_div_le_iff {a b c : Rat} (hc : (0 : Rat) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne := rat_ne_zero_of_pos hc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel hne] at hm
  · have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm
private theorem rat_le_div_iff {a b c : Rat} (hc : (0 : Rat) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne := rat_ne_zero_of_pos hc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel hne] at hm
  · have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm
private theorem rat_lt_iff_int {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) ↔ a * d < c * b := by
  rw [← Rat.not_le, ← Int.not_le, rat_le_iff_int' hd hb]
private theorem rf_ne {b : Int} (hb : b ≠ 0) : (b : Rat) ≠ 0 :=
  fun h => hb (Rat.intCast_inj.mp (by simpa using h))
private theorem rf_add {a b c d : Int} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) =
      ((a * d + c * b : Int) : Rat) / ((b * d : Int) : Rat) := by
  have h1 := r_div_sub_div (a := (a : Rat)) (b := (b : Rat)) (c := -(c : Rat)) (d := (d : Rat))
    (rf_ne hb) (rf_ne hd)
  rw [Rat.div_def (-(c : Rat)), Rat.neg_mul, ← Rat.div_def, Rat.sub_eq_add_neg, Rat.neg_neg,
      Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, ← Rat.intCast_mul, ← Rat.intCast_mul,
      ← Rat.intCast_add, ← Rat.intCast_mul] at h1; exact h1
private theorem rf_sub {a b c d : Int} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : Rat) / (b : Rat) - (c : Rat) / (d : Rat) =
      ((a * d - c * b : Int) : Rat) / ((b * d : Int) : Rat) := by
  rw [r_div_sub_div (rf_ne hb) (rf_ne hd), ← Rat.intCast_mul, ← Rat.intCast_mul,
      ← Rat.intCast_sub, ← Rat.intCast_mul]
private theorem rf_mul {a b c d : Int} (_hb : b ≠ 0) (_hd : d ≠ 0) :
    (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) =
      ((a * c : Int) : Rat) / ((b * d : Int) : Rat) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.intCast_mul, Rat.intCast_mul,
      Rat.inv_mul_rev, Rat.mul_assoc (a : Rat), Rat.mul_comm (b : Rat)⁻¹,
      Rat.mul_assoc (c : Rat), Rat.mul_comm (d : Rat)⁻¹, ← Rat.mul_assoc (a : Rat)]
private theorem rat_lt_of_mul_pos_right {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  have h1 := rat_mul_lt_left h (Rat.inv_pos.mpr hc)
  rw [Rat.mul_comm c⁻¹, Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hc), Rat.mul_one,
      Rat.mul_comm c⁻¹, Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hc), Rat.mul_one]
    at h1
  exact h1
private theorem rat_eq_of_mul_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one,
       Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one] at h1
private theorem ratAbs_lt_iff (q b : Rat) : ratAbs q < b ↔ -b < q ∧ q < b := by
  unfold ratAbs; by_cases h : q < 0
  · rw [ite_eq_left h]
    refine ⟨fun hlt => ⟨by have := Rat.neg_lt_neg hlt; rwa [Rat.neg_neg] at this,
      rat_lt_trans h (rat_lt_trans (rat_neg_pos h) hlt)⟩,
      fun ⟨h1, _⟩ => by have := Rat.neg_lt_neg h1; rwa [Rat.neg_neg] at this⟩
  · rw [ite_eq_right h]; have hnn := Rat.not_lt.mp h
    exact ⟨fun hlt =>
      ⟨rat_lt_of_lt_of_le (rat_neg_neg_of_pos (rat_lt_of_le_of_lt hnn hlt)) hnn, hlt⟩,
      fun h2 => h2.2⟩
private theorem i64_ofInt_toInt_valid {x : Int} (hx : ValidCoord x) :
    (Int64.ofInt x).toInt = x :=
  int64_ofInt_toInt_exact (Int.le_trans (by decide) hx.1) (Int.lt_of_le_of_lt hx.2 (by decide))
private theorem roundEvenRat_unique_of_lt_half {q : Rat} {k : Int}
    (h : ratAbs (q - (k : Rat)) < (1 : Rat) / 2) : roundEvenRat q = k := by
  have ⟨e1, e2⟩ := roundEvenRat_error_le_half q
  have hre : ratAbs ((roundEvenRat q : Rat) - q) ≤ (1 : Rat) / 2 := ratAbs_le_iff.mpr ⟨e1, e2⟩
  have h1 : ratAbs (((roundEvenRat q - k : Int) : Rat)) < 1 := by
    rw [Rat.intCast_sub, ← rat_sub_add_sub (roundEvenRat q : Rat) q (k : Rat)]
    have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
      rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one, Rat.mul_inv_cancel _ (by decide)]
    exact rat_lt_of_le_of_lt (ratAbs_add_le _ _) (hhalf ▸ rat_add_lt_of_le_of_lt hre h)
  rw [ratAbs_intCast] at h1
  have hnat : (roundEvenRat q - k).natAbs < 1 :=
    Int.ofNat_lt.mp (Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast]; exact h1))
  exact Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hnat)))
private theorem pow2_le_f64MaxFinite (k : Nat) (hk : k ≤ 1023) :
    ((2^k : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite; rw [← Rat.natCast_mul]; apply rat_natCast_le
  have h2 : (2 : Nat)^1023 ≤ (2^53 - 1) * (2 : Nat)^971 := by
    rw [show (2 : Nat)^1023 = (2 : Nat)^52 * (2 : Nat)^971 from Nat.pow_add 2 52 971]
    exact Nat.mul_le_mul_right ((2 : Nat)^971) (by decide)
  exact Nat.le_trans (pow2_le k 1023 hk) h2
private theorem f64Eps_nonneg : (0 : Rat) ≤ f64Eps :=
  Rat.le_of_lt (cf_div_pos rat_zero_lt_one (rat_pow2_pos 53))
private theorem f64Subnormal_nonneg : (0 : Rat) ≤ f64SubnormalHalfUlp :=
  cf_div_nonneg Rat.le_refl (rat_pow2_pos 1075)
private theorem ratAbs_rn_le {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) (q : Rat)
    (hq : ratAbs q ≤ f64MaxFinite) :
    ratAbs (rn q) ≤ (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
  have htri : ratAbs (rn q) ≤ ratAbs (rn q - q) + ratAbs q := by
    conv => lhs; rw [← rat_sub_add_cancel (rn q) q]
    exact ratAbs_add_le _ _
  have h2 := Rat.le_trans htri (rat_add_le_add (hrn.err_bound q hq) Rat.le_refl)
  rw [Rat.add_comm _ f64SubnormalHalfUlp, Rat.add_assoc, Rat.add_comm (f64Eps * ratAbs q),
      Rat.add_comm f64SubnormalHalfUlp,
      show ratAbs q + f64Eps * ratAbs q = (1 + f64Eps) * ratAbs q by
        rw [Rat.add_mul, Rat.one_mul]] at h2
  exact h2

public section

/-! ## 1. Binary64 Representability Bound & `scaleCoordDToI64_sound` -/

/-- Every binary64 value with magnitude `< 2^61` satisfies `|v| ≤ MAX_COORD`. -/
theorem isBinary64Val_lt_2p61_le_maxCoord {v : Rat}
    (hb : IsBinary64Val v) (hlt : ratAbs v < ((2^61 : Nat) : Rat)) :
    ratAbs v ≤ (MAX_COORD : Rat) := by
  rcases hb with ⟨m, e, hm, _, _, hv⟩
  have hmax : (MAX_COORD : Rat) = ((2^61 - 1 : Nat) : Rat) := by unfold MAX_COORD; rfl
  rw [hv] at hlt ⊢
  by_cases he : e ≥ 0
  · simp only [he, ↓reduceIte] at hlt ⊢
    have habs : ratAbs ((m : Rat) * ((2^e.toNat : Nat) : Rat)) =
        ((m.natAbs * 2^e.toNat : Nat) : Rat) := by
      rw [ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg Rat.natCast_nonneg, Rat.natCast_mul]
    rw [habs] at hlt ⊢
    have hltN : m.natAbs * 2^e.toNat < 2^61 := Int.ofNat_lt.mp
      (Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast, Rat.intCast_natCast]; exact hlt))
    rw [hmax]; exact rat_natCast_le (Nat.le_sub_one_of_lt hltN)
  · simp only [he, ↓reduceIte] at hlt ⊢
    have hpowPos : (0 : Rat) < ((2^(-e).toNat : Nat) : Rat) := rat_pow2_pos _
    have habs : ratAbs ((m : Rat) / ((2^(-e).toNat : Nat) : Rat)) =
        ((m.natAbs : Nat) : Rat) / ((2^(-e).toNat : Nat) : Rat) := by
      rw [Rat.div_def, ratAbs_mul, ratAbs_intCast,
          ratAbs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpowPos)), ← Rat.div_def]
    rw [habs]
    have hle1 : ((m.natAbs : Nat) : Rat) / ((2^(-e).toNat : Nat) : Rat) ≤
        ((m.natAbs : Nat) : Rat) := by
      rw [rat_div_le_iff hpowPos]
      simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left (rat_natCast_le (Nat.two_pow_pos _))
        (Rat.natCast_nonneg (a := m.natAbs))
    exact Rat.le_trans hle1
      (by rw [hmax]; exact rat_natCast_le (Nat.le_trans (Nat.le_of_lt hm) (by decide)))

/--
  `scaleCoordDToI64` is 100% sound for ANY compliant IEEE-754 binary64 rounding `rn`:
  whenever `|v * s| ≤ f64MaxFinite` and scaling succeeds (`= some out`), `out` satisfies
  `ValidCoord` (never exceeding `±MAX_COORD`!) and matches `v * s` within `1/2 + ε|v*s| + η`.
-/
theorem scaleCoordDToI64_sound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v s : Rat) (hfin : ratAbs (v * s) ≤ f64MaxFinite) (out : Int64)
    (hok : scaleCoordDToI64 rn v s = some out) :
    ValidCoord out.toInt ∧
    ratAbs ((out.toInt : Rat) - v * s) ≤
      (1 : Rat) / 2 + f64Eps * ratAbs (v * s) + f64SubnormalHalfUlp := by
  unfold scaleCoordDToI64 fmul64 at hok
  let prod := rn (v * s); let lim : Rat := ((2^61 : Nat) : Rat)
  by_cases hcond : (decide (-lim < prod) && decide (prod < lim)) = true
  · simp only [show (decide (-((2^61 : Nat) : Rat) < rn (v * s)) &&
        decide (rn (v * s) < ((2^61 : Nat) : Rat))) = true from hcond,
        ↓reduceIte, Option.some.injEq] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have ⟨hlo, hhi⟩ := ratAbs_le_iff.mp
      (isBinary64Val_lt_2p61_le_maxCoord (hrn.val_b64 (v * s) hfin)
        ((ratAbs_lt_iff prod lim).mpr hcond))
    have hmin_eq : (MIN_COORD : Rat) = -(MAX_COORD : Rat) := by
      unfold MIN_COORD; rw [Rat.intCast_neg]
    rw [← hmin_eq] at hlo
    have hvalid : ValidCoord (roundEvenRat prod) := roundEvenRat_mono_bounds hlo hhi
    have hout : out.toInt = roundEvenRat prod := by rw [← hok]; exact i64_ofInt_toInt_valid hvalid
    refine ⟨by rw [hout]; exact hvalid, ?_⟩; rw [hout]
    have ⟨e1, e2⟩ := roundEvenRat_error_le_half prod
    have htri := ratAbs_add_le ((roundEvenRat prod : Rat) - prod) (prod - v * s)
    rw [rat_sub_add_sub] at htri
    exact Rat.le_trans htri (by
      rw [Rat.add_assoc]
      exact rat_add_le_add (ratAbs_le_iff.mpr ⟨e1, e2⟩) (hrn.err_bound (v * s) hfin))
  · simp only [show (decide (-((2^61 : Nat) : Rat) < rn (v * s)) &&
        decide (rn (v * s) < ((2^61 : Nat) : Rat))) = false from Bool.eq_false_iff.mpr hcond,
        Bool.false_eq_true, ↓reduceIte] at hok
    cases hok

/-! ## 2. Fast-Path IEEE-754 `GetLineIntersectPt` Equivalence & Hybrid Exactness -/

private theorem f64_subnormal_le_eps : f64SubnormalHalfUlp ≤ f64Eps := by
  unfold f64SubnormalHalfUlp f64Eps
  rw [rat_div_le_iff (rat_pow2_pos 1075), Rat.div_def, Rat.one_mul]
  have h3 := rat_mul_le_mul_of_nonneg_right (rat_natCast_le (pow2_le 53 1075 (by decide)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow2_pos 53)))
  rw [Rat.mul_inv_cancel _ (pow2_rat_ne_zero 53)] at h3; rwa [Rat.mul_comm] at h3
private theorem int_div_pos_gap {a b : Int} (hb0 : b ≠ 0) (hbL : b.natAbs < 2^51)
    (hpos : 0 < (a : Rat) / (b : Rat)) :
    (1 : Rat) / ((2^51 : Nat) : Rat) ≤ (a : Rat) / (b : Rat) := by
  have hgap : ∀ (x y : Int), 0 < y → y < 2^51 → 0 < (x : Rat) / (y : Rat) →
      (1 : Rat) / ((2^51 : Nat) : Rat) ≤ (x : Rat) / (y : Rat) := fun x y hy hyL hq => by
    have hxPos : 0 < x := Int.not_le.mp fun hle => by
      have h1 := (rat_le_iff_int' hy (by decide : (0 : Int) < 1)).mpr
        (by rw [Int.mul_one, Int.zero_mul]; exact hle)
      rw [show ((0 : Int) : Rat) / ((1 : Int) : Rat) = 0 from r_div_one 0] at h1
      exact Rat.not_le.mpr hq h1
    change ((1 : Int) : Rat) / (((2^51 : Nat) : Int) : Rat) ≤ (x : Rat) / (y : Rat)
    rw [rat_le_iff_int' (by decide) hy, i_cast_pow2 51, Int.one_mul]
    have hx1 : (1 : Int) ≤ x := by have h := Int.lt_iff_add_one_le.mp hxPos; rwa [Int.zero_add] at h
    exact Int.le_trans (Int.le_of_lt hyL)
      (by have hm := Int.mul_le_mul_of_nonneg_right hx1 (by decide : (0 : Int) ≤ 2^51)
          rwa [Int.one_mul] at hm)
  have hltI := i_cast_pow2 51 ▸ Int.ofNat_lt.mpr hbL
  by_cases hbp : 0 < b
  · exact hgap a b hbp (Int.lt_of_le_of_lt Int.le_natAbs hltI) hpos
  · have hbn : 0 < -b := Int.neg_pos_of_neg
      ((Int.lt_or_eq_of_le (Int.not_lt.mp hbp)).elim id fun e => absurd e hb0)
    have hneg : (a : Rat) / (b : Rat) = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
      rw [Rat.intCast_neg, Rat.intCast_neg, rat_div_neg_neg]
    rw [hneg] at hpos ⊢
    exact hgap (-a) (-b) hbn
      (Int.lt_of_le_of_lt (by rw [← Int.natAbs_neg b]; exact Int.le_natAbs) hltI) hpos
private theorem f64_div_bounds_and_clamping {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {numI detI : Int} (hd0 : detI ≠ 0) (hnum_lt : numI.natAbs < 2^51)
    (hdet_lt : detI.natAbs < 2^51) :
    let tEx : Rat := (numI : Rat) / (detI : Rat)
    let t := rn tEx
    ratAbs tEx ≤ f64MaxFinite ∧ (t ≤ 0 ↔ tEx ≤ 0) ∧ (t ≥ 1 ↔ tEx ≥ 1) := by
  let tEx : Rat := (numI : Rat) / (detI : Rat); let t := rn tEx
  have hdNeQ : (detI : Rat) ≠ 0 := rf_ne hd0
  have htEx_fin : ratAbs tEx ≤ f64MaxFinite := by
    have hdPos : (0 : Rat) < ((detI.natAbs : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Int.natAbs_pos.mpr hd0)
    have hdiv : ratAbs tEx = ((numI.natAbs : Nat) : Rat) / ((detI.natAbs : Nat) : Rat) := by
      dsimp only [tEx]; rw [Rat.div_def, ratAbs_mul, ratAbs_intCast]
      have h1 : ratAbs ((detI : Rat) * (detI : Rat)⁻¹) = 1 := by
        rw [Rat.mul_inv_cancel _ hdNeQ]; rfl
      rw [ratAbs_mul, ratAbs_intCast] at h1
      have h2 := congrArg ((((detI.natAbs : Nat) : Rat))⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos hdPos),
          Rat.one_mul, Rat.mul_one] at h2
      rw [h2, ← Rat.div_def]
    have hle51 : ratAbs tEx ≤ ((2^51 : Nat) : Rat) := by
      have hdGe1 : (1 : Rat) ≤ ((detI.natAbs : Nat) : Rat) :=
        rat_natCast_le (Int.natAbs_pos.mpr hd0)
      rw [hdiv, rat_div_le_iff hdPos]
      have hm := rat_mul_le_mul_of_nonneg_left hdGe1 (Rat.natCast_nonneg (a := 2^51))
      rw [Rat.mul_one] at hm; exact Rat.le_trans (rat_natCast_le (Nat.le_of_lt hnum_lt)) hm
    exact Rat.le_trans hle51 (pow2_le_f64MaxFinite 51 (by decide))
  have ht_err := hrn.err_bound tEx htEx_fin
  have hle0_iff : t ≤ 0 ↔ tEx ≤ 0 := by
    refine ⟨fun htLe => Classical.byContradiction fun hnot => ?_,
            fun hle => by have := hrn.mono tEx 0 hle; rwa [hrn.zero_eq] at this⟩
    have htPos : 0 < tEx := Rat.not_le.mp hnot
    have htGe := int_div_pos_gap hd0 hdet_lt htPos
    have h1 := (ratAbs_le_iff.mp ht_err).1; rw [ratAbs_of_nonneg (Rat.le_of_lt htPos)] at h1
    have h1mu : (0 : Rat) ≤ 1 - f64Eps := by
      unfold f64Eps; apply (Rat.le_iff_sub_nonneg _ _).mp
      rw [rat_div_le_iff (rat_pow2_pos 53), Rat.one_mul]; exact rat_natCast_le (Nat.two_pow_pos 53)
    have h53_lt : f64Eps < (1 - f64Eps) * ((1 : Rat) / ((2^51 : Nat) : Rat)) := by
      unfold f64Eps
      apply rat_lt_of_mul_pos_right (rat_pow2_pos 51)
      rw [Rat.mul_assoc, Rat.div_mul_cancel (pow2_rat_ne_zero 51), Rat.mul_one]
      apply rat_lt_of_mul_pos_right (rat_pow2_pos 53)
      rw [Rat.mul_comm _ (((2^51 : Nat) : Rat)), Rat.mul_assoc,
          Rat.div_mul_cancel (pow2_rat_ne_zero 53), Rat.mul_one, rat_sub_mul, Rat.one_mul,
          Rat.div_mul_cancel (pow2_rat_ne_zero 53)]
      change (((2^51 : Nat) : Int) : Rat) < (((2^53 : Nat) : Int) : Rat) - ((1 : Int) : Rat)
      rw [← Rat.intCast_sub, Rat.intCast_lt_intCast, i_cast_pow2 51, i_cast_pow2 53]; decide
    have hA : (1 - f64Eps) * ((1 : Rat) / ((2^51 : Nat) : Rat)) - f64SubnormalHalfUlp ≤ t := by
      have hlow : (1 - f64Eps) * tEx - f64SubnormalHalfUlp ≤ t := by
        have h' := (Rat.add_le_add_right (c := tEx)).mpr h1
        rw [rat_sub_add_cancel, Rat.neg_add, Rat.add_assoc, Rat.add_comm (-f64SubnormalHalfUlp),
            ← Rat.add_assoc, Rat.add_comm (-(f64Eps * tEx)), ← Rat.sub_eq_add_neg,
            ← Rat.sub_eq_add_neg] at h'
        rwa [show tEx - f64Eps * tEx = (1 - f64Eps) * tEx by rw [rat_sub_mul, Rat.one_mul]] at h'
      have h2' := (Rat.add_le_add_right (c := -f64SubnormalHalfUlp)).mpr
        (rat_mul_le_mul_of_nonneg_left htGe h1mu)
      rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h2'; exact Rat.le_trans h2' hlow
    exact Rat.not_lt.mpr htLe (rat_lt_of_lt_of_le
      ((Rat.lt_iff_sub_pos _ _).mp (rat_lt_of_le_of_lt f64_subnormal_le_eps h53_lt)) hA)
  have hge1_iff : t ≥ 1 ↔ tEx ≥ 1 := by
    have hrn1 : rn 1 = 1 := by simpa using hrn.exact_int 1 (by decide)
    refine ⟨fun htGe => Classical.byContradiction fun hnot => ?_,
            fun hge => by have := hrn.mono 1 tEx hge; rwa [hrn1] at this⟩
    have htLt : tEx < 1 := Rat.not_le.mp hnot
    have htPos : 0 < tEx := Rat.not_le.mp fun h =>
      Rat.not_lt.mpr (Rat.le_trans htGe (hle0_iff.mpr h)) rat_zero_lt_one
    have h1sub : 1 - tEx = ((detI - numI : Int) : Rat) / (detI : Rat) := by
      dsimp only [tEx]; rw [rat_one_sub_div hdNeQ, Rat.intCast_sub]
    have hgap : (1 : Rat) / ((2^51 : Nat) : Rat) ≤ 1 - tEx := by
      rw [h1sub]; exact int_div_pos_gap hd0 hdet_lt (h1sub ▸ (Rat.lt_iff_sub_pos tEx 1).mp htLt)
    have h1 := (ratAbs_le_iff.mp ht_err).2; rw [ratAbs_of_nonneg (Rat.le_of_lt htPos)] at h1
    have h2 : f64Eps * tEx ≤ f64Eps := by
      simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt htLt) f64Eps_nonneg
    have h4 : f64Eps + f64Eps < (1 : Rat) / ((2^51 : Nat) : Rat) := by
      unfold f64Eps; rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one, ← Rat.div_def]
      change ((2 : Int) : Rat) / (((2^53 : Nat) : Int) : Rat) <
        ((1 : Int) : Rat) / (((2^51 : Nat) : Int) : Rat)
      rw [rat_lt_iff_int (by decide) (by decide), i_cast_pow2 51, i_cast_pow2 53]; decide
    have ht_hi : t ≤ tEx + (f64Eps + f64Eps) := by
      have ha := (Rat.add_le_add_right (c := tEx)).mpr
        (Rat.le_trans h1 (rat_add_le_add h2 f64_subnormal_le_eps))
      rwa [rat_sub_add_cancel, Rat.add_comm] at ha
    have hsum : tEx + (f64Eps + f64Eps) < 1 := by
      have hb := rat_add_lt_of_le_of_lt (Rat.le_refl (a := tEx)) (rat_lt_of_lt_of_le h4 hgap)
      rwa [Rat.add_comm tEx (1 - tEx), rat_sub_add_cancel] at hb
    exact Rat.not_lt.mpr htGe (rat_lt_of_le_of_lt ht_hi hsum)
  exact ⟨htEx_fin, hle0_iff, hge1_iff⟩
private theorem f64_fast_coord_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {tEx : Rat} (htEx0 : 0 < tEx) (htEx1 : tEx < 1)
    (ht0 : 0 < rn tEx) (ht1 : rn tEx < 1)
    (htFin : ratAbs tEx ≤ f64MaxFinite) {d : Int} (hd : d.natAbs < 2^25) :
    ratAbs (fmul64 rn (rn tEx) (d : Rat) - tEx * (d : Rat)) < (1 : Rat) / 100000 := by
  let t := rn tEx
  have hdAbs : ratAbs (d : Rat) ≤ ((2^25 : Nat) : Rat) := by
    rw [ratAbs_intCast]; exact rat_natCast_le (Nat.le_of_lt hd)
  have htdAbs : ratAbs (t * (d : Rat)) ≤ ((2^25 : Nat) : Rat) := by
    rw [ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt ht0)]
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt ht1) (ratAbs_nonneg (d : Rat))
    rw [Rat.one_mul] at hm; exact Rat.le_trans hm hdAbs
  have he1 : ratAbs (fmul64 rn t (d : Rat) - t * (d : Rat)) ≤
      f64Eps * ((2^25 : Nat) : Rat) + f64Eps := by
    unfold fmul64
    exact Rat.le_trans (hrn.err_bound (t * (d : Rat))
        (Rat.le_trans htdAbs (pow2_le_f64MaxFinite 25 (by decide))))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left htdAbs f64Eps_nonneg) f64_subnormal_le_eps)
  have ht_err : ratAbs (t - tEx) ≤ f64Eps + f64Eps := by
    have h1 := hrn.err_bound tEx htFin; rw [ratAbs_of_nonneg (Rat.le_of_lt htEx0)] at h1
    have h2 : f64Eps * tEx ≤ f64Eps := by
      simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt htEx1) f64Eps_nonneg
    exact Rat.le_trans h1 (rat_add_le_add h2 f64_subnormal_le_eps)
  have he2 : ratAbs (t * (d : Rat) - tEx * (d : Rat)) ≤
      (f64Eps + f64Eps) * ((2^25 : Nat) : Rat) := by
    rw [← rat_sub_mul, ratAbs_mul]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right ht_err (ratAbs_nonneg (d : Rat)))
      (rat_mul_le_mul_of_nonneg_left hdAbs (Rat.add_nonneg f64Eps_nonneg f64Eps_nonneg))
  have htri : ratAbs (fmul64 rn t (d : Rat) - tEx * (d : Rat)) ≤
      ratAbs (fmul64 rn t (d : Rat) - t * (d : Rat)) +
        ratAbs (t * (d : Rat) - tEx * (d : Rat)) := by
    rw [← rat_sub_add_sub _ (t * (d : Rat))]; exact ratAbs_add_le _ _
  have hnum : (f64Eps * ((2^25 : Nat) : Rat) + f64Eps) +
      (f64Eps + f64Eps) * ((2^25 : Nat) : Rat) < (1 : Rat) / 100000 := by
    unfold f64Eps
    apply rat_lt_of_mul_pos_right (by decide : (0 : Rat) < 100000)
    rw [Rat.div_mul_cancel (by decide : (100000 : Rat) ≠ 0)]
    apply rat_lt_of_mul_pos_right (rat_pow2_pos 53)
    rw [Rat.one_mul, Rat.mul_comm _ (100000 : Rat), Rat.mul_assoc,
        Rat.add_mul, Rat.add_mul, Rat.mul_assoc ((1 : Rat) / _),
        Rat.mul_comm (((2^25 : Nat) : Rat)), ← Rat.mul_assoc ((1 : Rat) / _),
        Rat.div_mul_cancel (pow2_rat_ne_zero 53), Rat.one_mul,
        Rat.mul_assoc ((1 : Rat) / _ + _), Rat.mul_comm (((2^25 : Nat) : Rat)),
        ← Rat.mul_assoc ((1 : Rat) / _ + _), Rat.add_mul,
        Rat.div_mul_cancel (pow2_rat_ne_zero 53)]
    have h := rat_natCast_lt (by decide : 100000 * ((2^25 + 1) + (1 + 1) * 2^25) < 2^53)
    simpa only [Rat.natCast_add, Rat.natCast_mul, show ((100000 : Nat) : Rat) = 100000 from rfl,
      show ((1 : Nat) : Rat) = 1 from rfl] using h
  exact rat_lt_of_le_of_lt (Rat.le_trans htri (rat_add_le_add he1 he2)) hnum
private theorem f64_fast_round_axis {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {tEx : Rat} (htEx0 : 0 < tEx) (htEx1 : tEx < 1) (ht0 : 0 < rn tEx) (ht1 : rn tEx < 1)
    (htFin : ratAbs tEx ≤ f64MaxFinite) (b d : Int) (hd : d.natAbs < 2^25)
    (hgd : ratAbs (fmul64 rn (rn tEx) (d : Rat) -
        (roundEvenRat (fmul64 rn (rn tEx) (d : Rat)) : Rat)) <
      (49999 : Rat) / (100000 : Rat)) :
    roundEvenRat ((b : Rat) + tEx * (d : Rat)) =
      b + roundEvenRat (fmul64 rn (rn tEx) (d : Rat)) := by
  have hsum : (1 : Rat) / 100000 + (49999 : Rat) / 100000 = (1 : Rat) / 2 := by
    apply rat_eq_of_mul_right (by decide : (100000 : Rat) ≠ 0)
    rw [Rat.add_mul, Rat.div_mul_cancel (by decide), Rat.div_mul_cancel (by decide)]
    apply rat_eq_of_mul_right (by decide : (2 : Rat) ≠ 0)
    rw [Rat.mul_assoc, Rat.mul_comm (100000 : Rat), ← Rat.mul_assoc,
        Rat.div_mul_cancel (by decide), Rat.one_mul]
    change (((1 : Int) : Rat) + ((49999 : Int) : Rat)) * ((2 : Int) : Rat) = ((100000 : Int) : Rat)
    rw [← Rat.intCast_add, ← Rat.intCast_mul]; rfl
  apply roundEvenRat_unique_of_lt_half
  have hsub : (b : Rat) + tEx * (d : Rat) -
      ((b + roundEvenRat (fmul64 rn (rn tEx) (d : Rat)) : Int) : Rat) =
      -(fmul64 rn (rn tEx) (d : Rat) - tEx * (d : Rat)) +
      (fmul64 rn (rn tEx) (d : Rat) - (roundEvenRat (fmul64 rn (rn tEx) (d : Rat)) : Rat)) := by
    rw [Rat.neg_sub, rat_sub_add_sub, Rat.intCast_add, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc (b : Rat), Rat.add_left_comm (tEx * (d : Rat)) (-(b : Rat)),
        ← Rat.add_assoc (b : Rat), Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
  rw [hsub]
  have htri := ratAbs_add_le (-(fmul64 rn (rn tEx) (d : Rat) - tEx * (d : Rat)))
    (fmul64 rn (rn tEx) (d : Rat) - (roundEvenRat (fmul64 rn (rn tEx) (d : Rat)) : Rat))
  rw [ratAbs_neg] at htri
  exact rat_lt_of_le_of_lt htri
    (hsum ▸ rat_add_lt_of_lt_of_le (f64_fast_coord_err hrn htEx0 htEx1 ht0 ht1 htFin hd)
      (Rat.le_of_lt hgd))
private theorem f64_fast_mul_sub_exact {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b c d : Int} (ha : a.natAbs < 2^25) (hb : b.natAbs < 2^25)
    (hc : c.natAbs < 2^25) (hd : d.natAbs < 2^25) :
    fsub64 rn (fmul64 rn (a : Rat) (b : Rat)) (fmul64 rn (c : Rat) (d : Rat)) =
      ((a * b - c * d : Int) : Rat) ∧ (a * b - c * d).natAbs < 2^51 := by
  have hm : ∀ u v : Int, u.natAbs < 2^25 → v.natAbs < 2^25 →
      fmul64 rn (u : Rat) (v : Rat) = ((u * v : Int) : Rat) ∧ (u * v).natAbs < 2^50 := by
    intro u v hu hv
    have hlt : (u * v).natAbs < 2^50 := by
      rw [Int.natAbs_mul]; have := Nat.mul_lt_mul'' hu hv; rwa [← Nat.pow_add] at this
    unfold fmul64
    rw [← Rat.intCast_mul, hrn.exact_int _ (Nat.le_trans (Nat.le_of_lt hlt) (by decide))]
    exact ⟨rfl, hlt⟩
  have ⟨hm1, hl1⟩ := hm a b ha hb; have ⟨hm2, hl2⟩ := hm c d hc hd
  have hlt : (a * b - c * d).natAbs < 2^51 := Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add hl1 hl2)
  unfold fsub64; rw [hm1, hm2, ← Rat.intCast_sub,
    hrn.exact_int _ (Nat.le_trans (Nat.le_of_lt hlt) (by decide))]; exact ⟨rfl, hlt⟩
private theorem f64_fast_clamp_core (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (ln1a ln1b : PointI64) (dx1 dy1 : Int) (tEx t : Rat)
    (htEq : t = rn tEx) (hdx1 : dx1.natAbs < 2^25) (hdy1 : dy1.natAbs < 2^25)
    (htFin : ratAbs tEx ≤ f64MaxFinite) (ht_le0 : t ≤ 0 ↔ tEx ≤ 0) (ht_ge1 : t ≥ 1 ↔ tEx ≥ 1)
    (res : Option PointI64)
    (hfast :
      (if t ≤ 0 then some (some { ln1a with z := 0 })
       else if t ≥ 1 then some (some { ln1b with z := 0 })
       else
         let ox := fmul64 rn t (dx1 : Rat); let oy := fmul64 rn t (dy1 : Rat)
         let rx := roundEvenRat ox; let ry := roundEvenRat oy
         let guard : Rat := (49999 : Rat) / (100000 : Rat)
         if ratAbs (ox - (rx : Rat)) < guard && ratAbs (oy - (ry : Rat)) < guard then
           some (some { x := Int64.ofInt (ln1a.x.toInt + rx),
                        y := Int64.ofInt (ln1a.y.toInt + ry), z := 0 })
         else none) = some res) :
    res = (if tEx ≤ 0 then some { x := ln1a.x.toInt, y := ln1a.y.toInt, z := 0 }
      else if tEx ≥ 1 then some { x := ln1b.x.toInt, y := ln1b.y.toInt, z := 0 }
      else some { x := roundEvenRat ((ln1a.x.toInt : Rat) + tEx * (dx1 : Rat)),
                  y := roundEvenRat ((ln1a.y.toInt : Rat) + tEx * (dy1 : Rat)), z := 0 }).map
      Point64.toPointI64 := by
  have hpt : ∀ p : PointI64,
      ({ x := p.x.toInt, y := p.y.toInt, z := 0 } : Point64).toPointI64 = { p with z := 0 } :=
    fun p => by unfold Point64.toPointI64; rw [i64_ofInt_toInt_self, i64_ofInt_toInt_self]; rfl
  by_cases ht0 : t ≤ 0
  · rw [ite_eq_left ht0] at hfast; cases hfast
    rw [ite_eq_left (ht_le0.mp ht0), Option.map_some, hpt]
  · have htEx_pos : 0 < tEx := Rat.not_le.mp fun h => ht0 (ht_le0.mpr h)
    rw [ite_eq_right ht0] at hfast; rw [ite_eq_right (Rat.not_le.mpr htEx_pos)]
    by_cases ht1 : t ≥ 1
    · rw [ite_eq_left ht1] at hfast; cases hfast
      rw [ite_eq_left (ht_ge1.mp ht1), Option.map_some, hpt]
    · have htEx_lt1 : tEx < 1 := Rat.not_le.mp fun h => ht1 (ht_ge1.mpr h)
      rw [ite_eq_right ht1] at hfast; rw [ite_eq_right (Rat.not_le.mpr htEx_lt1), Option.map_some]
      subst htEq
      let ox := fmul64 rn (rn tEx) (dx1 : Rat); let oy := fmul64 rn (rn tEx) (dy1 : Rat)
      let g : Rat := (49999 : Rat) / (100000 : Rat)
      by_cases hg : (decide (ratAbs (ox - (roundEvenRat ox : Rat)) < g) &&
          decide (ratAbs (oy - (roundEvenRat oy : Rat)) < g)) = true
      · rw [ite_eq_left hg] at hfast; cases hfast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; unfold Point64.toPointI64
        rw [f64_fast_round_axis hrn htEx_pos htEx_lt1 (Rat.not_le.mp ht0) (Rat.not_le.mp ht1)
              htFin ln1a.x.toInt dx1 hdx1 hg.1,
            f64_fast_round_axis hrn htEx_pos htEx_lt1 (Rat.not_le.mp ht0) (Rat.not_le.mp ht1)
              htFin ln1a.y.toInt dy1 hdy1 hg.2]; rfl
      · rw [ite_eq_right hg] at hfast; cases hfast

/--
  For ANY compliant IEEE-754 binary64 rounding `rn` and ALL `ValidI64` inputs,
  whenever the fast `double` path `getLineIntersectPtF64Fast` accepts, it agrees
  bit-for-bit with the exact 128/192-bit implementation `getLineIntersectPtI64_192`.
-/
theorem getLineIntersectPtF64Fast_agrees_with_exact (rn : Rat → Rat)
    (hrn : IsIEEE64Rounding rn) (s1a s1b s2a s2b : PointI64)
    (h1a : ValidI64 s1a) (h1b : ValidI64 s1b) (h2a : ValidI64 s2a) (h2b : ValidI64 s2b)
    (res : Option PointI64)
    (hfast : getLineIntersectPtF64Fast rn s1a s1b s2a s2b = some res) :
    res = getLineIntersectPtI64_192 s1a s1b s2a s2b := by
  rw [(getLineIntersectPtI64_192_correct s1a s1b s2a s2b h1a h1b h2a h2b).1]
  have hc1 := canonicalizeSegI64_spec s1a s1b h1a h1b
  have hc2 := canonicalizeSegI64_spec s2a s2b h2a h2b
  unfold getLineIntersectPtF64Fast at hfast; unfold getLineIntersectPtExact
  rcases hseg1 : canonicalizeSegI64 s1a s1b with ⟨ln1a, ln1b⟩
  rcases hseg2 : canonicalizeSegI64 s2a s2b with ⟨ln2a, ln2b⟩
  rw [hseg1] at hc1 hfast; rw [hseg2] at hc2 hfast
  rw [← hc1.2.2, ← hc2.2.2]
  let dx1 := ln1b.x.toInt - ln1a.x.toInt; let dy1 := ln1b.y.toInt - ln1a.y.toInt
  let dx2 := ln2b.x.toInt - ln2a.x.toInt; let dy2 := ln2b.y.toInt - ln2a.y.toInt
  let d12x := ln1a.x.toInt - ln2a.x.toInt; let d12y := ln1a.y.toInt - ln2a.y.toInt
  let detF := fsub64 rn (fmul64 rn (dy1 : Rat) (dx2 : Rat)) (fmul64 rn (dy2 : Rat) (dx1 : Rat))
  let numF := fsub64 rn (fmul64 rn (d12x : Rat) (dy2 : Rat)) (fmul64 rn (d12y : Rat) (dx2 : Rat))
  let tF := fdiv64 rn numF detF
  let detI := dy1 * dx2 - dy2 * dx1; let numI := d12x * dy2 - d12y * dx2
  change (if (decide (dx1.natAbs < 2^25) && decide (dy1.natAbs < 2^25) &&
      decide (dx2.natAbs < 2^25) && decide (dy2.natAbs < 2^25) &&
      decide (d12x.natAbs < 2^25) && decide (d12y.natAbs < 2^25)) = true then
      if detF == 0 then some none
      else if tF ≤ 0 then some (some { ln1a with z := 0 })
      else if tF ≥ 1 then some (some { ln1b with z := 0 })
      else
        let ox := fmul64 rn tF (dx1 : Rat); let oy := fmul64 rn tF (dy1 : Rat)
        let rx := roundEvenRat ox; let ry := roundEvenRat oy
        let guard : Rat := (49999 : Rat) / (100000 : Rat)
        if ratAbs (ox - (rx : Rat)) < guard && ratAbs (oy - (ry : Rat)) < guard then
          some (some { x := Int64.ofInt (ln1a.x.toInt + rx),
                       y := Int64.ofInt (ln1a.y.toInt + ry), z := 0 })
        else none
    else none) = some res at hfast
  change res = (if detI == 0 then none
    else
      let tEx : Rat := (numI : Rat) / (detI : Rat)
      if tEx ≤ 0 then some { x := ln1a.x.toInt, y := ln1a.y.toInt, z := 0 }
      else if tEx ≥ 1 then some { x := ln1b.x.toInt, y := ln1b.y.toInt, z := 0 }
      else some { x := roundEvenRat ((ln1a.x.toInt : Rat) + tEx * (dx1 : Rat)),
                  y := roundEvenRat ((ln1a.y.toInt : Rat) + tEx * (dy1 : Rat)), z := 0 }).map
    Point64.toPointI64
  by_cases hlim : (decide (dx1.natAbs < 2^25) && decide (dy1.natAbs < 2^25) &&
      decide (dx2.natAbs < 2^25) && decide (dy2.natAbs < 2^25) &&
      decide (d12x.natAbs < 2^25) && decide (d12y.natAbs < 2^25)) = true
  · rw [ite_eq_left hlim] at hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
    rcases hlim with ⟨⟨⟨⟨⟨hdx1, hdy1⟩, hdx2⟩, hdy2⟩, hd12x⟩, hd12y⟩
    have ⟨hdet_ex, hdet_lt⟩ := f64_fast_mul_sub_exact hrn hdy1 hdx2 hdy2 hdx1
    have ⟨hnum_ex, hnum_lt⟩ := f64_fast_mul_sub_exact hrn hd12x hdy2 hd12y hdx2
    by_cases hd0 : detI = 0
    · have hdb : (detF == 0) = true := beq_iff_eq.mpr
        (by dsimp only [detF]; rw [hdet_ex]; change ((detI : Int) : Rat) = 0; rw [hd0]; rfl)
      rw [ite_eq_left hdb] at hfast; cases hfast
      rw [ite_eq_left (beq_iff_eq.mpr hd0), Option.map_none]
    · have hdb : (detF == 0) = false :=
        beq_false_of_ne (by dsimp only [detF]; rw [hdet_ex]; exact rf_ne hd0)
      rw [hdb, ite_eq_right Bool.false_ne_true] at hfast
      rw [beq_false_of_ne hd0, ite_eq_right Bool.false_ne_true]
      have ⟨htEx_fin, ht_le0, ht_ge1⟩ := f64_div_bounds_and_clamping hrn hd0 hnum_lt hdet_lt
      have htEq : tF = rn ((numI : Rat) / (detI : Rat)) := by
        dsimp only [tF, numF, detF]; unfold fdiv64; rw [hnum_ex, hdet_ex]
      exact f64_fast_clamp_core rn hrn ln1a ln1b dx1 dy1 ((numI : Rat) / (detI : Rat)) tF htEq
        hdx1 hdy1 htEx_fin (htEq ▸ ht_le0) (htEq ▸ ht_ge1) res hfast
  · rw [ite_eq_right hlim] at hfast; cases hfast

/--
  Full hybrid `GetLineIntersectPt` (fast IEEE-754 `double` path + exact 128/192-bit fallback)
  is 100% bit-exact against `getLineIntersectPtExact` across ALL `ValidI64` inputs for ANY
  compliant IEEE-754 rounding `rn`.
-/
theorem getLineIntersectPtI64Hybrid_exact (rn : Rat → Rat)
    (hrn : IsIEEE64Rounding rn) (s1a s1b s2a s2b : PointI64)
    (h1a : ValidI64 s1a) (h1b : ValidI64 s1b) (h2a : ValidI64 s2a) (h2b : ValidI64 s2b) :
    getLineIntersectPtI64Hybrid rn s1a s1b s2a s2b =
      (getLineIntersectPtExact s1a.toPoint64 s1b.toPoint64 s2a.toPoint64 s2b.toPoint64).map
        Point64.toPointI64 ∧
    (∀ ip, getLineIntersectPtI64Hybrid rn s1a s1b s2a s2b = some ip → ValidI64 ip) := by
  have h192 := getLineIntersectPtI64_192_correct s1a s1b s2a s2b h1a h1b h2a h2b
  unfold getLineIntersectPtI64Hybrid
  cases hf : getLineIntersectPtF64Fast rn s1a s1b s2a s2b with
  | none => exact h192
  | some res =>
    rw [getLineIntersectPtF64Fast_agrees_with_exact rn hrn s1a s1b s2a s2b h1a h1b h2a h2b res hf]
    exact h192

/-! ## 3. Soundness of Shewchuk's IEEE-754 `CrossProductSign` Fast Filter -/

private theorem f64_subnormal_le_scaled {x : Rat} (k : Nat)
    (hx : (1 : Rat) / ((2^k : Nat) : Rat) ≤ x) (hk : k ≤ 963) :
    f64SubnormalHalfUlp ≤ ((1 : Rat) / ((2^(1075 - k) : Nat) : Rat)) * x := by
  have h1 : (1 : Rat) / ((2^(1075 - k) : Nat) : Rat) * ((1 : Rat) / ((2^k : Nat) : Rat)) =
      f64SubnormalHalfUlp := by
    unfold f64SubnormalHalfUlp
    have hpow : 2^(1075 - k) * 2^k = 2^1075 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_trans hk (by decide))]
    rw [rat_div_mul_div _ _ (pow2_rat_ne_zero _) (pow2_rat_ne_zero _), ← Rat.natCast_mul, hpow]
  rw [← h1]
  exact rat_mul_le_mul_of_nonneg_left hx
    (Rat.le_of_lt (cf_div_pos rat_zero_lt_one (rat_pow2_pos _)))
private theorem f64_filter_poly_bound :
    let u := f64Eps; let α : Rat := u + (1 : Rat) / ((2^113 : Nat) : Rat)
    let β := α / (1 - α)
    (0 : Rat) < α ∧ (1 : Rat) / 2 ≤ 1 - α ∧ 1 + α ≤ 2 ∧
    α + 2 * β + β * β ≤ (3 + 8 * u) * u * (1 - α) := by
  let S : Int := 2^53; let B : Int := 128 * S * S; let A : Int := 128 * S + 1
  have hBpos : (0 : Rat) < (B : Rat) := Rat.intCast_pos.mpr (by decide)
  have hBApos : (0 : Rat) < ((B - A : Int) : Rat) := Rat.intCast_pos.mpr (by decide)
  have hBne := rat_ne_zero_of_pos hBpos; have hBAne := rat_ne_zero_of_pos hBApos
  have hu : f64Eps = ((1 : Int) : Rat) / (S : Rat) := by
    unfold f64Eps; dsimp only [S]; rw [← i_cast_pow2 53]; rfl
  have h113 : ((2^113 : Nat) : Rat) = (B : Rat) := by
    rw [show (2^113 : Nat) = 128 * 2^53 * 2^53 by
          rw [show (128 : Nat) = 2^7 by rfl, ← Nat.pow_add, ← Nat.pow_add],
        Rat.natCast_mul, Rat.natCast_mul]
    dsimp only [B, S]; rw [Rat.intCast_mul, Rat.intCast_mul, ← i_cast_pow2 53]; rfl
  have hα : f64Eps + (1 : Rat) / ((2^113 : Nat) : Rat) = (A : Rat) / (B : Rat) := by
    rw [hu, h113, show (1 : Rat) = ((1 : Int) : Rat) from rfl, rf_add (by decide) (by decide)]
    exact Rat.le_antisymm ((rat_le_iff_int' (by decide) (by decide)).mpr (by decide))
      ((rat_le_iff_int' (by decide) (by decide)).mpr (by decide))
  have h1mα : 1 - (A : Rat) / (B : Rat) = ((B - A : Int) : Rat) / (B : Rat) := by
    rw [rat_one_sub_div hBne, Rat.intCast_sub]
  have hβ : ((A : Rat) / (B : Rat)) / (((B - A : Int) : Rat) / (B : Rat)) =
      (A : Rat) / ((B - A : Int) : Rat) := by
    apply rat_eq_of_mul_right (rat_ne_zero_of_pos (cf_div_pos hBApos hBpos))
    rw [Rat.div_mul_cancel (rat_ne_zero_of_pos (cf_div_pos hBApos hBpos)),
        Rat.div_def (A : Rat) (B : Rat), Rat.div_def ((B - A : Int) : Rat) (B : Rat),
        ← Rat.mul_assoc, Rat.div_mul_cancel hBAne]
  dsimp only; rw [hα, h1mα, hβ]
  refine ⟨cf_div_pos (Rat.intCast_pos.mpr (by decide)) hBpos,
    (rat_le_iff_int' (by decide) (by decide)).mpr (by decide), ?_, ?_⟩
  · have hle1 : (A : Rat) / (B : Rat) ≤ 1 := by
      rw [rat_div_le_iff hBpos, Rat.one_mul]; exact Rat.intCast_le_intCast.mpr (by decide)
    simpa [rat_one_add_one] using (Rat.add_le_add_left (c := (1 : Rat))).mpr hle1
  · have hL1 : (2 : Rat) * ((A : Rat) / ((B - A : Int) : Rat)) =
        ((2 * A : Int) : Rat) / ((B - A : Int) : Rat) := by
      rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, Rat.intCast_mul]; rfl
    have hL2 : (A : Rat) / (B : Rat) + 2 * ((A : Rat) / ((B - A : Int) : Rat)) +
        (A : Rat) / ((B - A : Int) : Rat) * ((A : Rat) / ((B - A : Int) : Rat)) =
        (((A * (B - A) + 2 * A * B) * ((B - A) * (B - A)) + A * A * (B * (B - A)) : Int) : Rat) /
          ((B * (B - A) * ((B - A) * (B - A)) : Int) : Rat) := by
      rw [hL1, rf_add (by decide) (by decide), rf_mul (by decide) (by decide),
          rf_add (by decide) (by decide)]
    have hR1 : ((3 : Rat) + 8 * (((1 : Int) : Rat) / (S : Rat))) =
        ((3 * S + 8 : Int) : Rat) / (S : Rat) := by
      rw [← r_div_one (3 : Rat), ← r_div_one (8 : Rat)]
      change ((3 : Int) : Rat) / ((1 : Int) : Rat) + ((8 : Int) : Rat) / ((1 : Int) : Rat) *
        (((1 : Int) : Rat) / (S : Rat)) = _
      rw [rf_mul (by decide) (by decide), rf_add (by decide) (by decide),
          Int.one_mul, Int.mul_one, Int.mul_one, Int.one_mul]
    have hR2 : (3 + 8 * f64Eps) * f64Eps * (((B - A : Int) : Rat) / (B : Rat)) =
        (((3 * S + 8) * (B - A) : Int) : Rat) / ((S * S * B : Int) : Rat) := by
      rw [hu, hR1, rf_mul (by decide) (by decide), Int.mul_one, rf_mul (by decide) (by decide)]
    rw [hL2, hR2]; exact (rat_le_iff_int' (by decide) (by decide)).mpr (by decide)
private theorem ratAbs_sandwich {x y α : Rat} (he : ratAbs (x - y) ≤ α * ratAbs y) :
    (1 - α) * ratAbs y ≤ ratAbs x ∧ ratAbs x ≤ (1 + α) * ratAbs y := by
  have htri1 := ratAbs_add_le x (-(x - y))
  rw [ratAbs_neg,
      show x + -(x - y) = y by rw [Rat.neg_sub, Rat.add_comm, rat_sub_add_cancel]] at htri1
  have hlo : (1 - α) * ratAbs y ≤ ratAbs x := by
    have h3 := (Rat.add_le_add_right (c := -(α * ratAbs y))).mpr
      (Rat.le_trans htri1 (rat_add_le_add Rat.le_refl he))
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h3
    rwa [show ratAbs y - α * ratAbs y = (1 - α) * ratAbs y by rw [rat_sub_mul, Rat.one_mul]] at h3
  have htri2 := ratAbs_add_le (x - y) y; rw [rat_sub_add_cancel] at htri2
  have hhi : ratAbs x ≤ (1 + α) * ratAbs y := by
    have h2 := Rat.le_trans htri2 (rat_add_le_add he Rat.le_refl)
    rwa [show α * ratAbs y + ratAbs y = (1 + α) * ratAbs y by
      rw [Rat.add_mul 1 α (ratAbs y), Rat.one_mul, Rat.add_comm]] at h2
  exact ⟨hlo, hhi⟩
private theorem f64_filter_single_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {d : Rat}
    (hlo : (1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs d) (hhi : ratAbs d ≤ ((2^500 : Nat) : Rat)) :
    let α : Rat := f64Eps + (1 : Rat) / ((2^113 : Nat) : Rat)
    ratAbs (rn d - d) ≤ α * ratAbs d ∧ (1 : Rat) / ((2^481 : Nat) : Rat) ≤ ratAbs (rn d) ∧
    ratAbs (rn d) ≤ ((2^501 : Nat) : Rat) ∧ (1 - α) * ratAbs d ≤ ratAbs (rn d) := by
  let α : Rat := f64Eps + (1 : Rat) / ((2^113 : Nat) : Rat)
  have ⟨_, h1mα_ge, h1pα_le, _⟩ := f64_filter_poly_bound
  have h1mα_nn : (0 : Rat) ≤ 1 - α :=
    Rat.le_trans (Rat.le_of_lt (cf_div_pos rat_zero_lt_one (by decide : (0 : Rat) < 2))) h1mα_ge
  have herr := hrn.err_bound d (Rat.le_trans hhi (pow2_le_f64MaxFinite 500 (by decide)))
  have hsub : f64SubnormalHalfUlp ≤ ((1 : Rat) / ((2^113 : Nat) : Rat)) * ratAbs d := by
    have hleP : (1 : Rat) / ((2^(1075 - 480) : Nat) : Rat) ≤ (1 : Rat) / ((2^113 : Nat) : Rat) := by
      rw [rat_div_le_iff (rat_pow2_pos (1075 - 480)), Rat.div_def]
      have h2 := rat_mul_le_mul_of_nonneg_right
        (rat_natCast_le (pow2_le 113 (1075 - 480) (by decide)))
        (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow2_pos 113)))
      rw [Rat.mul_inv_cancel _ (pow2_rat_ne_zero 113)] at h2
      rw [Rat.one_mul, Rat.mul_comm]; exact h2
    exact Rat.le_trans (f64_subnormal_le_scaled 480 hlo (by decide))
      (rat_mul_le_mul_of_nonneg_right hleP (ratAbs_nonneg d))
  have herrα : ratAbs (rn d - d) ≤ α * ratAbs d := by
    have h1 := rat_add_le_add (Rat.le_refl (a := f64Eps * ratAbs d)) hsub
    rw [← Rat.add_mul] at h1; exact Rat.le_trans herr h1
  have ⟨hlo_rn, hhi_rn⟩ := ratAbs_sandwich herrα
  have hlo481 : (1 : Rat) / ((2^481 : Nat) : Rat) ≤ ratAbs (rn d) := by
    have h2 := rat_mul_le_mul_of_nonneg_right h1mα_ge
      (Rat.le_of_lt (cf_div_pos rat_zero_lt_one (rat_pow2_pos 480)))
    rw [rat_div_mul_div 2 _ (by decide) (pow2_rat_ne_zero 480),
        ← pow2_succ_rat (k := 480) (m := 481) rfl] at h2
    exact Rat.le_trans (Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_left hlo h1mα_nn)) hlo_rn
  have hhi501 : ratAbs (rn d) ≤ ((2^501 : Nat) : Rat) := by
    rw [pow2_succ_rat (k := 500) (m := 501) rfl]
    exact Rat.le_trans (Rat.le_trans hhi_rn
      (rat_mul_le_mul_of_nonneg_right h1pα_le (ratAbs_nonneg d)))
      (rat_mul_le_mul_of_nonneg_left hhi rat_zero_le_two)
  exact ⟨herrα, hlo481, hhi501, hlo_rn⟩
private theorem f64_prod_filter_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (d1 d2 : Rat)
    (hd1 : d1 = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs d1 ∧
                      ratAbs d1 ≤ ((2^500 : Nat) : Rat)))
    (hd2 : d2 = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs d2 ∧
                      ratAbs d2 ≤ ((2^500 : Nat) : Rat))) :
    let p := fmul64 rn (rn d1) (rn d2)
    ratAbs p ≤ ((2^1003 : Nat) : Rat) ∧
    (p = 0 ∨ (1 : Rat) / ((2^963 : Nat) : Rat) ≤ ratAbs p) ∧
    ratAbs (p - d1 * d2) ≤ (3 + 8 * f64Eps) * f64Eps * ratAbs p := by
  let u := f64Eps; let α : Rat := u + (1 : Rat) / ((2^113 : Nat) : Rat)
  have ⟨hα_pos, h1mα_ge, h1pα_le, hconst⟩ := f64_filter_poly_bound
  have h1mα_pos : (0 : Rat) < 1 - α :=
    rat_lt_of_lt_of_le (cf_div_pos rat_zero_lt_one (by decide : (0 : Rat) < 2)) h1mα_ge
  have h1mα_nn : (0 : Rat) ≤ 1 - α := Rat.le_of_lt h1mα_pos
  rcases hd1 with rfl | ⟨hd1Lo, hd1Hi⟩
  · unfold fmul64; rw [hrn.zero_eq, Rat.zero_mul, hrn.zero_eq, Rat.zero_mul]
    simp only [Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.mul_zero]
    exact ⟨Rat.natCast_nonneg, Or.inl trivial, Rat.le_refl⟩
  · rcases hd2 with rfl | ⟨hd2Lo, hd2Hi⟩
    · unfold fmul64; rw [hrn.zero_eq, Rat.mul_zero, hrn.zero_eq, Rat.mul_zero]
      simp only [Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.mul_zero]
      exact ⟨Rat.natCast_nonneg, Or.inl trivial, Rat.le_refl⟩
    · have ⟨he1, hlo1, hhi1, h1m1⟩ := f64_filter_single_err hrn hd1Lo hd1Hi
      have ⟨he2, hlo2, hhi2, h1m2⟩ := f64_filter_single_err hrn hd2Lo hd2Hi
      have hprod_lo : (1 : Rat) / ((2^962 : Nat) : Rat) ≤ ratAbs (rn d1 * rn d2) := by
        rw [ratAbs_mul]
        have h2 := rat_mul_le_mul_of_nonneg_left hlo2
          (Rat.le_of_lt (cf_div_pos rat_zero_lt_one (rat_pow2_pos 481)))
        rw [rat_div_mul_div _ _ (pow2_rat_ne_zero 481) (pow2_rat_ne_zero 481),
            ← pow2_mul_rat (a := 481) (b := 481) (m := 962) rfl] at h2
        exact Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_right hlo1 (ratAbs_nonneg (rn d2)))
      have hprod_hi : ratAbs (rn d1 * rn d2) ≤ ((2^1002 : Nat) : Rat) := by
        rw [ratAbs_mul, pow2_mul_rat (a := 501) (b := 501) (m := 1002) rfl]
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hhi1 (ratAbs_nonneg (rn d2)))
          (rat_mul_le_mul_of_nonneg_left hhi2 (Rat.natCast_nonneg (a := 2^501)))
      have hp_err : ratAbs (fmul64 rn (rn d1) (rn d2) - rn d1 * rn d2) ≤
          α * ratAbs (rn d1 * rn d2) := by
        unfold fmul64
        have h1 := hrn.err_bound (rn d1 * rn d2)
          (Rat.le_trans hprod_hi (pow2_le_f64MaxFinite 1002 (by decide)))
        have h2 := f64_subnormal_le_scaled 962 hprod_lo (by decide)
        rw [show 1075 - 962 = 113 by rfl] at h2
        have h3 := rat_add_le_add (Rat.le_refl (a := f64Eps * ratAbs (rn d1 * rn d2))) h2
        rw [← Rat.add_mul] at h3; exact Rat.le_trans h1 h3
      have ⟨hp_lo_rel, hp_hi_rel⟩ := ratAbs_sandwich hp_err
      have hp_hi : ratAbs (fmul64 rn (rn d1) (rn d2)) ≤ ((2^1003 : Nat) : Rat) := by
        rw [pow2_succ_rat (k := 1002) (m := 1003) rfl]
        exact Rat.le_trans (Rat.le_trans hp_hi_rel
          (rat_mul_le_mul_of_nonneg_right h1pα_le (ratAbs_nonneg _)))
          (rat_mul_le_mul_of_nonneg_left hprod_hi rat_zero_le_two)
      have hp_lo963 : (1 : Rat) / ((2^963 : Nat) : Rat) ≤ ratAbs (fmul64 rn (rn d1) (rn d2)) := by
        have h2 := rat_mul_le_mul_of_nonneg_right h1mα_ge
          (Rat.le_of_lt (cf_div_pos rat_zero_lt_one (rat_pow2_pos 962)))
        rw [rat_div_mul_div 2 _ (by decide) (pow2_rat_ne_zero 962),
            ← pow2_succ_rat (k := 962) (m := 963) rfl] at h2
        exact Rat.le_trans
          (Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_left hprod_lo h1mα_nn)) hp_lo_rel
      refine ⟨hp_hi, Or.inr hp_lo963, ?_⟩
      let β := α / (1 - α); have hβ_nn : (0 : Rat) ≤ β := Rat.le_of_lt (cf_div_pos hα_pos h1mα_pos)
      have hrel : ∀ d : Rat, ratAbs (rn d - d) ≤ α * ratAbs d →
          (1 - α) * ratAbs d ≤ ratAbs (rn d) → ratAbs (d - rn d) ≤ β * ratAbs (rn d) := by
        intro d he hm; rw [← Rat.neg_sub (rn d) d, ratAbs_neg]
        have h4 : ratAbs (rn d - d) * (1 - α) ≤ α * ratAbs (rn d) :=
          Rat.le_trans (rat_mul_le_mul_of_nonneg_right he h1mα_nn)
            (by rw [Rat.mul_assoc α, Rat.mul_comm (ratAbs d)]
                exact rat_mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hα_pos))
        have h5 := (rat_le_div_iff h1mα_pos).mpr h4; rw [Rat.div_def] at h5
        dsimp only [β]; rw [Rat.div_def]
        rwa [Rat.mul_assoc α, Rat.mul_comm (ratAbs (rn d)), ← Rat.mul_assoc α] at h5
      have he1_rel := hrel d1 he1 h1m1; have he2_rel := hrel d2 he2 h1m2
      have hprod_diff : ratAbs (rn d1 * rn d2 - d1 * d2) ≤
          (2 * β + β * β) * ratAbs (rn d1 * rn d2) := by
        have hsp : rn d1 * rn d2 - d1 * d2 =
            -((d1 - rn d1) * rn d2 + rn d1 * (d2 - rn d2) + (d1 - rn d1) * (d2 - rn d2)) := by
          rw [Rat.add_comm ((d1 - rn d1) * rn d2), Rat.add_assoc, ← Rat.mul_add (d1 - rn d1),
              Rat.add_comm (rn d2), rat_sub_add_cancel, rat_mul_sub, rat_sub_mul,
              Rat.add_comm (rn d1 * d2 - rn d1 * rn d2), rat_sub_add_sub, Rat.neg_sub]
        rw [hsp, ratAbs_neg]
        have htri := Rat.le_trans
          (ratAbs_add_le ((d1 - rn d1) * rn d2 + rn d1 * (d2 - rn d2))
            ((d1 - rn d1) * (d2 - rn d2)))
          (rat_add_le_add (ratAbs_add_le ((d1 - rn d1) * rn d2) (rn d1 * (d2 - rn d2))) Rat.le_refl)
        rw [ratAbs_mul, ratAbs_mul, ratAbs_mul] at htri; rw [ratAbs_mul]
        have hb1 := rat_mul_le_mul_of_nonneg_right he1_rel (ratAbs_nonneg (rn d2))
        have hb2 := rat_mul_le_mul_of_nonneg_left he2_rel (ratAbs_nonneg (rn d1))
        have hb3 := Rat.le_trans
          (rat_mul_le_mul_of_nonneg_right he1_rel (ratAbs_nonneg (d2 - rn d2)))
          (rat_mul_le_mul_of_nonneg_left he2_rel (Rat.mul_nonneg hβ_nn (ratAbs_nonneg (rn d1))))
        have hsum := Rat.le_trans htri (rat_add_le_add (rat_add_le_add hb1 hb2) hb3)
        have hcomb : β * ratAbs (rn d1) * ratAbs (rn d2) + ratAbs (rn d1) * (β * ratAbs (rn d2)) +
            β * ratAbs (rn d1) * (β * ratAbs (rn d2)) =
            (2 * β + β * β) * (ratAbs (rn d1) * ratAbs (rn d2)) := by
          rw [Rat.add_mul, ← rat_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_mul,
              Rat.mul_assoc β (ratAbs (rn d1)),
              show ratAbs (rn d1) * (β * ratAbs (rn d2)) = β * (ratAbs (rn d1) * ratAbs (rn d2)) by
                rw [← Rat.mul_assoc, Rat.mul_comm (ratAbs (rn d1)) β, Rat.mul_assoc],
              show β * ratAbs (rn d1) * (β * ratAbs (rn d2)) =
                β * β * (ratAbs (rn d1) * ratAbs (rn d2)) by
                rw [Rat.mul_assoc β, ← Rat.mul_assoc (ratAbs (rn d1)) β,
                    Rat.mul_comm (ratAbs (rn d1)) β, Rat.mul_assoc β (ratAbs (rn d1)),
                    ← Rat.mul_assoc β β]]
        rwa [hcomb] at hsum
      have htot : ratAbs (fmul64 rn (rn d1) (rn d2) - d1 * d2) ≤
          (α + 2 * β + β * β) * ratAbs (rn d1 * rn d2) := by
        have h1 := ratAbs_add_le (fmul64 rn (rn d1) (rn d2) - rn d1 * rn d2)
          (rn d1 * rn d2 - d1 * d2)
        rw [rat_sub_add_sub] at h1
        have h2 := Rat.le_trans h1 (rat_add_le_add hp_err hprod_diff)
        rwa [← Rat.add_mul, ← Rat.add_assoc] at h2
      have h38nn : (0 : Rat) ≤ (3 + 8 * u) * u :=
        Rat.mul_nonneg (Rat.add_nonneg (Rat.natCast_nonneg (a := 3))
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := 8)) f64Eps_nonneg)) f64Eps_nonneg
      have hfin1 := rat_mul_le_mul_of_nonneg_right hconst (ratAbs_nonneg (rn d1 * rn d2))
      rw [Rat.mul_assoc ((3 + 8 * u) * u)] at hfin1
      exact Rat.le_trans htot (Rat.le_trans hfin1 (rat_mul_le_mul_of_nonneg_left hp_lo_rel h38nn))
private theorem f64_filter_coeff_lt :
    (1 + f64Eps) * ((3 + 8 * f64Eps) * f64Eps) + (1 : Rat) / 64 * (f64Eps * f64Eps) <
      ((3 : Rat) + 16 * f64Eps) * f64Eps * (1 - f64Eps - (1 : Rat) / 64 * (f64Eps * f64Eps)) := by
  let W : Int := 2^53
  have hu : f64Eps = ((1 : Int) : Rat) / (W : Rat) := by
    unfold f64Eps; dsimp only [W]; rw [← i_cast_pow2 53]; rfl
  have hlin : ∀ a b : Int, (a : Rat) + (b : Rat) * (((1 : Int) : Rat) / (W : Rat)) =
      ((a * W + b : Int) : Rat) / (W : Rat) := fun a b => by
    rw [← r_div_one (a : Rat), ← r_div_one (b : Rat)]
    change (a : Rat) / ((1 : Int) : Rat) + (b : Rat) / ((1 : Int) : Rat) *
      (((1 : Int) : Rat) / (W : Rat)) = _
    rw [rf_mul (by decide) (by decide), rf_add (by decide) (by decide),
        Int.one_mul, Int.mul_one, Int.mul_one, Int.one_mul]
  have h1p : (1 : Rat) + ((1 : Int) : Rat) / (W : Rat) = ((W + 1 : Int) : Rat) / (W : Rat) := by
    simpa [Rat.one_mul, Int.one_mul] using hlin 1 1
  have hsq : (1 : Rat) / 64 * (((1 : Int) : Rat) / (W : Rat) * (((1 : Int) : Rat) / (W : Rat))) =
      ((1 : Int) : Rat) / ((64 * (W * W) : Int) : Rat) := by
    change ((1 : Int) : Rat) / ((64 : Int) : Rat) * _ = _
    rw [rf_mul (by decide) (by decide), rf_mul (by decide) (by decide)]; rfl
  have h1m : (1 : Rat) - ((1 : Int) : Rat) / (W : Rat) -
      ((1 : Int) : Rat) / ((64 * (W * W) : Int) : Rat) =
      (((W - 1) * (64 * (W * W)) - W : Int) : Rat) / ((W * (64 * (W * W)) : Int) : Rat) := by
    rw [← r_div_one (1 : Rat)]
    change ((1 : Int) : Rat) / ((1 : Int) : Rat) - _ - _ = _
    rw [rf_sub (by decide) (by decide), Int.one_mul, Int.mul_one,
        rf_sub (by decide) (by decide), Int.one_mul]
  rw [hu, h1p, hsq, h1m,
      show (3 : Rat) + 8 * (((1 : Int) : Rat) / (W : Rat)) =
        ((3 * W + 8 : Int) : Rat) / (W : Rat) from hlin 3 8,
      show (3 : Rat) + 16 * (((1 : Int) : Rat) / (W : Rat)) =
        ((3 * W + 16 : Int) : Rat) / (W : Rat) from hlin 3 16]
  have hL : ((W + 1 : Int) : Rat) / (W : Rat) *
      (((3 * W + 8 : Int) : Rat) / (W : Rat) * (((1 : Int) : Rat) / (W : Rat))) +
      ((1 : Int) : Rat) / ((64 * (W * W) : Int) : Rat) =
      (((W + 1) * (3 * W + 8) * (64 * (W * W)) + W * (W * W) : Int) : Rat) /
        ((W * (W * W) * (64 * (W * W)) : Int) : Rat) := by
    rw [rf_mul (by decide) (by decide), Int.mul_one, rf_mul (by decide) (by decide),
        rf_add (by decide) (by decide), Int.one_mul]
  have hR : ((3 * W + 16 : Int) : Rat) / (W : Rat) * (((1 : Int) : Rat) / (W : Rat)) *
      ((((W - 1) * (64 * (W * W)) - W : Int) : Rat) / ((W * (64 * (W * W)) : Int) : Rat)) =
      (((3 * W + 16) * ((W - 1) * (64 * (W * W)) - W) : Int) : Rat) /
        ((W * W * (W * (64 * (W * W))) : Int) : Rat) := by
    rw [rf_mul (by decide) (by decide), Int.mul_one, rf_mul (by decide) (by decide)]
  rw [hL, hR]; exact (rat_lt_iff_int (by decide) (by decide)).mpr (by decide)
private theorem f64_filter_det_gap {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {p1 p2 : Rat} (hp1Hi : ratAbs p1 ≤ ((2^1003 : Nat) : Rat))
    (hp2Hi : ratAbs p2 ≤ ((2^1003 : Nat) : Rat))
    (hp1Lo : p1 = 0 ∨ (1 : Rat) / ((2^963 : Nat) : Rat) ≤ ratAbs p1)
    (hp2Lo : p2 = 0 ∨ (1 : Rat) / ((2^963 : Nat) : Rat) ≤ ratAbs p2)
    (hgt : ratAbs (rn (p1 - p2)) >
      ((3 : Rat) + 16 * f64Eps) * f64Eps * rn (ratAbs p1 + ratAbs p2)) :
    (3 + 8 * f64Eps) * f64Eps * (ratAbs p1 + ratAbs p2) < ratAbs (p1 - p2) := by
  let S := ratAbs p1 + ratAbs p2; let detsum := rn S
  have hS_nn : (0 : Rat) ≤ S := Rat.add_nonneg (ratAbs_nonneg p1) (ratAbs_nonneg p2)
  have hS_fin : ratAbs S ≤ f64MaxFinite := by
    rw [ratAbs_of_nonneg hS_nn]
    have p1004 : ((2^1004 : Nat) : Rat) = ((2^1003 : Nat) : Rat) + ((2^1003 : Nat) : Rat) := by
      rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
    exact Rat.le_trans (p1004 ▸ rat_add_le_add hp1Hi hp2Hi) (pow2_le_f64MaxFinite 1004 (by decide))
  have hp12_fin : ratAbs (p1 - p2) ≤ f64MaxFinite := by
    have h1 := ratAbs_add_le p1 (-p2); rw [ratAbs_neg, ← Rat.sub_eq_add_neg] at h1
    rw [ratAbs_of_nonneg hS_nn] at hS_fin; exact Rat.le_trans h1 hS_fin
  have h316_nn : (0 : Rat) ≤ ((3 : Rat) + 16 * f64Eps) * f64Eps :=
    Rat.mul_nonneg (Rat.add_nonneg (Rat.natCast_nonneg (a := 3))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := 16)) f64Eps_nonneg)) f64Eps_nonneg
  have hS_ge : (1 : Rat) / ((2^963 : Nat) : Rat) ≤ S := by
    rcases hp1Lo with rfl | h1
    · rcases hp2Lo with rfl | h2
      · exfalso; rw [Rat.sub_self, hrn.zero_eq, ratAbs_of_nonneg Rat.le_refl] at hgt
        have hds_nn : (0 : Rat) ≤ detsum := by have := hrn.mono 0 S hS_nn; rwa [hrn.zero_eq] at this
        exact Rat.not_le.mpr hgt (Rat.mul_nonneg h316_nn hds_nn)
      · dsimp only [S]; rw [ratAbs_of_nonneg Rat.le_refl, Rat.zero_add]; exact h2
    · exact Rat.le_trans h1 (by simpa [Rat.add_zero] using
        (Rat.add_le_add_left (c := ratAbs p1)).mpr (ratAbs_nonneg p2))
  have hη_le := f64_subnormal_le_scaled 963 hS_ge (by decide)
  have h112_eq : (1 : Rat) / ((2^112 : Nat) : Rat) = (1 : Rat) / 64 * (f64Eps * f64Eps) := by
    unfold f64Eps
    have p112 : (2^112 : Nat) = 64 * (2^53 * 2^53) := by
      rw [show (64 : Nat) = 2^6 by rfl, ← Nat.pow_add, ← Nat.pow_add]
    rw [p112, Rat.natCast_mul, Rat.natCast_mul,
        rat_div_mul_div _ _ (pow2_rat_ne_zero 53) (pow2_rat_ne_zero 53),
        rat_div_mul_div 64 _ (by decide)
          (rat_ne_zero_of_pos (Rat.mul_pos (rat_pow2_pos 53) (rat_pow2_pos 53)))]; rfl
  rw [show 1075 - 963 = 112 by rfl, h112_eq] at hη_le
  have hds_lo : (1 - f64Eps - (1 : Rat) / 64 * (f64Eps * f64Eps)) * S ≤ detsum := by
    have h1 := (ratAbs_le_iff.mp (hrn.err_bound S hS_fin)).1
    rw [ratAbs_of_nonneg hS_nn] at h1
    have h2 := (Rat.add_le_add_right (c := S)).mpr h1; rw [rat_sub_add_cancel, Rat.neg_add] at h2
    have h3 := Rat.le_trans ((Rat.add_le_add_right (c := S)).mpr
      (rat_add_le_add (Rat.le_refl (a := -(f64Eps * S))) (Rat.neg_le_neg hη_le))) h2
    rwa [show -(f64Eps * S) + -((1 : Rat) / 64 * (f64Eps * f64Eps) * S) + S =
      (1 - f64Eps - (1 : Rat) / 64 * (f64Eps * f64Eps)) * S by
      rw [rat_sub_mul, rat_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_comm _ S, ← Rat.add_assoc]] at h3
  have hdet_hi : ratAbs (rn (p1 - p2)) ≤ (1 + f64Eps) * ratAbs (p1 - p2) +
      (1 : Rat) / 64 * (f64Eps * f64Eps) * S :=
    Rat.le_trans (ratAbs_rn_le hrn (p1 - p2) hp12_fin) (rat_add_le_add Rat.le_refl hη_le)
  have hS_pos := rat_lt_of_lt_of_le (cf_div_pos rat_zero_lt_one (rat_pow2_pos 963)) hS_ge
  have h1 := rat_mul_le_mul_of_nonneg_left hds_lo h316_nn; rw [← Rat.mul_assoc] at h1
  have h2 : ((1 + f64Eps) * ((3 + 8 * f64Eps) * f64Eps) + (1 : Rat) / 64 * (f64Eps * f64Eps)) * S <
      ((3 : Rat) + 16 * f64Eps) * f64Eps *
        (1 - f64Eps - (1 : Rat) / 64 * (f64Eps * f64Eps)) * S := by
    rw [Rat.mul_comm _ S, Rat.mul_comm _ S]; exact rat_mul_lt_left f64_filter_coeff_lt hS_pos
  have hchain := rat_lt_of_lt_of_le (rat_lt_trans (rat_lt_of_lt_of_le h2 h1) hgt) hdet_hi
  rw [Rat.add_mul, Rat.mul_assoc (1 + f64Eps)] at hchain
  have h3 := Rat.add_lt_add_right.mp hchain
  have h1pu : (0 : Rat) < 1 + f64Eps := rat_lt_of_lt_of_le rat_zero_lt_one
    (by simpa [Rat.add_zero] using Rat.add_le_add_left.mpr f64Eps_nonneg)
  have h4 := rat_mul_lt_left h3 (Rat.inv_pos.mpr h1pu)
  rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos h1pu), Rat.one_mul,
       ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_ne_zero_of_pos h1pu), Rat.one_mul] at h4

/--
  Shewchuk's fast IEEE-754 binary64 `CrossProductSign` filter (`crossProductSignF64Filter`)
  is 100% sound for ANY compliant rounding `rn`: whenever the filter fires (`= some s`),
  `s` equals the exact rational sign of `(bx - ax) * (dy - cy) - (by_ - ay) * (dx - cx)`.
-/
theorem crossProductSignF64Filter_sound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (ax ay bx by_ cx cy dx dy : Rat)
    (hux : bx - ax = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs (bx - ax) ∧
                           ratAbs (bx - ax) ≤ ((2^500 : Nat) : Rat)))
    (huy : by_ - ay = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs (by_ - ay) ∧
                           ratAbs (by_ - ay) ≤ ((2^500 : Nat) : Rat)))
    (hvx : dx - cx = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs (dx - cx) ∧
                           ratAbs (dx - cx) ≤ ((2^500 : Nat) : Rat)))
    (hvy : dy - cy = 0 ∨ ((1 : Rat) / ((2^480 : Nat) : Rat) ≤ ratAbs (dy - cy) ∧
                           ratAbs (dy - cy) ≤ ((2^500 : Nat) : Rat)))
    (s : Int) (hres : crossProductSignF64Filter rn ax ay bx by_ cx cy dx dy = some s) :
    let detExact := (bx - ax) * (dy - cy) - (by_ - ay) * (dx - cx)
    s = (if detExact > 0 then 1 else if detExact < 0 then -1 else 0) := by
  unfold crossProductSignF64Filter fsub64 fadd64 at hres; dsimp only at hres
  have ⟨hp1Hi, hp1Lo, hp1Err⟩ := f64_prod_filter_err rn hrn (bx - ax) (dy - cy) hux hvy
  have ⟨hp2Hi, hp2Lo, hp2Err⟩ := f64_prod_filter_err rn hrn (by_ - ay) (dx - cx) huy hvx
  let p1 := fmul64 rn (rn (bx - ax)) (rn (dy - cy))
  let p2 := fmul64 rn (rn (by_ - ay)) (rn (dx - cx))
  let det := rn (p1 - p2); let S := ratAbs p1 + ratAbs p2
  let bound := ((3 : Rat) + 16 * f64Eps) * f64Eps * rn S
  let detExact := (bx - ax) * (dy - cy) - (by_ - ay) * (dx - cx)
  have hbound_nn : (0 : Rat) ≤ bound := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.add_nonneg (Rat.natCast_nonneg (a := 3))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := 16)) f64Eps_nonneg)) f64Eps_nonneg)
    (by have := hrn.mono 0 S (Rat.add_nonneg (ratAbs_nonneg p1) (ratAbs_nonneg p2))
        rwa [hrn.zero_eq] at this)
  have herr_sum : ratAbs ((p1 - p2) - detExact) ≤ (3 + 8 * f64Eps) * f64Eps * S := by
    have h1 := ratAbs_add_le (p1 - (bx - ax) * (dy - cy)) (-(p2 - (by_ - ay) * (dx - cx)))
    have hsub4 : ∀ (w x y z : Rat), (w - y) + -(x - z) = (w - x) - (y - z) := fun w x y z => by
      rw [Rat.sub_eq_add_neg w y, Rat.sub_eq_add_neg x z, Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg w x, Rat.sub_eq_add_neg y z, Rat.sub_eq_add_neg, Rat.neg_add,
          Rat.neg_neg, Rat.add_assoc w, Rat.add_left_comm (-y) (-x), ← Rat.add_assoc w]
    rw [ratAbs_neg, hsub4] at h1; dsimp only [S]; rw [Rat.mul_add]
    exact Rat.le_trans h1 (rat_add_le_add hp1Err hp2Err)
  change (if det > bound then some 1 else if det < -bound then some (-1) else none) = some s at hres
  change s = if detExact > 0 then 1 else if detExact < 0 then -1 else 0
  by_cases hgt : det > bound
  · simp only [hgt, ↓reduceIte, Option.some.injEq] at hres
    have hd_pos : 0 < det := rat_lt_of_le_of_lt hbound_nn hgt
    have hp_pos : 0 < p1 - p2 := Rat.not_le.mp fun hle => by
      have h1 := hrn.mono (p1 - p2) 0 hle; rw [hrn.zero_eq] at h1; exact Rat.not_lt.mpr h1 hd_pos
    have hgap := f64_filter_det_gap hrn hp1Hi hp2Hi hp1Lo hp2Lo
      (by rwa [ratAbs_of_nonneg (Rat.le_of_lt hd_pos)])
    rw [ratAbs_of_nonneg (Rat.le_of_lt hp_pos)] at hgap
    have hdetPos : detExact > 0 := by
      have h1 := (Rat.lt_iff_sub_pos _ _).mp
        (rat_lt_of_le_of_lt (ratAbs_le_iff.mp herr_sum).2 hgap)
      rwa [show (p1 - p2) - ((p1 - p2) - detExact) = detExact by
        rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at h1
    simp only [hdetPos, ↓reduceIte]; exact hres.symm
  · by_cases hlt : det < -bound
    · simp only [hgt, hlt, ↓reduceIte, Option.some.injEq] at hres
      have hd_neg : det < 0 := rat_lt_of_lt_of_le hlt (rat_neg_nonpos_of_nonneg hbound_nn)
      have hp_neg : p1 - p2 < 0 := Rat.not_le.mp fun hge => by
        have h1 := hrn.mono 0 (p1 - p2) hge; rw [hrn.zero_eq] at h1; exact Rat.not_lt.mpr h1 hd_neg
      have hgap := f64_filter_det_gap hrn hp1Hi hp2Hi hp1Lo hp2Lo (by
        rw [ratAbs_of_neg hd_neg]; have h1 := Rat.neg_lt_neg hlt; rwa [Rat.neg_neg] at h1)
      rw [ratAbs_of_neg hp_neg] at hgap
      have hdetNeg : detExact < 0 := by
        have h1 := rat_lt_of_lt_of_le (Rat.neg_lt_neg hgap) (ratAbs_le_iff.mp herr_sum).1
        rw [Rat.neg_neg] at h1; have h2 := (Rat.lt_iff_sub_pos _ _).mp h1
        rw [show (p1 - p2) - detExact - (p1 - p2) = -detExact by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm (p1 - p2), Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]] at h2
        have h4 := rat_neg_neg_of_pos h2; rwa [Rat.neg_neg] at h4
      simp only [show ¬ detExact > 0 from Rat.not_lt.mpr (Rat.le_of_lt hdetNeg),
        hdetNeg, ↓reduceIte]
      exact hres.symm
    · simp only [hgt, hlt, ↓reduceIte] at hres; cases hres

/-! ## 4. Constructive Non-Vacuous Inhabitation of `IsIEEE64Rounding` -/

private def pow2Int (e : Int) : Rat :=
  if e ≥ 0 then ((2^e.toNat : Nat) : Rat) else (1 : Rat) / ((2^(-e).toNat : Nat) : Rat)
private theorem pow2Int_pos (e : Int) : (0 : Rat) < pow2Int e := by
  unfold pow2Int; by_cases h : e ≥ 0
  · rw [ite_eq_left h]; exact rat_pow2_pos _
  · rw [ite_eq_right h]; exact cf_div_pos rat_zero_lt_one (rat_pow2_pos _)
private theorem pow2Int_ne_zero (e : Int) : pow2Int e ≠ 0 := rat_ne_zero_of_pos (pow2Int_pos e)
private theorem int_toNat_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).toNat = a.toNat + b.toNat := by
  apply Int.ofNat.inj; change ((a + b).toNat : Int) = ((a.toNat + b.toNat : Nat) : Int)
  rw [Int.natCast_add, Int.toNat_of_nonneg (Int.add_nonneg ha hb),
      Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
private theorem pow2Int_add_pos_neg {a b : Int} (ha : a ≥ 0) (hb : ¬ b ≥ 0) :
    pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int; have hbn : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hb))
  by_cases hab : a + b ≥ 0
  · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hab]
    have haEq : a.toNat = (a + b).toNat + (-b).toNat := by
      rw [← int_toNat_add hab hbn, Int.add_assoc, Int.add_right_neg, Int.add_zero]
    rw [haEq, Nat.pow_add, Rat.natCast_mul, Rat.div_def, Rat.one_mul, Rat.mul_assoc,
        Rat.mul_inv_cancel _ (pow2_rat_ne_zero _), Rat.mul_one]
  · have habn : 0 ≤ -(a + b) := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hab))
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right hab]
    have hbEq : (-b).toNat = (-(a + b)).toNat + a.toNat := by
      rw [← int_toNat_add habn ha, Int.neg_add, Int.add_assoc, Int.add_comm (-b),
          ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    rw [hbEq, Nat.pow_add, Rat.natCast_mul, Rat.div_def (1 : Rat) (_ * _), Rat.one_mul,
        Rat.inv_mul_rev, ← Rat.mul_assoc,
        Rat.mul_inv_cancel _ (pow2_rat_ne_zero _), Rat.one_mul, Rat.div_def (1 : Rat), Rat.one_mul]
private theorem pow2Int_add (a b : Int) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  by_cases ha : a ≥ 0 <;> by_cases hb : b ≥ 0
  · unfold pow2Int; rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (Int.add_nonneg ha hb),
        int_toNat_add ha hb, Nat.pow_add, Rat.natCast_mul]
  · exact pow2Int_add_pos_neg ha hb
  · rw [Int.add_comm, Rat.mul_comm]; exact pow2Int_add_pos_neg hb ha
  · unfold pow2Int
    have han : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp ha))
    have hbn : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hb))
    have hab : ¬ (a + b ≥ 0) :=
      Int.not_le.mpr (Int.add_lt_add (Int.not_le.mp ha) (Int.not_le.mp hb))
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab,
        show (-(a + b)).toNat = (-a).toNat + (-b).toNat by rw [Int.neg_add, int_toNat_add han hbn],
        Nat.pow_add, Rat.natCast_mul, rat_div_mul_div _ _ (pow2_rat_ne_zero _) (pow2_rat_ne_zero _)]
private theorem pow2Int_mul_natPow (e : Int) (k : Nat) :
    ((2^k : Int) : Rat) * pow2Int e = pow2Int (e + k) := by
  rw [pow2Int_add, Rat.mul_comm]; unfold pow2Int
  rw [ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast, ← i_cast_pow2 k]; rfl
private theorem pow2Int_mono {a b : Int} (h : a ≤ b) : pow2Int a ≤ pow2Int b := by
  rw [show b = a + (b - a) by rw [Int.add_comm, Int.sub_add_cancel], pow2Int_add]
  have hge1 : (1 : Rat) ≤ pow2Int (b - a) := by
    unfold pow2Int; rw [ite_eq_left (Int.sub_nonneg.mpr h)]
    exact rat_natCast_le (Nat.two_pow_pos _)
  simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt (pow2Int_pos a))
private theorem roundEven_step_mono {q1 q2 r1 r2 d : Int}
    (hq : q1 ≤ q2) (heq : q1 = q2 → r1 ≤ r2) :
    (if 2 * r1 < d then q1 else if 2 * r1 > d then q1 + 1
      else if q1 % 2 == 0 then q1 else q1 + 1) ≤
    (if 2 * r2 < d then q2 else if 2 * r2 > d then q2 + 1
      else if q2 % 2 == 0 then q2 else q2 + 1) := by
  have hbd : ∀ q r : Int, q ≤ (if 2 * r < d then q else if 2 * r > d then q + 1
      else if q % 2 == 0 then q else q + 1) ∧
      (if 2 * r < d then q else if 2 * r > d then q + 1
        else if q % 2 == 0 then q else q + 1) ≤ q + 1 := fun q r => by
    by_cases h1 : 2 * r < d
    · rw [ite_eq_left h1]; exact ⟨Int.le_refl q, Int.le_of_lt (Int.lt_succ q)⟩
    · rw [ite_eq_right h1]; by_cases h2 : 2 * r > d
      · rw [ite_eq_left h2]; exact ⟨Int.le_of_lt (Int.lt_succ q), Int.le_refl _⟩
      · rw [ite_eq_right h2]; by_cases hc : (q % 2 == 0) = true
        · rw [ite_eq_left hc]; exact ⟨Int.le_refl q, Int.le_of_lt (Int.lt_succ q)⟩
        · rw [ite_eq_right hc]; exact ⟨Int.le_of_lt (Int.lt_succ q), Int.le_refl _⟩
  by_cases hqeq : q1 = q2
  · subst hqeq; have h2r := Int.mul_le_mul_of_nonneg_left (heq rfl) (by decide : (0 : Int) ≤ 2)
    by_cases a1 : 2 * r1 < d
    · rw [ite_eq_left a1]; exact (hbd q1 r2).1
    · rw [ite_eq_right a1, ite_eq_right (Int.not_lt.mpr (Int.le_trans (Int.not_lt.mp a1) h2r))]
      by_cases a2 : 2 * r1 > d
      · rw [ite_eq_left a2, ite_eq_left (Int.lt_of_lt_of_le a2 h2r)]; exact Int.le_refl _
      · rw [ite_eq_right a2]; by_cases b2 : 2 * r2 > d
        · rw [ite_eq_left b2]; by_cases hc : (q1 % 2 == 0) = true
          · rw [ite_eq_left hc]; exact Int.le_of_lt (Int.lt_succ q1)
          · rw [ite_eq_right hc]; exact Int.le_refl _
        · rw [ite_eq_right b2]; exact Int.le_refl _
  · have hqlt := Int.lt_iff_add_one_le.mp ((Int.lt_or_eq_of_le hq).elim id fun e => absurd e hqeq)
    exact Int.le_trans (hbd q1 r1).2 (Int.le_trans hqlt (hbd q2 r2).1)
private theorem roundEvenRat_mono {q1 q2 : Rat} (h : q1 ≤ q2) :
    roundEvenRat q1 ≤ roundEvenRat q2 := by
  have hd1 : (0 : Int) < (q1.den : Int) := Int.natCast_pos.mpr q1.den_pos
  have hd2 : (0 : Int) < (q2.den : Int) := Int.natCast_pos.mpr q2.den_pos
  have hD : (0 : Int) < (q1.den : Int) * (q2.den : Int) := Int.mul_pos hd1 hd2
  let N1 := q1.num * (q2.den : Int); let N2 := q2.num * (q1.den : Int)
  let D := (q1.den : Int) * (q2.den : Int)
  have hmc : ∀ (a b c : Rat), b ≠ 0 → c ≠ 0 → a / b = (a * c) / (b * c) := fun a b c hb hc => by
    rw [Rat.div_def (a * c), Rat.inv_mul_rev, Rat.mul_assoc, ← Rat.mul_assoc c,
        Rat.mul_inv_cancel _ hc, Rat.one_mul, ← Rat.div_def]
  have hq1 : q1 = (N1 : Rat) / (D : Rat) := by
    have hs := Rat.mkRat_self q1; rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at hs
    dsimp only [N1, D]; rw [Rat.intCast_mul, Rat.intCast_mul]; conv => lhs; rw [← hs]
    exact hmc _ _ _ (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd1))
      (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd2))
  have hq2 : q2 = (N2 : Rat) / (D : Rat) := by
    have hs := Rat.mkRat_self q2; rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at hs
    dsimp only [N2, D]; rw [Rat.intCast_mul, Rat.intCast_mul, Rat.mul_comm ((q1.den : Int) : Rat)]
    conv => lhs; rw [← hs]
    exact hmc _ _ _ (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd2))
      (rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd1))
  have hN : N1 ≤ N2 := by
    have hle' : (N1 : Rat) / (D : Rat) ≤ (N2 : Rat) / (D : Rat) := by rw [← hq1, ← hq2]; exact h
    have h1 := (rat_le_iff_int' hD hD).mp hle'
    exact Int.not_lt.mp fun hgt => Int.not_le.mpr (Int.mul_lt_mul_of_pos_right hgt hD) h1
  rw [hq1, hq2, roundEvenRat_div_eq N1 D hD, roundEvenRat_div_eq N2 D hD]
  have hdm1 := Int.mul_ediv_add_emod N1 D; have hdm2 := Int.mul_ediv_add_emod N2 D
  have hfl_le : N1 / D ≤ N2 / D := Int.not_lt.mp fun hgt => by
    have h1 := Int.mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp hgt) (Int.le_of_lt hD)
    rw [Int.mul_add, Int.mul_one] at h1
    have h2 : D * (N2 / D) + N2 % D < D * (N1 / D) + N1 % D :=
      Int.lt_of_lt_of_le (Int.add_lt_add_left (Int.emod_lt_of_pos N2 hD) _)
        (Int.le_trans h1 (by simpa [Int.add_zero] using
          Int.add_le_add_left (Int.emod_nonneg N1 (Int.ne_of_gt hD)) _))
    rw [hdm1, hdm2] at h2; exact Int.not_le.mpr h2 hN
  refine roundEven_step_mono hfl_le fun heq => ?_
  have hdm1' : D * (N2 / D) + N1 % D = N1 := by rwa [heq] at hdm1
  exact Int.le_of_add_le_add_left
    (by rwa [hdm1', hdm2] : D * (N2 / D) + N1 % D ≤ D * (N2 / D) + N2 % D)
private def b64ExpLoop (q : Rat) : Nat → Int
  | 0 => -1074
  | k + 1 =>
    let e : Int := (k + 1 : Int) - 1074
    if pow2Int (e + 52) ≤ q then e else b64ExpLoop q k
private theorem b64ExpLoop_bounds (q : Rat) (n : Nat) :
    -1074 ≤ b64ExpLoop q n ∧ b64ExpLoop q n ≤ (n : Int) - 1074 ∧
    (b64ExpLoop q n > -1074 → pow2Int (b64ExpLoop q n + 52) ≤ q) ∧
    (q < pow2Int ((n : Int) - 1074 + 53) → q < pow2Int (b64ExpLoop q n + 53)) := by
  induction n with
  | zero =>
    unfold b64ExpLoop
    exact ⟨Int.le_refl _, by decide, fun h => absurd h (Int.lt_irrefl _), fun h => by simpa using h⟩
  | succ k ih =>
    unfold b64ExpLoop
    have h1 : (-1074 : Int) ≤ (k + 1 : Int) - 1074 := by
      have h2 := Int.add_le_add_right
        (Int.add_nonneg (Int.natCast_nonneg k) (by decide : (0 : Int) ≤ 1)) (-1074 : Int)
      rwa [Int.zero_add, ← Int.sub_eq_add_neg] at h2
    by_cases h : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q
    · rw [ite_eq_left h]
      exact ⟨h1, Int.le_refl _, fun _ => h, fun hlt => by simpa [Int.natCast_add] using hlt⟩
    · rw [ite_eq_right h]
      have heqE : ((k + 1 : Int) - 1074) + 52 = (k : Int) - 1074 + 53 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc (k : Int) 1 (-1074),
            Int.add_comm 1 (-1074), ← Int.add_assoc (k : Int), Int.add_assoc]; rfl
      have hle_succ : (k : Int) - 1074 ≤ ((k + 1 : Nat) : Int) - 1074 := by
        rw [Int.natCast_add, Int.natCast_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        exact Int.add_le_add_right (Int.le_of_lt (Int.lt_succ _)) _
      exact ⟨ih.1, Int.le_trans ih.2.1 hle_succ, ih.2.2.1,
             fun _ => ih.2.2.2 (by rw [heqE] at h; exact Rat.not_le.mp h)⟩
private theorem b64ExpLoop_mono {q1 q2 : Rat} (h : q1 ≤ q2) (n : Nat) :
    b64ExpLoop q1 n ≤ b64ExpLoop q2 n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    unfold b64ExpLoop
    by_cases h1 : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q1
    · rw [ite_eq_left h1, ite_eq_left (Rat.le_trans h1 h)]; exact Int.le_refl _
    · by_cases h2 : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q2
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact Int.le_trans (b64ExpLoop_bounds q1 k).2.1 (by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          exact Int.add_le_add_right (Int.le_of_lt (Int.lt_succ _)) _)
      · rw [ite_eq_right h1, ite_eq_right h2]; exact ih
private def rnB64Pos (q : Rat) : Rat :=
  if q ≥ f64MaxFinite then f64MaxFinite
  else let e := b64ExpLoop q 2045; (roundEvenRat (q / pow2Int e) : Rat) * pow2Int e
private def rnB64 (q : Rat) : Rat :=
  if q == 0 then 0 else if q < 0 then -rnB64Pos (-q) else rnB64Pos q
private theorem f64MaxFinite_lt_pow1024 :
    f64MaxFinite < pow2Int ((2045 : Int) - 1074 + 53) := by
  rw [show pow2Int ((2045 : Int) - 1074 + 53) = ((2^1024 : Nat) : Rat) by unfold pow2Int; rfl]
  unfold f64MaxFinite; rw [← Rat.natCast_mul]; apply rat_natCast_lt
  rw [show (2^1024 : Nat) = 2^53 * 2^971 by rw [← Nat.pow_add]]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
private theorem rnB64Pos_spec {q : Rat} (hq : (0 : Rat) < q) :
    0 ≤ rnB64Pos q ∧ rnB64Pos q ≤ f64MaxFinite ∧ IsBinary64Val (rnB64Pos q) ∧
    (q ≤ f64MaxFinite → ratAbs (rnB64Pos q - q) ≤ f64Eps * q + f64SubnormalHalfUlp) := by
  have hmax_b64 : IsBinary64Val f64MaxFinite := by
    refine ⟨(2^53 - 1 : Int), 971, by decide, by decide, by decide, ?_⟩; unfold f64MaxFinite; rfl
  unfold rnB64Pos; by_cases hge : q ≥ f64MaxFinite
  · rw [ite_eq_left hge]
    have hnn : (0 : Rat) ≤ f64MaxFinite := by
      unfold f64MaxFinite; exact Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    refine ⟨hnn, Rat.le_refl, hmax_b64, fun hle => ?_⟩
    rw [Rat.le_antisymm hle hge, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl]
    exact Rat.add_nonneg (Rat.mul_nonneg f64Eps_nonneg hnn) f64Subnormal_nonneg
  · rw [ite_eq_right hge]
    have hltMax : q < f64MaxFinite := Rat.not_le.mp hge
    have ⟨heLo, heHi, heGt, heLt⟩ := b64ExpLoop_bounds q 2045
    let e := b64ExpLoop q 2045; have hpe_pos := pow2Int_pos e
    have hq_lt_53 : q < pow2Int (e + 53) := heLt (rat_lt_trans hltMax f64MaxFinite_lt_pow1024)
    have hdiv_ge0 : (0 : Rat) ≤ q / pow2Int e := Rat.le_of_lt (cf_div_pos hq hpe_pos)
    have hdiv_le53 : q / pow2Int e ≤ ((2^53 : Int) : Rat) := by
      rw [rat_div_le_iff hpe_pos, pow2Int_mul_natPow e 53]; exact Rat.le_of_lt hq_lt_53
    have hm_b := roundEvenRat_mono_bounds (lo := 0) (hi := (2^53 : Int))
      (by simpa using hdiv_ge0) hdiv_le53
    let m := roundEvenRat (q / pow2Int e)
    have h971_bound : e = 971 → m ≤ 2^53 - 1 := fun heq => by
      have hdiv_le : q / pow2Int e ≤ ((2^53 - 1 : Int) : Rat) := by
        rw [rat_div_le_iff hpe_pos,
            show pow2Int e = ((2^971 : Nat) : Rat) by rw [heq]; unfold pow2Int; rfl]
        exact Rat.le_of_lt hltMax
      exact (roundEvenRat_mono_bounds (lo := 0) (hi := (2^53 - 1 : Int))
        (by simpa using hdiv_ge0) hdiv_le).2
    have hle_max : (m : Rat) * pow2Int e ≤ f64MaxFinite := by
      by_cases he971 : e = 971
      · rw [show pow2Int e = ((2^971 : Nat) : Rat) by rw [he971]; unfold pow2Int; rfl]
        unfold f64MaxFinite
        exact rat_mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (h971_bound he971)) Rat.natCast_nonneg
      · have heLe970 : e ≤ 970 := by
          have h1 : e + 1 ≤ 970 + 1 := Int.lt_iff_add_one_le.mp
            ((Int.lt_or_eq_of_le (show e ≤ 971 from heHi)).elim id fun h => absurd h he971)
          exact Int.le_of_add_le_add_right h1
        have h1 := rat_mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr hm_b.2) (Rat.le_of_lt hpe_pos)
        have h2 := rat_mul_le_mul_of_nonneg_left (pow2Int_mono heLe970)
          (Rat.intCast_nonneg.mpr (by decide : (0 : Int) ≤ 2^53))
        have h3 : ((2^53 : Int) : Rat) * pow2Int 970 ≤ f64MaxFinite := by
          unfold f64MaxFinite pow2Int; rw [ite_eq_left (by decide)]
          rw [show ((2^53 : Int) : Rat) = ((2^53 : Nat) : Rat) from rfl,
              ← Rat.natCast_mul, ← Rat.natCast_mul]
          apply rat_natCast_le; rw [show (970 : Int).toNat = 970 by rfl,
            (Nat.pow_add 2 53 970).symm.trans (Nat.pow_add 2 52 971)]
          exact Nat.mul_le_mul_right ((2 : Nat)^971) (by decide)
        exact Rat.le_trans (Rat.le_trans h1 h2) h3
    have hb64 : IsBinary64Val ((m : Rat) * pow2Int e) := by
      have hmul_pow : ∀ (k : Int) (ex : Int), (k : Rat) * pow2Int ex =
          if ex ≥ 0 then (k : Rat) * ((2^ex.toNat : Nat) : Rat)
          else (k : Rat) / ((2^(-ex).toNat : Nat) : Rat) := fun k ex => by
        unfold pow2Int; by_cases h : ex ≥ 0
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, Rat.div_def, Rat.div_def, Rat.one_mul]
      by_cases hlt53 : m < 2^53
      · refine ⟨m, e, Int.ofNat_lt.mp ?_, heLo, heHi, hmul_pow m e⟩
        rw [Int.natAbs_of_nonneg hm_b.1, i_cast_pow2 53]; exact hlt53
      · have hmEq : m = 2^53 := Int.le_antisymm hm_b.2 (Int.not_lt.mp hlt53)
        have heNe971 : e ≠ 971 := fun heq => absurd (hmEq ▸ h971_bound heq) (by decide)
        have he1_le := Int.lt_iff_add_one_le.mp
          ((Int.lt_or_eq_of_le (show e ≤ 971 from heHi)).elim id fun h => absurd h heNe971)
        refine ⟨(2^52 : Int), e + 1, by decide,
          Int.le_trans heLo (Int.le_of_lt (Int.lt_succ e)), he1_le, ?_⟩
        rw [show (m : Rat) * pow2Int e = ((2^52 : Int) : Rat) * pow2Int (e + 1) by
          rw [hmEq, pow2Int_add, show pow2Int 1 = ((2 : Int) : Rat) by unfold pow2Int; rfl,
              Rat.mul_comm (pow2Int e), ← Rat.mul_assoc, ← Rat.intCast_mul]; rfl]
        exact hmul_pow (2^52 : Int) (e + 1)
    refine ⟨Rat.mul_nonneg (Rat.intCast_nonneg.mpr hm_b.1) (Rat.le_of_lt hpe_pos),
      hle_max, hb64, fun _ => ?_⟩
    have ⟨e1, e2⟩ := roundEvenRat_error_le_half (q / pow2Int e)
    have herr1 : ratAbs ((m : Rat) * pow2Int e - q) ≤ (1 : Rat) / 2 * pow2Int e := by
      rw [show (m : Rat) * pow2Int e - q = ((m : Rat) - q / pow2Int e) * pow2Int e by
            rw [rat_sub_mul, Rat.div_mul_cancel (pow2Int_ne_zero e)],
          ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hpe_pos)]
      exact rat_mul_le_mul_of_nonneg_right (ratAbs_le_iff.mpr ⟨e1, e2⟩) (Rat.le_of_lt hpe_pos)
    by_cases heMin : e = -1074
    · have hhalf : (1 : Rat) / 2 * pow2Int e = f64SubnormalHalfUlp := by
        rw [heMin]; unfold pow2Int f64SubnormalHalfUlp; rw [ite_eq_right (by decide)]
        rw [show (-(-1074 : Int)).toNat = 1074 from rfl,
            rat_div_mul_div 2 _ (by decide) (pow2_rat_ne_zero 1074),
            ← pow2_succ_rat (k := 1074) (m := 1075) rfl]
      rw [hhalf] at herr1
      exact Rat.le_trans herr1 (by
        have h := (Rat.add_le_add_right (c := f64SubnormalHalfUlp)).mpr
          (Rat.mul_nonneg f64Eps_nonneg (Rat.le_of_lt hq))
        rwa [Rat.zero_add] at h)
    · have hge52 := heGt ((Int.lt_or_eq_of_le heLo).elim id fun h => absurd h.symm heMin)
      have hhalf : (1 : Rat) / 2 * pow2Int e = f64Eps * pow2Int (e + 52) := by
        rw [show pow2Int (e + 52) = ((2^52 : Int) : Rat) * pow2Int e from
          (pow2Int_mul_natPow e 52).symm]
        unfold f64Eps
        rw [show (2^53 : Nat) = 2 * 2^52 by rw [Nat.pow_succ, Nat.mul_comm], Rat.natCast_mul,
            show ((2 : Nat) : Rat) = (2 : Rat) from rfl,
            ← rat_div_mul_div 2 _ (by decide) (pow2_rat_ne_zero 52),
            Rat.mul_assoc ((1 : Rat) / 2), ← Rat.mul_assoc ((1 : Rat) / ((2^52 : Nat) : Rat)),
            show ((2^52 : Int) : Rat) = ((2^52 : Nat) : Rat) from rfl,
            Rat.div_mul_cancel (pow2_rat_ne_zero 52), Rat.one_mul]
      rw [hhalf] at herr1
      exact Rat.le_trans (Rat.le_trans herr1 (rat_mul_le_mul_of_nonneg_left hge52 f64Eps_nonneg))
        (by simpa [Rat.add_zero] using Rat.add_le_add_left.mpr f64Subnormal_nonneg)
private theorem rnB64Pos_mono {q1 q2 : Rat} (h1 : (0 : Rat) < q1) (hle : q1 ≤ q2) :
    rnB64Pos q1 ≤ rnB64Pos q2 := by
  by_cases hg2 : q2 ≥ f64MaxFinite
  · rw [show rnB64Pos q2 = f64MaxFinite by unfold rnB64Pos; simp [hg2]]
    exact (rnB64Pos_spec h1).2.1
  · have hg1 : ¬ q1 ≥ f64MaxFinite := fun hc => hg2 (Rat.le_trans hc hle)
    unfold rnB64Pos; rw [ite_eq_right hg1, ite_eq_right hg2]
    have he_le := b64ExpLoop_mono hle 2045
    by_cases heq : b64ExpLoop q1 2045 = b64ExpLoop q2 2045
    · rw [heq]; exact rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
        (roundEvenRat_mono (rat_div_le_div_r hle (pow2Int_pos _)))) (Rat.le_of_lt (pow2Int_pos _))
    · have ⟨he1Lo, _, _, he1Lt⟩ := b64ExpLoop_bounds q1 2045
      have ⟨_, _, he2Gt, he2Lt⟩ := b64ExpLoop_bounds q2 2045
      have he_lt := (Int.lt_or_eq_of_le he_le).elim id fun h => absurd h heq
      have hq1_lt := he1Lt (rat_lt_trans (Rat.not_le.mp hg1) f64MaxFinite_lt_pow1024)
      have hq2_lt := he2Lt (rat_lt_trans (Rat.not_le.mp hg2) f64MaxFinite_lt_pow1024)
      have hq2_ge := he2Gt (Int.lt_of_le_of_lt he1Lo he_lt)
      have hm1 : roundEvenRat (q1 / pow2Int (b64ExpLoop q1 2045)) ≤ 2^53 :=
        (roundEvenRat_mono_bounds (lo := 0) (hi := (2^53 : Int))
          (Rat.le_of_lt (cf_div_pos h1 (pow2Int_pos _)))
          (by rw [rat_div_le_iff (pow2Int_pos _), pow2Int_mul_natPow]; exact Rat.le_of_lt hq1_lt)).2
      have hm2 : 2^52 ≤ roundEvenRat (q2 / pow2Int (b64ExpLoop q2 2045)) :=
        (roundEvenRat_mono_bounds (lo := (2^52 : Int)) (hi := (2^53 : Int))
          (by rw [rat_le_div_iff (pow2Int_pos _), pow2Int_mul_natPow]; exact hq2_ge)
          (by rw [rat_div_le_iff (pow2Int_pos _), pow2Int_mul_natPow]; exact Rat.le_of_lt hq2_lt)).1
      have hA : (roundEvenRat (q1 / pow2Int (b64ExpLoop q1 2045)) : Rat) *
          pow2Int (b64ExpLoop q1 2045) ≤ pow2Int (b64ExpLoop q1 2045 + 53) := by
        have := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hm1)
          (Rat.le_of_lt (pow2Int_pos (b64ExpLoop q1 2045)))
        rwa [pow2Int_mul_natPow] at this
      have hB : pow2Int (b64ExpLoop q2 2045 + 52) ≤
          (roundEvenRat (q2 / pow2Int (b64ExpLoop q2 2045)) : Rat) *
            pow2Int (b64ExpLoop q2 2045) := by
        have := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hm2)
          (Rat.le_of_lt (pow2Int_pos (b64ExpLoop q2 2045)))
        rwa [pow2Int_mul_natPow] at this
      have hstep : b64ExpLoop q1 2045 + 53 ≤ b64ExpLoop q2 2045 + 52 := by
        have h := Int.add_le_add_right (Int.lt_iff_add_one_le.mp he_lt) 52; rwa [Int.add_assoc] at h
      exact Rat.le_trans hA (Rat.le_trans (pow2Int_mono hstep) hB)
private theorem rnB64Pos_exact_int {n : Nat} (hnLe : n ≤ 2^53) :
    rnB64Pos (n : Rat) = (n : Rat) := by
  have hltMax : (n : Rat) < f64MaxFinite := by
    have h2 : ((2^53 : Nat) : Rat) < f64MaxFinite := by
      unfold f64MaxFinite; rw [← Rat.natCast_mul]; apply rat_natCast_lt
      exact Nat.lt_of_lt_of_le (by decide : 2^53 < (2^53 - 1) * 2)
        (Nat.mul_le_mul_left _ (pow2_le 1 971 (by decide)))
    exact rat_lt_of_le_of_lt (rat_natCast_le hnLe) h2
  unfold rnB64Pos; rw [ite_eq_right (Rat.not_le.mpr hltMax)]; dsimp only
  let e := b64ExpLoop (n : Rat) 2045
  have ⟨_, _, heGt, _⟩ := b64ExpLoop_bounds (n : Rat) 2045
  by_cases heLe0 : e ≤ 0
  · have hdiv : (n : Rat) / pow2Int e = ((n * 2^(-e).toNat : Nat) : Rat) := by
      unfold pow2Int; by_cases h0 : e = 0
      · rw [h0, ite_eq_left (Int.le_refl 0), show (-0 : Int).toNat = 0 from rfl, Nat.pow_zero,
            Nat.mul_one, show ((2^(0 : Int).toNat : Nat) : Rat) = 1 from rfl, r_div_one]
      · rw [ite_eq_right (Int.not_le.mpr ((Int.lt_or_eq_of_le heLe0).elim id fun h => absurd h h0)),
            Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_inv]
    have hc : ((n * 2^(-e).toNat : Nat) : Rat) = (((n * 2^(-e).toNat : Nat) : Int) : Rat) := rfl
    change (roundEvenRat ((n : Rat) / pow2Int e) : Rat) * pow2Int e = (n : Rat)
    rw [hdiv, hc, roundEvenRat_int, ← hc, ← hdiv, Rat.div_mul_cancel (pow2Int_ne_zero e)]
  · have hePos : 0 < e := Int.not_le.mp heLe0
    have hge52 : pow2Int (e + 52) ≤ (n : Rat) := heGt (Int.lt_trans (by decide) hePos)
    have he1 : e = 1 := Classical.byContradiction fun hne1 => by
      have hge2 := Int.lt_iff_add_one_le.mp
        ((Int.lt_or_eq_of_le (Int.lt_iff_add_one_le.mp hePos)).elim id fun h => absurd h.symm hne1)
      have h54 : (((2^54 : Nat) : Int) : Rat) ≤ ((n : Int) : Rat) := Rat.le_trans
        (by change pow2Int 54 ≤ _; exact pow2Int_mono (Int.add_le_add_right hge2 52)) hge52
      exact Nat.not_le.mpr (Nat.lt_of_le_of_lt hnLe
        (Nat.pow_lt_pow_right (by decide) (show 53 < 54 by decide)))
        (Int.ofNat_le.mp (Rat.intCast_le_intCast.mp h54))
    have hn53 : n = 2^53 := by
      rw [he1] at hge52
      have h53 : (((2^53 : Nat) : Int) : Rat) ≤ ((n : Int) : Rat) := by
        change ((2^53 : Nat) : Rat) ≤ (n : Rat); simpa [pow2Int] using hge52
      exact Nat.le_antisymm hnLe (Int.ofNat_le.mp (Rat.intCast_le_intCast.mp h53))
    change (roundEvenRat ((n : Rat) / pow2Int e) : Rat) * pow2Int e = (n : Rat)
    rw [show pow2Int e = 2 by rw [he1]; unfold pow2Int; rfl, hn53]
    have hdiv : ((2^53 : Nat) : Rat) / 2 = ((2^52 : Int) : Rat) := by
      rw [show (2^53 : Nat) = 2^52 * 2 by rw [Nat.pow_succ], Rat.natCast_mul,
          show ((2 : Nat) : Rat) = (2 : Rat) from rfl, Rat.div_def,
          Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]; rfl
    rw [hdiv, roundEvenRat_int, show (2^53 : Nat) = 2^52 * 2 by rw [Nat.pow_succ],
        Rat.natCast_mul]; rfl
private theorem rnB64_neg (q : Rat) : rnB64 (-q) = -rnB64 q := by
  unfold rnB64; by_cases hz : (q == 0) = true
  · rw [beq_iff_eq.mp hz]; simp
  · have hqNe : q ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
    have hnqNe : -q ≠ 0 := fun h => hqNe (by rw [← Rat.neg_neg q, h, Rat.neg_zero])
    rw [ite_eq_right hz, ite_eq_right (by rw [beq_false_of_ne hnqNe]; decide)]
    by_cases hlt : q < 0
    · rw [ite_eq_left hlt,
          ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt (rat_neg_pos hlt))), Rat.neg_neg]
    · rw [ite_eq_right hlt, ite_eq_left (rat_neg_neg_of_pos (rat_lt_of_le_ne (Rat.not_lt.mp hlt)
        (Ne.symm hqNe))), Rat.neg_neg]

/--
  Constructive non-vacuous inhabitation of `IsIEEE64Rounding` in pure `Init`:
  `rnB64` satisfies all 6 binary64 rounding axioms.
-/
theorem isIEEE64Rounding_nonempty : ∃ rn, IsIEEE64Rounding rn := by
  refine ⟨rnB64, ?_, ?_, ?_, by unfold rnB64; simp, ?_, rnB64_neg⟩
  · intro q _; unfold rnB64; by_cases hz : (q == 0) = true
    · rw [ite_eq_left hz]; exact ⟨0, 0, by decide, by decide, by decide, by simp⟩
    · rw [ite_eq_right hz]; have hqNe : q ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
      by_cases hlt : q < 0
      · rw [ite_eq_left hlt]
        rcases (rnB64Pos_spec (rat_neg_pos hlt)).2.2.1 with ⟨m, e, hm, he1, he2, heq⟩
        refine ⟨-m, e, by rwa [Int.natAbs_neg], he1, he2, ?_⟩; rw [heq]
        by_cases he : e ≥ 0
        · rw [ite_eq_left he, ite_eq_left he, Rat.intCast_neg, Rat.neg_mul]
        · rw [ite_eq_right he, ite_eq_right he, Rat.intCast_neg,
              Rat.div_def, Rat.div_def, Rat.neg_mul]
      · rw [ite_eq_right hlt]
        exact (rnB64Pos_spec (rat_lt_of_le_ne (Rat.not_lt.mp hlt) (Ne.symm hqNe))).2.2.1
  · intro q hfin; unfold rnB64; by_cases hz : (q == 0) = true
    · rw [beq_iff_eq.mp hz]; simp only [beq_self_eq_true, ↓reduceIte, Rat.sub_self,
        ratAbs_of_nonneg Rat.le_refl, Rat.mul_zero, Rat.zero_add]; exact f64Subnormal_nonneg
    · rw [ite_eq_right hz]; have hqNe : q ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
      by_cases hlt : q < 0
      · rw [ite_eq_left hlt]; rw [ratAbs_of_neg hlt] at hfin ⊢
        have herr := (rnB64Pos_spec (rat_neg_pos hlt)).2.2.2 hfin
        rwa [show -rnB64Pos (-q) - q = -(rnB64Pos (-q) - (-q)) by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_add], ratAbs_neg]
      · rw [ite_eq_right hlt]
        have hpos := rat_lt_of_le_ne (Rat.not_lt.mp hlt) (Ne.symm hqNe)
        rw [ratAbs_of_nonneg (Rat.le_of_lt hpos)] at hfin ⊢
        exact (rnB64Pos_spec hpos).2.2.2 hfin
  · intro n hn; unfold rnB64; by_cases hz : ((n : Rat) == 0) = true
    · rw [ite_eq_left hz]; exact (beq_iff_eq.mp hz).symm
    · rw [ite_eq_right hz]; by_cases hlt : (n : Rat) < 0
      · rw [ite_eq_left hlt]
        have heq : -(n : Rat) = (n.natAbs : Rat) := by
          rw [← Rat.intCast_neg, ← Int.ofNat_natAbs_of_nonpos
            (Int.le_of_lt (Rat.intCast_lt_intCast.mp (by simpa using hlt)))]; rfl
        rw [heq, rnB64Pos_exact_int hn, ← heq, Rat.neg_neg]
      · rw [ite_eq_right hlt]
        have hnGe : 0 ≤ n := Rat.intCast_le_intCast.mp (by simpa using Rat.not_lt.mp hlt)
        have heq : (n : Rat) = (n.natAbs : Rat) := by
          conv => lhs; rw [← Int.natAbs_of_nonneg hnGe]
          rfl
        rw [heq, rnB64Pos_exact_int hn]
  · intro q1 q2 hle; unfold rnB64
    by_cases hz1 : (q1 == 0) = true
    · rw [beq_iff_eq.mp hz1] at hle; rw [ite_eq_left hz1]; by_cases hz2 : (q2 == 0) = true
      · simp [hz2]
      · rw [ite_eq_right hz2, ite_eq_right (Rat.not_lt.mpr hle)]
        exact (rnB64Pos_spec (rat_lt_of_le_ne hle (Ne.symm fun h => hz2 (beq_iff_eq.mpr h)))).1
    · rw [ite_eq_right hz1]; have hq1Ne : q1 ≠ 0 := fun h => hz1 (beq_iff_eq.mpr h)
      by_cases hlt1 : q1 < 0
      · rw [ite_eq_left hlt1]; have hnn1 := (rnB64Pos_spec (rat_neg_pos hlt1)).1
        by_cases hz2 : (q2 == 0) = true
        · rw [ite_eq_left hz2]; exact rat_neg_nonpos_of_nonneg hnn1
        · rw [ite_eq_right hz2]; have hq2Ne : q2 ≠ 0 := fun h => hz2 (beq_iff_eq.mpr h)
          by_cases hlt2 : q2 < 0
          · rw [ite_eq_left hlt2]
            exact Rat.neg_le_neg (rnB64Pos_mono (rat_neg_pos hlt2) (Rat.neg_le_neg hle))
          · rw [ite_eq_right hlt2]
            exact Rat.le_trans (rat_neg_nonpos_of_nonneg hnn1)
              (rnB64Pos_spec (rat_lt_of_le_ne (Rat.not_lt.mp hlt2) (Ne.symm hq2Ne))).1
      · rw [ite_eq_right hlt1]
        have hp1 := rat_lt_of_le_ne (Rat.not_lt.mp hlt1) (Ne.symm hq1Ne)
        have hp2 := rat_lt_of_lt_of_le hp1 hle
        rw [ite_eq_right (by rw [beq_false_of_ne (rat_ne_zero_of_pos hp2)]; decide),
            ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hp2))]
        exact rnB64Pos_mono hp1 hle

end

end LeanQbe.T.Examples.Clipper2.Proofs
