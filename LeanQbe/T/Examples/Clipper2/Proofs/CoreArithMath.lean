/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath: Machine-checked bit-exact `Int64`,
  `Int128Parts`, `SignedInt128`, `UInt192`, and `RoundDivExact` correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.CoreArith` (higher-level 128/192/256-bit geometry and
  `BigInt256` proofs live in `LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig`; IEEE-754
  binary64 proofs live in `LeanQbe.T.Examples.Clipper2.Proofs.CoreF64Math`).
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `native_decide`, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Nat` / `Int` / `Rat` / `UInt64` / `Int64` Micro-Kit -/

private theorem pow2_mul (a b : Nat) : 2^a * 2^b = 2^(a + b) := (Nat.pow_add 2 a b).symm
private theorem pow2_double (k : Nat) : 2^k + 2^k = 2^(k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
private theorem pow2_lt (a b : Nat) (h : a < b) : (2 : Nat)^a < (2 : Nat)^b :=
  Nat.pow_lt_pow_right (by decide) h
private theorem n_le_of_mul_add_le {a b B C : Nat} (hB : 0 < B) (h : a * B + b ≤ C * B) : a ≤ C :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right (a * B) b) h) hB
private theorem n_lt_of_mul_add_lt {a b B C : Nat} (h : a * B + b < C * B) : a < C :=
  Nat.lt_of_not_ge fun hge =>
    Nat.not_le.mpr h (Nat.le_trans (Nat.mul_le_mul_right B hge) (Nat.le_add_right _ _))
private theorem n_mul_add_lt {a b B C : Nat} (ha : a < C) (hb : b < B) : a * B + b < C * B := by
  have hm := Nat.mul_le_mul_right B ha; rw [Nat.succ_mul] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * B)) hm
private theorem i_ofNat_eq {x : Int} (h : 0 ≤ x) : x = (x.natAbs : Int) :=
  (Int.natAbs_of_nonneg h).symm
private theorem i_neg_ofNat_eq {x : Int} (h : x ≤ 0) : x = -(x.natAbs : Int) := by
  rw [Int.ofNat_natAbs_of_nonpos h, Int.neg_neg]
private theorem i_neg_eq_zero {x : Int} (h : -x = 0) : x = 0 := by
  rw [← Int.neg_neg x, h]; rfl
private theorem i_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  rw [← Int.sub_add_cancel a b, h, Int.zero_add]
private theorem i_neg_one_ne_zero : (-1 : Int) ≠ 0 := by decide
private theorem i_one_ne_zero : (1 : Int) ≠ 0 := by decide
private theorem i_natAbs_le_of_bounds {x : Int} {B : Nat}
    (hlo : -(B : Int) ≤ x) (hhi : x ≤ (B : Int)) : x.natAbs ≤ B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hx ▸ hhi)
  · have h1 := Int.neg_le_neg hlo; rw [Int.neg_neg] at h1
    exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hx)) ▸ h1)
private theorem i_natAbs_lt_of_bounds {x : Int} {B : Nat}
    (hlo : -(B : Int) < x) (hhi : x < (B : Int)) : x.natAbs < B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_lt.mp (Int.natAbs_of_nonneg hx ▸ hhi)
  · have h1 := Int.neg_lt_neg hlo; rw [Int.neg_neg] at h1
    exact Int.ofNat_lt.mp (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hx)) ▸ h1)
private theorem i_bounds_of_natAbs_le {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    -(B : Int) ≤ x ∧ x ≤ (B : Int) := by
  have hB : (x.natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr h
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx] at hB
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) hx, hB⟩
  · have hle := Int.le_of_lt (Int.not_le.mp hx); rw [Int.ofNat_natAbs_of_nonpos hle] at hB
    exact ⟨by have := Int.neg_le_neg hB; rwa [Int.neg_neg] at this,
           Int.le_trans hle (Int.natCast_nonneg B)⟩

public section

theorem triSign_pos {z : Int} (h : 0 < z) : triSign z = 1 := by
  unfold triSign; rw [ite_eq_left h]
theorem triSign_of_neg {z : Int} (h : z < 0) : triSign z = -1 := by
  unfold triSign; rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h)), ite_eq_left h]
private theorem triSign_zero : triSign 0 = 0 := rfl
theorem triSign_eq_zero_iff {z : Int} : triSign z = 0 ↔ z = 0 := by
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [triSign_of_neg hlt]
    exact ⟨fun h => absurd h i_neg_one_ne_zero, fun h => absurd h (Int.ne_of_lt hlt)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [triSign_pos hgt]
    exact ⟨fun h => absurd h i_one_ne_zero, fun h => absurd h (Int.ne_of_gt hgt)⟩
theorem triSign_pos_iff {z : Int} : 0 < triSign z ↔ 0 < z := by
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [triSign_of_neg hlt]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.not_lt.mpr (Int.le_of_lt hlt))⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [triSign_pos hgt]; exact ⟨fun _ => hgt, fun _ => by decide⟩
theorem triSign_le_zero_iff {z : Int} : triSign z ≤ 0 ↔ z ≤ 0 := by
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [triSign_of_neg hlt]; exact ⟨fun _ => Int.le_of_lt hlt, fun _ => by decide⟩
  · exact ⟨fun _ => Int.le_refl 0, fun _ => Int.le_refl 0⟩
  · rw [triSign_pos hgt]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.not_le.mpr hgt)⟩
theorem triSign_ge_zero_iff {z : Int} : 0 ≤ triSign z ↔ 0 ≤ z := by
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [triSign_of_neg hlt]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.not_le.mpr hlt)⟩
  · exact ⟨fun _ => Int.le_refl 0, fun _ => Int.le_refl 0⟩
  · rw [triSign_pos hgt]; exact ⟨fun _ => Int.le_of_lt hgt, fun _ => by decide⟩
theorem int_sq_eq_natAbs_sq (x : Int) : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  by_cases h : 0 ≤ x
  · conv => lhs; rw [i_ofNat_eq h]
    rw [Int.natCast_mul]
  · conv => lhs; rw [i_neg_ofNat_eq (Int.le_of_lt (Int.not_le.mp h))]
    rw [Int.neg_mul_neg, Int.natCast_mul]
theorem i_cast_pow2 (k : Nat) : ((2^k : Nat) : Int) = (2 : Int)^k := by
  rw [Int.natCast_pow]; rfl
private theorem i_emod2_sub1_iff (x : Int) : (x - 1) % 2 = 0 ↔ x % 2 ≠ 0 := by
  have hlt := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  have hge := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have hdm := Int.mul_ediv_add_emod x 2
  have h01 : x % 2 = 0 ∨ x % 2 = 1 :=
    (Int.lt_or_eq_of_le hge).elim (fun hpos => Or.inr (Int.le_antisymm
      (Int.le_of_add_le_add_right (Int.lt_iff_add_one_le.mp hlt)) (Int.lt_iff_add_one_le.mp hpos)))
      (fun heq => Or.inl heq.symm)
  rcases h01 with h0 | h1
  · have h2q : 2 * (x / 2) = x := by rw [← Int.add_zero (2 * (x / 2)), ← h0, hdm]
    rw [show x - 1 = 1 + (x / 2 - 1) * 2 by
          rw [Int.sub_mul, Int.one_mul, Int.mul_comm (x / 2) 2, h2q,
              Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_left_comm]; rfl,
        Int.add_mul_emod_self_right, h0]
    exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h⟩
  · rw [show x - 1 = 0 + (x / 2) * 2 by
          rw [Int.zero_add, Int.mul_comm, ← Int.add_sub_cancel (2 * (x / 2)) 1, ← h1, hdm],
        Int.add_mul_emod_self_right, h1]
    exact ⟨fun _ => by decide, fun _ => rfl⟩

theorem u64_lt_pow64 (a : UInt64) : a.toNat < 2^64 := by
  simpa [UInt64.size] using a.toNat_lt_size
private theorem u64_zero_toNat : (0 : UInt64).toNat = 0 := rfl
private theorem u64_one_toNat : (1 : UInt64).toNat = 1 := rfl
private theorem i64_zero_toInt : (0 : Int64).toInt = 0 := rfl
private theorem i64_bounds (a : Int64) : -(2^63 : Int) ≤ a.toInt ∧ a.toInt < (2^63 : Int) :=
  ⟨Int64.le_toInt a, Int64.toInt_lt a⟩
private theorem i64_natAbs_le_pow63 (a : Int64) : a.toInt.natAbs ≤ 2^63 := by
  have h1 : -((2^63 : Nat) : Int) ≤ a.toInt := by rw [Int.natCast_pow]; exact (i64_bounds a).1
  have h2 : a.toInt ≤ ((2^63 : Nat) : Int) := by
    rw [Int.natCast_pow]; exact Int.le_of_lt (i64_bounds a).2
  exact i_natAbs_le_of_bounds h1 h2
private theorem i64_natAbs_le_max_of_nonneg {a : Int64} (h : 0 ≤ a.toInt) :
    a.toInt.natAbs ≤ 2^63 - 1 := by
  have hlt : (a.toInt.natAbs : Int) < ((2^63 : Nat) : Int) := by
    rw [Int.natAbs_of_nonneg h, Int.natCast_pow]; exact (i64_bounds a).2
  exact Nat.le_sub_one_of_lt (Int.ofNat_lt.mp hlt)
theorem u64_add_no_carry {a b : UInt64} (h : a.toNat + b.toNat < 2^64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
theorem u64_sub_no_borrow {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem u64_add_carry (a b : UInt64) :
    (a + b).toNat + (if a + b < a then 1 else 0) * 2^64 = a.toNat + b.toNat := by
  by_cases hsum : a.toNat + b.toNat < 2^64
  · have hadd := u64_add_no_carry hsum
    have hnot : ¬ a + b < a := fun hc =>
      Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp hc) (hadd ▸ Nat.le_add_right a.toNat b.toNat)
    rw [ite_eq_right hnot, Nat.zero_mul, Nat.add_zero, hadd]
  · have hge := Nat.not_lt.mp hsum
    have hsub_lt : a.toNat + b.toNat - 2^64 < 2^64 := Nat.lt_of_add_lt_add_right (n := 2^64)
      (by rw [Nat.sub_add_cancel hge]; exact Nat.add_lt_add (u64_lt_pow64 a) (u64_lt_pow64 b))
    have hadd : (a + b).toNat = a.toNat + b.toNat - 2^64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
    have hltN : (a + b).toNat < a.toNat := by
      rw [hadd]; exact Nat.lt_of_add_lt_add_right (n := 2^64)
        (by rw [Nat.sub_add_cancel hge]; exact Nat.add_lt_add_left (u64_lt_pow64 b) a.toNat)
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hltN), Nat.one_mul, hadd, Nat.sub_add_cancel hge]

theorem u64_sub_borrow (a b : UInt64) :
    (a - b).toNat + b.toNat = a.toNat + (if a < b then 1 else 0) * 2^64 := by
  by_cases hlt : a < b
  · have hle := Nat.le_of_lt (u64_lt_pow64 b)
    have hsub_lt : 2^64 - b.toNat + a.toNat < 2^64 := Nat.lt_of_add_lt_add_right (n := b.toNat)
      (by rw [Nat.add_right_comm, Nat.sub_add_cancel hle]
          exact Nat.add_lt_add_left (UInt64.lt_iff_toNat_lt.mp hlt) (2^64))
    rw [ite_eq_left hlt, Nat.one_mul, UInt64.toNat_sub, Nat.mod_eq_of_lt hsub_lt,
        Nat.add_right_comm, Nat.sub_add_cancel hle, Nat.add_comm]
  · have hle := Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hlt)
    rw [ite_eq_right hlt, Nat.zero_mul, Nat.add_zero, u64_sub_no_borrow hle, Nat.sub_add_cancel hle]

private theorem u64_zero_sub_toNat {x : UInt64} (hx : 0 < x.toNat) :
    ((0 : UInt64) - x).toNat = 2^64 - x.toNat := by
  have h := u64_sub_borrow (0 : UInt64) x
  have hlt : (0 : UInt64) < x := UInt64.lt_iff_toNat_lt.mpr (u64_zero_toNat.symm ▸ hx)
  rw [ite_eq_left hlt, u64_zero_toNat, Nat.zero_add, Nat.one_mul] at h
  exact Nat.eq_sub_of_add_eq h

private theorem u64_zero_sub_sub_one (x : UInt64) :
    ((0 : UInt64) - x - (1 : UInt64)).toNat = 2^64 - 1 - x.toNat := by
  have hx := u64_lt_pow64 x
  by_cases h0 : x.toNat = 0
  · have hx0 : x = 0 := UInt64.toNat_inj.mp h0
    rw [hx0]; rfl
  · have h1 := u64_zero_sub_toNat (Nat.pos_of_ne_zero h0)
    have hge1 : (1 : UInt64).toNat ≤ ((0 : UInt64) - x).toNat := by
      rw [h1, u64_one_toNat]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hx)
    rw [u64_sub_no_borrow hge1, h1, u64_one_toNat, Nat.sub_right_comm]

theorem i64_ofInt_toInt_self (a : Int64) : Int64.ofInt a.toInt = a :=
  Int64.toInt_inj.mp (int64_ofInt_toInt_exact a.le_toInt a.toInt_lt)
theorem i64_lt_zero_iff (a : Int64) : a < 0 ↔ a.toInt < 0 := by
  rw [Int64.lt_iff_toInt_lt]; rfl
private theorem i64_sub_toInt_of_no_ovf {a b : Int64} (h : noInt64SubOverflow a b) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le h.1 h.2
theorem i64_add_toInt_of_no_ovf {a b : Int64} (h : noInt64AddOverflow a b) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le h.1 h.2

private theorem bne_decide_lt_cases (a b : Int) :
    (decide (a < 0) != decide (b < 0)) = true ↔ (a < 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b < 0) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [ha, hb, Int.not_le.mpr ha, Int.not_le.mpr hb]
  · simp [ha, hb, Int.not_lt.mp hb]
  · simp [ha, hb, Int.not_lt.mp ha]
  · simp [ha, hb]
private theorem bne_decide_lt_false_cases (a b : Int) :
    (decide (a < 0) != decide (b < 0)) = false ↔ (a < 0 ∧ b < 0) ∨ (0 ≤ a ∧ 0 ≤ b) := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [ha, hb]
  · simp [ha, hb, Int.not_le.mpr ha]
  · simp [ha, hb, Int.not_le.mpr hb]
  · simp [ha, hb, Int.not_lt.mp ha, Int.not_lt.mp hb]
private theorem int_mul_lt_zero_decide {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (x * y < 0) = (decide (x < 0) != decide (y < 0)) := by
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, bne_decide_lt_cases]
  by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
  · have hp := Int.mul_pos_of_neg_of_neg hx0 hy0
    simp [Int.not_lt.mpr (Int.le_of_lt hp), Int.not_le.mpr hx0, Int.not_le.mpr hy0]
  · have hyP : 0 < y := i_lt_of_le_ne (Int.not_lt.mp hy0) hy.symm
    simp [Int.mul_neg_of_neg_of_pos hx0 hyP, hx0, Int.le_of_lt hyP]
  · have hxP : 0 < x := i_lt_of_le_ne (Int.not_lt.mp hx0) hx.symm
    simp [Int.mul_neg_of_pos_of_neg hxP hy0, hy0, Int.le_of_lt hxP]
  · have hxP : 0 < x := i_lt_of_le_ne (Int.not_lt.mp hx0) hx.symm
    have hyP : 0 < y := i_lt_of_le_ne (Int.not_lt.mp hy0) hy.symm
    simp [Int.not_lt.mpr (Int.le_of_lt (Int.mul_pos hxP hyP)), hx0, hy0]

private theorem r_ne_of_gt {a b : Rat} (h : a < b) : b ≠ a := fun heq => Rat.lt_irrefl (heq ▸ h)
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_div_mul_eq (a b c : Rat) : a / b * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]
private theorem r_zero_div (a : Rat) : (0 : Rat) / a = 0 := by rw [Rat.div_def, Rat.zero_mul]
theorem r_div_one (a : Rat) : a / 1 = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
  rw [Rat.div_def, h1, Rat.mul_one]
private theorem r_le_add_of_nonneg_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  simpa [Rat.add_zero] using Rat.add_le_add_left.mpr hb
private theorem r_add_le_of_nonpos_r {a b : Rat} (hb : b ≤ 0) : a + b ≤ a := by
  simpa [Rat.add_zero] using Rat.add_le_add_left.mpr hb
private theorem r_add_div_same {a b c : Rat} (hc : c ≠ 0) : a + b / c = (a * c + b) / c := by
  rw [Rat.div_def (a * c + b), Rat.add_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hc,
      Rat.mul_one, ← Rat.div_def]
private theorem r_div_eq_iff {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (· * (b * d)) h
    rwa [← Rat.mul_assoc, Rat.div_mul_cancel hb, Rat.mul_comm b d,
         ← Rat.mul_assoc, Rat.div_mul_cancel hd] at h1
  · have h1 := congrArg (fun x => x * b⁻¹ * d⁻¹) h
    rwa [Rat.mul_comm a d, Rat.mul_assoc d a b⁻¹, Rat.mul_assoc d (a * b⁻¹) d⁻¹,
         Rat.mul_comm (a * b⁻¹) d⁻¹, ← Rat.mul_assoc d d⁻¹, Rat.mul_inv_cancel _ hd,
         Rat.one_mul, ← Rat.div_def, Rat.mul_assoc c b b⁻¹, Rat.mul_inv_cancel _ hb,
         Rat.mul_one, ← Rat.div_def] at h1
theorem r_div_sub_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h => by
    have h1 := congrArg (· * d⁻¹ * b⁻¹) h
    rw [Rat.zero_mul, Rat.zero_mul, Rat.mul_assoc b d d⁻¹, Rat.mul_inv_cancel _ hd,
        Rat.mul_one, Rat.mul_inv_cancel _ hb] at h1
    exact absurd h1 (by decide)
  have hinv : (b * d)⁻¹ = d⁻¹ * b⁻¹ := by
    have h1 : (b * d) * (d⁻¹ * b⁻¹) = 1 := by
      rw [Rat.mul_assoc b d, ← Rat.mul_assoc d d⁻¹, Rat.mul_inv_cancel _ hd,
          Rat.one_mul, Rat.mul_inv_cancel _ hb]
    have h2 := congrArg ((b * d)⁻¹ * ·) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbd, Rat.one_mul, Rat.mul_one] at h2
    exact h2.symm
  rw [Rat.div_def (a * d - c * b), r_sub_mul, hinv,
      Rat.mul_assoc a d _, ← Rat.mul_assoc d d⁻¹, Rat.mul_inv_cancel _ hd, Rat.one_mul,
      ← Rat.div_def, Rat.mul_comm d⁻¹ b⁻¹, Rat.mul_assoc c b _, ← Rat.mul_assoc b b⁻¹,
      Rat.mul_inv_cancel _ hb, Rat.one_mul, ← Rat.div_def]

/-! ## 1. Bit-exact `Int64` & `Int128Parts` -/

/-- `multiplyInt64Portable` is bit-exact for ALL `Int64 × Int64`, including `INT64_MIN`. -/
theorem multiplyInt64Portable_exact (a b : Int64) :
    (multiplyInt64Portable a b).toInt = a.toInt * b.toInt := by
  unfold multiplyInt64Portable Int128Parts.toInt
  have hprod := multiplyUInt64_exact (i64AbsU64 a) (i64AbsU64 b)
  rw [i64AbsU64_toNat a, i64AbsU64_toNat b] at hprod
  generalize multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b) = prod at hprod ⊢
  have hpLo := u64_lt_pow64 prod.lo
  have h126 : (2^63 : Nat) * 2^63 = 2^62 * 2^64 := (pow2_mul 63 63).trans (pow2_mul 62 64).symm
  have hhi_le62 : prod.hi.toNat ≤ 2^62 := n_le_of_mul_add_le (Nat.two_pow_pos 64)
    (by rw [hprod, ← h126]; exact Nat.mul_le_mul (i64_natAbs_le_pow63 a) (i64_natAbs_le_pow63 b))
  by_cases hneg : ((a < 0) != (b < 0)) = true
  · rw [ite_eq_left hneg]
    have hsign : (a.toInt < 0 ∧ 0 ≤ b.toInt) ∨ (0 ≤ a.toInt ∧ b.toInt < 0) := by
      simp only [i64_lt_zero_iff] at hneg; exact (bne_decide_lt_cases a.toInt b.toInt).mp hneg
    have hmul_neg : a.toInt * b.toInt = -((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [← Int.natAbs_mul]; rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact i_neg_ofNat_eq (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1) h2)
      · exact i_neg_ofNat_eq (Int.mul_nonpos_of_nonneg_of_nonpos h1 (Int.le_of_lt h2))
    have hab_strict : a.toInt.natAbs * b.toInt.natAbs < 2^62 * 2^64 := by
      rw [← h126]; rcases hsign with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (i64_natAbs_le_pow63 a) (i64_natAbs_le_max_of_nonneg h2))
          (Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos 63))
      · exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (i64_natAbs_le_max_of_nonneg h1) (i64_natAbs_le_pow63 b))
          (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 63))
    have hhi_lt62 : prod.hi.toNat < 2^62 := n_lt_of_mul_add_lt (hprod.symm ▸ hab_strict)
    by_cases hlo0 : prod.lo == 0
    · have hloEq : prod.lo = 0 := beq_iff_eq.mp hlo0
      have hloN : prod.lo.toNat = 0 := by rw [hloEq]; rfl
      rw [ite_eq_left hlo0]; dsimp only
      by_cases hhi0 : prod.hi.toNat = 0
      · have hhiEq : prod.hi = 0 := UInt64.toNat_inj.mp hhi0
        rw [hloEq, hhiEq, hmul_neg, ← hprod, hhi0, hloN]; rfl
      · have hsub0 : ((0 : UInt64) - prod.hi - (0 : UInt64)).toNat = 2^64 - prod.hi.toNat := by
          rw [u64_sub_no_borrow (Nat.zero_le _), u64_zero_toNat, Nat.sub_zero,
              u64_zero_sub_toNat (Nat.pos_of_ne_zero hhi0)]
        have hge63 : 2^63 ≤ 2^64 - prod.hi.toNat := Nat.le_sub_of_add_le
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hhi_lt62) (2^63)) (by decide))
        have hhiI : ((0 : UInt64) - prod.hi - (0 : UInt64)).toInt64.toInt =
            -(prod.hi.toNat : Int) := by
          rw [uint64_toInt64_toInt, hsub0, ite_eq_right (Nat.not_lt.mpr hge63),
              Int.ofNat_sub (Nat.le_of_lt (u64_lt_pow64 prod.hi)), i_cast_pow2 64,
              Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm ((2 : Int)^64),
              Int.add_assoc, Int.add_right_neg, Int.add_zero]
        rw [hloEq, hhiI, show ((0 : UInt64) - (0 : UInt64)).toNat = 0 from rfl, Int.natCast_zero,
            Int.add_zero, hmul_neg, ← hprod, hloN, Nat.add_zero, Int.natCast_mul, Int.neg_mul,
            i_cast_pow2 64]
    · have hloPos : 0 < prod.lo.toNat :=
        Nat.pos_of_ne_zero fun h => hlo0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
      rw [ite_eq_right hlo0]; dsimp only
      have hge63 : 2^63 ≤ 2^64 - 1 - prod.hi.toNat := Nat.le_sub_of_add_le
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hhi_lt62) (2^63)) (by decide))
      have hhiI : ((0 : UInt64) - prod.hi - (1 : UInt64)).toInt64.toInt =
          -(prod.hi.toNat : Int) - 1 := by
        rw [uint64_toInt64_toInt, u64_zero_sub_sub_one prod.hi, ite_eq_right (Nat.not_lt.mpr hge63),
            Int.ofNat_sub (Nat.le_trans (Nat.le_of_lt hhi_lt62) (by decide)),
            Int.ofNat_sub (by decide : 1 ≤ 2^64), i_cast_pow2 64, Int.natCast_one,
            Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
            Int.add_right_comm ((2 : Int)^64), Int.add_comm (-(prod.hi.toNat : Int)),
            ← Int.add_assoc ((2 : Int)^64), Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
      rw [hhiI, u64_zero_sub_toNat hloPos, Int.ofNat_sub (Nat.le_of_lt hpLo), i_cast_pow2 64,
          hmul_neg, ← hprod, Int.natCast_add, Int.natCast_mul, i_cast_pow2 64, Int.neg_add,
          Int.sub_mul, Int.one_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_assoc, ← Int.add_assoc (-(2^64 : Int)), Int.add_left_neg, Int.zero_add]
  · rw [ite_eq_right hneg]; dsimp only
    have hsign : (a.toInt < 0 ∧ b.toInt < 0) ∨ (0 ≤ a.toInt ∧ 0 ≤ b.toInt) := by
      simp only [i64_lt_zero_iff] at hneg
      exact (bne_decide_lt_false_cases a.toInt b.toInt).mp (Bool.eq_false_iff.mpr hneg)
    have hmul_pos : a.toInt * b.toInt = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [← Int.natAbs_mul]; rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact i_ofNat_eq (Int.le_of_lt (Int.mul_pos_of_neg_of_neg h1 h2))
      · exact i_ofNat_eq (Int.mul_nonneg h1 h2)
    rw [uint64_toInt64_toInt, ite_eq_left (Nat.lt_of_le_of_lt hhi_le62 (by decide)), hmul_pos,
        ← hprod, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl

private theorem i128_diff_pos {hi1 hi2 : Int} {lo1 lo2 : UInt64} (h : hi2 < hi1) :
    0 < (hi1 * 2^64 + (lo1.toNat : Int)) - (hi2 * 2^64 + (lo2.toNat : Int)) := by
  have h2 : (2^64 : Int) ≤ (hi1 - hi2) * 2^64 := by
    have := Int.mul_le_mul_of_nonneg_right (Int.sub_pos.mpr h) (by decide : (0 : Int) ≤ 2^64)
    rwa [Int.zero_add, Int.one_mul] at this
  have hlo : (lo2.toNat : Int) < (2^64 : Int) := by
    rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 lo2)
  rw [show (hi1 * 2^64 + (lo1.toNat : Int)) - (hi2 * 2^64 + (lo2.toNat : Int)) =
        ((hi1 - hi2) * 2^64 - (lo2.toNat : Int)) + (lo1.toNat : Int) by
        rw [Int.sub_mul, Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.add_assoc, Int.add_left_comm (lo1.toNat : Int), ← Int.add_assoc,
            Int.add_assoc (hi1 * 2^64 + -(hi2 * 2^64)), Int.add_comm (lo1.toNat : Int),
            ← Int.add_assoc]]
  exact Int.lt_of_lt_of_le (Int.sub_pos.mpr (Int.lt_of_lt_of_le hlo h2))
    (by simpa [Int.add_zero] using Int.add_le_add_left (Int.natCast_nonneg lo1.toNat) _)

/-- `compareProductsI64` equals exact `triSign (a * b - c * d)` for ALL `Int64`. -/
theorem compareProductsI64_exact (a b c d : Int64) :
    compareProductsI64 a b c d = triSign (a.toInt * b.toInt - c.toInt * d.toInt) := by
  unfold compareProductsI64
  have hab := multiplyInt64Portable_exact a b; have hcd := multiplyInt64Portable_exact c d
  unfold Int128Parts.toInt at hab hcd
  generalize multiplyInt64Portable a b = ab at hab ⊢
  generalize multiplyInt64Portable c d = cd at hcd ⊢; rw [← hab, ← hcd]
  by_cases hgt : ab.hi > cd.hi
  · rw [ite_eq_left hgt, triSign_pos (i128_diff_pos (Int64.lt_iff_toInt_lt.mp hgt))]
  · rw [ite_eq_right hgt]; by_cases hlt : ab.hi < cd.hi
    · have hpos := i128_diff_pos (lo1 := cd.lo) (lo2 := ab.lo) (Int64.lt_iff_toInt_lt.mp hlt)
      rw [ite_eq_left hlt, triSign_of_neg (by rw [← Int.neg_sub]; exact Int.neg_neg_of_pos hpos)]
    · rw [ite_eq_right hlt]
      have hhiEq := Int.le_antisymm (Int.not_lt.mp (mt Int64.lt_iff_toInt_lt.mpr hgt))
        (Int.not_lt.mp (mt Int64.lt_iff_toInt_lt.mpr hlt))
      rw [hhiEq, Int.add_sub_add_left]
      by_cases hloGt : ab.lo > cd.lo
      · rw [ite_eq_left hloGt,
            triSign_pos (Int.sub_pos.mpr (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp hloGt)))]
      · rw [ite_eq_right hloGt]; by_cases hloLt : ab.lo < cd.lo
        · rw [ite_eq_left hloLt,
              triSign_of_neg (i_sub_neg (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp hloLt)))]
        · have hloEq := Nat.le_antisymm (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hloGt))
            (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hloLt))
          rw [ite_eq_right hloLt, hloEq, Int.sub_self, triSign_zero]

/-- Subtracting any two `ValidCoord` `Int64` values never overflows and is exact. -/
theorem validCoord_sub_exact {a b : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) :
    noInt64SubOverflow a b ∧ (a - b).toInt = a.toInt - b.toInt := by
  have hno : noInt64SubOverflow a b := by
    unfold noInt64SubOverflow ValidCoord MIN_COORD MAX_COORD at *
    rw [Int.sub_eq_add_neg]
    exact ⟨Int.le_trans (by decide) (Int.add_le_add ha.1 (Int.neg_le_neg hb.2)),
           Int.lt_of_le_of_lt (Int.add_le_add ha.2 (Int.neg_le_neg hb.1)) (by decide)⟩
  exact ⟨hno, i64_sub_toInt_of_no_ovf hno⟩

/-- Adding any two `ValidCoord` `Int64` values never overflows and is exact. -/
theorem validCoord_add_exact {a b : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) :
    noInt64AddOverflow a b ∧ (a + b).toInt = a.toInt + b.toInt := by
  have hno : noInt64AddOverflow a b := by
    unfold noInt64AddOverflow ValidCoord MIN_COORD MAX_COORD at *
    exact ⟨Int.le_trans (by decide) (Int.add_le_add ha.1 hb.1),
           Int.lt_of_le_of_lt (Int.add_le_add ha.2 hb.2) (by decide)⟩
  exact ⟨hno, i64_add_toInt_of_no_ovf hno⟩

/-- `crossProductSignI64` has zero signed `Int64` overflow and equals exact `triSign cross2`. -/
theorem crossProductSignI64_exact_no_overflow (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    crossProductSignI64 p1 p2 p3 =
      triSign (cross2 p1.toPoint64 p2.toPoint64 p3.toPoint64) := by
  have ⟨hx1, hx1e⟩ := validCoord_sub_exact h2.1 h1.1
  have ⟨hy2, hy2e⟩ := validCoord_sub_exact h3.2 h2.2
  have ⟨hy1, hy1e⟩ := validCoord_sub_exact h2.2 h1.2
  have ⟨hx2, hx2e⟩ := validCoord_sub_exact h3.1 h2.1
  refine ⟨hx1, hy2, hy1, hx2, ?_⟩
  unfold crossProductSignI64 cross2 PointI64.toPoint64
  rw [compareProductsI64_exact, hx1e, hy2e, hy1e, hx2e]

/-- `dotProductSignI64` has zero signed `Int64` overflow and equals exact `triSign dot2`. -/
theorem dotProductSignI64_exact_no_overflow (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.x p2.x ∧
    noInt64SubOverflow p1.y p2.y ∧ noInt64SubOverflow p3.y p2.y ∧
    dotProductSignI64 p1 p2 p3 =
      triSign ((p2.x.toInt - p1.x.toInt) * (p3.x.toInt - p2.x.toInt) +
               (p2.y.toInt - p1.y.toInt) * (p3.y.toInt - p2.y.toInt)) := by
  have ⟨hx1, hx1e⟩ := validCoord_sub_exact h2.1 h1.1
  have ⟨hx2, hx2e⟩ := validCoord_sub_exact h3.1 h2.1
  have ⟨hy1, hy1e⟩ := validCoord_sub_exact h1.2 h2.2
  have ⟨hy2, hy2e⟩ := validCoord_sub_exact h3.2 h2.2
  refine ⟨hx1, hx2, hy1, hy2, ?_⟩
  unfold dotProductSignI64
  rw [compareProductsI64_exact, hx1e, hx2e, hy1e, hy2e,
      ← Int.neg_sub p2.y.toInt p1.y.toInt, Int.neg_mul, Int.sub_neg]

/-- `isCollinearI64` has zero signed `Int64` overflow and matches exact collinearity. -/
theorem isCollinearI64_exact_no_overflow (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    (isCollinearI64 p1 p2 p3 = true ↔
      cross2 p1.toPoint64 p2.toPoint64 p3.toPoint64 = 0) := by
  have ⟨hx1, hy2, hy1, hx2, hcp⟩ := crossProductSignI64_exact_no_overflow p1 p2 p3 h1 h2 h3
  refine ⟨hx1, hy2, hy1, hx2, ?_⟩
  unfold isCollinearI64; rw [hcp, beq_iff_eq]; exact triSign_eq_zero_iff

/-- `segmentsIntersectI64` has zero overflow and matches exact `SegsIntersectSpecQ`. -/
theorem segmentsIntersectI64_exact_no_overflow (a b c d : PointI64) (inclusive : Bool)
    (ha : ValidI64 a) (hb : ValidI64 b) (hc : ValidI64 c) (hd : ValidI64 d) :
    segmentsIntersectI64 a b c d inclusive = true ↔
      SegsIntersectSpecQ a.toPoint64 b.toPoint64 c.toPoint64 d.toPoint64 inclusive := by
  rw [← segmentsIntersect_iff_exact]
  have h1 := (crossProductSignI64_exact_no_overflow a b c ha hb hc).2.2.2.2
  have h2 := (crossProductSignI64_exact_no_overflow a b d ha hb hd).2.2.2.2
  have h3 := (crossProductSignI64_exact_no_overflow c d a hc hd ha).2.2.2.2
  have h4 := (crossProductSignI64_exact_no_overflow c d b hc hd hb).2.2.2.2
  rw [← crossProductSign64_exact] at h1 h2 h3 h4
  unfold segmentsIntersectI64 segmentsIntersect; rw [h1, h2, h3, h4]

private theorem i64_beq_eq (a b : Int64) : (a == b) = (a.toInt == b.toInt) := by
  by_cases h : a = b
  · rw [h]; simp
  · exact (beq_false_of_ne h).trans (beq_false_of_ne (fun h' => h (Int64.toInt_inj.mp h'))).symm
private theorem i64_lt_decide_eq (a b : Int64) : decide (a < b) = decide (a.toInt < b.toInt) :=
  Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt)

private theorem findFirstNotYI64Loop_eq (pt : PointI64) (poly : Array PointI64) (rem : Nat) :
    ∀ i, findFirstNotYI64Loop pt poly rem i =
      findFirstNotY64Loop pt.toPoint64 (poly.map PointI64.toPoint64) rem i := by
  induction rem with
  | zero => intro _; simp [findFirstNotYI64Loop, findFirstNotY64Loop]
  | succ rem ih =>
    intro i; unfold findFirstNotYI64Loop findFirstNotY64Loop; simp only [Array.size_map]
    by_cases h : i < poly.size
    · simp only [h, ↓reduceDIte, Array.getElem_map]
      rw [show (poly[i].y == pt.y) = ((poly[i].toPoint64).y == pt.toPoint64.y) from
        i64_beq_eq poly[i].y pt.y]
      by_cases he : ((poly[i].toPoint64).y == pt.toPoint64.y) = true
      · rw [ite_eq_left he, ite_eq_left he]; exact ih (i + 1)
      · rw [ite_eq_right he, ite_eq_right he]
    · simp [h]

private theorem findFirstNotYI64_eq (pt : PointI64) (poly : Array PointI64) (i : Nat) :
    findFirstNotYI64 pt poly i = findFirstNotY64 pt.toPoint64 (poly.map PointI64.toPoint64) i := by
  unfold findFirstNotYI64 findFirstNotY64; rw [Array.size_map]
  exact findFirstNotYI64Loop_eq pt poly (poly.size - i) i

theorem array_getBang_map_toPoint64 (poly : Array PointI64) (idx : Nat)
    (hidx : idx < poly.size) :
    (poly.map PointI64.toPoint64)[idx]! = (poly[idx]!).toPoint64 := by
  rw [getElem!_pos poly idx hidx,
      getElem!_pos (poly.map PointI64.toPoint64) idx (by simpa), Array.getElem_map]

theorem array_getBang_valid (poly : Array PointI64)
    (hpoly : ∀ p ∈ poly, ValidI64 p) (idx : Nat) (hidx : idx < poly.size) :
    ValidI64 poly[idx]! := by
  rw [getElem!_pos poly idx hidx]; exact hpoly poly[idx] (Array.getElem_mem hidx)

private theorem findFirstNotY64Loop_le (pt : Point64) (p : Path64) (rem : Nat) :
    ∀ i, findFirstNotY64Loop pt p rem i ≤ p.size := by
  induction rem with
  | zero => intro _; exact Nat.le_refl _
  | succ rem ih =>
    intro i; unfold findFirstNotY64Loop; by_cases h : i < p.size
    · simp only [h, ↓reduceDIte]; by_cases he : (p[i].y == pt.y) = true
      · rw [ite_eq_left he]; exact ih (i + 1)
      · rw [ite_eq_right he]; exact Nat.le_of_lt h
    · simp [h]

private theorem findFirstNotY64_le (pt : Point64) (p : Path64) (i : Nat) :
    findFirstNotY64 pt p i ≤ p.size := findFirstNotY64Loop_le pt p (p.size - i) i

private theorem pipScan_step_eq (prev curr pt : PointI64) (isAbove val : Bool)
    (k1 k2 : Bool → Bool → Option PointInPolygonResult × Bool × Bool)
    (hk : ∀ a b, k1 a b = k2 a b)
    (hcp : crossProductSignI64 prev curr pt =
      crossProductSign64 prev.toPoint64 curr.toPoint64 pt.toPoint64) :
    (if (isAbove && decide (curr.y < pt.y)) || (!isAbove && decide (curr.y > pt.y)) then
      k1 isAbove val
     else if curr.y == pt.y then
       let onHorz := curr.y == prev.y && (decide (pt.x < prev.x) != decide (pt.x < curr.x))
       if curr.x == pt.x || onHorz then (some .isOn, isAbove, val) else k1 isAbove val
     else if decide (pt.x < curr.x) && decide (pt.x < prev.x) then k1 (!isAbove) val
     else if decide (pt.x > prev.x) && decide (pt.x > curr.x) then k1 (!isAbove) (!val)
     else
       let d := crossProductSignI64 prev curr pt
       if d == 0 then (some .isOn, isAbove, val)
       else k1 (!isAbove) (if decide (d < 0) == isAbove then !val else val)) =
    (if (isAbove && decide (curr.toPoint64.y < pt.toPoint64.y)) ||
        (!isAbove && decide (curr.toPoint64.y > pt.toPoint64.y)) then k2 isAbove val
     else if curr.toPoint64.y == pt.toPoint64.y then
       let onHorz := curr.toPoint64.y == prev.toPoint64.y &&
         (decide (pt.toPoint64.x < prev.toPoint64.x) != decide (pt.toPoint64.x < curr.toPoint64.x))
       if curr.toPoint64.x == pt.toPoint64.x || onHorz then (some .isOn, isAbove, val)
       else k2 isAbove val
     else if decide (pt.toPoint64.x < curr.toPoint64.x) &&
         decide (pt.toPoint64.x < prev.toPoint64.x) then k2 (!isAbove) val
     else if decide (pt.toPoint64.x > prev.toPoint64.x) &&
         decide (pt.toPoint64.x > curr.toPoint64.x) then k2 (!isAbove) (!val)
     else
       let d := crossProductSign64 prev.toPoint64 curr.toPoint64 pt.toPoint64
       if d == 0 then (some .isOn, isAbove, val)
       else k2 (!isAbove) (if decide (d < 0) == isAbove then !val else val)) := by
  have hx : ∀ p : PointI64, p.toPoint64.x = p.x.toInt := fun _ => rfl
  have hy : ∀ p : PointI64, p.toPoint64.y = p.y.toInt := fun _ => rfl
  have hfn : k1 = k2 := funext fun a => funext fun b => hk a b
  subst hfn; dsimp only; rw [hcp]
  simp only [gt_iff_lt, hx, hy, i64_lt_decide_eq, i64_beq_eq]

private theorem pipScanI64_eq (pt : PointI64) (poly : Array PointI64) (first : Nat)
    (hn : 0 < poly.size) (hpt : ValidI64 pt) (hpoly : ∀ p ∈ poly, ValidI64 p)
    (rem : Nat) (isAbove val : Bool) :
    pipScanI64 pt poly first rem isAbove val =
      pipScan64 pt.toPoint64 (poly.map PointI64.toPoint64) first rem isAbove val := by
  induction rem generalizing isAbove val with
  | zero => rfl
  | succ r ih =>
    unfold pipScanI64 pipScan64
    simp only [Array.size_map]
    let n := poly.size; let step := (n - 1) - (r + 1)
    have hci : (first + 1 + step) % n < n := Nat.mod_lt _ hn
    have hpi : (first + step) % n < n := Nat.mod_lt _ hn
    rw [array_getBang_map_toPoint64 poly _ hci, array_getBang_map_toPoint64 poly _ hpi]
    have hcp := (crossProductSignI64_exact_no_overflow
      poly[(first + step) % n]! poly[(first + 1 + step) % n]! pt
      (array_getBang_valid poly hpoly _ hpi) (array_getBang_valid poly hpoly _ hci) hpt).2.2.2.2
    rw [← crossProductSign64_exact] at hcp
    exact pipScan_step_eq _ _ pt isAbove val _ _ ih hcp

/-- `pointInPolygonI64` has zero `Int64` overflow and equals exact `pointInPolygon64`. -/
theorem pointInPolygonI64_exact_no_overflow (pt : PointI64) (poly : Array PointI64)
    (hpt : ValidI64 pt) (hpoly : ∀ p ∈ poly, ValidI64 p) :
    pointInPolygonI64 pt poly =
      pointInPolygon64 pt.toPoint64 (poly.map PointI64.toPoint64) := by
  unfold pointInPolygonI64 pointInPolygon64; simp only [Array.size_map]
  by_cases hn : poly.size < 3
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < poly.size := Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.not_lt.mp hn)
    rw [findFirstNotYI64_eq]
    generalize hf : findFirstNotY64 pt.toPoint64 (poly.map PointI64.toPoint64) 0 = first
    by_cases hfe : (first == poly.size) = true
    · simp [hfe]
    · simp only [hfe, Bool.false_eq_true, ↓reduceIte]
      have hflt : first < poly.size := by
        have h1 := findFirstNotY64_le pt.toPoint64 (poly.map PointI64.toPoint64) 0
        rw [hf, Array.size_map] at h1
        exact Nat.lt_of_le_of_ne h1 (fun h => hfe (beq_iff_eq.mpr h))
      have hmod : (first + poly.size - 1) % poly.size < poly.size := Nat.mod_lt _ hpos
      rw [array_getBang_map_toPoint64 poly first hflt,
          array_getBang_map_toPoint64 poly _ hmod,
          show decide (poly[first]!.y < pt.y) =
            decide ((poly[first]!.toPoint64).y < pt.toPoint64.y) from
            i64_lt_decide_eq poly[first]!.y pt.y,
          pipScanI64_eq pt poly first hpos hpt hpoly]
      have hfv := array_getBang_valid poly hpoly first hflt
      have hpv := array_getBang_valid poly hpoly _ hmod
      have hcp := (crossProductSignI64_exact_no_overflow
        poly[(first + poly.size - 1) % poly.size]! poly[first]! pt hpv hfv hpt).2.2.2.2
      rw [← crossProductSign64_exact] at hcp; rw [hcp]; rfl

/-! ## 2. Exact `SignedInt128`, `UInt192`, and `RoundDivExact` -/

theorem u128_add_exact (alo ahi blo bhi : UInt64)
    (h : (ahi.toNat * 2^64 + alo.toNat) + (bhi.toNat * 2^64 + blo.toNat) < 2^128) :
    let lo := alo + blo
    let hi := ahi + bhi + (if lo < alo then (1 : UInt64) else 0)
    hi.toNat * 2^64 + lo.toNat =
      (ahi.toNat * 2^64 + alo.toNat) + (bhi.toNat * 2^64 + blo.toNat) := by
  let c : Nat := if alo + blo < alo then 1 else 0
  have hsum : (ahi.toNat + bhi.toNat + c) * 2^64 + (alo + blo).toNat =
      (ahi.toNat * 2^64 + alo.toNat) + (bhi.toNat * 2^64 + blo.toNat) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (ahi.toNat * 2^64 + bhi.toNat * 2^64),
        Nat.add_comm (c * 2^64), u64_add_carry alo blo, Nat.add_assoc (ahi.toNat * 2^64),
        Nat.add_left_comm (bhi.toNat * 2^64) alo.toNat, ← Nat.add_assoc (ahi.toNat * 2^64)]
  have hlt : ahi.toNat + bhi.toNat + c < 2^64 :=
    n_lt_of_mul_add_lt ((show (2^128 : Nat) = 2^64 * 2^64 by rw [pow2_mul]) ▸ hsum.symm ▸ h)
  have hlt1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ c) hlt
  have hcU : (if alo + blo < alo then (1 : UInt64) else 0).toNat = c := by
    dsimp only [c]; by_cases hc : alo + blo < alo <;> simp [hc]
  dsimp only
  rw [u64_add_no_carry (by rw [u64_add_no_carry hlt1, hcU]; exact hlt), u64_add_no_carry hlt1, hcU]
  exact hsum

private theorem u128_sub_exact (alo ahi blo bhi : UInt64)
    (h : bhi.toNat * 2^64 + blo.toNat ≤ ahi.toNat * 2^64 + alo.toNat) :
    let lo := alo - blo
    let hi := ahi - bhi - (if alo < blo then (1 : UInt64) else 0)
    hi.toNat * 2^64 + lo.toNat =
      (ahi.toNat * 2^64 + alo.toNat) - (bhi.toNat * 2^64 + blo.toNat) := by
  let b : Nat := if alo < blo then 1 else 0
  have hgeHi : bhi.toNat + b ≤ ahi.toNat := by
    dsimp only [b]; by_cases hc : alo < blo
    · rw [ite_eq_left hc]; exact Nat.le_of_not_lt fun hlt => Nat.not_le.mpr
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2^64) (Nat.le_of_lt_succ hlt))
          (UInt64.lt_iff_toNat_lt.mp hc)) h
    · rw [ite_eq_right hc, Nat.add_zero]; exact Nat.le_of_not_lt fun hlt =>
        Nat.not_le.mpr (Nat.lt_of_lt_of_le (n_mul_add_lt hlt (u64_lt_pow64 alo))
          (Nat.le_add_right _ _)) h
  have hge1 := Nat.le_trans (Nat.le_add_right _ b) hgeHi
  have hbU : (if alo < blo then (1 : UInt64) else 0).toNat = b := by
    dsimp only [b]; by_cases hc : alo < blo <;> simp [hc]
  have hge2 : b ≤ (ahi - bhi).toNat := by
    rw [u64_sub_no_borrow hge1]; exact Nat.le_sub_of_add_le' hgeHi
  dsimp only; rw [u64_sub_no_borrow (hbU.symm ▸ hge2), u64_sub_no_borrow hge1, hbU]
  apply Nat.eq_sub_of_add_eq
  have hsumHi : ahi.toNat - bhi.toNat - b + bhi.toNat + b = ahi.toNat := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_sub_of_add_le' hgeHi),
        Nat.sub_add_cancel hge1]
  rw [Nat.add_assoc, Nat.add_left_comm (alo - blo).toNat, ← Nat.add_assoc, ← Nat.add_mul,
      u64_sub_borrow alo blo, Nat.add_comm alo.toNat, ← Nat.add_assoc, ← Nat.add_mul, hsumHi]

/-- `mulSigned64` computes the exact signed 128-bit product in canonical sign-magnitude form. -/
theorem mulSigned64_exact (a b : Int64) :
    let r := mulSigned64 a b
    r.toInt = a.toInt * b.toInt ∧
    r.magNat = (a.toInt * b.toInt).natAbs ∧
    (r.sign = -1 ∨ r.sign = 0 ∨ r.sign = 1) ∧
    (r.sign = 0 ↔ r.magNat = 0) := by
  unfold mulSigned64 SignedInt128.toInt SignedInt128.magNat
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte]
    have hab0 : a.toInt * b.toInt = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hz; rcases hz with rfl | rfl <;> simp
    simp [hab0]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have ha0 : a.toInt ≠ 0 := fun h =>
      hz (Bool.or_eq_true _ _ |>.mpr (Or.inl (beq_iff_eq.mpr (Int64.toInt_inj.mp h))))
    have hb0 : b.toInt ≠ 0 := fun h =>
      hz (Bool.or_eq_true _ _ |>.mpr (Or.inr (beq_iff_eq.mpr (Int64.toInt_inj.mp h))))
    have hprod := multiplyUInt64_exact (i64AbsU64 a) (i64AbsU64 b)
    rw [i64AbsU64_toNat a, i64AbsU64_toNat b, ← Int.natAbs_mul] at hprod
    have hmagNe := Nat.ne_of_gt (Int.natAbs_pos.mpr (Int.mul_ne_zero ha0 hb0))
    by_cases hneg : ((a < 0) != (b < 0)) = true
    · simp only [hneg, ↓reduceIte]; rw [hprod]
      have hlt : a.toInt * b.toInt < 0 := by
        simp only [i64_lt_zero_iff] at hneg
        rw [← int_mul_lt_zero_decide ha0 hb0] at hneg; exact of_decide_eq_true hneg
      exact ⟨by rw [Int.neg_mul, Int.one_mul, ← i_neg_ofNat_eq (Int.le_of_lt hlt)], rfl,
        Or.inl trivial, ⟨fun h => absurd h i_neg_one_ne_zero, fun h => absurd h hmagNe⟩⟩
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]; rw [hprod]
      have hge : 0 ≤ a.toInt * b.toInt := by
        simp only [i64_lt_zero_iff] at hneg; rw [← int_mul_lt_zero_decide ha0 hb0] at hneg
        exact Int.not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hneg))
      exact ⟨by rw [Int.one_mul, ← i_ofNat_eq hge], rfl,
        Or.inr (Or.inr trivial), ⟨fun h => absurd h i_one_ne_zero, fun h => absurd h hmagNe⟩⟩

private theorem cmpUInt128_exact (alo ahi blo bhi : UInt64) :
    cmpUInt128 alo ahi blo bhi =
      triSign ((ahi.toNat : Int) * 2^64 + (alo.toNat : Int) -
               ((bhi.toNat : Int) * 2^64 + (blo.toNat : Int))) := by
  unfold cmpUInt128; by_cases hhi : (ahi != bhi) = true
  · rw [ite_eq_left hhi]
    have hne : ahi.toNat ≠ bhi.toNat := fun h => (bne_iff_ne.mp hhi) (UInt64.toNat_inj.mp h)
    by_cases hlt : ahi < bhi
    · have hpos := i128_diff_pos (lo1 := blo) (lo2 := alo)
        (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp hlt))
      rw [ite_eq_left hlt, triSign_of_neg (by rw [← Int.neg_sub]; exact Int.neg_neg_of_pos hpos)]
    · have hgt := Nat.lt_of_le_of_ne (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hlt)) hne.symm
      rw [ite_eq_right hlt, triSign_pos (i128_diff_pos (Int.ofNat_lt.mpr hgt))]
  · have heq : ahi.toNat = bhi.toNat :=
      congrArg UInt64.toNat (Classical.byContradiction fun h => hhi (bne_iff_ne.mpr h))
    rw [ite_eq_right hhi, heq, Int.add_sub_add_left]
    by_cases hlo : (alo != blo) = true
    · rw [ite_eq_left hlo]
      have hne : alo.toNat ≠ blo.toNat := fun h => (bne_iff_ne.mp hlo) (UInt64.toNat_inj.mp h)
      by_cases hlt : alo < blo
      · rw [ite_eq_left hlt,
            triSign_of_neg (i_sub_neg (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp hlt)))]
      · have hgt := Nat.lt_of_le_of_ne (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hlt)) hne.symm
        rw [ite_eq_right hlt, triSign_pos (Int.sub_pos.mpr (Int.ofNat_lt.mpr hgt))]
    · have heqLo : alo.toNat = blo.toNat :=
        congrArg UInt64.toNat (Classical.byContradiction fun h => hlo (bne_iff_ne.mpr h))
      rw [ite_eq_right hlo, heqLo, Int.sub_self, triSign_zero]

theorem cmpUInt128_eq_triSign_mag (a b : SignedInt128) :
    cmpUInt128 a.lo a.hi b.lo b.hi = triSign ((a.magNat : Int) - (b.magNat : Int)) := by
  rw [cmpUInt128_exact]; unfold SignedInt128.magNat; simp [Int.natCast_add, Int.natCast_mul]

/-- `subSigned128` is exact and preserves canonical form whenever `a.magNat + b.magNat < 2^128`. -/
theorem subSigned128_exact (a b : SignedInt128)
    (haS : a.sign = -1 ∨ a.sign = 0 ∨ a.sign = 1)
    (haZ : a.sign = 0 ↔ a.magNat = 0)
    (hbS : b.sign = -1 ∨ b.sign = 0 ∨ b.sign = 1)
    (hbZ : b.sign = 0 ↔ b.magNat = 0)
    (hbound : a.magNat + b.magNat < 2^128) :
    let r := subSigned128 a b
    r.toInt = a.toInt - b.toInt ∧
    r.magNat = (a.toInt - b.toInt).natAbs ∧
    (r.sign = -1 ∨ r.sign = 0 ∨ r.sign = 1) ∧
    (r.sign = 0 ↔ r.magNat = 0) := by
  have hpack : ∀ (r : SignedInt128), r.toInt = a.toInt - b.toInt →
      (r.sign = -1 ∨ r.sign = 0 ∨ r.sign = 1) → (r.sign = 0 ↔ r.magNat = 0) →
      r.toInt = a.toInt - b.toInt ∧ r.magNat = (a.toInt - b.toInt).natAbs ∧
      (r.sign = -1 ∨ r.sign = 0 ∨ r.sign = 1) ∧ (r.sign = 0 ↔ r.magNat = 0) := by
    intro r hto hs hz; refine ⟨hto, ?_, hs, hz⟩; rw [← hto]; unfold SignedInt128.toInt
    rcases hs with h | h | h
    · rw [h]; simp
    · rw [h, hz.mp h]; simp
    · rw [h]; simp
  dsimp only; generalize hrG : subSigned128 a b = r; unfold subSigned128 at hrG
  by_cases hb0 : (b.sign == 0) = true
  · rw [ite_eq_left hb0] at hrG; subst hrG
    have hbI : b.toInt = 0 := by unfold SignedInt128.toInt; rw [beq_iff_eq.mp hb0]; simp
    exact hpack a (by rw [hbI, Int.sub_zero]) haS haZ
  · have hbsNe : b.sign ≠ 0 := fun h => hb0 (beq_iff_eq.mpr h)
    rw [ite_eq_right hb0] at hrG
    by_cases ha0 : (a.sign == 0) = true
    · rw [ite_eq_left ha0] at hrG; subst hrG
      have haI : a.toInt = 0 := by unfold SignedInt128.toInt; rw [beq_iff_eq.mp ha0]; simp
      refine hpack _ ?_ (by dsimp only; rcases hbS with h | h | h <;> rw [h] <;> decide)
        ⟨fun h => hbZ.mp (i_neg_eq_zero h), fun h => by rw [hbZ.mpr h]; rfl⟩
      rw [haI, Int.zero_sub]; unfold SignedInt128.toInt SignedInt128.magNat; exact Int.neg_mul _ _
    · have hasNe : a.sign ≠ 0 := fun h => ha0 (beq_iff_eq.mpr h)
      have hamPos : 0 < a.magNat := Nat.pos_of_ne_zero (fun h => hasNe (haZ.mpr h))
      rw [ite_eq_right ha0] at hrG
      by_cases hdiff : (a.sign != b.sign) = true
      · have hne : a.sign ≠ b.sign := bne_iff_ne.mp hdiff
        rw [ite_eq_left hdiff] at hrG; subst hrG
        have hmag : ({ lo := a.lo + b.lo,
                       hi := a.hi + b.hi + (if a.lo + b.lo < a.lo then 1 else 0),
                       sign := a.sign } : SignedInt128).magNat = a.magNat + b.magNat :=
          u128_add_exact a.lo a.hi b.lo b.hi hbound
        have hbs_eq : b.sign = -a.sign := by
          rcases haS with ha | ha | ha
          · rcases hbS with hb | hb | hb
            · exact absurd (ha.trans hb.symm) hne
            · exact absurd hb hbsNe
            · rw [ha, hb]; rfl
          · exact absurd ha hasNe
          · rcases hbS with hb | hb | hb
            · rw [ha, hb]
            · exact absurd hb hbsNe
            · exact absurd (ha.trans hb.symm) hne
        refine hpack _ ?_ haS (by
          rw [hmag]; exact ⟨fun h => absurd h hasNe,
            fun h => absurd h (Nat.ne_of_gt (Nat.add_pos_left hamPos _))⟩)
        unfold SignedInt128.toInt
        rw [hmag, hbs_eq, Int.natCast_add, Int.mul_add, Int.neg_mul, Int.sub_neg]
      · have hsame : a.sign = b.sign :=
          Classical.byContradiction fun h => hdiff (bne_iff_ne.mpr h)
        rw [ite_eq_right hdiff] at hrG; have hcmp := cmpUInt128_eq_triSign_mag a b
        by_cases hc0 : (cmpUInt128 a.lo a.hi b.lo b.hi == 0) = true
        · rw [ite_eq_left hc0] at hrG; subst hrG
          have heq := Int.ofNat.inj (i_eq_of_sub_eq_zero (triSign_eq_zero_iff.mp
            (hcmp ▸ beq_iff_eq.mp hc0)))
          have h0I : a.toInt - b.toInt = 0 := by
            unfold SignedInt128.toInt; rw [hsame, heq, Int.sub_self]
          rw [h0I]; unfold SignedInt128.toInt SignedInt128.magNat; simp
        · rw [ite_eq_right hc0] at hrG
          have hcNe : cmpUInt128 a.lo a.hi b.lo b.hi ≠ 0 := fun h => hc0 (beq_iff_eq.mpr h)
          by_cases hcGt : cmpUInt128 a.lo a.hi b.lo b.hi > 0
          · rw [ite_eq_left hcGt] at hrG; subst hrG
            have hgt := Int.ofNat_lt.mp (Int.sub_pos.mp (triSign_pos_iff.mp (hcmp ▸ hcGt)))
            have hmag : ({ lo := a.lo - b.lo,
                           hi := a.hi - b.hi - (if a.lo < b.lo then 1 else 0),
                           sign := a.sign } : SignedInt128).magNat = a.magNat - b.magNat :=
              u128_sub_exact a.lo a.hi b.lo b.hi (Nat.le_of_lt hgt)
            refine hpack _ ?_ haS (by
              rw [hmag]; exact ⟨fun h => absurd h hasNe,
                fun h => absurd h (Nat.ne_of_gt (Nat.sub_pos_of_lt hgt))⟩)
            unfold SignedInt128.toInt
            rw [hmag, hsame, Int.ofNat_sub (Nat.le_of_lt hgt), Int.mul_sub]
          · rw [ite_eq_right hcGt] at hrG; subst hrG
            have hlt : a.magNat < b.magNat := by
              rw [hcmp] at hcGt hcNe
              have hneg := i_lt_of_le_ne (Int.not_lt.mp fun h => hcGt (triSign_pos_iff.mpr h))
                (fun h => hcNe (triSign_eq_zero_iff.mpr h))
              exact Int.ofNat_lt.mp
                (Int.sub_pos.mp (by rw [← Int.neg_sub]; exact Int.neg_pos_of_neg hneg))
            have hmag : ({ lo := b.lo - a.lo,
                           hi := b.hi - a.hi - (if b.lo < a.lo then 1 else 0),
                           sign := -a.sign } : SignedInt128).magNat = b.magNat - a.magNat :=
              u128_sub_exact b.lo b.hi a.lo a.hi (Nat.le_of_lt hlt)
            refine hpack _ ?_ (by dsimp only; rcases haS with h | h | h <;> rw [h] <;> decide) (by
              rw [hmag]; exact ⟨fun h => absurd (i_neg_eq_zero h) hasNe,
                fun h => absurd h (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))⟩)
            unfold SignedInt128.toInt
            rw [hmag, hsame, Int.ofNat_sub (Nat.le_of_lt hlt), Int.neg_mul, Int.mul_sub,
                Int.neg_sub]

/-- `mul128x64` computes the exact 192-bit unsigned product `(hi * 2^64 + lo) * k`. -/
theorem mul128x64_exact (lo hi k : UInt64) :
    (mul128x64 lo hi k).toNat = (hi.toNat * 2^64 + lo.toNat) * k.toNat := by
  unfold mul128x64 UInt192.toNat
  have hp0 := multiplyUInt64_exact lo k; have hp1 := multiplyUInt64_exact hi k
  generalize multiplyUInt64 lo k = p0 at hp0 ⊢; generalize multiplyUInt64 hi k = p1 at hp1 ⊢
  have hp1_hi_lt : p1.hi.toNat < 2^64 - 1 := n_lt_of_mul_add_lt (hp1.symm ▸ Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_sub_one_of_lt (u64_lt_pow64 hi))
      (Nat.le_sub_one_of_lt (u64_lt_pow64 k)))
    (Nat.mul_lt_mul_of_pos_left (by decide) (by decide)))
  let c : Nat := if p0.hi + p1.lo < p0.hi then 1 else 0
  have hcU : (if p0.hi + p1.lo < p0.hi then (1 : UInt64) else 0).toNat = c := by
    dsimp only [c]; by_cases h : p0.hi + p1.lo < p0.hi <;> simp [h]
  have hcLe : c ≤ 1 := by
    dsimp only [c]; by_cases h : p0.hi + p1.lo < p0.hi
    · rw [ite_eq_left h]; exact Nat.le_refl 1
    · rw [ite_eq_right h]; exact Nat.zero_le 1
  have hw2_lt : p1.hi.toNat + c < 2^64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_sub_one_of_lt hp1_hi_lt) c)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcLe _) (by decide))
  dsimp only
  rw [u64_add_no_carry (hcU.symm ▸ hw2_lt), hcU,
      show (2^128 : Nat) = 2^64 * 2^64 by rw [pow2_mul],
      Nat.add_mul, ← Nat.mul_assoc c, Nat.add_assoc (p1.hi.toNat * _),
      Nat.add_comm (c * 2^64 * 2^64), ← Nat.add_mul, u64_add_carry p0.hi p1.lo, ← Nat.mul_assoc,
      Nat.add_mul p0.hi.toNat, Nat.add_comm (p0.hi.toNat * 2^64),
      ← Nat.add_assoc (p1.hi.toNat * 2^64 * 2^64), Nat.add_assoc _ (p0.hi.toNat * 2^64),
      ← Nat.add_mul, hp1, hp0, Nat.add_mul, Nat.mul_right_comm]

/-- Exact characterization of `roundEvenRat (N / D)` for any positive integer denominator `D`. -/
theorem roundEvenRat_div_eq (N D : Int) (hD : 0 < D) :
    let fl := N / D
    let r := N % D
    roundEvenRat ((N : Rat) / (D : Rat)) =
      if 2 * r < D then fl
      else if 2 * r > D then fl + 1
      else if fl % 2 == 0 then fl
      else fl + 1 := by
  generalize hq : (N : Rat) / (D : Rat) = q; unfold roundEvenRat
  have hqden : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have hq_eq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have := Rat.mkRat_self q; rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at this; exact this.symm
  have hcross : N * (q.den : Int) = q.num * D := by
    have h1 := (r_div_eq_iff (r_ne_of_gt (Rat.intCast_pos.mpr hD))
      (r_ne_of_gt (Rat.intCast_pos.mpr hqden))).mp (hq.trans hq_eq)
    rw [← Rat.intCast_mul, ← Rat.intCast_mul] at h1; exact Rat.intCast_inj.mp h1
  have hdm1 := Int.mul_ediv_add_emod N D
  have hdm2 := Int.mul_ediv_add_emod q.num (q.den : Int)
  have hr1_ge := Int.emod_nonneg N (Int.ne_of_gt hD); have hr1_lt := Int.emod_lt_of_pos N hD
  have hr2_ge := Int.emod_nonneg q.num (Int.ne_of_gt hqden)
  have hr2_lt := Int.emod_lt_of_pos q.num hqden
  have hfl_eq : q.num / (q.den : Int) = N / D := by
    have hdiff : D * (q.den : Int) * (N / D - q.num / (q.den : Int)) =
        (q.num % (q.den : Int)) * D - (N % D) * (q.den : Int) := by
      have hL : D * (q.den : Int) * (N / D) = (N - N % D) * (q.den : Int) := by
        rw [Int.mul_right_comm, ← Int.add_sub_cancel (D * (N / D)) (N % D), hdm1]
      have hR : D * (q.den : Int) * (q.num / (q.den : Int)) =
          (q.num - q.num % (q.den : Int)) * D := by
        rw [Int.mul_assoc, Int.mul_comm D,
            ← Int.add_sub_cancel ((q.den : Int) * _) (q.num % _), hdm2]
      rw [Int.mul_sub, hL, hR, Int.sub_mul, Int.sub_mul, hcross, Int.sub_eq_add_neg,
          Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
          Int.add_comm (-(q.num * D)), ← Int.add_assoc, Int.add_assoc (q.num * D),
          Int.add_right_comm (q.num * D), Int.add_right_neg, Int.zero_add, Int.add_comm,
          ← Int.sub_eq_add_neg]
    have hDQ_pos := Int.mul_pos hD hqden
    have hhi : (q.num % (q.den : Int)) * D - (N % D) * (q.den : Int) < D * (q.den : Int) := by
      have h1 := Int.mul_lt_mul_of_pos_right hr2_lt hD; rw [Int.mul_comm (q.den : Int) D] at h1
      have h2 := Int.neg_nonpos_of_nonneg (Int.mul_nonneg hr1_ge (Int.le_of_lt hqden))
      have h3 : (q.num % (q.den : Int)) * D - (N % D) * (q.den : Int) ≤
          (q.num % (q.den : Int)) * D := by
        rw [Int.sub_eq_add_neg]; simpa [Int.add_zero] using Int.add_le_add_left h2 _
      exact Int.lt_of_le_of_lt h3 h1
    have hlo : -(D * (q.den : Int)) < (q.num % (q.den : Int)) * D - (N % D) * (q.den : Int) := by
      have h1 := Int.neg_lt_neg (Int.mul_lt_mul_of_pos_right hr1_lt hqden)
      have h2 := Int.mul_nonneg hr2_ge (Int.le_of_lt hD)
      have h3 : -((N % D) * (q.den : Int)) ≤
          (q.num % (q.den : Int)) * D - (N % D) * (q.den : Int) := by
        rw [Int.sub_eq_add_neg, Int.add_comm]; simpa [Int.add_zero] using Int.add_le_add_left h2 _
      exact Int.lt_of_lt_of_le h1 h3
    have hle0 : N / D - q.num / (q.den : Int) ≤ 0 := by
      have hnot : ¬ (1 ≤ N / D - q.num / (q.den : Int)) := fun h => by
        have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hDQ_pos)
        rw [Int.mul_one, hdiff] at hm; exact Int.not_le.mpr hhi hm
      have h := Int.lt_iff_add_one_le.mp (Int.not_le.mp hnot)
      rw [← Int.zero_add 1] at h; exact Int.le_of_add_le_add_right h
    have hge0 : 0 ≤ N / D - q.num / (q.den : Int) := by
      have hnot : ¬ (N / D - q.num / (q.den : Int) ≤ -1) := fun h => by
        have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hDQ_pos)
        rw [Int.mul_neg, Int.mul_one, hdiff] at hm; exact Int.not_le.mpr hlo hm
      have h := Int.lt_iff_add_one_le.mp (Int.not_le.mp hnot); rwa [Int.add_left_neg] at h
    exact (i_eq_of_sub_eq_zero (Int.le_antisymm hle0 hge0)).symm
  have hrem_cross : (q.num % (q.den : Int)) * D = (N % D) * (q.den : Int) := by
    rw [hfl_eq] at hdm2
    have h1 := congrArg (· * (q.den : Int)) hdm1; have h2 := congrArg (· * D) hdm2
    rw [Int.add_mul, Int.mul_right_comm] at h1
    rw [Int.add_mul, Int.mul_right_comm, Int.mul_comm (q.den : Int) D] at h2
    exact Int.add_left_cancel (by rw [h2, ← hcross, ← h1] :
      D * (q.den : Int) * (N / D) + (q.num % (q.den : Int)) * D =
        D * (q.den : Int) * (N / D) + (N % D) * (q.den : Int))
  have hlt_mul : ∀ x y : Int, 0 < y → (x * y < 0 ↔ x < 0) := fun x y hy =>
    ⟨fun h => Int.not_le.mp fun hge => Int.not_le.mpr h (Int.mul_nonneg hge (Int.le_of_lt hy)),
     fun h => Int.mul_neg_of_neg_of_pos h hy⟩
  have hsub_lt : ∀ u v : Int, u < v ↔ u - v < 0 := fun u v =>
    ⟨i_sub_neg, fun h => Int.sub_pos.mp (by rw [← Int.neg_sub]; exact Int.neg_pos_of_neg h)⟩
  have h1iff : 2 * (q.num % (q.den : Int)) < (q.den : Int) ↔ 2 * (N % D) < D := by
    have h1 : (2 * (q.num % (q.den : Int)) - (q.den : Int)) * D =
        (2 * (N % D) - D) * (q.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, hrem_cross, Int.mul_assoc, Int.mul_comm D]
    rw [hsub_lt (2 * (q.num % (q.den : Int))), hsub_lt (2 * (N % D)),
        ← hlt_mul _ D hD, h1, hlt_mul _ (q.den : Int) hqden]
  have h2iff : 2 * (q.num % (q.den : Int)) > (q.den : Int) ↔ 2 * (N % D) > D := by
    have h1 : ((q.den : Int) - 2 * (q.num % (q.den : Int))) * D =
        (D - 2 * (N % D)) * (q.den : Int) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, hrem_cross, Int.mul_assoc, Int.mul_comm D]
    rw [gt_iff_lt, gt_iff_lt, hsub_lt (q.den : Int), hsub_lt D,
        ← hlt_mul _ D hD, h1, hlt_mul _ (q.den : Int) hqden]
  dsimp only; rw [hfl_eq]
  by_cases h1 : 2 * (N % D) < D
  · rw [ite_eq_left h1, ite_eq_left (h1iff.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right fun c => h1 (h1iff.mp c)]
    by_cases h2 : 2 * (N % D) > D
    · rw [ite_eq_left h2, ite_eq_left (h2iff.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right fun c => h2 (h2iff.mp c)]

private theorem roundDivCore_neg_pos (base : Int) (q0 rm denNat : Nat) (hrem_lt : rm < denNat) :
    let qFin := if 2 * rm < denNat then q0 else if 2 * rm > denNat then q0 + 1
      else if (base + -(q0 : Int)) % 2 == 0 then q0 else q0 + 1
    let fl := base - (q0 : Int) - 1; let r' : Int := ((denNat - rm : Nat) : Int)
    base + -(qFin : Int) =
      if 2 * r' < (denNat : Int) then fl else if 2 * r' > (denNat : Int) then fl + 1
      else if fl % 2 == 0 then fl else fl + 1 := by
  have h2sub : 2 * ((denNat - rm : Nat) : Int) = 2 * (denNat : Int) - 2 * (rm : Int) := by
    rw [Int.ofNat_sub (Nat.le_of_lt hrem_lt), Int.mul_sub]
  have h2d : 2 * (denNat : Int) - (denNat : Int) = (denNat : Int) := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_sub_cancel]
  have hgt_of_lt : 2 * rm < denNat → (denNat : Int) < 2 * ((denNat - rm : Nat) : Int) := fun h => by
    rw [h2sub]
    have hI : 2 * (rm : Int) < (denNat : Int) := Int.ofNat_lt.mpr h
    have h1 := Int.add_lt_add_left (Int.neg_lt_neg hI) (2 * (denNat : Int))
    rwa [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, h2d] at h1
  have hlt_of_gt : denNat < 2 * rm → 2 * ((denNat - rm : Nat) : Int) < (denNat : Int) := fun h => by
    rw [h2sub]
    have hI : (denNat : Int) < 2 * (rm : Int) := Int.ofNat_lt.mpr h
    have h1 := Int.add_lt_add_left (Int.neg_lt_neg hI) (2 * (denNat : Int))
    rwa [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, h2d] at h1
  dsimp only
  by_cases h1 : 2 * rm < denNat
  · have hgt' := hgt_of_lt h1
    rw [ite_eq_left h1, ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hgt')), ite_eq_left hgt',
        Int.sub_add_cancel, Int.sub_eq_add_neg]
  · rw [ite_eq_right h1]; by_cases h2 : 2 * rm > denNat
    · rw [ite_eq_left h2, ite_eq_left (hlt_of_gt h2), Int.natCast_add, Int.neg_add,
          Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]; rfl
    · have heq := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      have h2eq : 2 * ((denNat - rm : Nat) : Int) = (denNat : Int) := by
        rw [h2sub, show (2 : Int) * (rm : Int) = (denNat : Int) by rw [← heq]; rfl, h2d]
      rw [ite_eq_right h2, h2eq, ite_eq_right (Int.lt_irrefl _), ite_eq_right (Int.lt_irrefl _),
          Int.sub_eq_add_neg (a := base) (b := (q0 : Int))]
      by_cases hev : ((base + -(q0 : Int)) % 2 == 0) = true
      · have h2m : ((base + -(q0 : Int) - 1) % 2 == 0) = false :=
          beq_false_of_ne fun h => (i_emod2_sub1_iff _).mp h (beq_iff_eq.mp hev)
        rw [ite_eq_left hev, h2m, ite_eq_right Bool.false_ne_true, Int.sub_add_cancel]
      · have h2m : ((base + -(q0 : Int) - 1) % 2 == 0) = true :=
          beq_iff_eq.mpr ((i_emod2_sub1_iff _).mpr fun h => hev (beq_iff_eq.mpr h))
        rw [ite_eq_right hev, ite_eq_left h2m, Int.natCast_add, Int.neg_add,
            Int.sub_eq_add_neg, Int.add_assoc]; rfl

private theorem roundDivCore_eq_roundEvenRat (base : Int) (prodNat denNat : Nat) (neg : Bool)
    (hden : 0 < denNat) :
    let q0 := prodNat / denNat; let rem := prodNat % denNat
    let qFin := if 2 * rem < denNat then q0 else if 2 * rem > denNat then q0 + 1
      else if (base + (if neg then -(q0 : Int) else (q0 : Int))) % 2 == 0 then q0 else q0 + 1
    base + (if neg then -(qFin : Int) else (qFin : Int)) =
      roundEvenRat ((base : Rat) +
        ((if neg then -(prodNat : Int) else (prodNat : Int)) : Rat) / ((denNat : Int) : Rat)) := by
  have hD : (0 : Int) < (denNat : Int) := Int.natCast_pos.mpr hden
  have hDneI := Int.ne_of_gt hD; have hDne := r_ne_of_gt (Rat.intCast_pos.mpr hD)
  have hcomb : ∀ s : Int, (base : Rat) + (s : Rat) / ((denNat : Int) : Rat) =
      ((base * (denNat : Int) + s : Int) : Rat) / ((denNat : Int) : Rat) := fun s => by
    rw [r_add_div_same hDne, Rat.intCast_add, Rat.intCast_mul]
  have hdmI : ((prodNat / denNat : Nat) : Int) * (denNat : Int) +
      ((prodNat % denNat : Nat) : Int) = (prodNat : Int) := by
    rw [Int.mul_comm, ← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod prodNat denNat]
  have hrem_lt : prodNat % denNat < denNat := Nat.mod_lt prodNat hden
  let q0 := prodNat / denNat; let rm := prodNat % denNat
  cases neg
  · change base + ((if 2 * rm < denNat then q0 else if 2 * rm > denNat then q0 + 1
      else if (base + (q0 : Int)) % 2 == 0 then q0 else q0 + 1 : Nat) : Int) =
      roundEvenRat ((base : Rat) + ((prodNat : Int) : Rat) / ((denNat : Int) : Rat))
    rw [hcomb (prodNat : Int), roundEvenRat_div_eq _ _ hD]
    have hdecomp : base * (denNat : Int) + (prodNat : Int) =
        (rm : Int) + (base + (q0 : Int)) * (denNat : Int) := by
      rw [Int.add_mul, Int.add_comm (rm : Int), Int.add_assoc, hdmI]
    have hrGe := Int.natCast_nonneg rm; have hrLt := Int.ofNat_lt.mpr hrem_lt
    rw [show (base * (denNat : Int) + (prodNat : Int)) / (denNat : Int) = base + (q0 : Int) by
          rw [hdecomp, Int.add_mul_ediv_right _ _ hDneI,
              Int.ediv_eq_zero_of_lt hrGe hrLt, Int.zero_add],
        show (base * (denNat : Int) + (prodNat : Int)) % (denNat : Int) = (rm : Int) by
          rw [hdecomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hrGe hrLt]]
    have hltIff : 2 * (rm : Int) < (denNat : Int) ↔ 2 * rm < denNat := Int.ofNat_lt
    have hgtIff : (denNat : Int) < 2 * (rm : Int) ↔ denNat < 2 * rm := Int.ofNat_lt
    by_cases h1 : 2 * rm < denNat
    · rw [ite_eq_left h1, ite_eq_left (hltIff.mpr h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hltIff.mp h1)]
      by_cases h2 : 2 * rm > denNat
      · rw [ite_eq_left h2, ite_eq_left (hgtIff.mpr h2), Int.natCast_add, Int.add_assoc]; rfl
      · rw [ite_eq_right h2, ite_eq_right (mt hgtIff.mp h2)]
        by_cases hev : ((base + (q0 : Int)) % 2 == 0) = true
        · rw [ite_eq_left hev, ite_eq_left hev]
        · rw [ite_eq_right hev, ite_eq_right hev, Int.natCast_add, Int.add_assoc]; rfl
  · change base + -((if 2 * rm < denNat then q0 else if 2 * rm > denNat then q0 + 1
      else if (base + -(q0 : Int)) % 2 == 0 then q0 else q0 + 1 : Nat) : Int) =
      roundEvenRat ((base : Rat) + (-(prodNat : Int) : Rat) / ((denNat : Int) : Rat))
    have hcombN : (base : Rat) + (-(prodNat : Int) : Rat) / ((denNat : Int) : Rat) =
        ((base * (denNat : Int) + -(prodNat : Int) : Int) : Rat) / ((denNat : Int) : Rat) := by
      simpa [Rat.intCast_neg] using hcomb (-(prodNat : Int))
    rw [hcombN, roundEvenRat_div_eq _ _ hD]
    change (q0 : Int) * (denNat : Int) + (rm : Int) = (prodNat : Int) at hdmI
    by_cases hr0 : rm = 0
    · have hdecomp : base * (denNat : Int) + -(prodNat : Int) =
          (base - (q0 : Int)) * (denNat : Int) := by
        rw [← hdmI, hr0, Int.natCast_zero, Int.add_zero, Int.sub_mul, Int.sub_eq_add_neg]
      rw [hdecomp, Int.mul_ediv_cancel _ hDneI, Int.mul_emod_left, hr0,
          Nat.mul_zero, Int.mul_zero, ite_eq_left hden, ite_eq_left hD, Int.sub_eq_add_neg]
    · have hrPos := Nat.pos_of_ne_zero hr0
      have hdecomp : base * (denNat : Int) + -(prodNat : Int) =
          ((denNat - rm : Nat) : Int) + (base - (q0 : Int) - 1) * (denNat : Int) := by
        rw [← hdmI, Int.ofNat_sub (Nat.le_of_lt hrem_lt), Int.sub_mul, Int.sub_mul, Int.one_mul,
            Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.add_comm ((denNat : Int) + _), Int.add_assoc (base * _ + _),
            ← Int.add_assoc (-(denNat : Int)), Int.add_left_neg, Int.zero_add, Int.add_assoc]
      have hrGe := Int.natCast_nonneg (denNat - rm)
      have hrLt := Int.ofNat_lt.mpr (Nat.sub_lt hden hrPos)
      rw [show (base * (denNat : Int) + -(prodNat : Int)) / (denNat : Int) =
            base - (q0 : Int) - 1 by
            rw [hdecomp, Int.add_mul_ediv_right _ _ hDneI,
                Int.ediv_eq_zero_of_lt hrGe hrLt, Int.zero_add],
          show (base * (denNat : Int) + -(prodNat : Int)) % (denNat : Int) =
            ((denNat - rm : Nat) : Int) by
            rw [hdecomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hrGe hrLt]]
      exact roundDivCore_neg_pos base q0 rm denNat hrem_lt

theorem rat_le_iff_int' {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) ↔ a * d ≤ c * b := by
  have hdbQ : (0 : Rat) < ((d * b : Int) : Rat) := Rat.intCast_pos.mpr (Int.mul_pos hd hb)
  have hsub : (c : Rat) / (d : Rat) - (a : Rat) / (b : Rat) =
      ((c * b - a * d : Int) : Rat) / ((d * b : Int) : Rat) := by
    rw [r_div_sub_div (r_ne_of_gt (Rat.intCast_pos.mpr hd)) (r_ne_of_gt (Rat.intCast_pos.mpr hb)),
        Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]
  rw [Rat.le_iff_sub_nonneg, hsub]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmul := Rat.mul_nonneg h (Rat.le_of_lt hdbQ)
    rw [Rat.div_mul_cancel (r_ne_of_gt hdbQ)] at hmul
    exact Int.sub_nonneg.mp (Rat.intCast_nonneg.mp hmul)
  · rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr h))
      (Rat.le_of_lt (Rat.inv_pos.mpr hdbQ))

private theorem i_min_of_le {a b : Int} (h : a ≤ b) : min a b = a := ite_eq_left h
private theorem i_max_of_le {a b : Int} (h : a ≤ b) : max a b = b := ite_eq_left h
private theorem i_min_of_gt {a b : Int} (h : b < a) : min a b = b := ite_eq_right (Int.not_le.mpr h)
private theorem i_max_of_gt {a b : Int} (h : b < a) : max a b = a := ite_eq_right (Int.not_le.mpr h)

private theorem lerp_rat_box (base delta : Int) (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((min base (base + delta) : Int) : Rat) ≤ (base : Rat) + t * (delta : Rat) ∧
    (base : Rat) + t * (delta : Rat) ≤ ((max base (base + delta) : Int) : Rat) := by
  have h1mt : (0 : Rat) ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
  by_cases hd0 : 0 ≤ delta
  · have hle : base ≤ base + delta := by simpa [Int.add_zero] using Int.add_le_add_left hd0 base
    rw [i_min_of_le hle, i_max_of_le hle, Rat.intCast_add]
    have hdQ : (0 : Rat) ≤ (delta : Rat) := Rat.intCast_nonneg.mpr hd0
    refine ⟨r_le_add_of_nonneg_r (Rat.mul_nonneg ht0 hdQ), ?_⟩
    have hm := Rat.mul_nonneg h1mt hdQ; rw [r_sub_mul, Rat.one_mul] at hm
    exact Rat.add_le_add_left.mpr ((Rat.le_iff_sub_nonneg _ _).mpr hm)
  · have hdN : delta < 0 := Int.not_le.mp hd0
    have hgt : base + delta < base := by simpa [Int.add_zero] using Int.add_lt_add_left hdN base
    rw [i_min_of_gt hgt, i_max_of_gt hgt, Rat.intCast_add]
    have hnd : (0 : Rat) ≤ -(delta : Rat) := by
      rw [← Rat.intCast_neg]
      exact Rat.intCast_nonneg.mpr (Int.neg_nonneg_of_nonpos (Int.le_of_lt hdN))
    have h1 := Rat.mul_nonneg h1mt hnd
    rw [r_sub_mul, Rat.one_mul, Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg,
        Rat.add_comm, ← Rat.sub_eq_add_neg] at h1
    have h2 := Rat.mul_nonneg ht0 hnd; rw [Rat.mul_neg] at h2
    have hhi : t * (delta : Rat) ≤ 0 := by
      have := Rat.neg_le_neg h2; rwa [Rat.neg_neg, Rat.neg_zero] at this
    exact ⟨Rat.add_le_add_left.mpr ((Rat.le_iff_sub_nonneg _ _).mpr h1), r_add_le_of_nonpos_r hhi⟩

private theorem validCoord_between {lo hi x : Int} (hlo : ValidCoord lo) (hhi : ValidCoord hi)
    (h1 : min lo hi ≤ x) (h2 : x ≤ max lo hi) : ValidCoord x := by
  by_cases h : lo ≤ hi
  · rw [i_min_of_le h] at h1; rw [i_max_of_le h] at h2
    exact ⟨Int.le_trans hlo.1 h1, Int.le_trans h2 hhi.2⟩
  · have hgt := Int.not_le.mp h
    rw [i_min_of_gt hgt] at h1; rw [i_max_of_gt hgt] at h2
    exact ⟨Int.le_trans hhi.1 h1, Int.le_trans h2 hlo.2⟩

private theorem noInt64AddOverflow_of_validCoord_sum {a b : Int64}
    (h : ValidCoord (a.toInt + b.toInt)) : noInt64AddOverflow a b :=
  ⟨Int.le_trans (by decide) h.1, Int.lt_of_le_of_lt h.2 (by decide)⟩

private theorem i64_ofInt_signed_nat {q : Nat} (hq : q ≤ 2^62) (neg : Bool) :
    (Int64.ofInt (if neg then -(q : Int) else (q : Int))).toInt =
      if neg then -(q : Int) else (q : Int) := by
  have hqI : (q : Int) ≤ 2^62 := by rw [← i_cast_pow2 62]; exact Int.ofNat_le.mpr hq
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact int64_ofInt_toInt_exact (Int.le_trans (by decide) (Int.natCast_nonneg q))
      (Int.lt_of_le_of_lt hqI (by decide))
  · simp only [↓reduceIte]
    exact int64_ofInt_toInt_exact (Int.le_trans (by decide) (Int.neg_le_neg hqI))
      (Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg q)) (by decide))

private theorem qFin_le_of_lt {q0 B : Nat} (h : q0 < B) (c1 c2 c3 : Bool) :
    (if c1 then q0 else if c2 then q0 + 1 else if c3 then q0 else q0 + 1) ≤ B := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp [Nat.le_of_lt h, Nat.succ_le_of_lt h]

/--
  `roundDivExact192` is bit-exact against `roundEvenRat`, never overflows `Int64`,
  and keeps `base + off` within `ValidCoord`.
-/
theorem roundDivExact192_exact (base : Int64) (nlo nhi : UInt64) (delta : Int64)
    (dlo dhi : UInt64)
    (hnum_pos : 0 < nhi.toNat * 2^64 + nlo.toNat)
    (hnum_lt : nhi.toNat * 2^64 + nlo.toNat < dhi.toNat * 2^64 + dlo.toNat)
    (hbase : ValidCoord base.toInt)
    (hend : ValidCoord (base.toInt + delta.toInt)) :
    let num : Nat := nhi.toNat * 2^64 + nlo.toNat
    let den : Nat := dhi.toNat * 2^64 + dlo.toNat
    let off := roundDivExact192 base nlo nhi delta dlo dhi
    noInt64AddOverflow base off ∧
    ValidCoord (base + off).toInt ∧
    base.toInt + off.toInt =
      roundEvenRat ((base.toInt : Rat) + (num : Rat) / (den : Rat) * (delta.toInt : Rat)) := by
  dsimp only
  have hdelta_lt : delta.toInt.natAbs < 2^62 := by
    have hd_eq : delta.toInt = (base.toInt + delta.toInt) + -base.toInt := by
      rw [Int.add_comm base.toInt, Int.add_neg_cancel_right]
    refine i_natAbs_lt_of_bounds ?_ ?_
    · rw [hd_eq, Int.natCast_pow]
      exact Int.lt_of_lt_of_le (by decide) (Int.add_le_add hend.1 (Int.neg_le_neg hbase.2))
    · rw [hd_eq, Int.natCast_pow]
      exact Int.lt_of_le_of_lt (Int.add_le_add hend.2 (Int.neg_le_neg hbase.1)) (by decide)
  let num : Nat := nhi.toNat * 2^64 + nlo.toNat; let den : Nat := dhi.toNat * 2^64 + dlo.toNat
  have hden_pos : 0 < den := Nat.lt_trans hnum_pos hnum_lt
  have ht_lo : (0 : Rat) ≤ (num : Rat) / (den : Rat) := by
    change (0 : Rat) ≤ ((num : Int) : Rat) / ((den : Int) : Rat)
    rw [show (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) from (r_div_one 0).symm,
        rat_le_iff_int' (by decide) (Int.natCast_pos.mpr hden_pos), Int.zero_mul, Int.mul_one]
    exact Int.natCast_nonneg num
  have ht_hi : (num : Rat) / (den : Rat) ≤ 1 := by
    change ((num : Int) : Rat) / ((den : Int) : Rat) ≤ 1
    rw [show (1 : Rat) = ((1 : Int) : Rat) / ((1 : Int) : Rat) from (r_div_one 1).symm,
        rat_le_iff_int' (Int.natCast_pos.mpr hden_pos) (by decide), Int.mul_one, Int.one_mul]
    exact Int.ofNat_le.mpr (Nat.le_of_lt hnum_lt)
  have hq_box := lerp_rat_box base.toInt delta.toInt ((num : Rat) / (den : Rat)) ht_lo ht_hi
  have hrb := roundEvenRat_mono_bounds hq_box.1 hq_box.2
  generalize hoffG : roundDivExact192 base nlo nhi delta dlo dhi = off
  unfold roundDivExact192 at hoffG
  by_cases hdz : (delta == 0) = true
  · have hd0 : delta.toInt = 0 := congrArg Int64.toInt (beq_iff_eq.mp hdz)
    rw [ite_eq_left hdz] at hoffG; subst hoffG
    have hno : noInt64AddOverflow base 0 :=
      noInt64AddOverflow_of_validCoord_sum (by rw [i64_zero_toInt, Int.add_zero]; exact hbase)
    exact ⟨hno, by rw [i64_add_toInt_of_no_ovf hno, i64_zero_toInt, Int.add_zero]; exact hbase,
      by rw [i64_zero_toInt, Int.add_zero, hd0, Rat.intCast_zero, Rat.mul_zero, Rat.add_zero,
             roundEvenRat_int]⟩
  · rw [ite_eq_right hdz] at hoffG
    have hden_ne : (den == 0) = false := beq_false_of_ne (Nat.ne_of_gt hden_pos)
    have hprod_eq : (mul128x64 nlo nhi (i64AbsU64 delta)).toNat = num * delta.toInt.natAbs := by
      rw [mul128x64_exact, i64AbsU64_toNat]
    let q0 := num * delta.toInt.natAbs / den; let rem := num * delta.toInt.natAbs % den
    let qFin := if 2 * rem < den then q0 else if 2 * rem > den then q0 + 1
      else if (base.toInt + (if delta < 0 then -(q0 : Int) else (q0 : Int))) % 2 == 0
        then q0 else q0 + 1
    have hoff_eq : off = Int64.ofInt (if delta < 0 then -(qFin : Int) else (qFin : Int)) := by
      rw [← hoffG]; dsimp only
      rw [hprod_eq, show (dhi.toNat * 2^64 + dlo.toNat == 0) = false from hden_ne,
          ite_eq_right Bool.false_ne_true]
    have hdNe : delta.toInt ≠ 0 := fun h =>
      hdz (beq_iff_eq.mpr (Int64.toInt_inj.mp (h.trans i64_zero_toInt.symm)))
    have hq0_lt : q0 < delta.toInt.natAbs :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hnum_lt (Int.natAbs_pos.mpr hdNe))
    have hcore := roundDivCore_eq_roundEvenRat base.toInt (num * delta.toInt.natAbs) den
      (decide (delta < 0)) hden_pos
    have hrat_eq : (if decide (delta < 0) = true
        then -(((num * delta.toInt.natAbs : Nat) : Int) : Rat)
        else (((num * delta.toInt.natAbs : Nat) : Int) : Rat)) / ((den : Int) : Rat) =
        (num : Rat) / (den : Rat) * (delta.toInt : Rat) := by
      have hmul : (if decide (delta < 0) then -((num * delta.toInt.natAbs : Nat) : Int)
          else ((num * delta.toInt.natAbs : Nat) : Int)) = (num : Int) * delta.toInt := by
        by_cases hneg : delta < 0
        · simp only [hneg, decide_true, ↓reduceIte]
          conv => rhs; rw [i_neg_ofNat_eq (Int.le_of_lt ((i64_lt_zero_iff delta).mp hneg))]
          rw [Int.natCast_mul, Int.mul_neg]
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
          conv => rhs; rw [i_ofNat_eq (Int.not_lt.mp (mt (i64_lt_zero_iff delta).mpr hneg))]
          rw [Int.natCast_mul]
      have hmulQ := congrArg (fun x : Int => (x : Rat)) hmul; rw [r_div_mul_eq]
      by_cases hneg : delta < 0
      · simp only [hneg, decide_true, ↓reduceIte, Rat.intCast_neg, Rat.intCast_mul] at hmulQ ⊢
        rw [hmulQ]; rfl
      · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Rat.intCast_mul] at hmulQ ⊢
        rw [hmulQ]; rfl
    have hqFin_le : qFin ≤ delta.toInt.natAbs := by
      simpa only [qFin, decide_eq_true_eq] using qFin_le_of_lt hq0_lt (decide (2 * rem < den))
        (decide (2 * rem > den))
        ((base.toInt + (if delta < 0 then -(q0 : Int) else (q0 : Int))) % 2 == 0)
    have hoff_toInt : off.toInt = if delta < 0 then -(qFin : Int) else (qFin : Int) := by
      rw [hoff_eq]; simpa only [decide_eq_true_eq] using
        i64_ofInt_signed_nat (Nat.le_of_lt (Nat.lt_of_le_of_lt hqFin_le hdelta_lt))
          (decide (delta < 0))
    have heq_main : base.toInt + off.toInt =
        roundEvenRat ((base.toInt : Rat) + (num : Rat) / (den : Rat) * (delta.toInt : Rat)) := by
      rw [hoff_toInt]; rw [← hrat_eq]; simpa only [qFin, q0, rem, decide_eq_true_eq] using hcore
    have hvalid_sum : ValidCoord (base.toInt + off.toInt) := by
      rw [heq_main]; exact validCoord_between hbase hend hrb.1 hrb.2
    have hno := noInt64AddOverflow_of_validCoord_sum hvalid_sum
    exact ⟨hno, by rw [i64_add_toInt_of_no_ovf hno]; exact hvalid_sum, heq_main⟩

private theorem signed_natAbs_cross (x c : Int) :
    (if (decide (x < 0) != decide (c < 0)) then -(x.natAbs : Int) else (x.natAbs : Int)) * c =
      x * (c.natAbs : Int) := by
  by_cases hx : x < 0 <;> by_cases hc : c < 0
  · simp only [hx, hc, decide_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx),
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hc), Int.neg_mul, Int.mul_neg]
  · simp only [hx, hc, decide_true, decide_false, Bool.true_bne, Bool.not_false, ↓reduceIte]
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hx), Int.neg_neg,
        Int.natAbs_of_nonneg (Int.not_lt.mp hc)]
  · simp only [hx, hc, decide_true, decide_false, Bool.false_bne, ↓reduceIte]
    rw [Int.natAbs_of_nonneg (Int.not_lt.mp hx),
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hc), Int.neg_mul, Int.mul_neg]
  · simp only [hx, hc, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [Int.natAbs_of_nonneg (Int.not_lt.mp hx), Int.natAbs_of_nonneg (Int.not_lt.mp hc)]

/--
  `roundDivExact128By64` is bit-exact against `roundEvenRat` whenever `c ≠ 0` and
  `|a * b / c| < 2^62`, with zero `Int64` overflow.
-/
theorem roundDivExact128By64_exact (base a b c : Int64)
    (hc_pos : 0 < c.toInt.natAbs)
    (hquot : (a.toInt * b.toInt).natAbs < 2^62 * c.toInt.natAbs) :
    let off := roundDivExact128By64 base a b c
    off.toInt.natAbs ≤ 2^62 ∧
    (ValidCoord base.toInt → noInt64AddOverflow base off) ∧
    base.toInt + off.toInt =
      roundEvenRat ((base.toInt : Rat) + ((a.toInt * b.toInt : Int) : Rat) / (c.toInt : Rat)) := by
  dsimp only; generalize hoffG : roundDivExact128By64 base a b c = off
  unfold roundDivExact128By64 at hoffG
  have hcNeI : c.toInt ≠ 0 := Int.natAbs_pos.mp hc_pos
  by_cases hz : (a == 0 || b == 0 || c == 0) = true
  · rw [ite_eq_left hz] at hoffG; subst hoffG
    have hcNe : c ≠ 0 := fun h => hcNeI (congrArg Int64.toInt h)
    have hab0 : a.toInt * b.toInt = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with (rfl | rfl) | rfl
      · simp
      · simp
      · exact absurd rfl hcNe
    refine ⟨by rw [i64_zero_toInt]; exact Nat.zero_le _, fun hbase => ?_, ?_⟩
    · exact noInt64AddOverflow_of_validCoord_sum (by rw [i64_zero_toInt, Int.add_zero]; exact hbase)
    · rw [i64_zero_toInt, Int.add_zero, hab0, Rat.intCast_zero, r_zero_div, Rat.add_zero,
          roundEvenRat_int]
  · rw [ite_eq_right hz] at hoffG
    have ha0 : a.toInt ≠ 0 := fun h =>
      hz (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr
        (Or.inl (beq_iff_eq.mpr (Int64.toInt_inj.mp (h.trans i64_zero_toInt.symm)))))))
    have hb0 : b.toInt ≠ 0 := fun h =>
      hz (Bool.or_eq_true _ _ |>.mpr (Or.inl (Bool.or_eq_true _ _ |>.mpr
        (Or.inr (beq_iff_eq.mpr (Int64.toInt_inj.mp (h.trans i64_zero_toInt.symm)))))))
    have hprod := multiplyUInt64_exact (i64AbsU64 a) (i64AbsU64 b)
    rw [i64AbsU64_toNat a, i64AbsU64_toNat b, ← Int.natAbs_mul] at hprod
    let ucNat := c.toInt.natAbs
    let q0 := (a.toInt * b.toInt).natAbs / ucNat; let rem := (a.toInt * b.toInt).natAbs % ucNat
    let neg := ((a < 0) != (b < 0)) != (c < 0)
    let qFinA := if 2 * rem > ucNat then q0 + 1
      else if 2 * rem == ucNat then
        if (base.toInt + (if neg then -(q0 : Int) else (q0 : Int))) % 2 != 0 then q0 + 1 else q0
      else q0
    let qFinB := if 2 * rem < ucNat then q0 else if 2 * rem > ucNat then q0 + 1
      else if (base.toInt + (if neg then -(q0 : Int) else (q0 : Int))) % 2 == 0 then q0 else q0 + 1
    have hoff_eq : off = Int64.ofInt (if neg then -(qFinA : Int) else (qFinA : Int)) := by
      rw [← hoffG]; dsimp only; rw [hprod, i64AbsU64_toNat c]
    have hq0_lt : q0 < 2^62 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hquot)
    have hcore := roundDivCore_eq_roundEvenRat base.toInt (a.toInt * b.toInt).natAbs ucNat
      neg hc_pos
    have hneg_eq : neg = (decide (a.toInt * b.toInt < 0) != decide (c.toInt < 0)) := by
      dsimp only [neg]; simp only [i64_lt_zero_iff, ← int_mul_lt_zero_decide ha0 hb0]
    have hrat_eq : (if neg = true then -(((a.toInt * b.toInt).natAbs : Int) : Rat)
        else (((a.toInt * b.toInt).natAbs : Int) : Rat)) / ((ucNat : Int) : Rat) =
        ((a.toInt * b.toInt : Int) : Rat) / (c.toInt : Rat) := by
      have hcNeQ : (c.toInt : Rat) ≠ 0 := fun h => hcNeI (Rat.intCast_inj.mp (by simpa using h))
      have hucNeQ := r_ne_of_gt (Rat.intCast_pos.mpr (Int.natCast_pos.mpr hc_pos))
      have hcross : (if neg then -((a.toInt * b.toInt).natAbs : Int)
          else ((a.toInt * b.toInt).natAbs : Int)) * c.toInt =
          (a.toInt * b.toInt) * (ucNat : Int) := by
        rw [hneg_eq]; exact signed_natAbs_cross (a.toInt * b.toInt) c.toInt
      rw [r_div_eq_iff hucNeQ hcNeQ]; have hrat := congrArg (fun x : Int => (x : Rat)) hcross
      cases hneg : neg <;>
        simp only [hneg, Bool.false_eq_true, ↓reduceIte, Rat.intCast_mul, Rat.intCast_neg] at hrat ⊢
      · exact hrat
      · exact hrat
    have hqFin_eq : qFinA = qFinB := by
      dsimp only [qFinA, qFinB]; by_cases hgt : 2 * rem > ucNat
      · rw [ite_eq_left hgt, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hgt)), ite_eq_left hgt]
      · rw [ite_eq_right hgt]; by_cases hlt : 2 * rem < ucNat
        · rw [ite_eq_left hlt, beq_false_of_ne (Nat.ne_of_lt hlt), ite_eq_right Bool.false_ne_true]
        · have heq := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
          rw [ite_eq_right hlt, ite_eq_right hgt, beq_iff_eq.mpr heq, ite_eq_left rfl]
          by_cases hv : ((base.toInt + if neg then -(q0 : Int) else (q0 : Int)) % 2 == 0) = true <;>
            simp [hv, bne]
    have hqFin_le : qFinA ≤ 2^62 := by
      rw [hqFin_eq]; simpa only [qFinB, decide_eq_true_eq] using qFin_le_of_lt hq0_lt
        (decide (2 * rem < ucNat)) (decide (2 * rem > ucNat))
        ((base.toInt + (if neg then -(q0 : Int) else (q0 : Int))) % 2 == 0)
    have hoff_toInt : off.toInt = if neg then -(qFinA : Int) else (qFinA : Int) := by
      rw [hoff_eq]; exact i64_ofInt_signed_nat hqFin_le neg
    have hoff_natAbs : off.toInt.natAbs ≤ 2^62 := by rw [hoff_toInt]; cases neg <;> simp [hqFin_le]
    refine ⟨hoff_natAbs, fun hbase => ?_, ?_⟩
    · have ho := i_bounds_of_natAbs_le hoff_natAbs; rw [Int.natCast_pow] at ho
      exact ⟨Int.le_trans (by decide) (Int.add_le_add hbase.1 ho.1),
             Int.lt_of_le_of_lt (Int.add_le_add hbase.2 ho.2) (by decide)⟩
    · rw [hoff_toInt, hqFin_eq, ← hrat_eq]; exact hcore

theorem validCoord_diff_natAbs_lt {a b : Int}
    (ha : ValidCoord a) (hb : ValidCoord b) : (a - b).natAbs < 2^62 := by
  apply i_natAbs_lt_of_bounds
  · rw [i_cast_pow2 62, Int.sub_eq_add_neg]
    exact Int.lt_of_lt_of_le (by decide) (Int.add_le_add ha.1 (Int.neg_le_neg hb.2))
  · rw [i_cast_pow2 62, Int.sub_eq_add_neg]
    exact Int.lt_of_le_of_lt (Int.add_le_add ha.2 (Int.neg_le_neg hb.1)) (by decide)

theorem validCoord_sub_natAbs_lt {a b : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) : (a - b).toInt.natAbs < 2^62 := by
  rw [(validCoord_sub_exact ha hb).2]; exact validCoord_diff_natAbs_lt ha hb

theorem mul_natAbs_lt_pow124 {x y : Nat} (hx : x < 2^62) (hy : y < 2^62) :
    x * y < 2^124 := by have := Nat.mul_lt_mul'' hx hy; rwa [pow2_mul] at this

theorem add_lt_pow128_of_lt124 {x y : Nat} (hx : x < 2^124) (hy : y < 2^124) :
    x + y < 2^128 :=
  Nat.lt_trans (Nat.add_lt_add hx hy)
    (by rw [pow2_double 124]; exact pow2_lt 125 128 (by decide))

theorem cross2_signed128_exact {a b c d e f g h : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) (hc : ValidCoord c.toInt)
    (hd : ValidCoord d.toInt) (he : ValidCoord e.toInt) (hf : ValidCoord f.toInt)
    (hg : ValidCoord g.toInt) (hh : ValidCoord h.toInt) :
    let s := subSigned128 (mulSigned64 (a - b) (c - d)) (mulSigned64 (e - f) (g - h))
    let v := (a.toInt - b.toInt) * (c.toInt - d.toInt) - (e.toInt - f.toInt) * (g.toInt - h.toInt)
    s.toInt = v ∧ s.magNat = v.natAbs ∧
    (s.sign = -1 ∨ s.sign = 0 ∨ s.sign = 1) ∧ (s.sign = 0 ↔ s.magNat = 0) := by
  have hp1 := mulSigned64_exact (a - b) (c - d); have hp2 := mulSigned64_exact (e - f) (g - h)
  have hl1 : (mulSigned64 (a - b) (c - d)).magNat < 2^124 := by
    rw [hp1.2.1, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt ha hb) (validCoord_sub_natAbs_lt hc hd)
  have hl2 : (mulSigned64 (e - f) (g - h)).magNat < 2^124 := by
    rw [hp2.2.1, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt he hf) (validCoord_sub_natAbs_lt hg hh)
  have hs := subSigned128_exact _ _ hp1.2.2.1 hp1.2.2.2 hp2.2.2.1 hp2.2.2.2
    (add_lt_pow128_of_lt124 hl1 hl2)
  have hv : (mulSigned64 (a - b) (c - d)).toInt - (mulSigned64 (e - f) (g - h)).toInt =
      (a.toInt - b.toInt) * (c.toInt - d.toInt) - (e.toInt - f.toInt) * (g.toInt - h.toInt) := by
    rw [hp1.1, hp2.1, (validCoord_sub_exact ha hb).2, (validCoord_sub_exact hc hd).2,
        (validCoord_sub_exact he hf).2, (validCoord_sub_exact hg hh).2]
  exact ⟨hs.1.trans hv, hs.2.1.trans (congrArg Int.natAbs hv), hs.2.2.1, hs.2.2.2⟩

private theorem perpDist_core_iff (cr : SignedInt128) (dx64 dy64 : Int64) (dx dy : Int)
    (hdx : dx64.toInt = dx) (hdy : dy64.toInt = dy)
    (hdxL : dx.natAbs < 2^62) (hdyL : dy.natAbs < 2^62) (hcrZ : cr.sign = 0 ↔ cr.magNat = 0) :
    (if cr.sign == 0 then true
     else if cr.hi != 0 || decide (cr.lo ≥ (1 : UInt64) <<< 62) then false
     else
       let lhs := multiplyUInt64 (cr.lo <<< 1) (cr.lo <<< 1)
       let x2 := multiplyUInt64 (i64AbsU64 dx64) (i64AbsU64 dx64)
       let y2 := multiplyUInt64 (i64AbsU64 dy64) (i64AbsU64 dy64)
       let lo := x2.lo + y2.lo
       let hi := x2.hi + y2.hi + (if lo < x2.lo then 1 else 0)
       decide (cmpUInt128 lhs.lo lhs.hi lo hi ≤ 0)) = true ↔
    4 * (cr.magNat * cr.magNat) ≤ dx.natAbs * dx.natAbs + dy.natAbs * dy.natAbs := by
  have hdx2 := mul_natAbs_lt_pow124 hdxL hdxL; have hdy2 := mul_natAbs_lt_pow124 hdyL hdyL
  by_cases hcz : (cr.sign == 0) = true
  · rw [ite_eq_left hcz, hcrZ.mp (beq_iff_eq.mp hcz), Nat.zero_mul, Nat.mul_zero]
    exact ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  · rw [ite_eq_right hcz]; have hpow62 : ((1 : UInt64) <<< 62).toNat = 2^62 := by decide
    by_cases hbig : (cr.hi != 0 || decide (cr.lo ≥ (1 : UInt64) <<< 62)) = true
    · rw [ite_eq_left hbig]
      have hge62 : 2^62 ≤ cr.magNat := by
        unfold SignedInt128.magNat
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hbig
        rcases hbig with hhi | hlo
        · have h2 := Nat.mul_le_mul_right (2^64)
            (Nat.pos_of_ne_zero fun h => hhi (UInt64.toNat_inj.mp h))
          rw [Nat.one_mul] at h2
          exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))
            (Nat.le_trans h2 (Nat.le_add_right _ _))
        · exact Nat.le_trans (hpow62 ▸ UInt64.le_iff_toNat_le.mp hlo) (Nat.le_add_left _ _)
      have h4cr : 2^126 ≤ 4 * (cr.magNat * cr.magNat) := by
        have h1 := Nat.mul_le_mul_left 4
          (by have := Nat.mul_le_mul hge62 hge62; rwa [pow2_mul] at this)
        rwa [show (4 : Nat) = 2^2 by rfl, pow2_mul] at h1
      have hsum : dx.natAbs * dx.natAbs + dy.natAbs * dy.natAbs < 2^126 :=
        Nat.lt_trans (Nat.add_lt_add hdx2 hdy2)
          (by rw [pow2_double 124]; exact pow2_lt 125 126 (by decide))
      exact ⟨fun h => absurd h Bool.false_ne_true,
             fun h => absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le hsum h4cr))⟩
    · rw [ite_eq_right hbig]
      have hhi0 : cr.hi.toNat = 0 := by
        by_cases h : cr.hi = 0
        · rw [h]; rfl
        · exact absurd (by simp [h]) hbig
      have hlo_lt : cr.lo.toNat < 2^62 := Nat.lt_of_not_ge fun h => hbig (by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hpow62]; exact h)))
      have hmag : cr.magNat = cr.lo.toNat := by
        unfold SignedInt128.magNat; rw [hhi0, Nat.zero_mul, Nat.zero_add]
      have htwoCr : (cr.lo <<< (1 : UInt64)).toNat = 2 * cr.lo.toNat := by
        have hlt64 : 2 * cr.lo.toNat < 2^64 := Nat.lt_trans
          (Nat.mul_lt_mul_of_pos_left hlo_lt Nat.zero_lt_two)
          (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact pow2_lt 63 64 (by decide))
        rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide,
            Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hlt64]
      have hlhs := multiplyUInt64_exact (cr.lo <<< 1) (cr.lo <<< 1); rw [htwoCr] at hlhs
      have hx2 := multiplyUInt64_exact (i64AbsU64 dx64) (i64AbsU64 dx64)
      have hy2 := multiplyUInt64_exact (i64AbsU64 dy64) (i64AbsU64 dy64)
      rw [i64AbsU64_toNat, hdx] at hx2; rw [i64AbsU64_toNat, hdy] at hy2; dsimp only
      generalize multiplyUInt64 (cr.lo <<< 1) (cr.lo <<< 1) = lhs at hlhs ⊢
      generalize multiplyUInt64 (i64AbsU64 dx64) (i64AbsU64 dx64) = x2 at hx2 ⊢
      generalize multiplyUInt64 (i64AbsU64 dy64) (i64AbsU64 dy64) = y2 at hy2 ⊢
      have hadd := u128_add_exact x2.lo x2.hi y2.lo y2.hi
        (by rw [hx2, hy2]; exact add_lt_pow128_of_lt124 hdx2 hdy2)
      dsimp only at hadd; rw [decide_eq_true_eq, cmpUInt128_exact, triSign_le_zero_iff]
      have hcast : ∀ {hi lo n : Nat}, hi * 2^64 + lo = n → (hi : Int) * 2^64 + (lo : Int) = n := by
        intro _ _ _ h
        simpa only [Int.natCast_add, Int.natCast_mul, i_cast_pow2 64] using
          congrArg (fun k : Nat => (k : Int)) h
      have h4 : 2 * cr.lo.toNat * (2 * cr.lo.toNat) = 4 * (cr.magNat * cr.magNat) := by
        rw [hmag, Nat.mul_assoc 2, Nat.mul_left_comm cr.lo.toNat 2, ← Nat.mul_assoc 2]
      rw [hcast (hlhs.trans h4), hcast (by rw [hadd, hx2, hy2] :
            (x2.hi + y2.hi + (if x2.lo + y2.lo < x2.lo then 1 else 0)).toNat * 2^64 +
            (x2.lo + y2.lo).toNat = dx.natAbs * dx.natAbs + dy.natAbs * dy.natAbs),
          ← Int.ofNat_le]
      exact ⟨fun h => Int.sub_nonneg.mp (by rw [← Int.neg_sub]; exact Int.neg_nonneg_of_nonpos h),
             fun h => by rw [← Int.neg_sub]; exact Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr h)⟩

/-- Exact 128-bit perpendicular-distance check `≤ 1/2` across ALL `ValidI64` points. -/
theorem perpDistLeHalfExactI64_iff (pt a b : PointI64)
    (hpt : ValidI64 pt) (ha : ValidI64 a) (hb : ValidI64 b) :
    let dx := b.x.toInt - a.x.toInt
    let dy := b.y.toInt - a.y.toInt
    let cr := dx * (pt.y.toInt - a.y.toInt) - dy * (pt.x.toInt - a.x.toInt)
    perpDistLeHalfExactI64 pt.x pt.y a.x a.y (b.x - a.x) (b.y - a.y) = true ↔
      4 * cr * cr ≤ dx * dx + dy * dy := by
  have hcr := cross2_signed128_exact hb.1 ha.1 hpt.2 ha.2 hb.2 ha.2 hpt.1 ha.1
  dsimp only at hcr ⊢; unfold perpDistLeHalfExactI64
  rw [Int.mul_assoc, int_sq_eq_natAbs_sq, int_sq_eq_natAbs_sq (b.x.toInt - a.x.toInt),
      int_sq_eq_natAbs_sq (b.y.toInt - a.y.toInt), ← hcr.2.1,
      show (4 : Int) = ((4 : Nat) : Int) from rfl, ← Int.natCast_mul, ← Int.natCast_add,
      Int.ofNat_le]
  exact perpDist_core_iff _ (b.x - a.x) (b.y - a.y) (b.x.toInt - a.x.toInt)
    (b.y.toInt - a.y.toInt) (validCoord_sub_exact hb.1 ha.1).2 (validCoord_sub_exact hb.2 ha.2).2
    (validCoord_diff_natAbs_lt hb.1 ha.1) (validCoord_diff_natAbs_lt hb.2 ha.2) hcr.2.2.2

/-- `canonicalizeSegI64` preserves `ValidI64` and agrees with `canonicalizeSeg`. -/
theorem canonicalizeSegI64_spec (a b : PointI64) (ha : ValidI64 a) (hb : ValidI64 b) :
    let (p, q) := canonicalizeSegI64 a b
    ValidI64 p ∧ ValidI64 q ∧
    (p.toPoint64, q.toPoint64) = canonicalizeSeg a.toPoint64 b.toPoint64 := by
  unfold canonicalizeSegI64 canonicalizeSeg
  rw [show decide (b.y > a.y) = decide (b.toPoint64.y > a.toPoint64.y) from
        i64_lt_decide_eq a.y b.y,
      show decide (b.x < a.x) = decide (b.toPoint64.x < a.toPoint64.x) from
        i64_lt_decide_eq b.x a.x,
      show (b.y == a.y) = (b.toPoint64.y == a.toPoint64.y) from i64_beq_eq b.y a.y]
  by_cases hc : (decide (b.toPoint64.y > a.toPoint64.y) ||
      (b.toPoint64.y == a.toPoint64.y && decide (b.toPoint64.x < a.toPoint64.x))) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨hb, ha, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨ha, hb, rfl⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
