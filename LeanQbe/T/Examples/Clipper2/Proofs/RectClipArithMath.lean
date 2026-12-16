/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipArithMath: Track B (Part 1) machine-checked
  fixed-width `Int64` (128/64-bit `RoundDivExact128By64`) correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip` (IEEE-754 binary64 `Float64` proofs live in
  `LeanQbe.T.Examples.Clipper2.Proofs.RectClipFloatMath`).
  Proves:
  1. `rectClip_crossProductSignI64_exact`: exact 128-bit `CrossProductSign` with zero `Int64`
     subtraction overflow across all `ValidI64`.
  2. `getSegmentIntersectionI64_128_exact`: across ALL `ValidI64` (`±MAX_COORD`), our commit
     `096fe98` fixed-width `getSegmentIntersectionI64_128` has ZERO `Int64` overflow, produces
     `ValidI64 ip`, exact `0` normal error, AND `≤ 1/2` tangential error!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Nat`/`Int`/`Rat` Helpers -/

private theorem rc_i_add_sub_cancel_l (a b : Int) : a + (b - a) = b := by
  rw [Int.add_comm, Int.sub_add_cancel]
private theorem rc_i_add_sub_cancel_l' (a b : Int) : a + b - a = b := by
  rw [Int.add_comm, Int.add_sub_cancel]
private theorem rc_i_add_neg_self (a : Int) : a + -a = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]
private theorem rc_i_min_comm (a b : Int) : min a b = min b a := by
  change (if a ≤ b then a else b) = (if b ≤ a then b else a)
  by_cases h1 : a ≤ b
  · rw [ite_eq_left h1]
    exact if h2 : b ≤ a then (ite_eq_left h2).symm ▸ Int.le_antisymm h1 h2
      else (ite_eq_right h2).symm
  · rw [ite_eq_right h1, ite_eq_left (Int.le_of_lt (Int.not_le.mp h1))]
private theorem rc_i_max_comm (a b : Int) : max a b = max b a := by
  change (if a ≤ b then b else a) = (if b ≤ a then a else b)
  by_cases h1 : a ≤ b
  · rw [ite_eq_left h1]
    exact if h2 : b ≤ a then (ite_eq_left h2).symm ▸ Int.le_antisymm h2 h1
      else (ite_eq_right h2).symm
  · rw [ite_eq_right h1, ite_eq_left (Int.le_of_lt (Int.not_le.mp h1))]
private theorem rc_i_le_min {x a b : Int} (h1 : x ≤ a) (h2 : x ≤ b) : x ≤ min a b := by
  change x ≤ (if a ≤ b then a else b)
  exact if h : a ≤ b then ite_eq_left h ▸ h1 else ite_eq_right h ▸ h2
private theorem rc_i_max_le {a b x : Int} (h1 : a ≤ x) (h2 : b ≤ x) : max a b ≤ x := by
  change (if a ≤ b then b else a) ≤ x
  exact if h : a ≤ b then ite_eq_left h ▸ h2 else ite_eq_right h ▸ h1
private theorem rc_i_natAbs_of_nonpos {a : Int} (h : a ≤ 0) : (a.natAbs : Int) = -a := by
  rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos h)
private theorem rc_i_natAbs_le_of_bounds {a : Int} {n : Nat}
    (h1 : -(n : Int) ≤ a) (h2 : a ≤ (n : Int)) : a.natAbs ≤ n := by
  by_cases h : 0 ≤ a
  · exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg h]; exact h2)
  · have hnp : a ≤ 0 := Int.le_of_lt (Int.not_le.mp h)
    exact Int.ofNat_le.mp (by
      rw [rc_i_natAbs_of_nonpos hnp]
      have h3 := Int.neg_le_neg h1; rwa [Int.neg_neg] at h3)
private theorem rc_i_sub_le_sub {a b c d : Int} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_le_add h1 (Int.neg_le_neg h2)
private theorem rc_valid_diff_bounds {a b : Int} (ha : ValidCoord a) (hb : ValidCoord b) :
    -(2^63 : Int) ≤ a - b ∧ a - b < (2^63 : Int) := by
  have ha' := validCoord_bounds ha; have hb' := validCoord_bounds hb
  refine ⟨Int.le_trans (by decide) (rc_i_sub_le_sub ha'.1 hb'.2),
    Int.lt_of_le_of_lt (rc_i_sub_le_sub ha'.2 hb'.1) (by decide)⟩
private theorem rc_valid_i64_bounds {a : Int} (ha : ValidCoord a) :
    -(2^63 : Int) ≤ a ∧ a < (2^63 : Int) := by
  have ha' := validCoord_bounds ha
  exact ⟨Int.le_trans (by decide) ha'.1, Int.lt_of_le_of_lt ha'.2 (by decide)⟩
private theorem rc_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rc_rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rc_rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
private theorem rc_rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]

/-! ## Track B (Part 1): Fixed-Width `Int64` 128/64-Bit Axis Intersection (`commit 096fe98`) -/

private theorem rc_int64_sub_exact {a b : Int64} (h : noInt64SubOverflow a b) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact bmod_pow64_eq h.1 h.2

private theorem rc_int64_add_exact {a b : Int64} (h : noInt64AddOverflow a b) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact bmod_pow64_eq h.1 h.2

private theorem rc_nat_lt_of_mul_le {a b c k m : Nat} (h : a * k + b ≤ m) (hm : m < c * k) :
    a < c := by
  have h1 : a * k < c * k := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ b) h) hm
  exact Nat.lt_of_mul_lt_mul_right h1

private theorem rc_multiplyInt64Portable_exact (a b : Int64) :
    (multiplyInt64Portable a b).toInt = a.toInt * b.toInt := by
  unfold multiplyInt64Portable Int128Parts.toInt; dsimp only
  have hmul := multiplyUInt64_exact (i64AbsU64 a) (i64AbsU64 b)
  rw [i64AbsU64_toNat a, i64AbsU64_toNat b] at hmul
  have ha_lo : -(2^63 : Int) ≤ a.toInt := a.le_toInt
  have ha_hi : a.toInt < (2^63 : Int) := a.toInt_lt
  have hb_lo : -(2^63 : Int) ≤ b.toInt := b.le_toInt
  have hb_hi : b.toInt < (2^63 : Int) := b.toInt_lt
  have h0 : (0 : Int64).toInt = 0 := rfl
  have ha_lt0 : (decide (a < 0) = true) ↔ a.toInt < 0 := by
    rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, h0]
  have hb_lt0 : (decide (b < 0) = true) ↔ b.toInt < 0 := by
    rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, h0]
  have hnat_mul : (a.toInt.natAbs * b.toInt.natAbs : Nat) = (a.toInt * b.toInt).natAbs :=
    (Int.natAbs_mul a.toInt b.toInt).symm
  generalize hprod_def : multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b) = prod at hmul ⊢
  have hplo : prod.lo.toNat < 2^64 := by
    have := prod.lo.toNat_lt_size; simpa [UInt64.size] using this
  have habs_le : ∀ x : Int64, x.toInt.natAbs ≤ 2^63 := fun x =>
    rc_i_natAbs_le_of_bounds x.le_toInt (Int.le_of_lt x.toInt_lt)
  have habs_lt_of_nn : ∀ x : Int64, 0 ≤ x.toInt → x.toInt.natAbs ≤ 2^63 - 1 := fun x hnn =>
    Nat.le_sub_one_of_lt (Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hnn]; exact x.toInt_lt))
  by_cases hneg : ((decide (a < 0)) != (decide (b < 0))) = true
  · simp only [hneg, ↓reduceIte]
    have hprod_neg : a.toInt * b.toInt ≤ 0 := by
      by_cases ha : a.toInt < 0
      · have hbt := ha_lt0.mpr ha
        have hb0 : 0 ≤ b.toInt := Int.not_lt.mp fun hlt => by
          rw [hbt, hb_lt0.mpr hlt] at hneg; cases hneg
        have hnn := Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg ha)) hb0
        rw [Int.neg_mul] at hnn
        have h3 := Int.neg_le_neg hnn; rwa [Int.neg_neg, Int.neg_zero] at h3
      · have haf : decide (a < 0) = false := by
          cases h : decide (a < 0) with | false => rfl | true => exact absurd (ha_lt0.mp h) ha
        have hbt : decide (b < 0) = true := by
          cases h : decide (b < 0) with | false => rw [haf, h] at hneg; cases hneg | true => rfl
        have hb0 := hb_lt0.mp hbt
        have hnn := Int.mul_nonneg (Int.not_lt.mp ha) (Int.le_of_lt (Int.neg_pos_of_neg hb0))
        rw [Int.mul_neg] at hnn
        have h3 := Int.neg_le_neg hnn; rwa [Int.neg_neg, Int.neg_zero] at h3
    have hbound : a.toInt.natAbs * b.toInt.natAbs ≤ 2^63 * (2^63 - 1) := by
      by_cases ha : a.toInt < 0
      · have hbt := ha_lt0.mpr ha
        have hb0 : 0 ≤ b.toInt := Int.not_lt.mp fun hlt => by
          rw [hbt, hb_lt0.mpr hlt] at hneg; cases hneg
        exact Nat.mul_le_mul (habs_le a) (habs_lt_of_nn b hb0)
      · have hle := Nat.mul_le_mul (habs_lt_of_nn a (Int.not_lt.mp ha)) (habs_le b)
        rwa [Nat.mul_comm (2^63 - 1) (2^63)] at hle
    have hhi_lt : prod.hi.toNat < 2^62 :=
      rc_nat_lt_of_mul_le (hmul.symm ▸ hbound) (by decide)
    have hprod_eq : -((prod.hi.toNat : Int) * (2^64 : Int) + (prod.lo.toNat : Int)) =
        a.toInt * b.toInt := by
      have hm : (prod.hi.toNat * 2^64 + prod.lo.toNat : Nat) = (a.toInt * b.toInt).natAbs :=
        hmul.trans hnat_mul
      have hmi : ((prod.hi.toNat * 2^64 + prod.lo.toNat : Nat) : Int) = -(a.toInt * b.toInt) := by
        rw [hm, rc_i_natAbs_of_nonpos hprod_neg]
      rw [Int.natCast_add, Int.natCast_mul] at hmi
      have h1 := congrArg (-·) hmi
      rw [Int.neg_neg] at h1; exact h1
    have h0u : (0 : UInt64).toNat = 0 := rfl
    by_cases hlo0 : prod.lo = 0
    · have hlo_nat : prod.lo.toNat = 0 := by rw [hlo0]; rfl
      simp only [hlo0, beq_self_eq_true, ↓reduceIte]
      have hsub0 : ((0 : UInt64) - 0 : UInt64).toNat = 0 := by decide
      by_cases hhi_z : prod.hi = 0
      · have hhi_nat : prod.hi.toNat = 0 := by rw [hhi_z]; rfl
        simp only [hhi_z, hsub0]
        have hz : ((0 : UInt64) - 0 - 0 : UInt64).toInt64.toInt = 0 := by decide
        rw [hz]; rw [hhi_nat, hlo_nat] at hprod_eq
        exact hprod_eq
      · have hhi_pos : 0 < prod.hi.toNat := Nat.pos_of_ne_zero fun hz =>
          hhi_z (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
        have hhi_le64 : prod.hi.toNat ≤ 2^64 := Nat.le_of_lt (Nat.lt_trans hhi_lt (by decide))
        have hhi0 : ((0 : UInt64) - prod.hi - 0 : UInt64) = (0 : UInt64) - prod.hi := by
          apply UInt64.eq_of_toBitVec_eq; simp
        have hhi_sub : ((0 : UInt64) - prod.hi - 0 : UInt64).toNat = 2^64 - prod.hi.toNat := by
          rw [hhi0, UInt64.toNat_sub, h0u, Nat.add_zero]
          exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hhi_pos)
        have hnotlt : ¬ (2^64 - prod.hi.toNat < 2^63) := Nat.not_lt.mpr (by
          have h1 : 2^63 + prod.hi.toNat ≤ 2^64 :=
            Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hhi_lt) _) (by decide)
          exact Nat.le_sub_of_add_le h1)
        rw [uint64_toInt64_toInt, hhi_sub, hsub0, ite_eq_right hnotlt, Int.ofNat_sub hhi_le64]
        rw [hlo_nat] at hprod_eq
        have hsimp : ((2^64 : Int) - (prod.hi.toNat : Int) - (2^64 : Int)) * (2^64 : Int) + 0 =
            -((prod.hi.toNat : Int) * (2^64 : Int) + 0) := by
          rw [Int.add_zero, Int.add_zero, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.add_right_comm, rc_i_add_neg_self, Int.zero_add, Int.neg_mul]
        exact hsimp.trans hprod_eq
    · have hlo_pos : 0 < prod.lo.toNat := Nat.pos_of_ne_zero fun hz =>
        hlo0 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
      simp only [beq_false_of_ne hlo0, Bool.false_eq_true, ↓reduceIte]
      have hlo_sub : ((0 : UInt64) - prod.lo : UInt64).toNat = 2^64 - prod.lo.toNat := by
        rw [UInt64.toNat_sub, h0u, Nat.add_zero]
        exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hlo_pos)
      have h1u : (1 : UInt64).toNat = 1 := rfl
      have hhi_le64 : prod.hi.toNat ≤ 2^64 := Nat.le_of_lt (Nat.lt_trans hhi_lt (by decide))
      have hhi_p1_le64 : prod.hi.toNat + 1 ≤ 2^64 :=
        Nat.le_trans (Nat.succ_le_of_lt hhi_lt) (by decide)
      have hhi_sub : ((0 : UInt64) - prod.hi - 1 : UInt64).toNat = 2^64 - prod.hi.toNat - 1 := by
        rw [UInt64.toNat_sub, UInt64.toNat_sub, h0u, h1u, Nat.add_zero]
        by_cases hp0 : prod.hi.toNat = 0
        · simp [hp0]
        · have hpos : 0 < prod.hi.toNat := Nat.pos_of_ne_zero hp0
          rw [Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpos)]
          have h1le : 1 ≤ 2^64 - prod.hi.toNat :=
            Nat.le_sub_of_add_le (Nat.add_comm _ 1 ▸ hhi_p1_le64)
          have hadd : (2^64 - 1) + (2^64 - prod.hi.toNat) = (2^64 - prod.hi.toNat - 1) + 2^64 := by
            rw [Nat.add_comm (2^64 - 1), ← Nat.add_sub_assoc (by decide : 1 ≤ 2^64),
              Nat.add_comm _ (2^64), Nat.add_sub_assoc h1le, Nat.add_comm (2^64)]
          rw [hadd, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.sub_lt (by decide) hpos))
      have hnotlt : ¬ (2^64 - prod.hi.toNat - 1 < 2^63) := Nat.not_lt.mpr (by
        rw [Nat.sub_sub]
        have h1 : 2^63 + (prod.hi.toNat + 1) ≤ 2^64 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hhi_lt) _) (by decide)
        exact Nat.le_sub_of_add_le h1)
      rw [uint64_toInt64_toInt, hhi_sub, hlo_sub, ite_eq_right hnotlt, Nat.sub_sub,
        Int.ofNat_sub hhi_p1_le64, Int.ofNat_sub (Nat.le_of_lt hplo), Int.natCast_add]
      have hsimp : (((2^64 : Int) - ((prod.hi.toNat : Int) + 1) - (2^64 : Int)) * (2^64 : Int) +
          ((2^64 : Int) - (prod.lo.toNat : Int))) =
          -((prod.hi.toNat : Int) * (2^64 : Int) + (prod.lo.toNat : Int)) := by
        have hcoef : (2^64 : Int) - ((prod.hi.toNat : Int) + 1) - (2^64 : Int) =
            -((prod.hi.toNat : Int) + 1) := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm, rc_i_add_neg_self,
            Int.zero_add]
        rw [hcoef, Int.neg_mul, Int.add_mul, Int.one_mul, Int.neg_add,
          Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-(2^64 : Int)),
          Int.add_comm (-(2^64 : Int)), rc_i_add_neg_self, Int.zero_add, ← Int.neg_add]
      exact hsimp.trans hprod_eq
  · simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte]
    have hprod_nn : 0 ≤ a.toInt * b.toInt := by
      by_cases ha : a.toInt < 0
      · have hbt := ha_lt0.mpr ha
        have hb0 : b.toInt < 0 := by
          cases h : decide (b < 0) with
          | false => exfalso; apply hneg; rw [hbt, h]; rfl
          | true => exact hb_lt0.mp h
        have hnn := Int.mul_nonneg
          (Int.le_of_lt (Int.neg_pos_of_neg ha)) (Int.le_of_lt (Int.neg_pos_of_neg hb0))
        rwa [Int.neg_mul_neg] at hnn
      · have haf : decide (a < 0) = false := by
          cases h : decide (a < 0) with | false => rfl | true => exact absurd (ha_lt0.mp h) ha
        have hb0 : 0 ≤ b.toInt := Int.not_lt.mp fun hlt => by
          apply hneg; rw [haf, hb_lt0.mpr hlt]; rfl
        exact Int.mul_nonneg (Int.not_lt.mp ha) hb0
    have hbound : a.toInt.natAbs * b.toInt.natAbs ≤ 2^63 * 2^63 :=
      Nat.mul_le_mul (habs_le a) (habs_le b)
    have hhi_lt : prod.hi.toNat < 2^63 :=
      rc_nat_lt_of_mul_le (hmul.symm ▸ hbound) (by decide)
    rw [uint64_toInt64_toInt]; simp only [hhi_lt, ↓reduceIte]
    have hm : (prod.hi.toNat * 2^64 + prod.lo.toNat : Nat) = (a.toInt * b.toInt).natAbs :=
      hmul.trans hnat_mul
    have hmi := congrArg (fun n : Nat => (n : Int)) hm
    rw [Int.natCast_add, Int.natCast_mul, Int.natAbs_of_nonneg hprod_nn] at hmi
    exact hmi

private theorem rc_i128_gt_of_hi {h1 h2 : Int} (l1 : Nat) {l2 : Nat}
    (hl2 : l2 < 2^64) (hhi : h2 < h1) :
    0 < (h1 * (2^64 : Int) + (l1 : Int)) - (h2 * (2^64 : Int) + (l2 : Int)) := by
  have hd : (1 : Int) ≤ h1 - h2 :=
    Int.le_sub_right_of_add_le (Int.add_comm h2 1 ▸ Int.add_one_le_iff.mpr hhi)
  have hm : (2^64 : Int) ≤ (h1 - h2) * (2^64 : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hd (by decide : (0 : Int) ≤ (2^64 : Int))
    rwa [Int.one_mul] at this
  have hlt : (l2 : Int) < (2^64 : Int) + (l1 : Int) :=
    Int.lt_of_lt_of_le (Int.ofNat_lt.mpr hl2) (Int.le_add_of_nonneg_right (Int.natCast_nonneg l1))
  have hre : (h1 * (2^64 : Int) + (l1 : Int)) - (h2 * (2^64 : Int) + (l2 : Int)) =
      (h1 - h2) * (2^64 : Int) + (l1 : Int) - (l2 : Int) := by
    rw [Int.sub_mul, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc,
      Int.add_left_comm (l1 : Int) (-(h2 * (2^64 : Int))), ← Int.add_assoc,
      ← @Int.sub_eq_add_neg (h1 * (2^64 : Int)), ← @Int.sub_eq_add_neg, Int.add_sub_assoc]
  rw [hre]
  exact Int.sub_pos.mpr (Int.lt_of_lt_of_le hlt (Int.add_le_add_right hm _))

private theorem rc_compareProductsI64_exact (a b c d : Int64) :
    compareProductsI64 a b c d = triSign (a.toInt * b.toInt - c.toInt * d.toInt) := by
  unfold compareProductsI64 triSign; dsimp only
  have hab := rc_multiplyInt64Portable_exact a b
  have hcd := rc_multiplyInt64Portable_exact c d
  unfold Int128Parts.toInt at hab hcd
  generalize hab_def : multiplyInt64Portable a b = ab at hab ⊢
  generalize hcd_def : multiplyInt64Portable c d = cd at hcd ⊢
  have hab_lo : ab.lo.toNat < 2^64 := by
    have := ab.lo.toNat_lt_size; simpa [UInt64.size] using this
  have hcd_lo : cd.lo.toNat < 2^64 := by
    have := cd.lo.toNat_lt_size; simpa [UInt64.size] using this
  rw [← hab, ← hcd]
  by_cases h1 : ab.hi > cd.hi
  · have hpos := rc_i128_gt_of_hi ab.lo.toNat hcd_lo (Int64.lt_iff_toInt_lt.mp h1)
    simp only [h1, hpos, ↓reduceIte]
  · by_cases h2 : ab.hi < cd.hi
    · have hpos := rc_i128_gt_of_hi cd.lo.toNat hab_lo (Int64.lt_iff_toInt_lt.mp h2)
      have hneg : ab.hi.toInt * 2^64 + (ab.lo.toNat : Int) -
          (cd.hi.toInt * 2^64 + (cd.lo.toNat : Int)) < 0 := by
        rw [← Int.neg_sub (cd.hi.toInt * 2^64 + _)]; exact Int.neg_neg_of_pos hpos
      simp only [h1, h2, hneg, Int.not_lt.mpr (Int.le_of_lt hneg), ↓reduceIte]
    · have hheq : ab.hi.toInt = cd.hi.toInt := Int.le_antisymm
        (Int.not_lt.mp fun h => h1 (Int64.lt_iff_toInt_lt.mpr h))
        (Int.not_lt.mp fun h => h2 (Int64.lt_iff_toInt_lt.mpr h))
      have hdiff : ab.hi.toInt * 2^64 + (ab.lo.toNat : Int) -
          (cd.hi.toInt * 2^64 + (cd.lo.toNat : Int)) =
          (ab.lo.toNat : Int) - (cd.lo.toNat : Int) := by
        rw [hheq, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc,
          Int.add_left_comm (ab.lo.toNat : Int) (-(cd.hi.toInt * 2^64)), ← Int.add_assoc,
          ← @Int.sub_eq_add_neg (cd.hi.toInt * 2^64), Int.sub_self, Int.zero_add,
          ← @Int.sub_eq_add_neg]
      rw [hdiff]
      by_cases h3 : ab.lo > cd.lo
      · have hpos : (ab.lo.toNat : Int) - (cd.lo.toNat : Int) > 0 :=
          Int.sub_pos.mpr (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp h3))
        simp only [h1, h2, h3, hpos, ↓reduceIte]
      · by_cases h4 : ab.lo < cd.lo
        · have hneg : (ab.lo.toNat : Int) - (cd.lo.toNat : Int) < 0 :=
            i_sub_neg (Int.ofNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp h4))
          simp only [h1, h2, h3, h4, hneg, Int.not_lt.mpr (Int.le_of_lt hneg), ↓reduceIte]
        · have hleq : ab.lo.toNat = cd.lo.toNat := Nat.le_antisymm
            (Nat.not_lt.mp fun h => h3 (UInt64.lt_iff_toNat_lt.mpr h))
            (Nat.not_lt.mp fun h => h4 (UInt64.lt_iff_toNat_lt.mpr h))
          rw [hleq, Int.sub_self]
          simp only [h1, h2, h3, h4, Int.lt_irrefl, ↓reduceIte]

private theorem rc_crossProductSignI64_exact (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    crossProductSignI64 p1 p2 p3 = crossProductSign64 p1.toPoint64 p2.toPoint64 p3.toPoint64 := by
  have hs1 : noInt64SubOverflow p2.x p1.x := rc_valid_diff_bounds h2.1 h1.1
  have hs2 : noInt64SubOverflow p3.y p2.y := rc_valid_diff_bounds h3.2 h2.2
  have hs3 : noInt64SubOverflow p2.y p1.y := rc_valid_diff_bounds h2.2 h1.2
  have hs4 : noInt64SubOverflow p3.x p2.x := rc_valid_diff_bounds h3.1 h2.1
  refine ⟨hs1, hs2, hs3, hs4, ?_⟩
  unfold crossProductSignI64
  rw [rc_compareProductsI64_exact, rc_int64_sub_exact hs1, rc_int64_sub_exact hs2,
      rc_int64_sub_exact hs3, rc_int64_sub_exact hs4, crossProductSign64_exact]
  rfl

private theorem rc_rat_int_ne_zero {n : Int} (h : n ≠ 0) : (n : Rat) ≠ 0 :=
  fun heq => h (Rat.intCast_inj.mp (by rw [heq]; rfl))

private theorem rc_i_div_parity_flip {a : Int} (h : (a + 1) % 2 = 0) : a % 2 ≠ 0 := by
  intro ha
  have h1 : (a + 1) % 2 = (a % 2 + 1 % 2) % 2 := Int.add_emod a 1 2
  rw [ha] at h1; rw [h] at h1
  exact absurd h1 (by decide)

private theorem rc_roundEvenRat_unique {q : Rat} {k : Int}
    (h : (-((1 : Rat) / 2) < (k : Rat) - q ∧ (k : Rat) - q < (1 : Rat) / 2) ∨
         ((k : Rat) - q = -((1 : Rat) / 2) ∧ k % 2 = 0) ∨
         ((k : Rat) - q = (1 : Rat) / 2 ∧ k % 2 = 0)) :
    roundEvenRat q = k := by
  have hq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have := Rat.mkRat_self q; rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at this; exact this.symm
  have hd_pos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have hd_ne_i : (q.den : Int) ≠ 0 := Int.ne_of_gt hd_pos
  have hd_ne : ((q.den : Int) : Rat) ≠ 0 := rc_rat_int_ne_zero hd_ne_i
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have h2d_pos_i : (0 : Int) < 2 * (q.den : Int) := Int.mul_pos (by decide) hd_pos
  have h2d_pos : (0 : Rat) < ((2 * (q.den : Int) : Int) : Rat) := Rat.intCast_pos.mpr h2d_pos_i
  have hscale : ∀ m : Int, ((m : Rat) - q) * ((2 * (q.den : Int) : Int) : Rat) =
      ((2 * (q.den : Int) * m - 2 * q.num : Int) : Rat) := by
    intro m
    conv => lhs; arg 1; arg 2; rw [hq]
    rw [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_mul]
    have h2 : ((2 : Int) : Rat) = 2 := rfl
    rw [h2, rc_rat_sub_mul]
    have h1 : (q.num : Rat) * ((q.den : Int) : Rat)⁻¹ * (2 * ((q.den : Int) : Rat)) =
        2 * (q.num : Rat) * (((q.den : Int) : Rat)⁻¹ * ((q.den : Int) : Rat)) := by
      rw [Rat.mul_assoc, rc_rat_mul_left_comm _ 2, ← Rat.mul_assoc, Rat.mul_comm (q.num : Rat) 2,
        Rat.mul_assoc]
    rw [h1, Rat.inv_mul_cancel _ hd_ne, Rat.mul_one, Rat.mul_comm (m : Rat)]
  have hhalf_pos : ((1 : Rat) / 2) * ((2 * (q.den : Int) : Int) : Rat) = ((q.den : Int) : Rat) := by
    rw [Rat.div_def, Rat.intCast_mul, Rat.one_mul]
    have h2 : ((2 : Int) : Rat) = 2 := rfl
    rw [h2, ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2_ne, Rat.one_mul]
  have hhalf_neg : (-((1 : Rat) / 2)) * ((2 * (q.den : Int) : Int) : Rat) =
      ((-(q.den : Int) : Int) : Rat) := by
    rw [Rat.intCast_neg, ← hhalf_pos, Rat.neg_mul]
  have hdm : (q.den : Int) * (q.num / (q.den : Int)) + q.num % (q.den : Int) = q.num :=
    Int.mul_ediv_add_emod q.num (q.den : Int)
  have hr_ge : 0 ≤ q.num % (q.den : Int) := Int.emod_nonneg q.num hd_ne_i
  have hr_lt : q.num % (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos q.num hd_pos
  have hint : (-(q.den : Int) < 2 * (q.den : Int) * k - 2 * q.num ∧
               2 * (q.den : Int) * k - 2 * q.num < (q.den : Int)) ∨
              (2 * (q.den : Int) * k - 2 * q.num = -(q.den : Int) ∧ k % 2 = 0) ∨
              (2 * (q.den : Int) * k - 2 * q.num = (q.den : Int) ∧ k % 2 = 0) := by
    rcases h with ⟨h1, h2⟩ | ⟨heq, hev⟩ | ⟨heq, hev⟩
    · left
      have h1' := Rat.mul_lt_mul_of_pos_right h1 h2d_pos; rw [hhalf_neg, hscale k] at h1'
      have h2' := Rat.mul_lt_mul_of_pos_right h2 h2d_pos; rw [hscale k, hhalf_pos] at h2'
      exact ⟨Rat.intCast_lt_intCast.mp h1', Rat.intCast_lt_intCast.mp h2'⟩
    · right; left
      have hm := congrArg (· * ((2 * (q.den : Int) : Int) : Rat)) heq
      rw [hscale k, hhalf_neg] at hm
      exact ⟨Rat.intCast_inj.mp hm, hev⟩
    · right; right
      have hm := congrArg (· * ((2 * (q.den : Int) : Int) : Rat)) heq
      rw [hscale k, hhalf_pos] at hm
      exact ⟨Rat.intCast_inj.mp hm, hev⟩
  have hmul_eq : 2 * (q.den : Int) * k - 2 * q.num =
      2 * (q.den : Int) * (k - q.num / (q.den : Int)) - 2 * (q.num % (q.den : Int)) := by
    conv => lhs; arg 2; rw [← hdm]
    rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.sub_eq_add_neg, Int.neg_add,
      ← Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]
  rw [hmul_eq] at hint
  let fl := q.num / (q.den : Int)
  let r := q.num % (q.den : Int)
  have hbd : -(q.den : Int) ≤ 2 * (q.den : Int) * (k - fl) - 2 * r ∧
      2 * (q.den : Int) * (k - fl) - 2 * r ≤ (q.den : Int) := by
    rcases hint with ⟨h1, h2⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · exact ⟨Int.le_of_lt h1, Int.le_of_lt h2⟩
    · rw [he]; exact ⟨Int.le_refl _, Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt hd_pos))
        (Int.le_of_lt hd_pos)⟩
    · rw [he]; exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt hd_pos))
        (Int.le_of_lt hd_pos), Int.le_refl _⟩
  have hdiff_cases : k = fl ∨ k = fl + 1 := by
    by_cases hlt : k < fl
    · exfalso
      have hkm : k - fl ≤ -1 := Int.le_sub_one_of_lt (i_sub_neg hlt)
      have hm := Int.mul_le_mul_of_nonneg_left hkm (Int.le_of_lt h2d_pos_i)
      rw [Int.mul_neg, Int.mul_one] at hm
      have h2r : 0 ≤ 2 * r := Int.mul_nonneg (by decide) hr_ge
      have hsub : 2 * (q.den : Int) * (k - fl) - 2 * r ≤ -(2 * (q.den : Int)) := by
        rw [Int.sub_eq_add_neg]
        exact Int.le_trans (Int.add_le_add hm (Int.neg_nonpos_of_nonneg h2r))
          (by rw [Int.add_zero]; exact Int.le_refl _)
      have hlt2 : -(2 * (q.den : Int)) < -(q.den : Int) := by
        rw [Int.two_mul, Int.neg_add]
        exact Int.lt_of_lt_of_le (Int.add_lt_add_left (Int.neg_neg_of_pos hd_pos) _)
          (by rw [Int.add_zero]; exact Int.le_refl _)
      exact Int.not_le.mpr (Int.lt_of_le_of_lt hsub hlt2) hbd.1
    · by_cases hgt : fl + 1 < k
      · exfalso
        have hkm : (2 : Int) ≤ k - fl := by
          have := Int.add_one_le_iff.mpr hgt
          rw [Int.add_assoc] at this
          exact Int.le_sub_right_of_add_le (Int.add_comm 2 fl ▸ this)
        have hm := Int.mul_le_mul_of_nonneg_left hkm (Int.le_of_lt h2d_pos_i)
        have h2r : 2 * r < 2 * (q.den : Int) := Int.mul_lt_mul_of_pos_left hr_lt (by decide)
        have hsub : (q.den : Int) < 2 * (q.den : Int) * (k - fl) - 2 * r := by
          have h4d : 2 * (q.den : Int) * 2 = 2 * (q.den : Int) + 2 * (q.den : Int) := by
            rw [Int.mul_comm _ 2, Int.two_mul]
          have hgt1 : 2 * (q.den : Int) < 2 * (q.den : Int) * (k - fl) - 2 * r := by
            have h3 := Int.sub_lt_sub_left h2r (2 * (q.den : Int) * 2)
            rw [h4d, Int.add_sub_cancel] at h3
            exact Int.lt_of_lt_of_le h3 (rc_i_sub_le_sub (h4d ▸ hm) (Int.le_refl _))
          have hd2 : (q.den : Int) < 2 * (q.den : Int) := by
            rw [Int.two_mul]
            exact Int.lt_add_of_pos_right _ hd_pos
          exact Int.lt_trans hd2 hgt1
        exact Int.not_le.mpr hsub hbd.2
      · have hge : fl ≤ k := Int.not_lt.mp hlt
        have hle : k ≤ fl + 1 := Int.not_lt.mp hgt
        rcases Int.lt_or_eq_of_le hge with hlt1 | heq1
        · right; exact Int.le_antisymm hle (Int.add_one_le_iff.mpr hlt1)
        · left; exact heq1.symm
  unfold roundEvenRat; dsimp only
  change (if 2 * r < (q.den : Int) then fl
    else if 2 * r > (q.den : Int) then fl + 1
    else if fl % 2 == 0 then fl else fl + 1) = k
  rcases hdiff_cases with rfl | rfl
  · rw [Int.sub_self, Int.mul_zero, Int.zero_sub] at hint
    by_cases h1 : 2 * r < (q.den : Int)
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : 2 * r > (q.den : Int)
      · exfalso
        have hlt2 : -(2 * r) < -(q.den : Int) := Int.neg_lt_neg h2
        rcases hint with ⟨ha, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
        · exact Int.lt_irrefl _ (Int.lt_trans ha hlt2)
        · exact Int.lt_irrefl _ (he ▸ hlt2)
        · have hle0 : -(2 * r) ≤ 0 := Int.neg_nonpos_of_nonneg (Int.mul_nonneg (by decide) hr_ge)
          exact Int.not_le.mpr hd_pos (he ▸ hle0)
      · have heq2 : 2 * r = (q.den : Int) :=
          Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)
        have hev : fl % 2 = 0 := by
          rcases hint with ⟨ha, _⟩ | ⟨_, hev⟩ | ⟨he, _⟩
          · exact absurd (heq2 ▸ ha) (Int.lt_irrefl _)
          · exact hev
          · exfalso; rw [heq2] at he
            have hneg : -(q.den : Int) < (q.den : Int) :=
              Int.lt_trans (Int.neg_neg_of_pos hd_pos) hd_pos
            exact Int.lt_irrefl _ (he ▸ hneg)
        simp only [h1, h2, hev, beq_self_eq_true, ↓reduceIte]
  · rw [rc_i_add_sub_cancel_l', Int.mul_one] at hint
    by_cases h1 : 2 * r < (q.den : Int)
    · exfalso
      have hgt2 : (q.den : Int) < 2 * (q.den : Int) - 2 * r := by
        have h3 := Int.sub_lt_sub_left h1 (2 * (q.den : Int))
        have h4 : 2 * (q.den : Int) - (q.den : Int) = (q.den : Int) := by
          rw [Int.two_mul, Int.add_sub_cancel]
        rwa [h4] at h3
      rcases hint with ⟨_, hb⟩ | ⟨he, _⟩ | ⟨he, _⟩
      · exact Int.lt_irrefl _ (Int.lt_trans hgt2 hb)
      · exact Int.lt_irrefl _ (Int.lt_trans (Int.lt_trans (Int.neg_neg_of_pos hd_pos) hd_pos)
          (he ▸ hgt2))
      · exact Int.lt_irrefl _ (he ▸ hgt2)
    · by_cases h2 : 2 * r > (q.den : Int)
      · simp only [h1, h2, ↓reduceIte]
      · have heq2 : 2 * r = (q.den : Int) :=
          Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)
        have hsub2 : 2 * (q.den : Int) - 2 * r = (q.den : Int) := by
          rw [heq2, Int.two_mul, Int.add_sub_cancel]
        rw [hsub2] at hint
        have hodd : fl % 2 ≠ 0 := by
          rcases hint with ⟨_, hb⟩ | ⟨he, _⟩ | ⟨_, hev⟩
          · exact absurd hb (Int.lt_irrefl _)
          · exfalso
            exact Int.lt_irrefl _ (he.symm ▸ Int.lt_trans (Int.neg_neg_of_pos hd_pos) hd_pos)
          · exact rc_i_div_parity_flip hev
        simp only [h1, h2, beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]

private theorem rc_i_even_add_sub_flip {a : Int} (h : a % 2 ≠ 0) :
    (a + 1) % 2 = 0 ∧ (a - 1) % 2 = 0 := by
  have hge : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have hlt : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have h1 : a % 2 = 1 := by
    have hpos : 0 < a % 2 := i_lt_of_le_ne hge (Ne.symm h)
    exact Int.le_antisymm (Int.le_sub_one_of_lt hlt) (Int.add_one_le_iff.mpr hpos)
  constructor
  · rw [Int.add_emod, h1]; decide
  · rw [Int.sub_emod, h1]; decide

private theorem rc_roundEvenRat_unique_div {base m u k : Int} (hu : 0 < u)
    (h : (-u < 2 * (k * u - m) ∧ 2 * (k * u - m) < u) ∨
         (2 * (k * u - m) = -u ∧ (base + k) % 2 = 0) ∨
         (2 * (k * u - m) = u ∧ (base + k) % 2 = 0)) :
    roundEvenRat ((base : Rat) + (m : Rat) / (u : Rat)) = base + k := by
  have hu_ne : (u : Rat) ≠ 0 := rc_rat_int_ne_zero (Int.ne_of_gt hu)
  have h2u_pos : (0 : Rat) < ((2 * u : Int) : Rat) :=
    Rat.intCast_pos.mpr (Int.mul_pos (by decide) hu)
  have h2q : ((2 : Int) : Rat) = 2 := rfl
  have h2_ne : (2 : Rat) ≠ 0 := by decide
  have hdiff : ((base + k : Int) : Rat) - ((base : Rat) + (m : Rat) / (u : Rat)) =
      ((k * u - m : Int) : Rat) / (u : Rat) := by
    rw [Rat.intCast_add, Rat.div_def, Rat.div_def, Rat.intCast_sub, Rat.intCast_mul,
      rc_rat_sub_mul, Rat.mul_assoc (k : Rat), Rat.mul_inv_cancel _ hu_ne, Rat.mul_one,
      Rat.sub_eq_add_neg ((base : Rat) + _), Rat.neg_add, Rat.add_assoc,
      Rat.add_left_comm (k : Rat) (-(base : Rat)), ← Rat.add_assoc, Rat.add_neg_cancel,
      Rat.zero_add, ← Rat.sub_eq_add_neg]
  have hhalf_u : (u : Rat) * ((2 * u : Int) : Rat)⁻¹ = (1 : Rat) / 2 := by
    rw [Rat.intCast_mul, h2q, Rat.inv_mul_rev, Rat.div_def, ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ hu_ne]
  have h2x_u : ∀ x : Int, ((2 * x : Int) : Rat) * ((2 * u : Int) : Rat)⁻¹ =
      (x : Rat) / (u : Rat) := by
    intro x
    rw [Rat.intCast_mul, Rat.intCast_mul, h2q, Rat.inv_mul_rev, Rat.div_def, Rat.mul_assoc 2,
      ← Rat.mul_assoc (x : Rat), Rat.mul_comm 2, Rat.mul_assoc, Rat.inv_mul_cancel _ h2_ne,
      Rat.mul_one]
  apply rc_roundEvenRat_unique; rw [hdiff]
  rcases h with ⟨h1, h2⟩ | ⟨he, hev⟩ | ⟨he, hev⟩
  · left
    have hinv := Rat.inv_pos.mpr h2u_pos
    have h1' := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h1) hinv
    have h2' := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h2) hinv
    rw [Rat.intCast_neg, Rat.neg_mul, hhalf_u, h2x_u] at h1'
    rw [h2x_u, hhalf_u] at h2'
    exact ⟨h1', h2'⟩
  · right; left
    have hm := congrArg (fun x : Int => (x : Rat) * ((2 * u : Int) : Rat)⁻¹) he
    rw [h2x_u, Rat.intCast_neg, Rat.neg_mul, hhalf_u] at hm
    exact ⟨hm, hev⟩
  · right; right
    have hm := congrArg (fun x : Int => (x : Rat) * ((2 * u : Int) : Rat)⁻¹) he
    rw [h2x_u, hhalf_u] at hm
    exact ⟨hm, hev⟩

private theorem rc_i_qu_sub {q u r p : Int} (h : q * u + r = p) :
    (q + 1) * u - p = u - r ∧ (-(q + 1)) * u - (-p) = r - u ∧
    q * u - p = -r ∧ (-q) * u - (-p) = r := by
  subst h
  have h1 : (q + 1) * u - (q * u + r) = u - r := by
    rw [Int.add_mul, Int.one_mul, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc,
      Int.add_left_comm u (-(q * u)), ← Int.add_assoc, rc_i_add_neg_self, Int.zero_add,
      ← Int.sub_eq_add_neg]
  have h3 : q * u - (q * u + r) = -r := by
    rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, rc_i_add_neg_self, Int.zero_add]
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [Int.neg_mul, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg, ← Int.neg_sub ((q + 1) * u),
      h1, Int.neg_sub]
  · rw [Int.neg_mul, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg, ← Int.neg_sub (q * u),
      h3, Int.neg_neg]

private theorem rc_roundEven_div_step (baseInt : Int) (prodNat ucNat : Nat) (neg : Bool)
    (huc_pos : 0 < ucNat) :
    let q0 := prodNat / ucNat
    let rem := prodNat % ucNat
    let qFin :=
      if 2 * rem > ucNat then q0 + 1
      else if 2 * rem == ucNat then
        let vLo := baseInt + (if neg then -(q0 : Int) else (q0 : Int))
        if vLo % 2 != 0 then q0 + 1 else q0
      else q0
    let offInt : Int := if neg then -(qFin : Int) else (qFin : Int)
    roundEvenRat ((baseInt : Rat) +
      (if neg = true then -((prodNat : Int) : Rat) else ((prodNat : Int) : Rat)) /
        ((ucNat : Int) : Rat)) = baseInt + offInt := by
  dsimp only
  have hdmNat : prodNat / ucNat * ucNat + prodNat % ucNat = prodNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod prodNat ucNat
  have hrem_lt_nat : prodNat % ucNat < ucNat := Nat.mod_lt prodNat huc_pos
  generalize hq0_def : prodNat / ucNat = q0 at hdmNat ⊢
  generalize hrem_def : prodNat % ucNat = rem at hdmNat hrem_lt_nat ⊢
  have hdmI : (q0 : Int) * (ucNat : Int) + (rem : Int) = (prodNat : Int) := by
    have h3 := congrArg (fun n : Nat => (n : Int)) hdmNat
    simpa only [Int.natCast_add, Int.natCast_mul] using h3
  have hrem_lt : (rem : Int) < (ucNat : Int) := Int.ofNat_lt.mpr hrem_lt_nat
  have huc_posI : (0 : Int) < (ucNat : Int) := Int.natCast_pos.mpr huc_pos
  have hm_cast : (if neg = true then -((prodNat : Int) : Rat) else ((prodNat : Int) : Rat)) =
      ((if neg = true then -(prodNat : Int) else (prodNat : Int) : Int) : Rat) := by
    cases neg <;> simp
  rw [hm_cast]
  apply rc_roundEvenRat_unique_div huc_posI
  rcases rc_i_qu_sub hdmI with ⟨h_pos_q1, h_neg_q1, h_pos_q0, h_neg_q0⟩
  have hq1c : ((q0 + 1 : Nat) : Int) = (q0 : Int) + 1 := Int.natCast_add q0 1
  by_cases hgt : 2 * rem > ucNat
  · rw [ite_eq_left hgt]; left
    have hgtI : (ucNat : Int) < 2 * (rem : Int) := by
      have := Int.ofNat_lt.mpr hgt; rwa [Int.natCast_mul] at this
    have h1 : -(ucNat : Int) < 2 * ((ucNat : Int) - (rem : Int)) :=
      Int.lt_trans (Int.neg_neg_of_pos huc_posI) (Int.mul_pos (by decide) (Int.sub_pos.mpr hrem_lt))
    have h2 : 2 * ((ucNat : Int) - (rem : Int)) < (ucNat : Int) := by
      rw [Int.mul_sub]
      have h3 := Int.sub_lt_sub_left hgtI (2 * (ucNat : Int))
      have h4 : 2 * (ucNat : Int) - (ucNat : Int) = (ucNat : Int) := by
        rw [Int.two_mul, Int.add_sub_cancel]
      rwa [h4] at h3
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hq1c, h_pos_q1]; exact ⟨h1, h2⟩
    · simp only [↓reduceIte]; rw [hq1c, h_neg_q1, ← Int.neg_sub (ucNat : Int), Int.mul_neg]
      exact ⟨Int.neg_lt_neg h2,
        Int.lt_trans (Int.neg_neg_of_pos (Int.mul_pos (by decide) (Int.sub_pos.mpr hrem_lt)))
          huc_posI⟩
  · rw [ite_eq_right hgt]
    by_cases heq : (2 * rem == ucNat) = true
    · have heqI : 2 * (rem : Int) = (ucNat : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) (beq_iff_eq.mp heq)
        rwa [Int.natCast_mul] at this
      rw [ite_eq_left heq]
      by_cases hodd : ((baseInt + if neg = true then -(q0 : Int) else (q0 : Int)) % 2 != 0) = true
      · have hodd' := bne_iff_ne.mp hodd
        rw [ite_eq_left hodd]
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hodd' ⊢
          rw [hq1c, h_pos_q1]; right; right
          exact ⟨by rw [Int.mul_sub, heqI, Int.two_mul, Int.add_sub_cancel],
            by rw [← Int.add_assoc]; exact (rc_i_even_add_sub_flip hodd').1⟩
        · simp only [↓reduceIte] at hodd' ⊢
          rw [hq1c, h_neg_q1]; right; left
          exact ⟨by rw [← Int.neg_sub (ucNat : Int), Int.mul_neg, Int.mul_sub, heqI, Int.two_mul,
              Int.add_sub_cancel],
            by rw [Int.neg_add, ← Int.add_assoc, ← Int.sub_eq_add_neg]
               exact (rc_i_even_add_sub_flip hodd').2⟩
      · have heven' : (baseInt + if neg = true then -(q0 : Int) else (q0 : Int)) % 2 = 0 :=
          Classical.byContradiction fun h => hodd (bne_iff_ne.mpr h)
        rw [ite_eq_right hodd]
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte] at heven' ⊢
          rw [h_pos_q0]; right; left; exact ⟨by rw [Int.mul_neg, heqI], heven'⟩
        · simp only [↓reduceIte] at heven' ⊢
          rw [h_neg_q0]; right; right; exact ⟨heqI, heven'⟩
    · have hltI : 2 * (rem : Int) < (ucNat : Int) := by
        have hlt' := Nat.lt_of_le_of_ne (Nat.not_lt.mp hgt) (fun h => heq (beq_iff_eq.mpr h))
        have := Int.ofNat_lt.mpr hlt'; rwa [Int.natCast_mul] at this
      have hnn2r : (0 : Int) ≤ 2 * (rem : Int) := Int.mul_nonneg (by decide) (Int.natCast_nonneg _)
      rw [ite_eq_right heq]; left
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [h_pos_q0, Int.mul_neg]
        exact ⟨Int.neg_lt_neg hltI, Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg hnn2r) huc_posI⟩
      · simp only [↓reduceIte]; rw [h_neg_q0]
        exact ⟨Int.lt_of_lt_of_le (Int.neg_neg_of_pos huc_posI) hnn2r, hltI⟩

private theorem rc_i_mul_sign_neg_iff {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (x * y < 0) = (decide (x < 0) != decide (y < 0)) := by
  by_cases h1 : x < 0 <;> by_cases h2 : y < 0
  · have hp : 0 < x * y := by
      have := Int.mul_pos (Int.neg_pos_of_neg h1) (Int.neg_pos_of_neg h2)
      rwa [Int.neg_mul_neg] at this
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false (Int.not_lt.mpr (Int.le_of_lt hp))]
    rfl
  · have hy_pos : 0 < y := i_lt_of_le_ne (Int.not_lt.mp h2) (Ne.symm hy)
    have hn : x * y < 0 := by
      have := Int.mul_pos (Int.neg_pos_of_neg h1) hy_pos
      rw [Int.neg_mul] at this; exact Int.neg_neg_of_pos this |> fun h => by rwa [Int.neg_neg] at h
    rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true hn]; rfl
  · have hx_pos : 0 < x := i_lt_of_le_ne (Int.not_lt.mp h1) (Ne.symm hx)
    have hn : x * y < 0 := by
      have := Int.mul_pos hx_pos (Int.neg_pos_of_neg h2)
      rw [Int.mul_neg] at this; exact Int.neg_neg_of_pos this |> fun h => by rwa [Int.neg_neg] at h
    rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true hn]; rfl
  · have hp := Int.mul_pos (i_lt_of_le_ne (Int.not_lt.mp h1) (Ne.symm hx))
      (i_lt_of_le_ne (Int.not_lt.mp h2) (Ne.symm hy))
    rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (Int.not_lt.mpr (Int.le_of_lt hp))]
    rfl

private theorem rc_i_natAbs_cross {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    (0 ≤ x * y → x * (y.natAbs : Int) = (x.natAbs : Int) * y) ∧
    (x * y < 0 → x * (y.natAbs : Int) = -((x.natAbs : Int) * y)) := by
  by_cases h1 : 0 < x <;> by_cases h2 : 0 < y
  · have hnn : 0 ≤ x * y := Int.le_of_lt (Int.mul_pos h1 h2)
    refine ⟨fun _ => by rw [Int.natAbs_of_nonneg (Int.le_of_lt h1),
      Int.natAbs_of_nonneg (Int.le_of_lt h2)], fun h => absurd h (Int.not_lt.mpr hnn)⟩
  · have hy_neg : y < 0 := i_lt_of_le_ne (Int.not_lt.mp h2) hy
    have hlt : x * y < 0 := by
      have := Int.mul_pos h1 (Int.neg_pos_of_neg hy_neg)
      rw [Int.mul_neg] at this
      have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
    refine ⟨fun h => absurd hlt (Int.not_lt.mpr h), fun _ => by
      rw [Int.natAbs_of_nonneg (Int.le_of_lt h1), rc_i_natAbs_of_nonpos (Int.le_of_lt hy_neg),
        Int.mul_neg]⟩
  · have hx_neg : x < 0 := i_lt_of_le_ne (Int.not_lt.mp h1) hx
    have hlt : x * y < 0 := by
      have := Int.mul_pos (Int.neg_pos_of_neg hx_neg) h2
      rw [Int.neg_mul] at this
      have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
    refine ⟨fun h => absurd hlt (Int.not_lt.mpr h), fun _ => by
      rw [rc_i_natAbs_of_nonpos (Int.le_of_lt hx_neg), Int.natAbs_of_nonneg (Int.le_of_lt h2),
        Int.neg_mul, Int.neg_neg]⟩
  · have hx_neg : x < 0 := i_lt_of_le_ne (Int.not_lt.mp h1) hx
    have hy_neg : y < 0 := i_lt_of_le_ne (Int.not_lt.mp h2) hy
    have hnn : 0 ≤ x * y := by
      have := Int.mul_pos (Int.neg_pos_of_neg hx_neg) (Int.neg_pos_of_neg hy_neg)
      rw [Int.neg_mul_neg] at this; exact Int.le_of_lt this
    refine ⟨fun _ => by
      rw [rc_i_natAbs_of_nonpos (Int.le_of_lt hx_neg), rc_i_natAbs_of_nonpos (Int.le_of_lt hy_neg),
        Int.mul_neg, Int.neg_mul], fun h => absurd h (Int.not_lt.mpr hnn)⟩

private theorem rc_roundDivExact128By64_exact (base a b c : Int64) (hc : c.toInt ≠ 0) :
    let exactQ : Rat := (base.toInt : Rat) + ((a.toInt * b.toInt : Int) : Rat) / (c.toInt : Rat)
    let off : Int := roundEvenRat exactQ - base.toInt
    (-(2^63 : Int) ≤ off ∧ off < 2^63) →
    (roundDivExact128By64 base a b c).toInt = off := by
  dsimp only
  intro hbounds
  let exactQ : Rat := (base.toInt : Rat) + ((a.toInt * b.toInt : Int) : Rat) / (c.toInt : Rat)
  unfold roundDivExact128By64; dsimp only
  have hc_ne0 : (c == 0) = false := beq_false_of_ne (fun h => hc (by rw [h]; rfl))
  by_cases ha0 : a = 0
  · subst ha0
    have h0i : (0 : Int64).toInt = 0 := rfl
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h0i, Int.zero_mul, Rat.intCast_zero,
      Rat.div_def, Rat.zero_mul, Rat.add_zero, roundEvenRat_int, Int.sub_self]
  · by_cases hb0 : b = 0
    · subst hb0
      have h0i : (0 : Int64).toInt = 0 := rfl
      simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte, h0i, Int.mul_zero,
        Rat.intCast_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero, roundEvenRat_int, Int.sub_self]
    · have ha_ne : a.toInt ≠ 0 := fun h => ha0 (Int64.toInt_inj.mp h)
      have hb_ne : b.toInt ≠ 0 := fun h => hb0 (Int64.toInt_inj.mp h)
      simp only [beq_false_of_ne ha0, beq_false_of_ne hb0, hc_ne0, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      have hmul := multiplyUInt64_exact (i64AbsU64 a) (i64AbsU64 b)
      rw [i64AbsU64_toNat a, i64AbsU64_toNat b] at hmul
      have huc : (i64AbsU64 c).toNat = c.toInt.natAbs := i64AbsU64_toNat c
      let prodNat := (multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b)).hi.toNat * 2^64 +
          (multiplyUInt64 (i64AbsU64 a) (i64AbsU64 b)).lo.toNat
      let ucNat := (i64AbsU64 c).toNat
      have huc_pos : 0 < ucNat := by
        dsimp only [ucNat]; rw [huc]; exact Int.natAbs_pos.mpr hc
      have hprod_eq : prodNat = (a.toInt * b.toInt).natAbs := by
        dsimp only [prodNat]; rw [hmul, Int.natAbs_mul]
      let neg := ((decide (a < 0)) != (decide (b < 0))) != (decide (c < 0))
      have hab_ne : a.toInt * b.toInt ≠ 0 := Int.mul_ne_zero ha_ne hb_ne
      have hneg_iff : neg = true ↔ (a.toInt * b.toInt) * c.toInt < 0 := by
        have h0 : (0 : Int64).toInt = 0 := rfl
        have hlt : ∀ x : Int64, decide (x < 0) = decide (x.toInt < 0) :=
          fun x => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, h0])
        dsimp only [neg]
        rw [hlt a, hlt b, hlt c, ← rc_i_mul_sign_neg_iff ha_ne hb_ne,
          ← rc_i_mul_sign_neg_iff hab_ne hc, decide_eq_true_eq]
      let q0 := prodNat / ucNat
      let rem := prodNat % ucNat
      let qFin :=
        if 2 * rem > ucNat then q0 + 1
        else if 2 * rem == ucNat then
          let vLo := base.toInt + (if neg then -(q0 : Int) else (q0 : Int))
          if vLo % 2 != 0 then q0 + 1 else q0
        else q0
      let offInt : Int := if neg then -(qFin : Int) else (qFin : Int)
      have hfrac_eq : ((a.toInt * b.toInt : Int) : Rat) / (c.toInt : Rat) =
          (if neg then -((prodNat : Int) : Rat) else ((prodNat : Int) : Rat)) /
            ((ucNat : Int) : Rat) := by
        have huc_ne : ((ucNat : Int) : Rat) ≠ 0 :=
          rc_rat_int_ne_zero (Int.ne_of_gt (Int.natCast_pos.mpr huc_pos))
        have hc_neQ : (c.toInt : Rat) ≠ 0 := rc_rat_int_ne_zero hc
        have hcr := rc_i_natAbs_cross hab_ne hc
        have hm : ((a.toInt * b.toInt : Int) : Rat) * ((ucNat : Int) : Rat) =
            (if neg then -((prodNat : Int) : Rat) else ((prodNat : Int) : Rat)) *
              (c.toInt : Rat) := by
          cases hn : neg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hnn : 0 ≤ (a.toInt * b.toInt) * c.toInt := Int.not_lt.mp fun hlt => by
              rw [hneg_iff.mpr hlt] at hn; cases hn
            have hint : (a.toInt * b.toInt) * (ucNat : Int) = (prodNat : Int) * c.toInt := by
              dsimp only [ucNat]; rw [huc, hprod_eq]; exact hcr.1 hnn
            rw [← Rat.intCast_mul, ← Rat.intCast_mul, hint]
          · simp only [↓reduceIte]
            have hneg' : (a.toInt * b.toInt) * c.toInt < 0 := hneg_iff.mp hn
            have hint : (a.toInt * b.toInt) * (ucNat : Int) = -(prodNat : Int) * c.toInt := by
              dsimp only [ucNat]; rw [huc, hprod_eq, Int.neg_mul]; exact hcr.2 hneg'
            rw [← Rat.intCast_neg, ← Rat.intCast_mul, ← Rat.intCast_mul, hint]
        have hstep := congrArg (· * ((ucNat : Int) : Rat)⁻¹ * (c.toInt : Rat)⁻¹) hm
        rw [Rat.div_def, Rat.div_def]
        rw [Rat.mul_assoc ((a.toInt * b.toInt : Int) : Rat), Rat.mul_inv_cancel _ huc_ne,
          Rat.mul_one, rc_rat_mul_right_comm _ (c.toInt : Rat), Rat.mul_assoc _ (c.toInt : Rat),
          Rat.mul_inv_cancel _ hc_neQ, Rat.mul_one] at hstep
        exact hstep
      have hround_eq : roundEvenRat exactQ = base.toInt + offInt := by
        dsimp only [exactQ]; rw [hfrac_eq]
        exact rc_roundEven_div_step base.toInt prodNat ucNat neg huc_pos
      have hoff_eq : offInt = roundEvenRat exactQ - base.toInt := by
        rw [hround_eq, rc_i_add_sub_cancel_l']
      change (Int64.ofInt offInt).toInt = _
      rw [hoff_eq]
      exact int64_ofInt_toInt_exact hbounds.1 hbounds.2

private theorem rc_canonicalizeSegI64_eq (p1 p2 : PointI64) :
    let (a, b) := canonicalizeSegI64 p1 p2
    (a.toPoint64, b.toPoint64) = canonicalizeSeg p1.toPoint64 p2.toPoint64 := by
  unfold canonicalizeSegI64 canonicalizeSeg PointI64.toPoint64
  dsimp only
  have hgt : decide (p2.y > p1.y) = decide (p2.y.toInt > p1.y.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt
  have heq : (p2.y == p1.y) = (p2.y.toInt == p1.y.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact Int64.toInt_inj.symm
  have hlt : decide (p2.x < p1.x) = decide (p2.x.toInt < p1.x.toInt) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt
  rw [hgt, heq, hlt]
  cases (decide (p2.y.toInt > p1.y.toInt) ||
    (p2.y.toInt == p1.y.toInt && decide (p2.x.toInt < p1.x.toInt))) <;> rfl

private theorem rc_clampI64_toInt (v lo hi : Int64) :
    (clampI64 v lo hi).toInt = clampInt v.toInt lo.toInt hi.toInt := by
  unfold clampI64 clampInt
  by_cases h1 : v < lo
  · rw [ite_eq_left h1, ite_eq_left (Int64.lt_iff_toInt_lt.mp h1)]
  · have h1' : ¬ (v.toInt < lo.toInt) := fun h => h1 (Int64.lt_iff_toInt_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : v > hi
    · rw [ite_eq_left h2, ite_eq_left (Int64.lt_iff_toInt_lt.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (Int64.lt_iff_toInt_lt.mpr h))]

private theorem rc_lerp_between_endpoints {u1 u2 uE v1 v2 : Int}
    (hne : u1 ≠ u2) (h1 : min u1 u2 ≤ uE) (h2 : uE ≤ max u1 u2) :
    let vExact : Rat := (v1 : Rat) + (((uE - u1) * (v2 - v1) : Int) : Rat) / ((u2 - u1 : Int) : Rat)
    ((min v1 v2 : Int) : Rat) ≤ vExact ∧ vExact ≤ ((max v1 v2 : Int) : Rat) := by
  dsimp only
  let t : Rat := ((uE - u1 : Int) : Rat) / ((u2 - u1 : Int) : Rat)
  have hre : (v1 : Rat) + (((uE - u1) * (v2 - v1) : Int) : Rat) / ((u2 - u1 : Int) : Rat) =
      ((1 : Rat) - t) * (v1 : Rat) + t * (v2 : Rat) := by
    dsimp only [t]
    rw [Rat.intCast_mul, Rat.intCast_sub v2 v1, Rat.div_def, Rat.div_def, rc_rat_sub_mul,
      Rat.one_mul, rc_rat_mul_right_comm ((uE - u1 : Int) : Rat), rc_rat_mul_sub,
      Rat.add_comm ((v1 : Rat) - _), @Rat.sub_eq_add_neg (v1 : Rat), ← Rat.add_assoc,
      Rat.add_comm _ (v1 : Rat), Rat.add_assoc (v1 : Rat), ← Rat.sub_eq_add_neg]
  have ht_bnds : 0 ≤ t ∧ t ≤ 1 := by
    dsimp only [t]
    change (if u1 ≤ u2 then u1 else u2) ≤ uE at h1
    change uE ≤ (if u1 ≤ u2 then u2 else u1) at h2
    by_cases hp : 0 < u2 - u1
    · have hle12 : u1 ≤ u2 := Int.le_of_lt (Int.sub_pos.mp hp)
      rw [ite_eq_left hle12] at h1 h2
      exact ⟨rat_div_nonneg (Int.sub_nonneg.mpr h1) hp,
        rat_div_le_int (c := 1) hp (by rw [Int.one_mul]; exact rc_i_sub_le_sub h2 (Int.le_refl _))⟩
    · have hlt21 : u2 < u1 :=
        i_lt_of_le_ne (Int.not_lt.mp fun h => hp (Int.sub_pos.mpr h)) hne.symm
      have hn : 0 < u1 - u2 := Int.sub_pos.mpr hlt21
      rw [ite_eq_right (Int.not_le.mpr hlt21)] at h1 h2
      have hneg : ((uE - u1 : Int) : Rat) / ((u2 - u1 : Int) : Rat) =
          ((u1 - uE : Int) : Rat) / ((u1 - u2 : Int) : Rat) := by
        have h0 := rc_rat_div_cancel_mul_left (a := uE - u1) (b := u2 - u1) (c := -1) (by decide)
        rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_sub, Int.neg_sub] at h0
        exact h0.symm
      rw [hneg]
      exact ⟨rat_div_nonneg (Int.sub_nonneg.mpr h2) hn,
        rat_div_le_int (c := 1) hn (by rw [Int.one_mul]; exact rc_i_sub_le_sub (Int.le_refl _) h1)⟩
  rw [hre]
  have h1mt : 0 ≤ (1 : Rat) - t := (Rat.le_iff_sub_nonneg _ _).mp ht_bnds.2
  have hlo1 : ((min v1 v2 : Int) : Rat) ≤ (v1 : Rat) := rat_intCast_le (i_min_le_l _ _)
  have hlo2 : ((min v1 v2 : Int) : Rat) ≤ (v2 : Rat) := rat_intCast_le (i_min_le_r _ _)
  have hhi1 : (v1 : Rat) ≤ ((max v1 v2 : Int) : Rat) := rat_intCast_le (i_le_max_l _ _)
  have hhi2 : (v2 : Rat) ≤ ((max v1 v2 : Int) : Rat) := rat_intCast_le (i_le_max_r _ _)
  have hpart : ∀ c : Rat, ((1 : Rat) - t) * c + t * c = c := fun c => by
    rw [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul]
  exact ⟨by have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left hlo1 h1mt)
              (rat_mul_le_mul_of_nonneg_left hlo2 ht_bnds.1)
            rwa [hpart] at h,
    by have h := rat_add_le_add (rat_mul_le_mul_of_nonneg_left hhi1 h1mt)
         (rat_mul_le_mul_of_nonneg_left hhi2 ht_bnds.1)
       rwa [hpart] at h⟩

private theorem rc_triSign_same_pos {x y d : Int} (hd : d ≠ 0)
    (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    (decide (triSign (x * d) > 0) == decide (triSign (y * d) > 0)) = true := by
  have hmul : ∀ u v : Int, (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) →
      (decide (triSign u > 0) == decide (triSign v > 0)) = true := by
    intro u v huv; unfold triSign
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [hu, hv, ↓reduceIte]; rfl
    · simp only [hu, hv, Int.not_lt.mpr (Int.le_of_lt hu), Int.not_lt.mpr (Int.le_of_lt hv),
        ↓reduceIte]; rfl
  by_cases hdp : 0 < d
  · apply hmul
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨Int.mul_pos hx hdp, Int.mul_pos hy hdp⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := Int.mul_pos (Int.neg_pos_of_neg hx) hdp; rw [Int.neg_mul] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
      · have := Int.mul_pos (Int.neg_pos_of_neg hy) hdp; rw [Int.neg_mul] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
  · have hdn : d < 0 := i_lt_of_le_ne (Int.not_lt.mp hdp) hd
    apply hmul
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := Int.mul_pos hx (Int.neg_pos_of_neg hdn); rw [Int.mul_neg] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
      · have := Int.mul_pos hy (Int.neg_pos_of_neg hdn); rw [Int.mul_neg] at this
        have := Int.neg_neg_of_pos this; rwa [Int.neg_neg] at this
    · refine Or.inl ⟨?_, ?_⟩
      · have := Int.mul_pos (Int.neg_pos_of_neg hx) (Int.neg_pos_of_neg hdn)
        rwa [Int.neg_mul_neg] at this
      · have := Int.mul_pos (Int.neg_pos_of_neg hy) (Int.neg_pos_of_neg hdn)
        rwa [Int.neg_mul_neg] at this

private theorem rc_straddle_of_opp_sign {u1 u2 uE d : Int} (hd : d ≠ 0)
    (hs : ¬((decide (triSign ((uE - u1) * d) > 0) ==
             decide (triSign ((uE - u2) * d) > 0)) = true)) :
    min u1 u2 ≤ uE ∧ uE ≤ max u1 u2 := by
  have hnl : ¬(u1 < uE ∧ u2 < uE) := fun ⟨h1, h2⟩ =>
    hs (rc_triSign_same_pos hd (Or.inl ⟨Int.sub_pos.mpr h1, Int.sub_pos.mpr h2⟩))
  have hng : ¬(uE < u1 ∧ uE < u2) := fun ⟨h1, h2⟩ =>
    hs (rc_triSign_same_pos hd (Or.inr ⟨i_sub_neg h1, i_sub_neg h2⟩))
  constructor
  · by_cases h : u1 ≤ uE
    · exact i_min_le_of_le (Or.inl h)
    · have h2 : u2 ≤ uE := Int.not_lt.mp fun h2 => hng ⟨Int.not_le.mp h, h2⟩
      exact i_min_le_of_le (Or.inr h2)
  · by_cases h : uE ≤ u1
    · exact i_le_max_of_le (Or.inl h)
    · have h2 : uE ≤ u2 := Int.not_lt.mp fun h2 => hnl ⟨Int.not_le.mp h, h2⟩
      exact i_le_max_of_le (Or.inr h2)

private theorem rc_i64_minmax_toInt (a b : Int64) :
    (if a ≤ b then a else b).toInt = min a.toInt b.toInt ∧
    (if a ≤ b then b else a).toInt = max a.toInt b.toInt := by
  constructor
  · change (if a ≤ b then a else b).toInt = (if a.toInt ≤ b.toInt then a.toInt else b.toInt)
    by_cases h : a ≤ b
    · rw [ite_eq_left h, ite_eq_left (Int64.le_iff_toInt_le.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hl => h (Int64.le_iff_toInt_le.mpr hl))]
  · change (if a ≤ b then b else a).toInt = (if a.toInt ≤ b.toInt then b.toInt else a.toInt)
    by_cases h : a ≤ b
    · rw [ite_eq_left h, ite_eq_left (Int64.le_iff_toInt_le.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hl => h (Int64.le_iff_toInt_le.mpr hl))]

private theorem rc_ite6_map_eq {α β : Type} (f : α → β)
    {c1 c2 c3 c4 c5 c6 c1' c2' c3' c4' c5' c6' : Bool}
    {e1 e2 e3 e4 e5 e6 fl : Option α} {e1' e2' e3' e4' e5' e6' fr : Option β}
    (hc1 : c1 = c1') (hc2 : c2 = c2') (hc3 : c3 = c3')
    (hc4 : c4 = c4') (hc5 : c5 = c5') (hc6 : c6 = c6')
    (h1 : c1' = true → e1.map f = e1') (h2 : c2' = true → e2.map f = e2')
    (h3 : c3' = true → e3.map f = e3') (h4 : c4' = true → e4.map f = e4')
    (h5 : c5' = true → e5.map f = e5') (h6 : c6' = true → e6.map f = e6')
    (hf : c1' = false → c2' = false → c3' = false → c4' = false → c5' = false → c6' = false →
      fl.map f = fr) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else fl).map f =
    (if c1' then e1' else if c2' then e2' else if c3' then e3' else if c4' then e4'
     else if c5' then e5' else if c6' then e6' else fr) := by
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  cases c1'
  · cases c2'
    · cases c3'
      · cases c4'
        · cases c5'
          · cases c6'
            · exact hf rfl rfl rfl rfl rfl rfl
            · exact h6 rfl
          · exact h5 rfl
        · exact h4 rfl
      · exact h3 rfl
    · exact h2 rfl
  · exact h1 rfl

private theorem rc_ite2_vert_map {α β : Type} (f : α → β) {bx bx' bp bp' : Bool}
    {ep fl f2 : Option α} {ep' fr f2' : Option β}
    (hbx : bx = true) (hbx' : bx' = true) (hbp : bp = false) (hbp' : bp' = false)
    (h : fl.map f = fr) :
    (if bx then (if bp then ep else fl) else f2).map f =
    (if bx' then (if bp' then ep' else fr) else f2') := by
  rw [hbx, hbx', hbp, hbp']; exact h

private theorem rc_ite2_horz_map {α β : Type} (f : α → β) {bx bx' by_ by_' bp bp' : Bool}
    {ex ep fl f2 : Option α} {ex' ep' fr f2' : Option β}
    (hbx : bx = false) (hbx' : bx' = false) (hby : by_ = true) (hby' : by_' = true)
    (hbp : bp = false) (hbp' : bp' = false) (h : fl.map f = fr) :
    (if bx then ex else if by_ then (if bp then ep else fl) else f2).map f =
    (if bx' then ex' else if by_' then (if bp' then ep' else fr) else f2') := by
  rw [hbx, hbx', hby, hby', hbp, hbp']; exact h

private theorem rc_axis_clamp_toInt (au bu av bv uE v3 v4 : Int64)
    (hau : ValidCoord au.toInt) (hbu : ValidCoord bu.toInt)
    (hav : ValidCoord av.toInt) (hbv : ValidCoord bv.toInt) (huE : ValidCoord uE.toInt)
    (hne : au.toInt ≠ bu.toInt)
    (hstrad : min au.toInt bu.toInt ≤ uE.toInt ∧ uE.toInt ≤ max au.toInt bu.toInt) :
    let vExact : Rat := (av.toInt : Rat) +
      (((uE.toInt - au.toInt) * (bv.toInt - av.toInt) : Int) : Rat) /
        ((bu.toInt - au.toInt : Int) : Rat)
    (clampI64 (av + roundDivExact128By64 av (uE - au) (bv - av) (bu - au))
      (if v3 ≤ v4 then v3 else v4) (if v3 ≤ v4 then v4 else v3)).toInt =
    clampInt (roundEvenRat vExact) (min v3.toInt v4.toInt) (max v3.toInt v4.toInt) := by
  dsimp only
  have hsub1 : noInt64SubOverflow uE au := rc_valid_diff_bounds huE hau
  have hsub2 : noInt64SubOverflow bv av := rc_valid_diff_bounds hbv hav
  have hsub3 : noInt64SubOverflow bu au := rc_valid_diff_bounds hbu hau
  let vExact : Rat := (av.toInt : Rat) +
    (((uE.toInt - au.toInt) * (bv.toInt - av.toInt) : Int) : Rat) /
      ((bu.toInt - au.toInt : Int) : Rat)
  have hv_in : ((min av.toInt bv.toInt : Int) : Rat) ≤ vExact ∧
      vExact ≤ ((max av.toInt bv.toInt : Int) : Rat) :=
    rc_lerp_between_endpoints hne hstrad.1 hstrad.2
  have hr := roundEvenRat_mono_bounds hv_in.1 hv_in.2
  have hrv : ValidCoord (roundEvenRat vExact) :=
    ⟨Int.le_trans (rc_i_le_min hav.1 hbv.1) hr.1, Int.le_trans hr.2 (rc_i_max_le hav.2 hbv.2)⟩
  have hdv_eq : (roundDivExact128By64 av (uE - au) (bv - av) (bu - au)).toInt =
      roundEvenRat vExact - av.toInt := by
    have hdu_ne : (bu - au).toInt ≠ 0 := by
      rw [rc_int64_sub_exact hsub3]
      exact fun h => hne (Int.eq_of_sub_eq_zero h).symm
    have hr := rc_roundDivExact128By64_exact av (uE - au) (bv - av) (bu - au) hdu_ne
    rw [rc_int64_sub_exact hsub1, rc_int64_sub_exact hsub2, rc_int64_sub_exact hsub3] at hr
    exact hr (rc_valid_diff_bounds hrv hav)
  have hadd_ok : noInt64AddOverflow av (roundDivExact128By64 av (uE - au) (bv - av) (bu - au)) := by
    unfold noInt64AddOverflow; rw [hdv_eq, rc_i_add_sub_cancel_l]
    exact rc_valid_i64_bounds hrv
  have hmm := rc_i64_minmax_toInt v3 v4
  rw [rc_clampI64_toInt, rc_int64_add_exact hadd_ok, hdv_eq, rc_i_add_sub_cancel_l, hmm.1, hmm.2]

private theorem rc_col_map_eq (p a b : PointI64) :
    (if pointI64Eq2D p a || pointI64Eq2D p b then some p
     else if a.y == b.y then
       if decide (p.x > a.x) == decide (p.x < b.x) then some p else none
     else if decide (p.y > a.y) == decide (p.y < b.y) then some p else none).map
      PointI64.toPoint64 =
    (if p.toPoint64.eq2D a.toPoint64 || p.toPoint64.eq2D b.toPoint64 then some p.toPoint64
     else if a.toPoint64.y == b.toPoint64.y then
       if decide (p.toPoint64.x > a.toPoint64.x) == decide (p.toPoint64.x < b.toPoint64.x) then
         some p.toPoint64
       else none
     else if decide (p.toPoint64.y > a.toPoint64.y) == decide (p.toPoint64.y < b.toPoint64.y) then
       some p.toPoint64
     else none) := by
  have heqI : ∀ x y : Int64, (x == y) = (x.toInt == y.toInt) :=
    fun x y => Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Int64.toInt_inj.symm)
  have hltI : ∀ x y : Int64, decide (x < y) = decide (x.toInt < y.toInt) :=
    fun x y => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact Int64.lt_iff_toInt_lt)
  have heq2d : ∀ x y : PointI64, pointI64Eq2D x y = x.toPoint64.eq2D y.toPoint64 := by
    intro x y; unfold pointI64Eq2D Point64.eq2D PointI64.toPoint64; rw [heqI, heqI]
  rw [heq2d, heq2d]
  cases (p.toPoint64.eq2D a.toPoint64 || p.toPoint64.eq2D b.toPoint64)
  · unfold PointI64.toPoint64; dsimp only
    rw [heqI, hltI, hltI, hltI, hltI]
    cases (a.y.toInt == b.y.toInt)
    · cases (decide (p.y.toInt > a.y.toInt) == decide (p.y.toInt < b.y.toInt)) <;> rfl
    · cases (decide (p.x.toInt > a.x.toInt) == decide (p.x.toInt < b.x.toInt)) <;> rfl
  · rfl

private theorem rc_strad_axis_vert {p1 p2 p3 p4 : PointI64}
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y)
    (hs1 : (decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = false) :
    min p1.x.toInt p2.x.toInt ≤ p3.x.toInt ∧ p3.x.toInt ≤ max p1.x.toInt p2.x.toInt := by
  have hxe : p3.x.toInt = p4.x.toInt := by rw [hx]
  have hs1n : ¬((decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = true) := by
    rw [hs1]; decide
  have hc1' : cross2 p1.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.x.toInt - p1.x.toInt) * (p4.y.toInt - p3.y.toInt) := by
    unfold cross2 PointI64.toPoint64; dsimp only; rw [hxe, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hc2' : cross2 p2.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.x.toInt - p2.x.toInt) * (p4.y.toInt - p3.y.toInt) := by
    unfold cross2 PointI64.toPoint64; dsimp only; rw [hxe, Int.sub_self, Int.mul_zero, Int.sub_zero]
  have hdy_ne : p4.y.toInt - p3.y.toInt ≠ 0 := fun h =>
    hny (Int64.toInt_inj.mp (Int.eq_of_sub_eq_zero h).symm)
  rw [crossProductSign64_exact, crossProductSign64_exact, hc1', hc2'] at hs1n
  exact rc_straddle_of_opp_sign hdy_ne hs1n

private theorem rc_strad_axis_horz {p1 p2 p3 p4 : PointI64}
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x)
    (hs1 : (decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = false) :
    min p1.y.toInt p2.y.toInt ≤ p3.y.toInt ∧ p3.y.toInt ≤ max p1.y.toInt p2.y.toInt := by
  have hye : p3.y.toInt = p4.y.toInt := by rw [hy]
  have hs1n : ¬((decide (crossProductSign64 p1.toPoint64 p3.toPoint64 p4.toPoint64 > 0) ==
      decide (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 > 0)) = true) := by
    rw [hs1]; decide
  have hc1' : cross2 p1.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.y.toInt - p1.y.toInt) * (-(p4.x.toInt - p3.x.toInt)) := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [hye, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.mul_neg]
  have hc2' : cross2 p2.toPoint64 p3.toPoint64 p4.toPoint64 =
      (p3.y.toInt - p2.y.toInt) * (-(p4.x.toInt - p3.x.toInt)) := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [hye, Int.sub_self, Int.mul_zero, Int.zero_sub, Int.mul_neg]
  have hdx_ne : -(p4.x.toInt - p3.x.toInt) ≠ 0 := fun h =>
    hnx (Int64.toInt_inj.mp (Int.eq_of_sub_eq_zero (Int.neg_eq_zero.mp h)).symm)
  rw [crossProductSign64_exact, crossProductSign64_exact, hc1', hc2'] at hs1n
  exact rc_straddle_of_opp_sign hdx_ne hs1n

private theorem getSegmentIntersectionI64_128_eq_exact (p1 p2 p3 p4 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    (getSegmentIntersectionI64_128 p1 p2 p3 p4).map PointI64.toPoint64 =
      getSegmentIntersectionExact p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 := by
  have hc1 := (rc_crossProductSignI64_exact p1 p3 p4 h1 h3 h4).2.2.2.2
  have hc2 := (rc_crossProductSignI64_exact p2 p3 p4 h2 h3 h4).2.2.2.2
  have hc3 := (rc_crossProductSignI64_exact p3 p1 p2 h3 h1 h2).2.2.2.2
  have hc4 := (rc_crossProductSignI64_exact p4 p1 p2 h4 h1 h2).2.2.2.2
  unfold getSegmentIntersectionI64_128 getSegmentIntersectionExact
  dsimp only
  apply rc_ite6_map_eq PointI64.toPoint64 (by rw [hc1]) (by rw [hc2]) (by rw [hc1, hc2])
    (by rw [hc3]) (by rw [hc4]) (by rw [hc3, hc4])
  · intro _; rw [hc2]; cases (crossProductSign64 p2.toPoint64 p3.toPoint64 p4.toPoint64 == 0)
    · exact rc_col_map_eq p1 p3 p4
    · rfl
  · intro _; exact rc_col_map_eq p2 p3 p4
  · intro _; rfl
  · intro _; exact rc_col_map_eq p3 p1 p2
  · intro _; exact rc_col_map_eq p4 p1 p2
  · intro _; rfl
  · intro _ _ hs1 _ _ _
    have hcan := rc_canonicalizeSegI64_eq p1 p2
    rcases hcab : canonicalizeSegI64 p1 p2 with ⟨a, b⟩
    rw [hcab] at hcan; dsimp only at hcan
    have hpair : (a = p1 ∧ b = p2) ∨ (a = p2 ∧ b = p1) := by
      unfold canonicalizeSegI64 at hcab
      by_cases hc : (decide (p2.y > p1.y) || (p2.y == p1.y && decide (p2.x < p1.x))) = true
      · rw [ite_eq_left hc] at hcab; injection hcab with ha hb; exact Or.inr ⟨ha.symm, hb.symm⟩
      · rw [ite_eq_right hc] at hcab; injection hcab with ha hb; exact Or.inl ⟨ha.symm, hb.symm⟩
    rcases (hpair.elim (fun ⟨ha, hb⟩ => And.intro (ha ▸ h1) (hb ▸ h2))
      (fun ⟨ha, hb⟩ => And.intro (ha ▸ h2) (hb ▸ h1))) with ⟨hav, hbv⟩
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · have hxe : p3.x.toInt = p4.x.toInt := by rw [hx]
      by_cases hpx : p1.x.toInt = p2.x.toInt
      · rw [beq_iff_eq.mpr hx, ite_eq_left rfl, beq_iff_eq.mpr (Int64.toInt_inj.mp hpx),
          ite_eq_left rfl]
        unfold PointI64.toPoint64; dsimp only
        rw [beq_iff_eq.mpr hxe, ite_eq_left rfl, beq_iff_eq.mpr hpx, ite_eq_left rfl]; rfl
      · have hax_ne : a.x.toInt ≠ b.x.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hpx) (fun ⟨ha, hb⟩ => ha ▸ hb ▸ Ne.symm hpx)
        have hstrad12 := rc_strad_axis_vert hx hny hs1
        have hstrad_x : min a.x.toInt b.x.toInt ≤ p3.x.toInt ∧
            p3.x.toInt ≤ max a.x.toInt b.x.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hstrad12)
            (fun ⟨ha, hb⟩ => by rw [ha, hb, rc_i_min_comm, rc_i_max_comm]; exact hstrad12)
        have hpxi : p1.x ≠ p2.x := fun h => hpx (by rw [h])
        apply rc_ite2_vert_map PointI64.toPoint64 (beq_iff_eq.mpr hx) (beq_iff_eq.mpr hxe)
          (beq_false_of_ne hpxi) (beq_false_of_ne hpx)
        rw [← hcan]; dsimp only [PointI64.toPoint64, Option.map_some]
        have hy_fin := rc_axis_clamp_toInt a.x b.x a.y b.y p3.x p3.y p4.y
          hav.1 hbv.1 hav.2 hbv.2 h3.1 hax_ne hstrad_x
        exact congrArg some (by rw [hy_fin]; rfl)
    · have hye : p3.y.toInt = p4.y.toInt := by rw [hy]
      have hnxI : p3.x.toInt ≠ p4.x.toInt := fun h => hnx (Int64.toInt_inj.mp h)
      by_cases hpy : p1.y.toInt = p2.y.toInt
      · have hneF : ¬(false = true) := by decide
        rw [beq_false_of_ne hnx, ite_eq_right hneF, beq_iff_eq.mpr hy, ite_eq_left rfl,
          beq_iff_eq.mpr (Int64.toInt_inj.mp hpy), ite_eq_left rfl]
        unfold PointI64.toPoint64; dsimp only
        rw [beq_false_of_ne hnxI, ite_eq_right hneF, beq_iff_eq.mpr hye, ite_eq_left rfl,
          beq_iff_eq.mpr hpy, ite_eq_left rfl]; rfl
      · have hay_ne : a.y.toInt ≠ b.y.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hpy) (fun ⟨ha, hb⟩ => ha ▸ hb ▸ Ne.symm hpy)
        have hstrad12 := rc_strad_axis_horz hy hnx hs1
        have hstrad_y : min a.y.toInt b.y.toInt ≤ p3.y.toInt ∧
            p3.y.toInt ≤ max a.y.toInt b.y.toInt :=
          hpair.elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ hstrad12)
            (fun ⟨ha, hb⟩ => by rw [ha, hb, rc_i_min_comm, rc_i_max_comm]; exact hstrad12)
        have hpyi : p1.y ≠ p2.y := fun h => hpy (by rw [h])
        apply rc_ite2_horz_map PointI64.toPoint64 (beq_false_of_ne hnx) (beq_false_of_ne hnxI)
          (beq_iff_eq.mpr hy) (beq_iff_eq.mpr hye) (beq_false_of_ne hpyi) (beq_false_of_ne hpy)
        rw [← hcan]; dsimp only [PointI64.toPoint64, Option.map_some]
        have hx_fin := rc_axis_clamp_toInt a.y b.y a.x b.x p3.y p3.x p4.x
          hav.2 hbv.2 hav.1 hbv.1 h3.2 hay_ne hstrad_y
        exact congrArg some (by rw [hx_fin]; rfl)

public section

/--
  **TRACK B HEADLINE THEOREM (`getSegmentIntersectionI64_128_exact`)**:
  Across ALL `ValidI64` (`±MAX_COORD`) inputs and any non-degenerate axis-aligned edge `[p3, p4]`:
  1. ZERO `Int64` subtraction or addition overflow;
  2. Returns `none` iff `¬ SegsIntersectSpecQ ... true`;
  3. Returns `some ip` with `ValidI64 ip`, `SegsIntersectSpecQ ... true`, `onAxisAlignedEdge`,
     EXACT `0` normal error, AND `≤ 1/2` tangential error relative to `exactCrossingQ`!
-/
theorem getSegmentIntersectionI64_128_exact (p1 p2 p3 p4 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionI64_128 p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true
    | some ip =>
      ValidI64 ip ∧
      SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true ∧
      onAxisAlignedEdge ip.toPoint64 p3.toPoint64 p4.toPoint64 ∧
      let (qx, qy) := exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
      (p3.x = p4.x → ip.x = p3.x ∧ ratAbs ((ip.y.toInt : Rat) - qy) ≤ (1 : Rat) / 2) ∧
      (p3.y = p4.y → ip.y = p3.y ∧ ratAbs ((ip.x.toInt : Rat) - qx) ≤ (1 : Rat) / 2) := by
  have haxis64 : (p3.toPoint64.x = p4.toPoint64.x ∧ p3.toPoint64.y ≠ p4.toPoint64.y) ∨
      (p3.toPoint64.y = p4.toPoint64.y ∧ p3.toPoint64.x ≠ p4.toPoint64.x) := by
    unfold PointI64.toPoint64
    rcases haxis with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · left; exact ⟨by rw [hx], fun h => hny (Int64.toInt_inj.mp h)⟩
    · right; exact ⟨by rw [hy], fun h => hnx (Int64.toInt_inj.mp h)⟩
  have hsp := getSegmentIntersectionExact_spec
    p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 haxis64
  have heq := getSegmentIntersectionI64_128_eq_exact p1 p2 p3 p4 h1 h2 h3 h4 haxis
  cases hres : getSegmentIntersectionI64_128 p1 p2 p3 p4 with
  | none =>
    rw [hres] at heq; dsimp only [Option.map_none] at heq; rw [← heq] at hsp; exact hsp
  | some ip =>
    rw [hres] at heq; dsimp only [Option.map_some] at heq; rw [← heq] at hsp
    have hip_valid : ValidI64 ip := by
      unfold ValidI64 at h3 h4 ⊢
      have hon := hsp.2.1
      unfold onAxisAlignedEdge PointI64.toPoint64 at hon; dsimp only at hon
      rcases hon with hv | hh
      · exact ⟨hv.2.1 ▸ h3.1, Int.le_trans (rc_i_le_min h3.2.1 h4.2.1) hv.2.2.1,
          Int.le_trans hv.2.2.2 (rc_i_max_le h3.2.2 h4.2.2)⟩
      · exact ⟨⟨Int.le_trans (rc_i_le_min h3.1.1 h4.1.1) hh.2.2.1,
          Int.le_trans hh.2.2.2 (rc_i_max_le h3.1.2 h4.1.2)⟩, hh.2.1 ▸ h3.2⟩
    refine ⟨hip_valid, hsp.1, hsp.2.1, ?_, ?_⟩
    · intro hx
      have hv := hsp.2.2.1 (by unfold PointI64.toPoint64; rw [hx])
      exact ⟨Int64.toInt_inj.mp hv.1, hv.2⟩
    · intro hy
      have hh := hsp.2.2.2 (by unfold PointI64.toPoint64; rw [hy])
      exact ⟨Int64.toInt_inj.mp hh.1, hh.2⟩

theorem rectClip_crossProductSignI64_exact (p1 p2 p3 : PointI64)
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) :
    noInt64SubOverflow p2.x p1.x ∧ noInt64SubOverflow p3.y p2.y ∧
    noInt64SubOverflow p2.y p1.y ∧ noInt64SubOverflow p3.x p2.x ∧
    crossProductSignI64 p1 p2 p3 = crossProductSign64 p1.toPoint64 p2.toPoint64 p3.toPoint64 :=
  rc_crossProductSignI64_exact p1 p2 p3 h1 h2 h3

end

end LeanQbe.T.Examples.Clipper2.Proofs
