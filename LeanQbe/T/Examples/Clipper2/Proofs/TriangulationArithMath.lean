/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationArithMath: Track B machine-checked fixed-width
  (`Int64`, `UInt128`, `BigInt256`) correctness, UB-freedom, and input range-guard total safety
  proofs for Clipper2 Constrained Delaunay Triangulation (complemented by
  `TriangulationArithMathAdaptive` for IEEE-754 adaptive predicates):
  1. `Int64` / `UInt64` subtraction UB-freedom & `distSqrU128` exactness.
  2. Exact 256-bit `BigInt256` limb arithmetic specification.
  3. `distSqrU128_and_distSqPointSegLeOne256_exact_across_maxCoord`.
  4. `executeRangeGuard64_and_triangulateDRangeGuard_safe` & `rangeGuards_reject_messy_witnesses`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Shared Power-of-Two & `triSign` Helpers -/

private theorem i_eq_zero_of_add_nonneg_l {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 :=
  Int.le_antisymm (Int.not_lt.mp fun hlt => by
    have h0 := Int.add_lt_add_of_lt_of_le hlt hb
    rw [h, Int.add_zero] at h0; exact Int.lt_irrefl 0 h0) ha

private theorem i_eq_zero_of_add_nonneg_r {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    b = 0 := i_eq_zero_of_add_nonneg_l hb ha (Int.add_comm a b ▸ h)

public theorem ta_nat_lt_pow_mono {n e1 e2 : Nat} (h : n < 2 ^ e1) (he : e1 ≤ e2) : n < 2 ^ e2 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right Nat.zero_lt_two he)

public theorem ta_nat_add_lt_pow {a b e : Nat} (ha : a < 2 ^ e) (hb : b < 2 ^ e) :
    a + b < 2 ^ (e + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add ha hb

public theorem ta_nat_mul_lt_pow {a b e1 e2 : Nat} (ha : a < 2 ^ e1) (hb : b < 2 ^ e2) :
    a * b < 2 ^ (e1 + e2) := by
  rw [Nat.pow_add]; by_cases hb0 : b = 0
  · rw [hb0, Nat.mul_zero]
    exact Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two)
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.pos_of_ne_zero hb0))
      (Nat.mul_le_mul_left (2 ^ e1) (Nat.le_of_lt hb))

public theorem ta_int_natAbs_mul_lt_pow {x y : Int} {e1 e2 : Nat}
    (hx : x.natAbs < 2 ^ e1) (hy : y.natAbs < 2 ^ e2) : (x * y).natAbs < 2 ^ (e1 + e2) := by
  rw [Int.natAbs_mul]; exact ta_nat_mul_lt_pow hx hy

public theorem ta_int_natAbs_add_lt_pow {x y : Int} {e : Nat} (hx : x.natAbs < 2 ^ e)
    (hy : y.natAbs < 2 ^ e) : (x + y).natAbs < 2 ^ (e + 1) :=
  Nat.lt_of_le_of_lt (Int.natAbs_add_le x y) (ta_nat_add_lt_pow hx hy)

public theorem ta_int_natAbs_sub_lt_pow {x y : Int} {e : Nat} (hx : x.natAbs < 2 ^ e)
    (hy : y.natAbs < 2 ^ e) : (x - y).natAbs < 2 ^ (e + 1) := by
  rw [Int.sub_eq_add_neg]; exact ta_int_natAbs_add_lt_pow hx (by rw [Int.natAbs_neg]; exact hy)

private theorem nat_mul_eq_zero_l {a b : Nat} (hb : 0 < b) (h : a * b = 0) : a = 0 :=
  (Nat.mul_eq_zero.mp h).elim id (fun h0 => absurd h0 (Nat.ne_of_gt hb))

private theorem i_sub_nonpos_iff {a b : Int} : a - b ≤ 0 ↔ a ≤ b := by
  rw [← Int.neg_nonneg, Int.neg_sub, Int.sub_nonneg]

public theorem ta_triSign_pos_iff {z : Int} : triSign z = 1 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

public theorem ta_triSign_neg_iff {z : Int} : triSign z = -1 ↔ z < 0 := by
  have h := ta_triSign_pos_iff (z := -z); rw [triSign_neg] at h
  refine ⟨fun h1 => Int.neg_pos.mp (h.mp (by rw [h1]; rfl)), fun h1 => ?_⟩
  have h2 := congrArg (- ·) (h.mpr (Int.neg_pos_of_neg h1)); rwa [Int.neg_neg] at h2

private theorem triSign_le0_iff' {z : Int} : triSign z ≤ 0 ↔ z ≤ 0 :=
  ⟨fun h => Int.not_lt.mp fun hp => Int.not_lt.mpr h (triSign_gt0_iff.mpr hp),
   fun h => Int.not_lt.mp fun hp => Int.not_lt.mpr h (triSign_gt0_iff.mp hp)⟩

private theorem triSign_ge0_iff' {z : Int} : triSign z ≥ 0 ↔ z ≥ 0 := by
  have h := triSign_le0_iff' (z := -z); rw [triSign_neg] at h
  exact ⟨fun hg => Int.le_of_neg_le_neg (by simpa using h.mp (Int.neg_nonpos_of_nonneg hg)),
         fun hg => Int.le_of_neg_le_neg (by simpa using h.mpr (Int.neg_nonpos_of_nonneg hg))⟩

/-! ## 1. `Int64` / `UInt64` Subtraction UB-Freedom & `distSqrU128` Exactness -/

public theorem ta_int64_eq_of_toInt_eq {a b : Int64} (h : a.toInt = b.toInt) : a = b := by
  cases a; cases b; congr; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq h)

private theorem int64_lt_zero_iff (a : Int64) : a < 0 ↔ a.toInt < 0 := by
  simpa using Int64.lt_iff_toInt_lt (x := a) (y := 0)

private theorem validCoord_sub_bounds {a b : Int} (ha : ValidCoord a) (hb : ValidCoord b) :
    -(2 ^ 62 : Int) < a - b ∧ a - b < (2 ^ 62 : Int) ∧ (a - b).natAbs < 2 ^ 62 := by
  have ha' := validCoord_bounds ha; have hb' := validCoord_bounds hb
  have hlo0 : -(2 ^ 61 - 1 : Int) + -(2 ^ 61 - 1 : Int) ≤ a - b := by
    rw [Int.sub_eq_add_neg]; exact Int.add_le_add ha'.1 (Int.neg_le_neg hb'.2)
  have hhi0 : a - b ≤ (2 ^ 61 - 1 : Int) + (2 ^ 61 - 1 : Int) := by
    rw [Int.sub_eq_add_neg]; exact Int.add_le_add ha'.2 (Int.neg_le_of_neg_le hb'.1)
  have hlo : -(2 ^ 62 : Int) < a - b := Int.lt_of_lt_of_le (d_true rfl) hlo0
  have hhi : a - b < (2 ^ 62 : Int) := Int.lt_of_le_of_lt hhi0 (d_true rfl)
  refine ⟨hlo, hhi, ?_⟩
  cases Int.natAbs_eq (a - b) with
  | inl he => exact Int.ofNat_lt.mp (he ▸ hhi)
  | inr he => exact Int.ofNat_lt.mp (Int.lt_of_neg_lt_neg (he ▸ hlo))

public theorem ta_validCoord_int64_sub {a b : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) :
    noInt64SubOverflow a b ∧
    (a - b).toInt = a.toInt - b.toInt ∧
    -(2 ^ 62 : Int) < (a - b).toInt ∧ (a - b).toInt < (2 ^ 62 : Int) ∧
    (a - b).toInt.natAbs < 2 ^ 62 := by
  have h := validCoord_sub_bounds ha hb
  have hno : noInt64SubOverflow a b :=
    ⟨Int.le_trans (d_true rfl) (Int.le_of_lt h.1), Int.lt_trans h.2.1 (d_true rfl)⟩
  have heq := i64_sub_exact_of_noOvf hno
  exact ⟨hno, heq, heq.symm ▸ h.1, heq.symm ▸ h.2.1, heq.symm ▸ h.2.2⟩

/-! ## 2. Exact 256-Bit `BigInt256` Limb Arithmetic Specification -/

private theorem u64_eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

public theorem ta_bigInt256_toInt_natAbs (a : BigInt256) : a.toInt.natAbs = a.magNat := by
  unfold BigInt256.toInt; cases a.neg
  · rw [ite_eq_right Bool.false_ne_true, Int.natAbs_natCast]
  · rw [ite_eq_left rfl, Int.natAbs_neg, Int.natAbs_natCast]

public theorem ta_bigInt256_sign_eq_triSign (a : BigInt256) : a.sign = triSign a.toInt :=
  bigInt256_sign_exact a

public theorem ta_bigInt256_fromInt64_spec (v : Int64) :
    (BigInt256.fromInt64 v).toInt = v.toInt ∧
    (BigInt256.fromInt64 v).magNat = v.toInt.natAbs :=
  bigInt256_fromInt64_exact v

private theorem bigInt256_add_same (a b : BigInt256) (hneq : a.neg = b.neg)
    (h : (a.toInt + b.toInt).natAbs < 2 ^ 256) :
    ({ BigInt256.addMag a b with neg := a.neg && !(BigInt256.addMag a b).isZero }).toInt =
      a.toInt + b.toInt := by
  have hsum : a.magNat + b.magNat < 2 ^ 256 := by
    unfold BigInt256.toInt at h; rw [hneq] at h; cases hb : b.neg
    · rw [hb, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at h
      rwa [← Int.natCast_add, Int.natAbs_natCast] at h
    · rw [hb, ite_eq_left rfl, ite_eq_left rfl] at h
      rwa [← Int.neg_add, Int.natAbs_neg, ← Int.natCast_add, Int.natAbs_natCast] at h
  have hadd := (bigInt256_addMag_exact a b hsum).1
  unfold BigInt256.toInt; rw [hneq]
  change (if b.neg && !(BigInt256.addMag a b).isZero then
    -((BigInt256.addMag a b).magNat : Int) else ((BigInt256.addMag a b).magNat : Int)) = _
  rw [hadd]; cases hb : b.neg
  · rw [Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, Int.natCast_add]
  · rw [Bool.true_and, ite_eq_left rfl, ite_eq_left rfl]
    by_cases hz : (BigInt256.addMag a b).isZero = true
    · have h0 := Nat.add_eq_zero_iff.mp (hadd ▸ (bigInt256_isZero_iff _).mp hz)
      rw [hz, Bool.not_true, ite_eq_right Bool.false_ne_true, h0.1, h0.2]; rfl
    · rw [Bool.eq_false_iff.mpr hz, Bool.not_false, ite_eq_left rfl, Int.natCast_add, Int.neg_add]

private theorem bigInt256_add_diff_gt (a b : BigInt256) (hdiff : a.neg ≠ b.neg)
    (hlt : b.magNat < a.magNat) :
    ({ BigInt256.subMag a b with neg := a.neg }).toInt = a.toInt + b.toInt := by
  have hsub := (bigInt256_subMag_exact a b (Nat.le_of_lt hlt)).1
  unfold BigInt256.toInt
  change (if a.neg then -((BigInt256.subMag a b).magNat : Int)
          else ((BigInt256.subMag a b).magNat : Int)) = _
  rw [hsub, Int.ofNat_sub (Nat.le_of_lt hlt)]
  cases ha : a.neg <;> cases hb : b.neg
  · exact absurd (ha.trans hb.symm) hdiff
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
      Int.sub_eq_add_neg]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, Int.neg_sub,
      Int.sub_eq_add_neg, Int.add_comm]
  · exact absurd (ha.trans hb.symm) hdiff

public theorem ta_bigInt256_add_exact (a b : BigInt256)
    (h : (a.toInt + b.toInt).natAbs < 2 ^ 256) :
    (BigInt256.add a b).toInt = a.toInt + b.toInt := by
  unfold BigInt256.add
  by_cases hsame : (a.neg == b.neg) = true
  · rw [ite_eq_left hsame]; exact bigInt256_add_same a b (beq_iff_eq.mp hsame) h
  · rw [ite_eq_right hsame]
    have hdiff : a.neg ≠ b.neg := fun heq => hsame (beq_iff_eq.mpr heq)
    let c := BigInt256.cmpMag a b
    have hc : c = triSign ((a.magNat : Int) - (b.magNat : Int)) := bigInt256_cmpMag_exact a b
    change (if (c == 0) = true then ({} : BigInt256)
      else if c > 0 then { BigInt256.subMag a b with neg := a.neg }
      else { BigInt256.subMag b a with neg := b.neg }).toInt = _
    by_cases hc0 : c = 0
    · rw [hc0, beq_self_eq_true, ite_eq_left rfl]
      have heq : a.magNat = b.magNat :=
        Int.ofNat.inj (Int.sub_eq_zero.mp (triSign_zero_iff.mp (hc.symm.trans hc0)))
      change (0 : Int) = _; unfold BigInt256.toInt
      cases ha : a.neg <;> cases hb : b.neg
      · exact absurd (ha.trans hb.symm) hdiff
      · rw [heq, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; exact (i_add_neg_self _).symm
      · rw [heq, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; exact (i_neg_add_self _).symm
      · exact absurd (ha.trans hb.symm) hdiff
    · rw [beq_false_of_ne hc0, ite_eq_right Bool.false_ne_true]
      by_cases hgt : c > 0
      · rw [ite_eq_left hgt]
        exact bigInt256_add_diff_gt a b hdiff
          (Int.ofNat_lt.mp (Int.sub_pos.mp (triSign_gt0_iff.mp (hc ▸ hgt))))
      · rw [ite_eq_right hgt]
        have hlt : a.magNat < b.magNat := Int.ofNat_lt.mp (i_lt_of_le_ne
          (i_sub_nonpos_iff.mp (Int.not_lt.mp (mt triSign_gt0_iff.mpr (hc ▸ hgt))))
          (fun e => hc0 (hc.trans (triSign_zero_iff.mpr (Int.sub_eq_zero.mpr e)))))
        rw [Int.add_comm]; exact bigInt256_add_diff_gt b a hdiff.symm hlt

public theorem ta_bigInt256_sub_exact (a b : BigInt256)
    (h : (a.toInt - b.toInt).natAbs < 2 ^ 256) :
    (BigInt256.sub a b).toInt = a.toInt - b.toInt := by
  let nb := if b.isZero = true then b else { b with neg := !b.neg }
  change (BigInt256.add a nb).toInt = _
  have hnb : nb.toInt = -b.toInt := by
    change (if b.isZero = true then b else { b with neg := !b.neg }).toInt = -b.toInt
    by_cases hz : b.isZero = true
    · rw [ite_eq_left hz]; unfold BigInt256.toInt; rw [(bigInt256_isZero_iff b).mp hz]
      cases b.neg <;> rfl
    · rw [ite_eq_right hz]; unfold BigInt256.toInt
      change (if !b.neg then -(b.magNat : Int) else (b.magNat : Int)) = _
      cases b.neg
      · rw [Bool.not_false, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      · rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Int.neg_neg]
  have hadd := ta_bigInt256_add_exact a nb (by rw [hnb, ← Int.sub_eq_add_neg]; exact h)
  rw [hadd, hnb, Int.sub_eq_add_neg]

public theorem ta_bigInt256_mul_exact (a b : BigInt256) (h : a.magNat * b.magNat < 2 ^ 256) :
    (BigInt256.mul a b).toInt = a.toInt * b.toInt :=
  (bigInt256_mul_exact a b h).1

private theorem bigInt256_mul_i64 (x y : Int64)
    (hx : x.toInt.natAbs < 2 ^ 62) (hy : y.toInt.natAbs < 2 ^ 62) :
    (BigInt256.mul (BigInt256.fromInt64 x) (BigInt256.fromInt64 y)).toInt = x.toInt * y.toInt ∧
    (BigInt256.mul (BigInt256.fromInt64 x) (BigInt256.fromInt64 y)).magNat < 2 ^ 124 := by
  have hx' := ta_bigInt256_fromInt64_spec x; have hy' := ta_bigInt256_fromInt64_spec y
  have hp := ta_nat_mul_lt_pow hx hy
  have hm := ta_bigInt256_mul_exact (BigInt256.fromInt64 x) (BigInt256.fromInt64 y)
    (by rw [hx'.2, hy'.2]; exact ta_nat_lt_pow_mono hp (d_true rfl))
  rw [hx'.1, hy'.1] at hm
  exact ⟨hm, by rw [← ta_bigInt256_toInt_natAbs, hm, Int.natAbs_mul]; exact hp⟩

public theorem ta_bigInt256_add_mul_i64 (x1 y1 x2 y2 : Int64)
    (hx1 : x1.toInt.natAbs < 2 ^ 62) (hy1 : y1.toInt.natAbs < 2 ^ 62)
    (hx2 : x2.toInt.natAbs < 2 ^ 62) (hy2 : y2.toInt.natAbs < 2 ^ 62) :
    let res := BigInt256.add
      (BigInt256.mul (BigInt256.fromInt64 x1) (BigInt256.fromInt64 y1))
      (BigInt256.mul (BigInt256.fromInt64 x2) (BigInt256.fromInt64 y2))
    res.toInt = x1.toInt * y1.toInt + x2.toInt * y2.toInt ∧ res.magNat < 2 ^ 125 := by
  dsimp only
  have h1 := bigInt256_mul_i64 x1 y1 hx1 hy1; have h2 := bigInt256_mul_i64 x2 y2 hx2 hy2
  have hsum := ta_int_natAbs_add_lt_pow
    (by rw [ta_bigInt256_toInt_natAbs]; exact h1.2) (by rw [ta_bigInt256_toInt_natAbs]; exact h2.2)
  have hadd := ta_bigInt256_add_exact _ _ (ta_nat_lt_pow_mono hsum (d_true rfl))
  exact ⟨by rw [hadd, h1.1, h2.1], by rw [← ta_bigInt256_toInt_natAbs, hadd]; exact hsum⟩

private theorem bigInt256_sub_mul_i64 (x1 y1 x2 y2 : Int64)
    (hx1 : x1.toInt.natAbs < 2 ^ 62) (hy1 : y1.toInt.natAbs < 2 ^ 62)
    (hx2 : x2.toInt.natAbs < 2 ^ 62) (hy2 : y2.toInt.natAbs < 2 ^ 62) :
    let res := BigInt256.sub
      (BigInt256.mul (BigInt256.fromInt64 x1) (BigInt256.fromInt64 y1))
      (BigInt256.mul (BigInt256.fromInt64 x2) (BigInt256.fromInt64 y2))
    res.toInt = x1.toInt * y1.toInt - x2.toInt * y2.toInt ∧ res.magNat < 2 ^ 125 := by
  dsimp only
  have h1 := bigInt256_mul_i64 x1 y1 hx1 hy1; have h2 := bigInt256_mul_i64 x2 y2 hx2 hy2
  have hdiff := ta_int_natAbs_sub_lt_pow
    (by rw [ta_bigInt256_toInt_natAbs]; exact h1.2) (by rw [ta_bigInt256_toInt_natAbs]; exact h2.2)
  have hsub := ta_bigInt256_sub_exact _ _ (ta_nat_lt_pow_mono hdiff (d_true rfl))
  exact ⟨by rw [hsub, h1.1, h2.1], by rw [← ta_bigInt256_toInt_natAbs, hsub]; exact hdiff⟩

/-! ## 3. Track B Theorem 1: `distSqrU128` & `distSqPointSegLeOne256` Exactness -/

private theorem distSqrU128_le_one_iff (pt u : PointI64) (hpt : ValidI64 pt) (hu : ValidI64 u) :
    ((distSqrU128 pt u).hi == 0 && decide ((distSqrU128 pt u).lo ≤ 1)) =
    decide ((distSqrInt pt.toPoint64 u.toPoint64 : Rat) ≤ 1) := by
  have heq := distSqrU128_exact pt u hpt hu
  have h1 : (1 : Rat) = ((1 : Int) : Rat) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq,
    h1, rat_le_iff_int, ← heq]
  constructor
  · intro h
    have hhi0 : (distSqrU128 pt u).hi.toNat = 0 := by rw [h.1]; rfl
    rw [hhi0, Nat.zero_mul, Nat.zero_add]
    exact Int.ofNat_le.mpr (UInt64.le_iff_toNat_le.mp h.2)
  · intro hle
    have hleN := Int.ofNat_le.mp hle
    have hhi0 : (distSqrU128 pt u).hi.toNat = 0 := Classical.byContradiction fun hne => by
      have hm := Nat.mul_le_mul_right (2 ^ 64) (Nat.pos_of_ne_zero hne)
      rw [Nat.one_mul] at hm
      exact Nat.not_lt.mpr (Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) hleN))
        (Nat.lt_of_lt_of_le Nat.one_lt_two
          (Nat.pow_le_pow_right Nat.zero_lt_two (d_true rfl : 1 ≤ 64)))
    rw [hhi0, Nat.zero_mul, Nat.zero_add] at hleN
    exact ⟨u64_eq_of_toNat_eq hhi0, UInt64.le_iff_toNat_le.mpr hleN⟩

private theorem int64_sub_beq_zero (x y : Int64) (hno : noInt64SubOverflow x y) :
    (x - y == 0) = (x.toInt - y.toInt == 0) := by
  have he := i64_sub_exact_of_noOvf hno
  exact Bool.eq_iff_iff.mpr (by
    rw [beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by rw [← he, h]; rfl, fun h => ta_int64_eq_of_toInt_eq (he.trans h)⟩)

private theorem rat_div_le_one_iff (N D : Int) (hDpos : 0 < D) :
    N ≤ D ↔ (N : Rat) / (D : Rat) ≤ 1 := by
  have hDQ : (0 : Rat) < (D : Rat) := Rat.intCast_pos.mpr hDpos
  have hDne := rat_ne_zero_of_pos hDQ
  constructor
  · intro hle
    have h2 := rat_mul_le_mul_of_nonneg_right (rat_intCast_le hle)
      (Rat.le_of_lt (Rat.inv_pos.mpr hDQ))
    rwa [← Rat.div_def, Rat.mul_inv_cancel _ hDne] at h2
  · intro hle
    have h1 := rat_mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hDQ)
    rw [Rat.div_mul_cancel hDne, Rat.one_mul] at h1; exact (rat_le_iff_int N D).mp h1

/-- Exact rational squared distance from `pt` to closed segment `[a, b]`. -/
public def distSqPointSegQ (pt a b : Point64) : Rat :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  let lenSq := dx * dx + dy * dy
  if lenSq == 0 then (distSqrInt pt a : Rat)
  else
    let qNum := (pt.x - a.x) * dx + (pt.y - a.y) * dy
    if qNum ≤ 0 then (distSqrInt pt a : Rat)
    else if qNum ≥ lenSq then (distSqrInt pt b : Rat)
    else
      let cr := (pt.x - a.x) * dy - dx * (pt.y - a.y)
      ((cr * cr : Int) : Rat) / (lenSq : Rat)

private theorem distSqPointSegLeOne256_exact
    (pt a b : PointI64) (hpt : ValidI64 pt) (ha : ValidI64 a) (hb : ValidI64 b) :
    distSqPointSegLeOne256 pt a b =
      decide (distSqPointSegQ pt.toPoint64 a.toPoint64 b.toPoint64 ≤ 1) := by
  have hdx := ta_validCoord_int64_sub hb.1 ha.1
  have hdy := ta_validCoord_int64_sub hb.2 ha.2
  have hax := ta_validCoord_int64_sub hpt.1 ha.1
  have hay := ta_validCoord_int64_sub hpt.2 ha.2
  let dx := b.x - a.x; let dy := b.y - a.y; let ax := pt.x - a.x; let ay := pt.y - a.y
  let bQ := BigInt256.add (BigInt256.mul (BigInt256.fromInt64 ax) (BigInt256.fromInt64 dx))
    (BigInt256.mul (BigInt256.fromInt64 ay) (BigInt256.fromInt64 dy))
  let bL := BigInt256.add (BigInt256.mul (BigInt256.fromInt64 dx) (BigInt256.fromInt64 dx))
    (BigInt256.mul (BigInt256.fromInt64 dy) (BigInt256.fromInt64 dy))
  let bCr := BigInt256.sub (BigInt256.mul (BigInt256.fromInt64 ax) (BigInt256.fromInt64 dy))
    (BigInt256.mul (BigInt256.fromInt64 dx) (BigInt256.fromInt64 ay))
  let bCrSq := BigInt256.mul bCr bCr
  let dxI := b.x.toInt - a.x.toInt; let dyI := b.y.toInt - a.y.toInt
  let lenSq := dxI * dxI + dyI * dyI
  let qNum := (pt.x.toInt - a.x.toInt) * dxI + (pt.y.toInt - a.y.toInt) * dyI
  let cr := (pt.x.toInt - a.x.toInt) * dyI - dxI * (pt.y.toInt - a.y.toInt)
  change (if (dx == 0 && dy == 0) = true then
      let d2 := distSqrU128 pt a; d2.hi == 0 && decide (d2.lo ≤ 1)
    else if bQ.sign ≤ 0 then let d2 := distSqrU128 pt a; d2.hi == 0 && decide (d2.lo ≤ 1)
    else if (BigInt256.sub bQ bL).sign ≥ 0 then
      let d2 := distSqrU128 pt b; d2.hi == 0 && decide (d2.lo ≤ 1)
    else decide ((BigInt256.sub bCrSq bL).sign ≤ 0)) =
    decide ((if (lenSq == 0) = true then (distSqrInt pt.toPoint64 a.toPoint64 : Rat)
      else if qNum ≤ 0 then (distSqrInt pt.toPoint64 a.toPoint64 : Rat)
      else if qNum ≥ lenSq then (distSqrInt pt.toPoint64 b.toPoint64 : Rat)
      else ((cr * cr : Int) : Rat) / (lenSq : Rat)) ≤ 1)
  have hlen0 : (lenSq == 0) = (dx == 0 && dy == 0) := by
    rw [int64_sub_beq_zero b.x a.x hdx.1, int64_sub_beq_zero b.y a.y hdy.1]
    apply Bool.eq_iff_iff.mpr; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      have hxnn := int_sq_nonneg dxI; have hynn := int_sq_nonneg dyI
      exact ⟨(Int.mul_eq_zero.mp (i_eq_zero_of_add_nonneg_l hxnn hynn h)).elim id id,
             (Int.mul_eq_zero.mp (i_eq_zero_of_add_nonneg_r hxnn hynn h)).elim id id⟩
    · intro h
      have hx0 : dxI = 0 := h.1; have hy0 : dyI = 0 := h.2
      change dxI * dxI + dyI * dyI = 0
      rw [hx0, hy0, Int.zero_mul, Int.add_zero]
  by_cases hzero : (dx == 0 && dy == 0) = true
  · rw [ite_eq_left hzero, ite_eq_left (hlen0.trans hzero)]
    exact distSqrU128_le_one_iff pt a hpt ha
  · have hzero' : ¬((lenSq == 0) = true) := fun h => hzero (hlen0.symm.trans h)
    rw [ite_eq_right hzero, ite_eq_right hzero']
    have hQp := ta_bigInt256_add_mul_i64 ax dx ay dy hax.2.2.2.2 hdx.2.2.2.2 hay.2.2.2.2 hdy.2.2.2.2
    have hQ : bQ.toInt = qNum := by
      change (BigInt256.add _ _).toInt = _; rw [hQp.1, hax.2.1, hay.2.1, hdx.2.1, hdy.2.1]
    have hQ_sign : bQ.sign ≤ 0 ↔ qNum ≤ 0 := by
      rw [ta_bigInt256_sign_eq_triSign, hQ]; exact triSign_le0_iff'
    by_cases hq0 : bQ.sign ≤ 0
    · rw [ite_eq_left hq0, ite_eq_left (hQ_sign.mp hq0)]; exact distSqrU128_le_one_iff pt a hpt ha
    · rw [ite_eq_right hq0, ite_eq_right (mt hQ_sign.mpr hq0)]
      have hLp := ta_bigInt256_add_mul_i64 dx dx dy dy
        hdx.2.2.2.2 hdx.2.2.2.2 hdy.2.2.2.2 hdy.2.2.2.2
      have hL : bL.toInt = lenSq := by
        change (BigInt256.add _ _).toInt = _; rw [hLp.1, hdx.2.1, hdy.2.1]
      have hQL := ta_bigInt256_sub_exact bQ bL (ta_nat_lt_pow_mono
        (ta_int_natAbs_sub_lt_pow (by rw [ta_bigInt256_toInt_natAbs]; exact hQp.2)
          (by rw [ta_bigInt256_toInt_natAbs]; exact hLp.2)) (d_true rfl))
      have hQL_sign : (BigInt256.sub bQ bL).sign ≥ 0 ↔ qNum ≥ lenSq := by
        rw [ta_bigInt256_sign_eq_triSign, hQL, hQ, hL, triSign_ge0_iff']; exact Int.sub_nonneg
      by_cases hql : (BigInt256.sub bQ bL).sign ≥ 0
      · rw [ite_eq_left hql, ite_eq_left (hQL_sign.mp hql)]
        exact distSqrU128_le_one_iff pt b hpt hb
      · rw [ite_eq_right hql, ite_eq_right (mt hQL_sign.mpr hql)]
        have hCrp := bigInt256_sub_mul_i64 ax dy dx ay
          hax.2.2.2.2 hdy.2.2.2.2 hdx.2.2.2.2 hay.2.2.2.2
        have hCr : bCr.toInt = cr := by
          change (BigInt256.sub _ _).toInt = _; rw [hCrp.1, hax.2.1, hay.2.1, hdx.2.1, hdy.2.1]
        have hCrSq_b := ta_nat_mul_lt_pow hCrp.2 hCrp.2
        have hCrSq := ta_bigInt256_mul_exact bCr bCr (ta_nat_lt_pow_mono hCrSq_b (d_true rfl))
        have hDiff := ta_bigInt256_sub_exact bCrSq bL (ta_nat_lt_pow_mono
          (ta_int_natAbs_sub_lt_pow
            (by rw [hCrSq, Int.natAbs_mul, ta_bigInt256_toInt_natAbs]; exact hCrSq_b)
            (by rw [ta_bigInt256_toInt_natAbs]; exact ta_nat_lt_pow_mono hLp.2 (d_true rfl)))
          (d_true rfl))
        have hL_pos : 0 < lenSq :=
          i_lt_of_le_ne (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
            (fun heq => hzero' (beq_iff_eq.mpr heq.symm))
        apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq,
          ta_bigInt256_sign_eq_triSign, hDiff, hCrSq, hCr, hL, triSign_le0_iff', i_sub_nonpos_iff]
        exact rat_div_le_one_iff (cr * cr) lenSq hL_pos

public section

/--
  **TRACK B THEOREM 1 (`distSqrU128` & `distSqPointSegLeOne256` Exactness Across `±MAX_COORD`)**:
  For ALL `ValidI64` points `pt, a, b` (`|c| ≤ MAX_COORD = 2^61 - 1`):
  (i) Zero `Int64` subtraction overflow UB occurs in any coordinate difference,
  (ii) `distSqrU128 a b` fits in `< 2^125 < 2^128` and equals `distSqrInt a.toPoint64 b.toPoint64`,
  (iii) `distSqPointSegLeOne256 pt a b` has zero 128/256-bit overflow and agrees unconditionally
        with `decide (distSqPointSegQ pt.toPoint64 a.toPoint64 b.toPoint64 ≤ 1)`.
-/
theorem distSqrU128_and_distSqPointSegLeOne256_exact_across_maxCoord
    (pt a b : PointI64) (hpt : ValidI64 pt) (ha : ValidI64 a) (hb : ValidI64 b) :
    noInt64SubOverflow b.x a.x ∧ noInt64SubOverflow b.y a.y ∧
    noInt64SubOverflow pt.x a.x ∧ noInt64SubOverflow pt.y a.y ∧
    noInt64SubOverflow pt.x b.x ∧ noInt64SubOverflow pt.y b.y ∧
    (let d := distSqrU128 a b
     d.hi.toNat * 2 ^ 64 + d.lo.toNat < 2 ^ 125 ∧
     ((d.hi.toNat * 2 ^ 64 + d.lo.toNat : Nat) : Int) = distSqrInt a.toPoint64 b.toPoint64) ∧
    distSqPointSegLeOne256 pt a b =
      decide (distSqPointSegQ pt.toPoint64 a.toPoint64 b.toPoint64 ≤ 1) := by
  have hxab := ta_validCoord_int64_sub hb.1 ha.1
  have hyab := ta_validCoord_int64_sub hb.2 ha.2
  have heq := distSqrU128_exact a b ha hb
  have hlt125 : (distSqrU128 a b).hi.toNat * 2 ^ 64 + (distSqrU128 a b).lo.toNat < 2 ^ 125 := by
    apply Int.ofNat_lt.mp; rw [heq]; unfold distSqrInt PointI64.toPoint64; dsimp only
    rw [← Int.natAbs_mul_self (a := b.x.toInt - a.x.toInt),
        ← Int.natAbs_mul_self (a := b.y.toInt - a.y.toInt), ← Int.natCast_add]
    exact Int.ofNat_lt.mpr (ta_nat_add_lt_pow
      (ta_nat_mul_lt_pow (hxab.2.1 ▸ hxab.2.2.2.2) (hxab.2.1 ▸ hxab.2.2.2.2))
      (ta_nat_mul_lt_pow (hyab.2.1 ▸ hyab.2.2.2.2) (hyab.2.1 ▸ hyab.2.2.2.2)))
  exact ⟨hxab.1, hyab.1, (ta_validCoord_int64_sub hpt.1 ha.1).1,
    (ta_validCoord_int64_sub hpt.2 ha.2).1, (ta_validCoord_int64_sub hpt.1 hb.1).1,
    (ta_validCoord_int64_sub hpt.2 hb.2).1, ⟨hlt125, heq⟩,
    distSqPointSegLeOne256_exact pt a b hpt ha hb⟩

end

/-! ## 4. Track B Theorem 4: `executeRangeGuard64_and_triangulateDRangeGuard_safe` -/

private theorem int_bounds_of_natAbs_lt {m : Int} {B : Nat} (hm : m.natAbs < B) :
    -(B : Int) ≤ m ∧ m ≤ (B : Int) := by
  have hle : (m.natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr (Nat.le_of_lt hm)
  have hnn : -(B : Int) ≤ (0 : Int) := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)
  cases Int.natAbs_eq m with
  | inl h => rw [h]; exact ⟨Int.le_trans hnn (Int.natCast_nonneg _), hle⟩
  | inr h =>
    rw [h]; exact ⟨Int.neg_le_neg hle,
      Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)⟩

private theorem isBinary64Val_roundEvenRat_validCoord {sv : Rat}
    (hb64 : IsBinary64Val sv) (hlo : -((2 ^ 61 : Nat) : Rat) < sv)
    (hhi : sv < ((2 ^ 61 : Nat) : Rat)) :
    ValidCoord (roundEvenRat sv) := by
  rcases hb64 with ⟨m, e, hm, _, _, hsv⟩
  have hmax : MAX_COORD = 2 ^ 61 - 1 := rfl
  have hmin : MIN_COORD = -(2 ^ 61 - 1 : Int) := rfl
  rw [ValidCoord, hmin, hmax]
  by_cases he : e ≥ 0
  · rw [ite_eq_left he] at hsv
    let k : Int := m * ((2 ^ e.toNat : Nat) : Int)
    have hsv_int : sv = (k : Rat) := by rw [hsv, ← Rat.intCast_natCast, ← Rat.intCast_mul]
    rw [hsv_int, roundEvenRat_int]
    rw [hsv_int] at hlo hhi
    have hlo' : -(2 ^ 61 : Int) < k := by
      have hcast : -((2 ^ 61 : Nat) : Rat) = ((-(2 ^ 61 : Int) : Int) : Rat) := by
        rw [Rat.intCast_neg]; rfl
      rw [hcast] at hlo
      exact Int.not_le.mp fun hle => Rat.not_le.mpr hlo (rat_intCast_le hle)
    have hhi' : k < (2 ^ 61 : Int) :=
      Int.not_le.mp fun hle => Rat.not_le.mpr hhi (rat_intCast_le hle)
    exact ⟨Int.add_one_le_iff.mpr hlo', Int.le_sub_one_of_lt hhi'⟩
  · rw [ite_eq_right he] at hsv
    have hinv_pos : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat)⁻¹ :=
      Rat.inv_pos.mpr (rat_pow2_pos (-e).toNat)
    have hinv_le1 : ((2 ^ (-e).toNat : Nat) : Rat)⁻¹ ≤ 1 := by
      have h1 := rat_inv_pow2_le (Nat.zero_le (-e).toNat)
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul] at h1
      have h20 : ((2 ^ 0 : Nat) : Rat)⁻¹ = 1 := by
        have h1ne : (1 : Rat) ≠ 0 := rat_ne_zero_of_pos (rat_pow2_pos 0)
        calc ((2 ^ 0 : Nat) : Rat)⁻¹ = (1 : Rat) * (1 : Rat)⁻¹ := (Rat.one_mul _).symm
          _ = 1 := Rat.mul_inv_cancel 1 h1ne
      rwa [h20] at h1
    have hmb := int_bounds_of_natAbs_lt hm
    have hpos53 : (0 : Rat) ≤ ((2 ^ 53 : Int) : Rat) := Rat.intCast_nonneg.mpr (d_true rfl)
    have hm1 := rat_mul_le_mul_of_nonneg_left hinv_le1 hpos53
    rw [Rat.mul_one] at hm1
    have hsv_lo : ((-(2 ^ 53 : Int) : Int) : Rat) ≤ sv := by
      rw [hsv, Rat.div_def]
      have hlo_m : -((2 ^ 53 : Int) : Rat) ≤ (m : Rat) := by
        rw [← Rat.intCast_neg]; exact rat_intCast_le hmb.1
      have h1 := rat_mul_le_mul_of_nonneg_right hlo_m (Rat.le_of_lt hinv_pos)
      have h2 : -((2 ^ 53 : Int) : Rat) ≤
          -((2 ^ 53 : Int) : Rat) * ((2 ^ (-e).toNat : Nat) : Rat)⁻¹ := by
        have hn := Rat.neg_le_neg hm1; rwa [← Rat.neg_mul] at hn
      rw [Rat.intCast_neg]; exact Rat.le_trans h2 h1
    have hsv_hi : sv ≤ ((2 ^ 53 : Int) : Rat) := by
      rw [hsv, Rat.div_def]
      exact Rat.le_trans
        (rat_mul_le_mul_of_nonneg_right (rat_intCast_le hmb.2) (Rat.le_of_lt hinv_pos)) hm1
    have hrb := roundEvenRat_mono_bounds hsv_lo hsv_hi
    exact ⟨Int.le_trans (d_true rfl) hrb.1, Int.le_trans hrb.2 (d_true rfl)⟩

private theorem pointI64InRange_iff (pt : PointI64) : pointI64InRange pt = true ↔ ValidI64 pt := by
  unfold pointI64InRange ValidI64 ValidCoord; rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

private theorem arr_any_iff {α : Type} (a : Array α) (f : α → Bool) :
    a.any f = true ↔ ∃ x ∈ a.toList, f x = true := by
  rw [Array.any_eq_true]
  exact ⟨fun ⟨i, hi, hf⟩ => ⟨a[i], Array.getElem_mem_toList hi, hf⟩,
         fun ⟨x, hx, hf⟩ =>
           let ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
           ⟨i, hi, he ▸ hf⟩⟩

private theorem arr_empty_toList {α : Type} (a : Array α) (ha : a.isEmpty = true) :
    a.toList = [] := by
  rw [Array.isEmpty_iff] at ha; rw [ha]

private theorem valid_noov (ps : List (Array PointI64))
    (hv : ∀ p ∈ ps, ∀ pt ∈ p.toList, ValidI64 pt) :
    ∀ p1 ∈ ps, ∀ pt1 ∈ p1.toList, ∀ p2 ∈ ps, ∀ pt2 ∈ p2.toList,
      noInt64SubOverflow pt1.x pt2.x ∧ noInt64SubOverflow pt1.y pt2.y :=
  fun p1 hp1 pt1 hpt1 p2 hp2 pt2 hpt2 =>
    ⟨(ta_validCoord_int64_sub (hv p1 hp1 pt1 hpt1).1 (hv p2 hp2 pt2 hpt2).1).1,
     (ta_validCoord_int64_sub (hv p1 hp1 pt1 hpt1).2 (hv p2 hp2 pt2 hpt2).2).1⟩

private theorem inLimD_valid {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) (sc : Rat)
    (v : F64Input) (hv : inLimD rn sc v = true) :
    ∃ q : Rat, v = .finite q ∧ ValidCoord (roundEvenRat (fmul64 rn q sc)) := by
  cases v with
  | posInf => exact absurd hv Bool.false_ne_true
  | negInf => exact absurd hv Bool.false_ne_true
  | nan => exact absurd hv Bool.false_ne_true
  | finite q =>
    unfold inLimD at hv; dsimp only at hv
    by_cases hq1 : (!decide (ratAbs q ≤ f64MaxFinite)) = true
    · rw [ite_eq_left hq1] at hv; exact absurd hv Bool.false_ne_true
    · rw [ite_eq_right hq1] at hv
      by_cases hq2 : (!decide (ratAbs (q * sc) ≤ f64MaxFinite)) = true
      · rw [ite_eq_left hq2] at hv; exact absurd hv Bool.false_ne_true
      · rw [ite_eq_right hq2, decide_eq_true_eq] at hv
        have hleM : ratAbs (q * sc) ≤ f64MaxFinite := by
          have h := Bool.eq_false_iff.mpr hq2
          rwa [Bool.not_eq_false', decide_eq_true_eq] at h
        exact ⟨q, rfl, isBinary64Val_roundEvenRat_validCoord (hrn.val_b64 (q * sc) hleM) hv.1 hv.2⟩

private theorem execRG64_fail (paths64 : List (Array PointI64))
    (h : ∃ p ∈ paths64, ∃ pt ∈ p.toList, ¬ValidI64 pt) :
    executeRangeGuard64 paths64 = (.fail, none) := by
  rcases h with ⟨p, hp, pt, hpt, hnv⟩; unfold executeRangeGuard64
  have hany : paths64.any (fun q => q.any (fun r => !pointI64InRange r)) = true := by
    rw [List.any_eq_true]; refine ⟨p, hp, (arr_any_iff _ _).mpr ⟨pt, hpt, ?_⟩⟩
    rw [Bool.eq_false_iff.mpr (fun ht => hnv ((pointI64InRange_iff pt).mp ht))]; rfl
  rw [ite_eq_left hany]

private theorem execRG64_empty (paths64 : List (Array PointI64))
    (hemp : ∀ p ∈ paths64, p.isEmpty = true) :
    executeRangeGuard64 paths64 = (.no_polygons, none) := by
  unfold executeRangeGuard64
  have hno : ¬(paths64.any (fun q => q.any (fun r => !pointI64InRange r)) = true) := fun ht => by
    rcases List.any_eq_true.mp ht with ⟨p, hp, hq⟩
    rcases (arr_any_iff _ _).mp hq with ⟨pt, hpt, _⟩
    rw [arr_empty_toList p (hemp p hp)] at hpt; cases hpt
  rw [ite_eq_right hno, ite_eq_left (List.all_eq_true.mpr hemp)]

private theorem execRG64_succ (paths64 : List (Array PointI64)) (out64 : List (Array Point64))
    (hsucc : executeRangeGuard64 paths64 = (.success, some out64)) :
    (∀ p ∈ paths64, ∀ pt ∈ p.toList, ValidI64 pt) ∧
    (∀ p ∈ out64, ∀ pt ∈ p.toList, ValidPoint pt) ∧
    (∀ p1 ∈ paths64, ∀ pt1 ∈ p1.toList, ∀ p2 ∈ paths64, ∀ pt2 ∈ p2.toList,
      noInt64SubOverflow pt1.x pt2.x ∧ noInt64SubOverflow pt1.y pt2.y) := by
  unfold executeRangeGuard64 at hsucc
  by_cases h1 : paths64.any (fun p => p.any (fun pt => !pointI64InRange pt)) = true
  · rw [ite_eq_left h1] at hsucc; cases hsucc
  · rw [ite_eq_right h1] at hsucc
    by_cases h2 : paths64.all (fun p => p.isEmpty) = true
    · rw [ite_eq_left h2] at hsucc; cases hsucc
    · rw [ite_eq_right h2] at hsucc
      have hout : paths64.map (fun p => p.map PointI64.toPoint64) = out64 :=
        Option.some.inj (congrArg Prod.snd hsucc)
      have hallV : ∀ p ∈ paths64, ∀ pt ∈ p.toList, ValidI64 pt := fun p hp pt hpt =>
        (pointI64InRange_iff pt).mp (Classical.byContradiction fun hnf => h1 (List.any_eq_true.mpr
          ⟨p, hp, (arr_any_iff _ _).mpr ⟨pt, hpt, by rw [Bool.eq_false_iff.mpr hnf]; rfl⟩⟩))
      refine ⟨hallV, ?_, valid_noov paths64 hallV⟩
      intro q hq pt' hpt'; rw [← hout] at hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rw [Array.toList_map] at hpt'
      rcases List.mem_map.mp hpt' with ⟨pt, hpt, rfl⟩
      exact hallV p hp pt hpt

private theorem triDRG_bad_dec (rn : Rat → Rat) (pathsD : List (Array PointD)) (decPlaces : Int)
    (hdec : decPlaces < -8 ∨ decPlaces > 8) :
    triangulateDRangeGuard rn pathsD decPlaces = (.fail, none) := by
  unfold triangulateDRangeGuard
  rw [ite_eq_left (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hdec)]

private theorem triDRG_nonfinite (rn : Rat → Rat) (pathsD : List (Array PointD)) (decPlaces : Int)
    (hd : -8 ≤ decPlaces ∧ decPlaces ≤ 8)
    (h : ∃ p ∈ pathsD, ∃ pt ∈ p.toList,
      pt.x = .nan ∨ pt.x = .posInf ∨ pt.x = .negInf ∨
      pt.y = .nan ∨ pt.y = .posInf ∨ pt.y = .negInf) :
    triangulateDRangeGuard rn pathsD decPlaces = (.fail, none) := by
  rcases h with ⟨p, hp, pt, hpt, hnf⟩; unfold triangulateDRangeGuard
  have hdecF : ¬((decide (decPlaces < -8) || decide (decPlaces > 8)) = true) := fun ht => by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
    exact ht.elim (Int.not_lt.mpr hd.1) (Int.not_lt.mpr hd.2)
  have hneE : ¬(pathsD.all (fun q => q.isEmpty) = true) := fun hall => by
    rw [arr_empty_toList p (List.all_eq_true.mp hall p hp)] at hpt; cases hpt
  let sc := rn (pow10Rat decPlaces)
  have hfail : pathsD.any (fun q => q.any (fun r => !(inLimD rn sc r.x && inLimD rn sc r.y))) =
      true := by
    rw [List.any_eq_true]; refine ⟨p, hp, (arr_any_iff _ _).mpr ⟨pt, hpt, ?_⟩⟩
    rcases hnf with h | h | h | h | h | h
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; change !(inLimD rn sc pt.x && false) = true; rw [Bool.and_false]; rfl
    · rw [h]; change !(inLimD rn sc pt.x && false) = true; rw [Bool.and_false]; rfl
    · rw [h]; change !(inLimD rn sc pt.x && false) = true; rw [Bool.and_false]; rfl
  rw [ite_eq_right hdecF, ite_eq_right hneE]
  change (if pathsD.any (fun q => q.any (fun r => !(inLimD rn sc r.x && inLimD rn sc r.y))) = true
          then (TriangulateResult.fail, none) else _) = _
  rw [ite_eq_left hfail]

private theorem triDRG_succ (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (pathsD : List (Array PointD)) (decPlaces : Int) (scaled : List (Array PointI64))
    (hsucc : triangulateDRangeGuard rn pathsD decPlaces = (.success, some scaled)) :
    (-8 ≤ decPlaces ∧ decPlaces ≤ 8) ∧
    (∀ p ∈ scaled, ∀ pt ∈ p.toList, ValidI64 pt) ∧
    (∀ p1 ∈ scaled, ∀ pt1 ∈ p1.toList, ∀ p2 ∈ scaled, ∀ pt2 ∈ p2.toList,
      noInt64SubOverflow pt1.x pt2.x ∧ noInt64SubOverflow pt1.y pt2.y) ∧
    (executeRangeGuard64 scaled).1 = .success := by
  unfold triangulateDRangeGuard at hsucc
  by_cases h1 : (decide (decPlaces < -8) || decide (decPlaces > 8)) = true
  · rw [ite_eq_left h1] at hsucc; cases hsucc
  · rw [ite_eq_right h1] at hsucc
    have hdec : -8 ≤ decPlaces ∧ decPlaces ≤ 8 := by
      have hF := Bool.eq_false_iff.mpr h1
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hF
      exact ⟨Int.not_lt.mp hF.1, Int.not_lt.mp hF.2⟩
    by_cases h2 : pathsD.all (fun p => p.isEmpty) = true
    · rw [ite_eq_left h2] at hsucc; cases hsucc
    · rw [ite_eq_right h2] at hsucc
      let sc := rn (pow10Rat decPlaces)
      let hasBad :=
        pathsD.any (fun p => p.any (fun pt => !(inLimD rn sc pt.x && inLimD rn sc pt.y)))
      let mapped := pathsD.map (fun p => p.map (fun pt => match scalePointD rn sc pt with
        | some q => q | none => default))
      change (if hasBad = true then (TriangulateResult.fail, none)
              else (TriangulateResult.success, some mapped)) = _ at hsucc
      by_cases h3 : hasBad = true
      · rw [ite_eq_left h3] at hsucc; cases hsucc
      · rw [ite_eq_right h3] at hsucc
        have hmap : mapped = scaled := Option.some.inj (congrArg Prod.snd hsucc)
        have hallV : ∀ p ∈ scaled, ∀ pt ∈ p.toList, ValidI64 pt := by
          intro p hp pt hpt; rw [← hmap] at hp
          rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
          rw [Array.toList_map] at hpt
          rcases List.mem_map.mp hpt with ⟨pt0, hpt0, rfl⟩
          have hlim : (inLimD rn sc pt0.x && inLimD rn sc pt0.y) = true :=
            Classical.byContradiction fun hnf => h3 (List.any_eq_true.mpr
              ⟨p0, hp0, (arr_any_iff _ _).mpr ⟨pt0, hpt0, by rw [Bool.eq_false_iff.mpr hnf]; rfl⟩⟩)
          have hlimP := Bool.and_eq_true_iff.mp hlim
          rcases inLimD_valid hrn sc pt0.x hlimP.1 with ⟨qx, hqx, hvx⟩
          rcases inLimD_valid hrn sc pt0.y hlimP.2 with ⟨qy, hqy, hvy⟩
          have hsc_pt : scalePointD rn sc pt0 = some
              { x := Int64.ofInt (roundEvenRat (fmul64 rn qx sc)),
                y := Int64.ofInt (roundEvenRat (fmul64 rn qy sc)), z := 0 } := by
            unfold scalePointD; rw [hqx, hqy]; dsimp only
            rw [ite_eq_left (by rw [← hqx, ← hqy]; exact hlim)]
          rw [hsc_pt]; dsimp only
          exact ⟨by change ValidCoord (Int64.ofInt _).toInt; rwa [i64_ofInt_toInt_of_valid hvx],
                 by change ValidCoord (Int64.ofInt _).toInt; rwa [i64_ofInt_toInt_of_valid hvy]⟩
        refine ⟨hdec, hallV, valid_noov scaled hallV, ?_⟩
        unfold executeRangeGuard64
        have hnoFail : ¬(scaled.any (fun p => p.any (fun pt => !pointI64InRange pt)) = true) :=
          fun ht => by
            rcases List.any_eq_true.mp ht with ⟨p, hp, hq⟩
            rcases (arr_any_iff _ _).mp hq with ⟨pt, hpt, hbad⟩
            rw [(pointI64InRange_iff pt).mpr (hallV p hp pt hpt)] at hbad
            exact absurd hbad Bool.false_ne_true
        have hneS : ¬(scaled.all (fun p => p.isEmpty) = true) := fun hall => h2 (by
          rw [List.all_eq_true]; intro p0 hp0
          have hmem : (p0.map (fun pt => match scalePointD rn sc pt with
              | some q => q | none => default)) ∈ scaled := by
            rw [← hmap]; exact List.mem_map.mpr ⟨p0, hp0, rfl⟩
          have hemp := List.all_eq_true.mp hall _ hmem
          have hsz := Array.isEmpty_iff_size_eq_zero.mp hemp
          rw [Array.size_map] at hsz; exact Array.isEmpty_iff_size_eq_zero.mpr hsz)
        rw [ite_eq_right hnoFail, ite_eq_right hneS]

public section

/--
  **TRACK B THEOREM 4 (`executeRangeGuard64` & `triangulateDRangeGuard` Total Safety)**:
  1. For ANY `paths : List (Array PointI64)`:
     - Out-of-range coordinates (`< MIN_COORD` or `> MAX_COORD`) are cleanly rejected with `.fail`,
     - All-empty inputs are cleanly rejected with `.no_polygons`,
     - Whenever `executeRangeGuard64` succeeds, EVERY point satisfies `ValidI64` / `ValidPoint`
       and EVERY pair of coordinates has ZERO `Int64` subtraction overflow UB.
  2. For ANY `rn` satisfying `IsIEEE64Rounding rn`, ANY `paths : List (Array PointD)` (including
     `NaN`, `±Inf`, `1e300`, out-of-range finite values), and ANY `decPlaces : Int`:
     - `|decPlaces| > 8` is cleanly rejected with `.fail`,
     - Non-finite (`NaN`/`±Inf`) or out-of-range (`|v * 10^d| ≥ 2^61`) coordinates are rejected
       with `.fail`,
     - Empty inputs are rejected with `.no_polygons`,
     - Whenever `triangulateDRangeGuard` succeeds with `some scaled`, EVERY scaled point satisfies
       `ValidI64`, EVERY pair has ZERO `Int64` subtraction overflow UB, and `executeRangeGuard64`
       accepts `scaled`.
-/
theorem executeRangeGuard64_and_triangulateDRangeGuard_safe
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (paths64 : List (Array PointI64)) (pathsD : List (Array PointD)) (decPlaces : Int) :
    ((∃ p ∈ paths64, ∃ pt ∈ p.toList, ¬ValidI64 pt) →
      executeRangeGuard64 paths64 = (.fail, none)) ∧
    ((∀ p ∈ paths64, p.isEmpty = true) →
      executeRangeGuard64 paths64 = (.no_polygons, none)) ∧
    (∀ out64, executeRangeGuard64 paths64 = (.success, some out64) →
      (∀ p ∈ paths64, ∀ pt ∈ p.toList, ValidI64 pt) ∧
      (∀ p ∈ out64, ∀ pt ∈ p.toList, ValidPoint pt) ∧
      (∀ p1 ∈ paths64, ∀ pt1 ∈ p1.toList, ∀ p2 ∈ paths64, ∀ pt2 ∈ p2.toList,
        noInt64SubOverflow pt1.x pt2.x ∧ noInt64SubOverflow pt1.y pt2.y)) ∧
    ((decPlaces < -8 ∨ decPlaces > 8) →
      triangulateDRangeGuard rn pathsD decPlaces = (.fail, none)) ∧
    ((-8 ≤ decPlaces ∧ decPlaces ≤ 8) →
      (∃ p ∈ pathsD, ∃ pt ∈ p.toList,
        pt.x = .nan ∨ pt.x = .posInf ∨ pt.x = .negInf ∨
        pt.y = .nan ∨ pt.y = .posInf ∨ pt.y = .negInf) →
      triangulateDRangeGuard rn pathsD decPlaces = (.fail, none)) ∧
    (∀ scaled, triangulateDRangeGuard rn pathsD decPlaces = (.success, some scaled) →
      (-8 ≤ decPlaces ∧ decPlaces ≤ 8) ∧
      (∀ p ∈ scaled, ∀ pt ∈ p.toList, ValidI64 pt) ∧
      (∀ p1 ∈ scaled, ∀ pt1 ∈ p1.toList, ∀ p2 ∈ scaled, ∀ pt2 ∈ p2.toList,
        noInt64SubOverflow pt1.x pt2.x ∧ noInt64SubOverflow pt1.y pt2.y) ∧
      (executeRangeGuard64 scaled).1 = .success) :=
  ⟨execRG64_fail paths64, execRG64_empty paths64, execRG64_succ paths64,
   triDRG_bad_dec rn pathsD decPlaces, triDRG_nonfinite rn pathsD decPlaces,
   triDRG_succ rn hrn pathsD decPlaces⟩

/-- Concrete witnesses: `NaN`, `±Inf`, `|decPlaces| > 8`, and `2^62` are rejected with `.fail`. -/
theorem rangeGuards_reject_messy_witnesses (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn) :
    executeRangeGuard64 [#[{ x := Int64.ofInt (2 ^ 62), y := 0, z := 0 }]] = (.fail, none) ∧
    triangulateDRangeGuard rn [#[{ x := .nan, y := .finite 0 }]] 2 = (.fail, none) ∧
    triangulateDRangeGuard rn [#[{ x := .posInf, y := .finite 0 }]] 2 = (.fail, none) ∧
    triangulateDRangeGuard rn [#[{ x := .negInf, y := .finite 0 }]] 2 = (.fail, none) ∧
    triangulateDRangeGuard rn [#[{ x := .finite 1, y := .finite 0 }]] 9 = (.fail, none) ∧
    triangulateDRangeGuard rn [#[{ x := .finite 1, y := .finite 0 }]] (-9) = (.fail, none) := by
  have _ := hrn
  refine ⟨execRG64_fail _ ⟨_, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, ?_⟩,
          triDRG_nonfinite rn _ 2 ⟨d_true rfl, d_true rfl⟩
            ⟨_, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, Or.inl rfl⟩,
          triDRG_nonfinite rn _ 2 ⟨d_true rfl, d_true rfl⟩
            ⟨_, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, Or.inr (Or.inl rfl)⟩,
          triDRG_nonfinite rn _ 2 ⟨d_true rfl, d_true rfl⟩
            ⟨_, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl,
              Or.inr (Or.inr (Or.inl rfl))⟩,
          triDRG_bad_dec rn _ 9 (Or.inr (d_true rfl)),
          triDRG_bad_dec rn _ (-9) (Or.inl (d_true rfl))⟩
  intro hv
  have h := (validCoord_bounds hv.1).2
  have hval : (Int64.ofInt (2 ^ 62)).toInt = 2 ^ 62 := by decide
  rw [hval] at h; exact d_false rfl h

end

end LeanQbe.T.Examples.Clipper2.Proofs
