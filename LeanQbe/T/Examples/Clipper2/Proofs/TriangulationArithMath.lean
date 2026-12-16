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

private theorem i_add_neg_self (c : Int) : c + -c = 0 := by rw [← Int.sub_eq_add_neg, Int.sub_self]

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

private theorem triSign_zero_iff' {z : Int} : triSign z = 0 ↔ z = 0 :=
  ⟨triSign_eq_zero, fun h => by rw [h]; rfl⟩

private theorem triSign_gt0_iff' {z : Int} : triSign z > 0 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => d_true rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem triSign_le0_iff' {z : Int} : triSign z ≤ 0 ↔ z ≤ 0 :=
  ⟨fun h => Int.not_lt.mp fun hp => Int.not_lt.mpr h (triSign_gt0_iff'.mpr hp),
   fun h => Int.not_lt.mp fun hp => Int.not_lt.mpr h (triSign_gt0_iff'.mp hp)⟩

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

private theorem int64_sub_exact_of_noOverflow {a b : Int64} (h : noInt64SubOverflow a b) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact bmod_pow64_eq h.1 h.2

public theorem ta_validCoord_int64_sub {a b : Int64}
    (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt) :
    noInt64SubOverflow a b ∧
    (a - b).toInt = a.toInt - b.toInt ∧
    -(2 ^ 62 : Int) < (a - b).toInt ∧ (a - b).toInt < (2 ^ 62 : Int) ∧
    (a - b).toInt.natAbs < 2 ^ 62 := by
  have h := validCoord_sub_bounds ha hb
  have hno : noInt64SubOverflow a b :=
    ⟨Int.le_trans (d_true rfl) (Int.le_of_lt h.1), Int.lt_trans h.2.1 (d_true rfl)⟩
  have heq := int64_sub_exact_of_noOverflow hno
  exact ⟨hno, heq, heq.symm ▸ h.1, heq.symm ▸ h.2.1, heq.symm ▸ h.2.2⟩

private theorem u64_add_cases (x y : UInt64) :
    (x + y < x → (x + y).toNat + 2 ^ 64 = x.toNat + y.toNat ∧ x.toNat + y.toNat ≥ 2 ^ 64) ∧
    (¬ (x + y < x) → (x + y).toNat = x.toNat + y.toNat ∧ x.toNat + y.toNat < 2 ^ 64) := by
  have hadd := UInt64.toNat_add x y
  by_cases hsum : x.toNat + y.toNat < 2 ^ 64
  · have heq : (x + y).toNat = x.toNat + y.toNat := hadd ▸ Nat.mod_eq_of_lt hsum
    have hnlt : ¬ (x + y < x) := fun h =>
      Nat.not_lt.mpr (Nat.le_add_right x.toNat y.toNat) (heq ▸ UInt64.lt_iff_toNat_lt.mp h)
    exact ⟨fun h => absurd h hnlt, fun _ => ⟨heq, hsum⟩⟩
  · have hge : 2 ^ 64 ≤ x.toNat + y.toNat := Nat.not_lt.mp hsum
    have hsub_lt : x.toNat + y.toNat - 2 ^ 64 < x.toNat :=
      Nat.sub_lt_left_of_lt_add hge
        (Nat.add_comm x.toNat (2 ^ 64) ▸ Nat.add_lt_add_left y.toNat_lt x.toNat)
    have heq : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by
      rw [hadd, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (Nat.lt_trans hsub_lt x.toNat_lt)]
    have hlt : x + y < x := UInt64.lt_iff_toNat_lt.mpr (heq.symm ▸ hsub_lt)
    exact ⟨fun _ => ⟨by rw [heq, Nat.sub_add_cancel hge], hge⟩, fun hn => absurd hlt hn⟩

private theorem u64_sub_cases (x y : UInt64) :
    (x < y → (x - y).toNat = 2 ^ 64 + x.toNat - y.toNat ∧ x.toNat < y.toNat) ∧
    (¬ (x < y) → (x - y).toNat = x.toNat - y.toNat ∧ y.toNat ≤ x.toNat) := by
  have hy := y.toNat_lt; have hsub := UInt64.toNat_sub x y
  by_cases hlt : x < y
  · have hltN : x.toNat < y.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have h1 : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + x.toNat - y.toNat := by
      rw [Nat.add_comm (2 ^ 64 - y.toNat), ← Nat.add_sub_assoc (Nat.le_of_lt hy),
        Nat.add_comm x.toNat]
    have h2 : 2 ^ 64 + x.toNat - y.toNat < 2 ^ 64 :=
      Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hy) (Nat.le_add_right _ _))
        (Nat.add_comm (2 ^ 64) y.toNat ▸ Nat.add_lt_add_left hltN (2 ^ 64))
    exact ⟨fun _ => ⟨by rw [hsub, h1, Nat.mod_eq_of_lt h2], hltN⟩, fun hn => absurd hlt hn⟩
  · have hleN : y.toNat ≤ x.toNat := Nat.not_lt.mp fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    have h1 : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by
      rw [Nat.add_comm (2 ^ 64 - y.toNat), ← Nat.add_sub_assoc (Nat.le_of_lt hy),
        Nat.add_comm x.toNat, Nat.add_sub_assoc hleN]
    have heq : (x - y).toNat = x.toNat - y.toNat := by
      rw [hsub, h1, Nat.add_mod_left,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.toNat_lt)]
    exact ⟨fun h => absurd h hlt, fun _ => ⟨heq, hleN⟩⟩

private theorem ui128_add_exact (px py : UInt128Struct)
    (hlt : (px.hi.toNat * 2 ^ 64 + px.lo.toNat) + (py.hi.toNat * 2 ^ 64 + py.lo.toNat) < 2 ^ 128) :
    let lo := px.lo + py.lo
    let hi := px.hi + py.hi + (if lo < px.lo then 1 else 0)
    hi.toNat * 2 ^ 64 + lo.toNat =
      (px.hi.toNat * 2 ^ 64 + px.lo.toNat) + (py.hi.toNat * 2 ^ 64 + py.lo.toNat) := by
  dsimp only
  rw [Nat.pow_add 2 64 64] at hlt
  have hhi_sum : px.hi.toNat + py.hi.toNat < 2 ^ 64 :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (by
      rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hlt)
  have hhi_add : (px.hi + py.hi).toNat = px.hi.toNat + py.hi.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hhi_sum]
  by_cases hc : px.lo + py.lo < px.lo
  · have hlo := (u64_add_cases px.lo py.lo).1 hc
    rw [ite_eq_left hc]
    have hhi1_lt : px.hi.toNat + py.hi.toNat + 1 < 2 ^ 64 := by
      have h1 : (px.hi.toNat + py.hi.toNat + 1) * 2 ^ 64 ≤
          (px.hi.toNat * 2 ^ 64 + px.lo.toNat) + (py.hi.toNat * 2 ^ 64 + py.lo.toNat) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul,
          show (px.hi.toNat * 2 ^ 64 + px.lo.toNat) + (py.hi.toNat * 2 ^ 64 + py.lo.toNat) =
            px.hi.toNat * 2 ^ 64 + py.hi.toNat * 2 ^ 64 + (px.lo.toNat + py.lo.toNat) by
            rw [Nat.add_assoc, Nat.add_left_comm px.lo.toNat, ← Nat.add_assoc]]
        exact Nat.add_le_add_left hlo.2 _
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 hlt)
    rw [UInt64.toNat_add, hhi_add, UInt64.toNat_one, Nat.mod_eq_of_lt hhi1_lt,
      Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm (2 ^ 64), hlo.1,
      ← Nat.add_assoc, Nat.add_right_comm _ (py.hi.toNat * 2 ^ 64), Nat.add_assoc]
  · have hlo := (u64_add_cases px.lo py.lo).2 hc
    rw [ite_eq_right hc, UInt64.add_zero, hhi_add, Nat.add_mul, hlo.1, Nat.add_assoc,
      Nat.add_left_comm (py.hi.toNat * 2 ^ 64), ← Nat.add_assoc]

private theorem sq_natAbs_eq_int (z : Int) : ((z.natAbs * z.natAbs : Nat) : Int) = z * z := by
  rw [Int.natCast_mul]
  cases Int.natAbs_eq z with
  | inl h => rw [← h]
  | inr h =>
    have hneg : (z.natAbs : Int) = -z := by conv => rhs; rw [h, Int.neg_neg]
    rw [hneg, Int.neg_mul_neg]

private theorem distSqrU128_exact_aux (a b : PointI64) (ha : ValidI64 a) (hb : ValidI64 b) :
    noInt64SubOverflow b.x a.x ∧ noInt64SubOverflow b.y a.y ∧
    let d := distSqrU128 a b
    d.hi.toNat * 2 ^ 64 + d.lo.toNat < 2 ^ 125 ∧
    ((d.hi.toNat * 2 ^ 64 + d.lo.toNat : Nat) : Int) = distSqrInt a.toPoint64 b.toPoint64 := by
  have hx := ta_validCoord_int64_sub hb.1 ha.1
  have hy := ta_validCoord_int64_sub hb.2 ha.2
  refine ⟨hx.1, hy.1, ?_⟩
  let ax := i64AbsU64 (b.x - a.x); let ay := i64AbsU64 (b.y - a.y)
  let px := multiplyUInt64 ax ax; let py := multiplyUInt64 ay ay
  have hpx := multiplyUInt64_exact ax ax; have hpy := multiplyUInt64_exact ay ay
  rw [i64AbsU64_toNat] at hpx hpy
  have hsum125 : (b.x - a.x).toInt.natAbs * (b.x - a.x).toInt.natAbs +
      (b.y - a.y).toInt.natAbs * (b.y - a.y).toInt.natAbs < 2 ^ 125 :=
    ta_nat_add_lt_pow (ta_nat_mul_lt_pow hx.2.2.2.2 hx.2.2.2.2)
      (ta_nat_mul_lt_pow hy.2.2.2.2 hy.2.2.2.2)
  have hadd := ui128_add_exact px py
    (by rw [hpx, hpy]; exact ta_nat_lt_pow_mono hsum125 (d_true rfl))
  dsimp only [distSqrU128]; rw [hadd, hpx, hpy]
  refine ⟨hsum125, ?_⟩
  unfold distSqrInt PointI64.toPoint64; dsimp only
  rw [Int.natCast_add, sq_natAbs_eq_int, sq_natAbs_eq_int, hx.2.1, hy.2.1]

/-! ## 2. Exact 256-Bit `BigInt256` Limb Arithmetic Specification -/

private theorem nat_limb_bound {hi lo B M : Nat} (hhi : hi < M) (hlo : lo < B) :
    hi * B + lo < M * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo (hi * B))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B hhi)

private theorem u64_limb2_lt (w1 w0 : UInt64) : w1.toNat * 2 ^ 64 + w0.toNat < 2 ^ 128 := by
  have h := nat_limb_bound w1.toNat_lt w0.toNat_lt; rwa [← Nat.pow_add] at h

private theorem u64_limb3_lt (w2 w1 w0 : UInt64) :
    w2.toNat * 2 ^ 128 + (w1.toNat * 2 ^ 64 + w0.toNat) < 2 ^ 192 := by
  have h := nat_limb_bound w2.toNat_lt (u64_limb2_lt w1 w0); rwa [← Nat.pow_add] at h

private theorem bigInt256_magNat_lt (a : BigInt256) : a.magNat < 2 ^ 256 := by
  unfold BigInt256.magNat
  have h := nat_limb_bound a.w3.toNat_lt (u64_limb3_lt a.w2 a.w1 a.w0)
  rw [← Nat.pow_add] at h; simpa only [Nat.add_assoc] using h

private theorem u64_eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_or_eq_zero {x y : UInt64} (h : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
  have hbv : x.toBitVec ||| y.toBitVec = 0 := congrArg UInt64.toBitVec h
  have hbit : ∀ i, i < 64 →
      x.toBitVec.getLsbD i = false ∧ y.toBitVec.getLsbD i = false := fun i _ =>
    by simpa [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] using
      congrArg (fun v => v.getLsbD i) hbv
  exact ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by simp [(hbit i hi).1]),
         UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => by simp [(hbit i hi).2])⟩

private theorem bigInt256_isZero_iff (a : BigInt256) : a.isZero = true ↔ a.magNat = 0 := by
  unfold BigInt256.isZero BigInt256.magNat; rw [beq_iff_eq]
  constructor
  · intro h
    have h0123 := u64_or_eq_zero h; have h012 := u64_or_eq_zero h0123.1
    have h01 := u64_or_eq_zero h012.1
    rw [h01.1, h01.2, h012.2, h0123.2]; rfl
  · intro h
    have h3210 := Nat.add_eq_zero_iff.mp h; have h321 := Nat.add_eq_zero_iff.mp h3210.1
    have h32 := Nat.add_eq_zero_iff.mp h321.1
    have h0 : a.w0 = 0 := u64_eq_of_toNat_eq h3210.2
    have h1 : a.w1 = 0 :=
      u64_eq_of_toNat_eq (nat_mul_eq_zero_l (Nat.pow_pos Nat.zero_lt_two) h321.2)
    have h2 : a.w2 = 0 :=
      u64_eq_of_toNat_eq (nat_mul_eq_zero_l (Nat.pow_pos Nat.zero_lt_two) h32.2)
    have h3 : a.w3 = 0 :=
      u64_eq_of_toNat_eq (nat_mul_eq_zero_l (Nat.pow_pos Nat.zero_lt_two) h32.1)
    rw [h0, h1, h2, h3]; rfl

public theorem ta_bigInt256_toInt_natAbs (a : BigInt256) : a.toInt.natAbs = a.magNat := by
  unfold BigInt256.toInt; cases a.neg
  · rw [ite_eq_right Bool.false_ne_true, Int.natAbs_natCast]
  · rw [ite_eq_left rfl, Int.natAbs_neg, Int.natAbs_natCast]

public theorem ta_bigInt256_sign_eq_triSign (a : BigInt256) : a.sign = triSign a.toInt := by
  unfold BigInt256.sign BigInt256.toInt
  by_cases hz : a.isZero = true
  · rw [ite_eq_left hz, (bigInt256_isZero_iff a).mp hz]; cases a.neg <;> rfl
  · have hpos : (0 : Int) < (a.magNat : Int) :=
      Int.ofNat_lt.mpr (Nat.pos_of_ne_zero fun h0 => hz ((bigInt256_isZero_iff a).mpr h0))
    rw [ite_eq_right hz]; cases a.neg
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact (ta_triSign_pos_iff.mpr hpos).symm
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (ta_triSign_neg_iff.mpr (Int.neg_neg_of_pos hpos)).symm

public theorem ta_bigInt256_fromInt64_spec (v : Int64) :
    (BigInt256.fromInt64 v).toInt = v.toInt ∧
    (BigInt256.fromInt64 v).magNat = v.toInt.natAbs := by
  have hmag : (BigInt256.fromInt64 v).magNat = v.toInt.natAbs := by
    unfold BigInt256.fromInt64 BigInt256.magNat; dsimp only
    rw [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, i64AbsU64_toNat]
  refine ⟨?_, hmag⟩
  unfold BigInt256.toInt; rw [hmag]
  change (if decide (v < 0) then -(v.toInt.natAbs : Int) else (v.toInt.natAbs : Int)) = _
  by_cases hneg : v < 0
  · rw [decide_eq_true hneg, ite_eq_left rfl]
    cases Int.natAbs_eq v.toInt with
    | inl h =>
      exact absurd (h ▸ Int.natCast_nonneg _) (Int.not_le.mpr ((int64_lt_zero_iff v).mp hneg))
    | inr h => exact h.symm
  · rw [decide_eq_false hneg, ite_eq_right Bool.false_ne_true]
    exact Int.natAbs_of_nonneg (Int.not_lt.mp (mt (int64_lt_zero_iff v).mpr hneg))

private theorem nat_limb_lt_of_hi_lt {a b alo blo B : Nat} (hlt : a < b) (halo : alo < B) :
    a * B + alo < b * B + blo :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul] at *; exact Nat.add_lt_add_left halo (a * B))
    (Nat.le_trans (Nat.mul_le_mul_right B hlt) (Nat.le_add_right _ _))

private theorem limb_cmp_branch {x y : UInt64} {A B : Nat}
    (hxy : (x != y) = true) (hpos : x.toNat > y.toNat → B < A) (hneg : x.toNat < y.toNat → A < B) :
    (if x > y then (1 : Int) else -1) = triSign ((A : Int) - (B : Int)) := by
  have hne : x.toNat ≠ y.toNat := fun he => (bne_iff_ne.mp hxy) (u64_eq_of_toNat_eq he)
  by_cases hg : x > y
  · rw [ite_eq_left hg]
    exact (ta_triSign_pos_iff.mpr
      (Int.sub_pos.mpr (Int.ofNat_lt.mpr (hpos (UInt64.lt_iff_toNat_lt.mp hg))))).symm
  · rw [ite_eq_right hg]
    have hlt := Nat.lt_of_le_of_ne (Nat.not_lt.mp fun h => hg (UInt64.lt_iff_toNat_lt.mp h)) hne
    exact (ta_triSign_neg_iff.mpr (i_sub_neg (Int.ofNat_lt.mpr (hneg hlt)))).symm

private theorem u64_toNat_eq_of_bne_false {x y : UInt64} (h : ¬((x != y) = true)) :
    x.toNat = y.toNat :=
  congrArg UInt64.toNat (Classical.byContradiction fun hn => h (bne_iff_ne.mpr hn))

private theorem nat_add4_r (w3 w2 w1 w0 : Nat) : w3 + w2 + w1 + w0 = w3 + (w2 + (w1 + w0)) := by
  rw [Nat.add_assoc, Nat.add_assoc]

private theorem bigInt256_cmpMag_spec (a b : BigInt256) :
    BigInt256.cmpMag a b = triSign ((a.magNat : Int) - (b.magNat : Int)) := by
  unfold BigInt256.cmpMag BigInt256.magNat
  by_cases h3 : (a.w3 != b.w3) = true
  · rw [ite_eq_left h3]
    exact limb_cmp_branch h3
      (fun h => by
        rw [nat_add4_r, nat_add4_r]; exact nat_limb_lt_of_hi_lt h (u64_limb3_lt b.w2 b.w1 b.w0))
      (fun h => by
        rw [nat_add4_r, nat_add4_r]; exact nat_limb_lt_of_hi_lt h (u64_limb3_lt a.w2 a.w1 a.w0))
  · rw [ite_eq_right h3]; have h3e := u64_toNat_eq_of_bne_false h3
    by_cases h2 : (a.w2 != b.w2) = true
    · rw [ite_eq_left h2]
      exact limb_cmp_branch h2
        (fun h => by rw [nat_add4_r, nat_add4_r, h3e]
                     exact Nat.add_lt_add_left (nat_limb_lt_of_hi_lt h (u64_limb2_lt b.w1 b.w0)) _)
        (fun h => by rw [nat_add4_r, nat_add4_r, h3e]
                     exact Nat.add_lt_add_left (nat_limb_lt_of_hi_lt h (u64_limb2_lt a.w1 a.w0)) _)
    · rw [ite_eq_right h2]; have h2e := u64_toNat_eq_of_bne_false h2
      by_cases h1 : (a.w1 != b.w1) = true
      · rw [ite_eq_left h1]
        exact limb_cmp_branch h1
          (fun h => by rw [nat_add4_r, nat_add4_r, h3e, h2e]
                       exact Nat.add_lt_add_left
                         (Nat.add_lt_add_left (nat_limb_lt_of_hi_lt h b.w0.toNat_lt) _) _)
          (fun h => by rw [nat_add4_r, nat_add4_r, h3e, h2e]
                       exact Nat.add_lt_add_left
                         (Nat.add_lt_add_left (nat_limb_lt_of_hi_lt h a.w0.toNat_lt) _) _)
      · rw [ite_eq_right h1]; have h1e := u64_toNat_eq_of_bne_false h1
        by_cases h0 : (a.w0 != b.w0) = true
        · rw [ite_eq_left h0]
          exact limb_cmp_branch h0
            (fun h => by rw [h3e, h2e, h1e]; exact Nat.add_lt_add_left h _)
            (fun h => by rw [h3e, h2e, h1e]; exact Nat.add_lt_add_left h _)
        · rw [ite_eq_right h0, h3e, h2e, h1e, u64_toNat_eq_of_bne_false h0, Int.sub_self]; rfl

private theorem u64_add2_carry (x y : UInt64) :
    (if x + y < x then (1 : UInt64) else 0).toNat ≤ 1 ∧
    (if x + y < x then (1 : UInt64) else 0).toNat * 2 ^ 64 + (x + y).toNat = x.toNat + y.toNat := by
  by_cases hlt : x + y < x
  · rw [ite_eq_left hlt, UInt64.toNat_one, Nat.one_mul]
    exact ⟨Nat.le_refl 1, by rw [Nat.add_comm]; exact (u64_add_cases x y).1 hlt |>.1⟩
  · rw [ite_eq_right hlt, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
    exact ⟨Nat.zero_le 1, (u64_add_cases x y).2 hlt |>.1⟩

private theorem u64_add_carry (x y c : UInt64) (hc : c.toNat ≤ 1) :
    let sa := x + y; let ca : UInt64 := if sa < x then 1 else 0
    let sb := sa + c; let cb : UInt64 := if sb < sa then 1 else 0
    (ca + cb).toNat ≤ 1 ∧ (ca + cb).toNat * 2 ^ 64 + sb.toNat = x.toNat + y.toNat + c.toNat := by
  dsimp only
  by_cases h1 : x + y < x
  · have heq1 := (u64_add_cases x y).1 h1 |>.1
    have hlt_sa : (x + y).toNat + 1 < 2 ^ 64 := by
      have h3 : x.toNat + y.toNat + 2 ≤ 2 ^ 64 + 2 ^ 64 := by
        have h : (x.toNat + 1) + (y.toNat + 1) ≤ 2 ^ 64 + 2 ^ 64 :=
          Nat.add_le_add x.toNat_lt y.toNat_lt
        rw [Nat.add_assoc, Nat.add_left_comm 1 y.toNat, ← Nat.add_assoc] at h; exact h
      have h4 : (x + y).toNat + 1 + 2 ^ 64 < 2 ^ 64 + 2 ^ 64 := by
        rw [Nat.add_right_comm, heq1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h3
      exact Nat.lt_of_add_lt_add_right h4
    have h2 : ¬ (x + y + c < x + y) := fun h =>
      Nat.not_lt.mpr (u64_add_cases (x + y) c |>.1 h).2
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) hlt_sa)
    rw [ite_eq_left h1, ite_eq_right h2, UInt64.add_zero, UInt64.toNat_one, Nat.one_mul]
    exact ⟨Nat.le_refl 1,
      by rw [(u64_add_cases (x + y) c).2 h2 |>.1, Nat.add_comm (2 ^ 64), Nat.add_right_comm, heq1]⟩
  · have heq1 := (u64_add_cases x y).2 h1 |>.1
    by_cases h2 : x + y + c < x + y
    · rw [ite_eq_right h1, ite_eq_left h2, UInt64.zero_add, UInt64.toNat_one, Nat.one_mul]
      exact ⟨Nat.le_refl 1,
        by rw [Nat.add_comm (2 ^ 64), (u64_add_cases (x + y) c).1 h2 |>.1, heq1]⟩
    · rw [ite_eq_right h1, ite_eq_right h2, UInt64.add_zero, UInt64.toNat_zero,
        Nat.zero_mul, Nat.zero_add]
      exact ⟨Nat.zero_le 1, by rw [(u64_add_cases (x + y) c).2 h2 |>.1, heq1]⟩

private theorem i_cancel_B_sub3 (B x y b : Int) : B + x - y - b - B = x - y - b := by
  rw [Int.sub_eq_add_neg (a := B + x - y - b), Int.sub_eq_add_neg (a := B + x - y),
    Int.sub_eq_add_neg (a := B + x), Int.add_right_comm (B + x + -y), Int.add_right_comm (B + x),
    Int.add_comm B x, Int.add_assoc x B (-B), i_add_neg_self, Int.add_zero,
    ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]

private theorem i_cancel_B_sub2 (B x y b : Int) : B + (x - y) - b - B = x - y - b := by
  rw [Int.sub_eq_add_neg (a := B + (x - y) - b), Int.sub_eq_add_neg (a := B + (x - y)),
    Int.add_right_comm (B + (x - y)), Int.add_comm B (x - y), Int.add_assoc (x - y) B (-B),
    i_add_neg_self, Int.add_zero, ← Int.sub_eq_add_neg]

private theorem u64_sub2_borrow (x y : UInt64) :
    (if x < y then (1 : UInt64) else 0).toNat ≤ 1 ∧
    ((x - y).toNat : Int) - ((if x < y then (1 : UInt64) else 0).toNat : Int) * 2 ^ 64 =
      (x.toNat : Int) - (y.toNat : Int) := by
  by_cases hlt : x < y
  · have heq := (u64_sub_cases x y).1 hlt |>.1
    have hyle : y.toNat ≤ 2 ^ 64 + x.toNat :=
      Nat.le_trans (Nat.le_of_lt y.toNat_lt) (Nat.le_add_right _ _)
    rw [ite_eq_left hlt, UInt64.toNat_one, Int.ofNat_one, Int.one_mul, heq,
      Int.ofNat_sub hyle, Int.natCast_add]
    refine ⟨Nat.le_refl 1, ?_⟩
    have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
    rw [h64, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm ((2 ^ 64 : Int) + _),
      Int.add_comm (2 ^ 64 : Int), Int.add_assoc (x.toNat : Int), i_add_neg_self, Int.add_zero,
      ← Int.sub_eq_add_neg]
  · have hsub := (u64_sub_cases x y).2 hlt
    rw [ite_eq_right hlt, UInt64.toNat_zero, Int.ofNat_zero, Int.zero_mul, Int.sub_zero,
      hsub.1, Int.ofNat_sub hsub.2]
    exact ⟨Nat.zero_le 1, rfl⟩

private theorem u64_sub_borrow (x y b : UInt64) (hb : b.toNat ≤ 1) :
    let da := x - y; let ba : UInt64 := if x < y then 1 else 0
    let db := da - b; let bb : UInt64 := if da < b then 1 else 0
    (ba + bb).toNat ≤ 1 ∧
    (db.toNat : Int) - ((ba + bb).toNat : Int) * 2 ^ 64 =
      (x.toNat : Int) - (y.toNat : Int) - (b.toNat : Int) := by
  dsimp only
  have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
  by_cases h1 : x < y
  · have heq1 := (u64_sub_cases x y).1 h1 |>.1
    have hge1 : 1 ≤ (x - y).toNat := by
      rw [heq1]; exact Nat.le_sub_of_add_le' (Nat.le_trans y.toNat_lt (Nat.le_add_right _ _))
    have h2 : ¬ (x - y < b) := fun h =>
      Nat.not_lt.mpr (Nat.le_trans hb hge1) (UInt64.lt_iff_toNat_lt.mp h)
    have hsub2 := (u64_sub_cases (x - y) b).2 h2
    rw [ite_eq_left h1, ite_eq_right h2, UInt64.add_zero, UInt64.toNat_one,
      Int.ofNat_one, Int.one_mul]
    refine ⟨Nat.le_refl 1, ?_⟩
    rw [hsub2.1, Int.ofNat_sub hsub2.2, heq1,
      Int.ofNat_sub (Nat.le_trans (Nat.le_of_lt y.toNat_lt) (Nat.le_add_right _ _)),
      Int.natCast_add, h64]
    exact i_cancel_B_sub3 _ _ _ _
  · have hsub1 := (u64_sub_cases x y).2 h1
    by_cases h2 : x - y < b
    · have heq2 := (u64_sub_cases (x - y) b).1 h2 |>.1
      rw [ite_eq_right h1, ite_eq_left h2, UInt64.zero_add, UInt64.toNat_one,
        Int.ofNat_one, Int.one_mul]
      refine ⟨Nat.le_refl 1, ?_⟩
      rw [heq2, Int.ofNat_sub (Nat.le_trans (Nat.le_of_lt b.toNat_lt) (Nat.le_add_right _ _)),
        Int.natCast_add, hsub1.1, Int.ofNat_sub hsub1.2, h64]
      exact i_cancel_B_sub2 _ _ _ _
    · have hsub2 := (u64_sub_cases (x - y) b).2 h2
      rw [ite_eq_right h1, ite_eq_right h2, UInt64.add_zero, UInt64.toNat_zero,
        Int.ofNat_zero, Int.zero_mul, Int.sub_zero]
      exact ⟨Nat.zero_le 1, by rw [hsub2.1, Int.ofNat_sub hsub2.2, hsub1.1, Int.ofNat_sub hsub1.2]⟩

private theorem limb4_add_arith (a0 a1 a2 a3 b0 b1 b2 b3 s0 s1 s2 c0 c1 c2 B : Nat)
    (h0 : c0 * B + s0 = a0 + b0) (h1 : c1 * B + s1 = a1 + b1 + c0)
    (h2 : c2 * B + s2 = a2 + b2 + c1) :
    (a3 + b3 + c2) * (B * B * B) + s2 * (B * B) + s1 * B + s0 =
      (a3 * (B * B * B) + a2 * (B * B) + a1 * B + a0) +
      (b3 * (B * B * B) + b2 * (B * B) + b1 * B + b0) := by
  have hB3 : c2 * (B * B * B) + s2 * (B * B) = (a2 + b2 + c1) * (B * B) := by
    rw [← h2, Nat.add_mul, Nat.mul_assoc c2 B (B * B), ← Nat.mul_assoc B B B]
  have hB2 : c1 * (B * B) + s1 * B = (a1 + b1 + c0) * B := by
    rw [← h1, Nat.add_mul, Nat.mul_assoc c1 B B]
  have hp : ∀ x y z w : Nat, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
    rw [Nat.add_assoc, Nat.add_left_comm y z, ← Nat.add_assoc]
  rw [Nat.add_mul (a3 + b3), Nat.add_assoc ((a3 + b3) * _), hB3,
    Nat.add_mul (a2 + b2), ← Nat.add_assoc ((a3 + b3) * _),
    Nat.add_assoc _ (c1 * (B * B)), hB2,
    Nat.add_mul (a1 + b1), ← Nat.add_assoc (_ + (a2 + b2) * _),
    Nat.add_assoc _ (c0 * B), h0, Nat.add_mul a3, Nat.add_mul a2, Nat.add_mul a1,
    hp (a3 * _) (b3 * _) (a2 * _) (b2 * _),
    hp (a3 * _ + a2 * _) (b3 * _ + b2 * _) (a1 * _) (b1 * _),
    hp (a3 * _ + a2 * _ + a1 * _) (b3 * _ + b2 * _ + b1 * _) a0 b0]

private theorem bigInt256_addMag_exact (a b : BigInt256) (h : a.magNat + b.magNat < 2 ^ 256) :
    (BigInt256.addMag a b).magNat = a.magNat + b.magNat := by
  let s0 := a.w0 + b.w0; let c0 : UInt64 := if s0 < a.w0 then 1 else 0
  let s1a := a.w1 + b.w1; let c1a : UInt64 := if s1a < a.w1 then 1 else 0
  let s1 := s1a + c0; let c1b : UInt64 := if s1 < s1a then 1 else 0; let c1 := c1a + c1b
  let s2a := a.w2 + b.w2; let c2a : UInt64 := if s2a < a.w2 then 1 else 0
  let s2 := s2a + c1; let c2b : UInt64 := if s2 < s2a then 1 else 0; let c2 := c2a + c2b
  let s3 := a.w3 + b.w3 + c2
  have h0p := u64_add2_carry a.w0 b.w0
  have h1p := u64_add_carry a.w1 b.w1 c0 h0p.1
  have h2p := u64_add_carry a.w2 b.w2 c1 h1p.1
  have hB2 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := (Nat.pow_add 2 64 64).symm
  have hB3 : (2 ^ 64 : Nat) * 2 ^ 64 * 2 ^ 64 = 2 ^ 192 := by rw [hB2, ← Nat.pow_add]
  have hres := limb4_add_arith a.w0.toNat a.w1.toNat a.w2.toNat a.w3.toNat
    b.w0.toNat b.w1.toNat b.w2.toNat b.w3.toNat
    s0.toNat s1.toNat s2.toNat c0.toNat c1.toNat c2.toNat (2 ^ 64) h0p.2 h1p.2 h2p.2
  rw [hB3, hB2] at hres
  have hlt3 : a.w3.toNat + b.w3.toNat + c2.toNat < 2 ^ 64 := by
    have hle : (a.w3.toNat + b.w3.toNat + c2.toNat) * 2 ^ 192 ≤ a.magNat + b.magNat := by
      change _ ≤ (a.w3.toNat * 2 ^ 192 + a.w2.toNat * 2 ^ 128 + a.w1.toNat * 2 ^ 64 + a.w0.toNat) +
        (b.w3.toNat * 2 ^ 192 + b.w2.toNat * 2 ^ 128 + b.w1.toNat * 2 ^ 64 + b.w0.toNat)
      rw [← hres]
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Nat.lt_of_mul_lt_mul_right ((Nat.pow_add 2 64 192) ▸ Nat.lt_of_le_of_lt hle h)
  have hs3 : s3.toNat = a.w3.toNat + b.w3.toNat + c2.toNat := by
    change (a.w3 + b.w3 + c2).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt3), Nat.mod_eq_of_lt hlt3]
  change s3.toNat * 2 ^ 192 + s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + s0.toNat = _
  rw [hs3]; exact hres

private theorem limb4_sub_arith (a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 k0 k1 k2 B : Int)
    (h0 : d0 - k0 * B = a0 - b0) (h1 : d1 - k1 * B = a1 - b1 - k0)
    (h2 : d2 - k2 * B = a2 - b2 - k1) :
    (a3 - b3 - k2) * (B * B * B) + d2 * (B * B) + d1 * B + d0 =
      (a3 * (B * B * B) + a2 * (B * B) + a1 * B + a0) -
      (b3 * (B * B * B) + b2 * (B * B) + b1 * B + b0) := by
  have hd2 : d2 * (B * B) - k2 * (B * B * B) = (a2 - b2 - k1) * (B * B) := by
    rw [← h2, Int.sub_mul, Int.mul_assoc k2 B (B * B), ← Int.mul_assoc B B B]
  have hd1 : d1 * B - k1 * (B * B) = (a1 - b1 - k0) * B := by
    rw [← h1, Int.sub_mul, Int.mul_assoc k1 B B]
  have hst : ∀ x y z : Int, (x - y) + z = x + (z - y) := fun x y z => by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-y) z]
  have hp : ∀ x y z w : Int, (x - y) + (z - w) = (x + z) - (y + w) := fun x y z w => by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add,
      Int.add_assoc, Int.add_left_comm (-y) z, ← Int.add_assoc]
  rw [Int.sub_mul (a3 - b3), hst, hd2, Int.add_assoc ((a3 - b3) * _),
    Int.sub_mul (a2 - b2), hst, hd1, ← Int.add_assoc,
    Int.add_assoc ((a3 - b3) * _ + (a2 - b2) * _),
    Int.sub_mul (a1 - b1), hst, h0, ← Int.add_assoc,
    Int.sub_mul a3, Int.sub_mul a2, Int.sub_mul a1, hp, hp, hp]

private theorem bigInt256_subMag_exact (a b : BigInt256) (h : b.magNat ≤ a.magNat) :
    (BigInt256.subMag a b).magNat = a.magNat - b.magNat := by
  let d0 := a.w0 - b.w0; let b0 : UInt64 := if a.w0 < b.w0 then 1 else 0
  let d1a := a.w1 - b.w1; let b1a : UInt64 := if a.w1 < b.w1 then 1 else 0
  let d1 := d1a - b0; let b1b : UInt64 := if d1a < b0 then 1 else 0; let b1 := b1a + b1b
  let d2a := a.w2 - b.w2; let b2a : UInt64 := if a.w2 < b.w2 then 1 else 0
  let d2 := d2a - b1; let b2b : UInt64 := if d2a < b1 then 1 else 0; let b2 := b2a + b2b
  let d3 := a.w3 - b.w3 - b2
  have h0p := u64_sub2_borrow a.w0 b.w0
  have h1p := u64_sub_borrow a.w1 b.w1 b0 h0p.1
  have h2p := u64_sub_borrow a.w2 b.w2 b1 h1p.1
  have hres := limb4_sub_arith a.w0.toNat a.w1.toNat a.w2.toNat a.w3.toNat
    b.w0.toNat b.w1.toNat b.w2.toNat b.w3.toNat
    d0.toNat d1.toNat d2.toNat b0.toNat b1.toNat b2.toNat (2 ^ 64) h0p.2 h1p.2 h2p.2
  have hB2 : (2 ^ 64 : Int) * 2 ^ 64 = 2 ^ 128 := congrArg Nat.cast (Nat.pow_add 2 64 64).symm
  have hB3 : (2 ^ 64 : Int) * 2 ^ 64 * 2 ^ 64 = 2 ^ 192 := by
    rw [hB2]; exact congrArg Nat.cast (Nat.pow_add 2 128 64).symm
  have hcast_mag : ∀ x : BigInt256, (x.magNat : Int) =
      (x.w3.toNat : Int) * 2 ^ 192 + (x.w2.toNat : Int) * 2 ^ 128 +
      (x.w1.toNat : Int) * 2 ^ 64 + (x.w0.toNat : Int) := fun x => by
    unfold BigInt256.magNat
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add,
      Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hB3, hB2, ← hcast_mag a, ← hcast_mag b] at hres
  have hge3I : (0 : Int) ≤ (a.w3.toNat : Int) - (b.w3.toNat : Int) - (b2.toNat : Int) := by
    refine Int.not_lt.mp fun hlt => ?_
    have hmul : ((a.w3.toNat : Int) - (b.w3.toNat : Int) - (b2.toNat : Int)) * 2 ^ 192 ≤
        -(2 ^ 192 : Int) := by
      have hle_neg1 : (a.w3.toNat : Int) - (b.w3.toNat : Int) - (b2.toNat : Int) ≤ -1 :=
        Int.le_sub_one_of_lt hlt
      have hm := Int.mul_le_mul_of_nonneg_right hle_neg1 (Int.natCast_nonneg (2 ^ 192))
      rwa [Int.neg_mul, Int.one_mul] at hm
    have hloI : (d2.toNat : Int) * 2 ^ 128 + (d1.toNat : Int) * 2 ^ 64 + (d0.toNat : Int) <
        2 ^ 192 := by
      have hc := Int.ofNat_lt.mpr (u64_limb3_lt d2 d1 d0)
      rwa [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
        ← Int.add_assoc] at hc
    have hneg : ((a.w3.toNat : Int) - (b.w3.toNat : Int) - (b2.toNat : Int)) * 2 ^ 192 +
        (d2.toNat : Int) * 2 ^ 128 + (d1.toNat : Int) * 2 ^ 64 + (d0.toNat : Int) < 0 := by
      rw [Int.add_assoc _ ((d2.toNat : Int) * _), Int.add_assoc _ (_ + _)]
      have hsum := Int.add_lt_add_of_le_of_lt hmul hloI; rwa [i_neg_add_self] at hsum
    exact Int.not_lt.mpr (hres ▸ Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)) hneg
  have hge3 : b.w3.toNat + b2.toNat ≤ a.w3.toNat :=
    Int.ofNat_le.mp (by rw [Int.natCast_add, ← Int.sub_nonneg, ← Int.sub_sub]; exact hge3I)
  have hbw3_le : b.w3.toNat ≤ a.w3.toNat := Nat.le_trans (Nat.le_add_right _ _) hge3
  have hb2_le : b2.toNat ≤ a.w3.toNat - b.w3.toNat := Nat.le_sub_of_add_le' hge3
  have hd3 : d3.toNat = a.w3.toNat - b.w3.toNat - b2.toNat := by
    have h1eq := (u64_sub_cases a.w3 b.w3).2
      (fun hl => Nat.not_lt.mpr hbw3_le (UInt64.lt_iff_toNat_lt.mp hl)) |>.1
    have h2eq := (u64_sub_cases (a.w3 - b.w3) b2).2
      (fun hl => Nat.not_lt.mpr hb2_le (h1eq ▸ UInt64.lt_iff_toNat_lt.mp hl)) |>.1
    change (a.w3 - b.w3 - b2).toNat = _; rw [h2eq, h1eq]
  apply Int.ofNat.inj
  change (({ w0 := d0, w1 := d1, w2 := d2, w3 := d3 } : BigInt256).magNat : Int) =
    ((a.magNat - b.magNat : Nat) : Int)
  rw [hcast_mag { w0 := d0, w1 := d1, w2 := d2, w3 := d3 }, Int.ofNat_sub h]
  change (d3.toNat : Int) * 2 ^ 192 + (d2.toNat : Int) * 2 ^ 128 +
    (d1.toNat : Int) * 2 ^ 64 + (d0.toNat : Int) = _
  rw [hd3, Int.ofNat_sub hb2_le, Int.ofNat_sub hbw3_le]; exact hres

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
  have hadd := bigInt256_addMag_exact a b hsum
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
  have hsub := bigInt256_subMag_exact a b (Nat.le_of_lt hlt)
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
    have hc : c = triSign ((a.magNat : Int) - (b.magNat : Int)) := bigInt256_cmpMag_spec a b
    change (if (c == 0) = true then ({} : BigInt256)
      else if c > 0 then { BigInt256.subMag a b with neg := a.neg }
      else { BigInt256.subMag b a with neg := b.neg }).toInt = _
    by_cases hc0 : c = 0
    · rw [hc0, beq_self_eq_true, ite_eq_left rfl]
      have heq : a.magNat = b.magNat :=
        Int.ofNat.inj (Int.sub_eq_zero.mp (triSign_zero_iff'.mp (hc.symm.trans hc0)))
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
          (Int.ofNat_lt.mp (Int.sub_pos.mp (triSign_gt0_iff'.mp (hc ▸ hgt))))
      · rw [ite_eq_right hgt]
        have hlt : a.magNat < b.magNat := Int.ofNat_lt.mp (i_lt_of_le_ne
          (i_sub_nonpos_iff.mp (Int.not_lt.mp (mt triSign_gt0_iff'.mpr (hc ▸ hgt))))
          (fun e => hc0 (hc.trans (triSign_zero_iff'.mpr (Int.sub_eq_zero.mpr e)))))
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

private theorem setLimb_magNat (acc : BigInt256) (idx : Nat) (hi : idx < 4) (v : UInt64) :
    (acc.setLimb idx v).magNat + (acc.getLimb idx).toNat * 2 ^ (64 * idx) =
      acc.magNat + v.toNat * 2 ^ (64 * idx) := by
  match idx with
  | 0 =>
    change (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + v.toNat) +
      acc.w0.toNat * 1 =
      (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      v.toNat * 1
    rw [Nat.mul_one, Nat.mul_one, Nat.add_right_comm]
  | 1 =>
    change (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + v.toNat * 2 ^ 64 + acc.w0.toNat) +
      acc.w1.toNat * 2 ^ 64 =
      (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      v.toNat * 2 ^ 64
    rw [Nat.add_right_comm (_ + _) (v.toNat * _), Nat.add_right_comm (_ + _ + _) (v.toNat * _),
      Nat.add_right_comm (_ + _) acc.w0.toNat]
  | 2 =>
    change (acc.w3.toNat * 2 ^ 192 + v.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      acc.w2.toNat * 2 ^ 128 =
      (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      v.toNat * 2 ^ 128
    rw [Nat.add_right_comm _ (v.toNat * _), Nat.add_right_comm (_ + _) (v.toNat * _),
      Nat.add_right_comm (_ + _ + _) (v.toNat * _), Nat.add_right_comm (_ + _) acc.w0.toNat,
      Nat.add_right_comm _ (acc.w1.toNat * _)]
  | 3 =>
    change (v.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      acc.w3.toNat * 2 ^ 192 =
      (acc.w3.toNat * 2 ^ 192 + acc.w2.toNat * 2 ^ 128 + acc.w1.toNat * 2 ^ 64 + acc.w0.toNat) +
      v.toNat * 2 ^ 192
    rw [Nat.add_comm (v.toNat * _), Nat.add_right_comm _ (v.toNat * _),
      Nat.add_right_comm (_ + _) (v.toNat * _), Nat.add_right_comm (_ + _ + _) (v.toNat * _),
      Nat.add_right_comm (_ + _) acc.w0.toNat, Nat.add_right_comm _ (acc.w1.toNat * _),
      Nat.add_comm (acc.w2.toNat * _)]
  | k + 4 => exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem nat_cancel_bridge {A B C D E F : Nat} (h1 : A + B = C + D) (h2 : E + D = B + F) :
    A + E = C + F :=
  Nat.add_right_cancel (by
    rw [Nat.add_assoc A E, Nat.add_left_comm E B D, ← Nat.add_assoc A B, h1, h2,
      Nat.add_assoc C D, Nat.add_left_comm D B F, Nat.add_comm D F,
      ← Nat.add_assoc C B, ← Nat.add_assoc (C + B) F D, Nat.add_right_comm C B F,
      Nat.add_assoc (C + F)])

private theorem mulRow_step_eq (acc : BigInt256) (idx : Nat) (hi : idx < 4)
    (ai bj carry : UInt64) :
    let p := multiplyUInt64 ai bj; let cur := acc.getLimb idx
    let s1 := cur + p.lo; let c1 : UInt64 := if s1 < cur then 1 else 0
    let s2 := s1 + carry; let c2 : UInt64 := if s2 < s1 then 1 else 0
    (acc.setLimb idx s2).magNat + (p.hi + c1 + c2).toNat * 2 ^ (64 * (idx + 1)) =
      acc.magNat + (ai.toNat * bj.toNat + carry.toNat) * 2 ^ (64 * idx) := by
  intro p cur s1 c1 s2 c2
  have hmax : cur.toNat + ai.toNat * bj.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hgen : ∀ B m : Nat, B = m + 1 → m + m * m + m < B * B := fun B m hB => by
      rw [hB, Nat.succ_mul, Nat.mul_succ, Nat.add_comm m (m * m)]; exact Nat.lt_succ_self _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_sub_one_of_lt cur.toNat_lt)
        (Nat.mul_le_mul (Nat.le_sub_one_of_lt ai.toNat_lt) (Nat.le_sub_one_of_lt bj.toNat_lt)))
        (Nat.le_sub_one_of_lt carry.toNat_lt))
      (hgen (2 ^ 64) (2 ^ 64 - 1) (Nat.sub_add_cancel (Nat.one_le_pow 64 2 Nat.zero_lt_two)).symm)
  have hraw : (p.hi.toNat + c1.toNat + c2.toNat) * 2 ^ 64 + s2.toNat =
      cur.toNat + ai.toNat * bj.toNat + carry.toNat := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (p.hi.toNat * _ + _), (u64_add2_carry s1 carry).2,
      ← Nat.add_assoc, Nat.add_assoc (p.hi.toNat * _), (u64_add2_carry cur p.lo).2,
      Nat.add_comm cur.toNat, ← Nat.add_assoc (p.hi.toNat * _), multiplyUInt64_exact ai bj,
      Nat.add_comm (ai.toNat * bj.toNat)]
  have hsum_hi : p.hi.toNat + c1.toNat + c2.toNat < 2 ^ 64 :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hraw.symm ▸ hmax))
  have hcarry : (p.hi + c1 + c2).toNat = p.hi.toNat + c1.toNat + c2.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_hi),
      Nat.mod_eq_of_lt hsum_hi]
  rw [show 2 ^ (64 * (idx + 1)) = 2 ^ 64 * 2 ^ (64 * idx) by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]]
  have hmul_key := congrArg (· * 2 ^ (64 * idx)) (hcarry ▸ hraw)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.add_mul] at hmul_key
  exact nat_cancel_bridge (setLimb_magNat acc idx hi s2)
    (by rw [Nat.add_mul, ← Nat.add_assoc]; exact hmul_key)

private def rowPartialSum (ai : UInt64) (b : BigInt256) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let j := (4 - i) - (k + 1)
    ai.toNat * (b.getLimb j).toNat * 2 ^ (64 * (i + j)) + rowPartialSum ai b i k

private theorem mulRow_loop_mod (a b : BigInt256) (i : Nat) :
    ∀ (rem j : Nat) (carry : UInt64) (acc : BigInt256), j + rem = 4 - i → i < 4 →
      (BigInt256.mulRowLoop b i (a.getLimb i) rem j carry acc).magNat % 2 ^ 256 =
      (acc.magNat + carry.toNat * 2 ^ (64 * (i + j)) +
       rowPartialSum (a.getLimb i) b i rem) % 2 ^ 256 := by
  intro rem; induction rem with
  | zero =>
    intro j carry acc hj hi; unfold BigInt256.mulRowLoop
    simp only [rowPartialSum, Nat.add_zero]
    rw [Nat.add_zero] at hj
    rw [show 64 * (i + j) = 256 by rw [hj, Nat.add_sub_of_le (Nat.le_of_lt hi)],
      Nat.add_mul_mod_self_right]
  | succ rem ih =>
    intro j carry acc hj hi; unfold BigInt256.mulRowLoop
    have hj1 : (j + 1) + rem = 4 - i := by rw [Nat.add_assoc, Nat.add_comm 1 rem, hj]
    have hij_lt : i + j < 4 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rem))
      (Nat.le_of_eq (by rw [Nat.add_assoc, hj, Nat.add_sub_of_le (Nat.le_of_lt hi)]))
    rw [ih (j + 1) _ _ hj1 hi, show i + (j + 1) = (i + j) + 1 from (Nat.add_assoc i j 1).symm,
      mulRow_step_eq acc (i + j) hij_lt (a.getLimb i) (b.getLimb j) carry]
    have hps : rowPartialSum (a.getLimb i) b i (rem + 1) =
        (a.getLimb i).toNat * (b.getLimb j).toNat * 2 ^ (64 * (i + j)) +
        rowPartialSum (a.getLimb i) b i rem := by
      rw [rowPartialSum]; dsimp only
      rw [show 4 - i - (rem + 1) = j by rw [← hj, Nat.add_sub_cancel]]
    rw [hps]
    exact congrArg (· % 2 ^ 256) (by
      rw [Nat.add_mul, Nat.add_comm (_ * _ * _), ← Nat.add_assoc, Nat.add_assoc (acc.magNat + _)])

private theorem mulRow_mod_exact (a b r : BigInt256) (i : Nat) (hi : i < 4) :
    (BigInt256.mulRow a b i r).magNat % 2 ^ 256 =
      (r.magNat + rowPartialSum (a.getLimb i) b i (4 - i)) % 2 ^ 256 := by
  unfold BigInt256.mulRow
  by_cases hz : (a.getLimb i == 0) = true
  · rw [ite_eq_left hz]
    have hzn : (a.getLimb i).toNat = 0 := by rw [beq_iff_eq.mp hz]; rfl
    have hps : ∀ k, rowPartialSum (a.getLimb i) b i k = 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => unfold rowPartialSum; dsimp only; rw [hzn, Nat.zero_mul, Nat.zero_mul, ih]
    rw [hps, Nat.add_zero]
  · rw [ite_eq_right hz]
    have h := mulRow_loop_mod a b i (4 - i) 0 0 r (Nat.zero_add _) hi
    rwa [Nat.add_zero, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at h

private theorem nat_mul_pair (x p y q : Nat) : (x * p) * (y * q) = x * y * (p * q) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm p, ← Nat.mul_assoc, ← Nat.mul_assoc]

private theorem limb4_mul_poly (a0 a1 a2 a3 b0 b1 b2 b3 B : Nat) :
    (a0 * b0 * 1 + (a0 * b1 * B + (a0 * b2 * (B * B) + (a0 * b3 * (B * B * B) + 0)))) +
    (a1 * b0 * B + (a1 * b1 * (B * B) + (a1 * b2 * (B * B * B) + 0))) +
    (a2 * b0 * (B * B) + (a2 * b1 * (B * B * B) + 0)) + (a3 * b0 * (B * B * B) + 0) +
    (a1 * b3 + a2 * b2 + a3 * b1) * (B * B * B * B) +
    (a2 * b3 + a3 * b2) * (B * B * B * B * B) + (a3 * b3) * (B * B * B * B * B * B) =
    (a3 * (B * B * B) + a2 * (B * B) + a1 * B + a0) *
    (b3 * (B * B * B) + b2 * (B * B) + b1 * B + b0) := by
  have hB12 : B * (B * B) = B * B * B := (Nat.mul_assoc B B B).symm
  have hB13 : B * (B * B * B) = B * B * B * B := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hB22 : (B * B) * (B * B) = B * B * B * B := (Nat.mul_assoc (B * B) B B).symm
  have hB23 : (B * B) * (B * B * B) = B * B * B * B * B := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hB32 : (B * B * B) * (B * B) = B * B * B * B * B := (Nat.mul_assoc (B * B * B) B B).symm
  have hB33 : (B * B * B) * (B * B * B) = B * B * B * B * B * B := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hrev4 : ∀ x y z w : Nat, x + y + z + w = w + z + y + x := fun x y z w => by
    rw [Nat.add_comm x y, Nat.add_right_comm y x z, Nat.add_right_comm (y + z) x w,
      Nat.add_comm y z, Nat.add_right_comm z y w, Nat.add_comm z w]
  have hsw : ∀ x y z w : Nat, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
    rw [Nat.add_assoc, Nat.add_left_comm y z, ← Nat.add_assoc]
  let P := b3 * (B * B * B) + b2 * (B * B) + b1 * B + b0
  change _ = (a3 * (B * B * B) + a2 * (B * B) + a1 * B + a0) * P
  have hr0 : a0 * P = a0 * b0 * 1 + (a0 * b1 * B + (a0 * b2 * (B * B) +
      (a0 * b3 * (B * B * B) + 0))) := by
    dsimp only [P]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← Nat.mul_assoc a0 b3, ← Nat.mul_assoc a0 b2, ← Nat.mul_assoc a0 b1,
      Nat.mul_one, Nat.add_zero, Nat.add_comm _ (a0 * b0),
      Nat.add_comm _ (a0 * b1 * B), Nat.add_comm _ (a0 * b2 * (B * B))]
  have hr1 : a1 * B * P = (a1 * b0 * B + (a1 * b1 * (B * B) + (a1 * b2 * (B * B * B) + 0))) +
      a1 * b3 * (B * B * B * B) := by
    dsimp only [P]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_pair a1 B b3, nat_mul_pair a1 B b2, nat_mul_pair a1 B b1, Nat.mul_right_comm a1 B b0,
      hB13, hB12, Nat.add_zero, Nat.add_comm (a1 * b3 * _),
      Nat.add_right_comm (a1 * b2 * _) (a1 * b3 * _),
      Nat.add_right_comm (a1 * b2 * _ + a1 * b1 * _) (a1 * b3 * _),
      Nat.add_comm (a1 * b2 * _), Nat.add_comm (a1 * b1 * _ + a1 * b2 * _)]
  have hr2 : a2 * (B * B) * P = (a2 * b0 * (B * B) + (a2 * b1 * (B * B * B) + 0)) +
      a2 * b2 * (B * B * B * B) + a2 * b3 * (B * B * B * B * B) := by
    dsimp only [P]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_mul_pair a2 (B * B) b3,
      nat_mul_pair a2 (B * B) b2, nat_mul_pair a2 (B * B) b1, Nat.mul_right_comm a2 (B * B) b0,
      hB23, hB22, Nat.add_zero]; exact hrev4 _ _ _ _
  have hr3 : a3 * (B * B * B) * P = (a3 * b0 * (B * B * B) + 0) + a3 * b1 * (B * B * B * B) +
      a3 * b2 * (B * B * B * B * B) + a3 * b3 * (B * B * B * B * B * B) := by
    dsimp only [P]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_mul_pair a3 (B * B * B) b3,
      nat_mul_pair a3 (B * B * B) b2, nat_mul_pair a3 (B * B * B) b1,
      Nat.mul_right_comm a3 (B * B * B) b0, hB33, hB32, Nat.add_zero]; exact hrev4 _ _ _ _
  rw [Nat.add_mul (a3 * (B * B * B) + a2 * (B * B) + a1 * B),
    Nat.add_mul (a3 * (B * B * B) + a2 * (B * B)), Nat.add_mul (a3 * (B * B * B)),
    hr3, hr2, hr1, hr0, Nat.add_mul (a1 * b3 + a2 * b2), Nat.add_mul (a1 * b3),
    Nat.add_mul (a2 * b3)]
  have hcol : ∀ r0 r1 r2 r3 x1 x2 x3 y2 y3 z3 : Nat,
      r0 + r1 + r2 + r3 + (x1 + x2 + x3) + (y2 + y3) + z3 =
        (r3 + x3 + y3 + z3) + (r2 + x2 + y2) + (r1 + x1) + r0 := by
    intro r0 r1 r2 r3 x1 x2 x3 y2 y3 z3
    have h1 : (r3 + x3 + y3 + z3) + (r2 + x2 + y2) =
        (r3 + r2) + (x3 + x2) + (y3 + y2) + z3 := by
      rw [Nat.add_right_comm (r3 + x3 + y3) z3, hsw (r3 + x3) y3 (r2 + x2) y2,
        hsw r3 x3 r2 x2, Nat.add_right_comm (r3 + r2) (x3 + x2)]
    rw [h1, Nat.add_right_comm _ z3 (r1 + x1), Nat.add_right_comm _ (y3 + y2) (r1 + x1),
      hsw (r3 + r2) (x3 + x2) r1 x1, Nat.add_right_comm _ z3 r0,
      Nat.add_right_comm _ (y3 + y2) r0, Nat.add_right_comm _ (x3 + x2 + x1) r0,
      hrev4 r0 r1 r2 r3, Nat.add_comm (x1 + x2) x3, Nat.add_comm x1 x2,
      ← Nat.add_assoc x3 x2 x1, Nat.add_comm y2 y3]
  exact hcol _ _ _ _ _ _ _ _ _ _

private theorem bigInt256_mul_nonzero (a b : BigInt256) (h : a.magNat * b.magNat < 2 ^ 256) :
    let r0 := BigInt256.mulRow a b 0 {}
    let r1 := BigInt256.mulRow a b 1 r0
    let r2 := BigInt256.mulRow a b 2 r1
    let r3 := BigInt256.mulRow a b 3 r2
    ({ r3 with neg := (a.neg != b.neg) && !r3.isZero }).toInt = a.toInt * b.toInt := by
  intro r0 r1 r2 r3
  have hmod_add : ∀ x y m : Nat, (x + y) % m = (x % m + y) % m := fun x y m => by
    rw [Nat.add_mod x y m, Nat.add_mod (x % m) y m, Nat.mod_mod]
  have h0 := mulRow_mod_exact a b {} 0 (d_true rfl)
  have h1 := mulRow_mod_exact a b r0 1 (d_true rfl)
  have h2 := mulRow_mod_exact a b r1 2 (d_true rfl)
  have h3 := mulRow_mod_exact a b r2 3 (d_true rfl)
  have hcomb : r3.magNat % 2 ^ 256 =
      (rowPartialSum (a.getLimb 0) b 0 4 + rowPartialSum (a.getLimb 1) b 1 3 +
       rowPartialSum (a.getLimb 2) b 2 2 + rowPartialSum (a.getLimb 3) b 3 1) % 2 ^ 256 := by
    have h0' : r0.magNat % 2 ^ 256 = rowPartialSum (a.getLimb 0) b 0 4 % 2 ^ 256 := by
      have hz : ({} : BigInt256).magNat = 0 := rfl; rwa [hz, Nat.zero_add] at h0
    rw [h3, hmod_add r2.magNat _, h2, ← hmod_add, Nat.add_assoc, hmod_add r1.magNat _, h1,
      ← hmod_add, Nat.add_assoc, hmod_add r0.magNat _, h0', ← hmod_add, ← Nat.add_assoc,
      ← Nat.add_assoc]
  have hB2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := (Nat.pow_add 2 64 64).symm
  have hB3 : 2 ^ 128 * 2 ^ 64 = 2 ^ 192 := (Nat.pow_add 2 128 64).symm
  have hB4 : 2 ^ 192 * 2 ^ 64 = 2 ^ 256 := (Nat.pow_add 2 192 64).symm
  let B5 : Nat := 2 ^ 256 * 2 ^ 64; let B6 : Nat := B5 * 2 ^ 64
  have hrow_exp :
      rowPartialSum (a.getLimb 0) b 0 4 + rowPartialSum (a.getLimb 1) b 1 3 +
      rowPartialSum (a.getLimb 2) b 2 2 + rowPartialSum (a.getLimb 3) b 3 1 +
      (a.w1.toNat * b.w3.toNat + a.w2.toNat * b.w2.toNat + a.w3.toNat * b.w1.toNat) * 2 ^ 256 +
      (a.w2.toNat * b.w3.toNat + a.w3.toNat * b.w2.toNat) * B5 +
      (a.w3.toNat * b.w3.toNat) * B6 = a.magNat * b.magNat := by
    have hp := limb4_mul_poly a.w0.toNat a.w1.toNat a.w2.toNat a.w3.toNat
      b.w0.toNat b.w1.toNat b.w2.toNat b.w3.toNat (2 ^ 64)
    rwa [hB2, hB3, hB4] at hp
  have hterm0 : ∀ k M : Nat, 2 ^ 256 ≤ M → k * M < 2 ^ 256 → k = 0 := fun k M hM hlt =>
    Classical.byContradiction fun hne => Nat.not_lt.mpr
      (by have hm := Nat.mul_le_mul (Nat.pos_of_ne_zero hne) hM; rwa [Nat.one_mul] at hm) hlt
  have hpos64 : 1 ≤ 2 ^ 64 := Nat.one_le_pow 64 2 Nat.zero_lt_two
  have h1B : 2 ^ 256 ≤ B5 := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ 256) hpos64
  have h2B : 2 ^ 256 ≤ B6 := Nat.le_trans h1B (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B5 hpos64)
  have hsum_lt := hrow_exp.symm ▸ h
  have ht1 := hterm0 _ (2 ^ 256) (Nat.le_refl _) (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hsum_lt)
  have ht2 := hterm0 _ B5 h1B (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hsum_lt)
  have ht3 := hterm0 _ B6 h2B (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum_lt)
  have hdrop3 : ∀ s x1 x2 x3 M1 M2 M3 r : Nat,
      s + x1 * M1 + x2 * M2 + x3 * M3 = r → x1 = 0 → x2 = 0 → x3 = 0 → s = r := by
    intro s x1 x2 x3 M1 M2 M3 r hr hx1 hx2 hx3
    rw [hx1, hx2, hx3, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero] at hr; exact hr
  have hlo_eq := hdrop3 _ _ _ _ _ _ _ _ hrow_exp ht1 ht2 ht3
  rw [hlo_eq, Nat.mod_eq_of_lt (bigInt256_magNat_lt r3), Nat.mod_eq_of_lt h] at hcomb
  unfold BigInt256.toInt
  change (if ((a.neg != b.neg) && !r3.isZero) then -(r3.magNat : Int) else (r3.magNat : Int)) = _
  rw [hcomb]
  by_cases hr0 : r3.isZero = true
  · have hm0 : a.magNat * b.magNat = 0 := hcomb ▸ (bigInt256_isZero_iff r3).mp hr0
    have h0i : (a.magNat : Int) * (b.magNat : Int) = 0 := by rw [← Int.natCast_mul, hm0]; rfl
    rw [hr0, Bool.not_true, Bool.and_false, ite_eq_right Bool.false_ne_true, hm0]
    cases a.neg <;> cases b.neg
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, h0i]; rfl
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Int.mul_neg, h0i]; rfl
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, Int.neg_mul, h0i]; rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, Int.neg_mul_neg, h0i]; rfl
  · rw [Bool.eq_false_iff.mpr hr0, Bool.not_false, Bool.and_true]
    have hft : (false != true) = true := rfl; have htf : (true != false) = true := rfl
    cases a.neg <;> cases b.neg
    · rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        ite_eq_right Bool.false_ne_true, Int.natCast_mul]
    · rw [ite_eq_left hft, ite_eq_right Bool.false_ne_true, ite_eq_left rfl,
        Int.natCast_mul, Int.mul_neg]
    · rw [ite_eq_left htf, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        Int.natCast_mul, Int.neg_mul]
    · rw [bne_self_eq_false, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left rfl,
        Int.natCast_mul, Int.neg_mul_neg]

public theorem ta_bigInt256_mul_exact (a b : BigInt256) (h : a.magNat * b.magNat < 2 ^ 256) :
    (BigInt256.mul a b).toInt = a.toInt * b.toInt := by
  unfold BigInt256.mul
  by_cases hz : (a.isZero || b.isZero) = true
  · rw [ite_eq_left hz]; change (0 : Int) = _
    cases Bool.or_eq_true_iff.mp hz with
    | inl ha => unfold BigInt256.toInt; rw [(bigInt256_isZero_iff a).mp ha]; cases a.neg <;> simp
    | inr hb => unfold BigInt256.toInt; rw [(bigInt256_isZero_iff b).mp hb]; cases b.neg <;> simp
  · rw [ite_eq_right hz]; exact bigInt256_mul_nonzero a b h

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
  have heq := (distSqrU128_exact_aux pt u hpt hu).2.2.2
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
  have he := int64_sub_exact_of_noOverflow hno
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
  have hab := distSqrU128_exact_aux a b ha hb
  have hpa := distSqrU128_exact_aux a pt ha hpt
  have hpb := distSqrU128_exact_aux b pt hb hpt
  exact ⟨hab.1, hab.2.1, hpa.1, hpa.2.1, hpb.1, hpb.2.1, hab.2.2,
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

private theorem int64_ofInt_toInt_valid {z : Int} (hz : ValidCoord z) :
    (Int64.ofInt z).toInt = z := by
  have hb := validCoord_bounds hz
  exact int64_ofInt_toInt_exact
    (Int.le_trans (d_true rfl) hb.1) (Int.lt_of_le_of_lt hb.2 (d_true rfl))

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
          exact ⟨by change ValidCoord (Int64.ofInt _).toInt; rwa [int64_ofInt_toInt_valid hvx],
                 by change ValidCoord (Int64.ofInt _).toInt; rwa [int64_ofInt_toInt_valid hvy]⟩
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
