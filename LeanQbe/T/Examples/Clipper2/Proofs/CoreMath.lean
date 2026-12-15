/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
import Init.Omega

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreMath: Machine-checked correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Core` (128-bit multiplication, cross-product/collinearity,
  `SegmentsIntersect`, `GetLineIntersectPt`/`roundRat`, `Area`, and `Bounds`/`ScalePaths`).
  `PointInPolygon` proofs live in `LeanQbe.T.Examples.Clipper2.Proofs.CorePipMath`.
  Pure Lean 4 (`Init` only), zero `sorry`s, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. 128-bit multiplication and exact signed cross-product predicates -/

private theorem nat_mul_pow32_or_eq_add (u v : Nat) (hv : v < 2^32) :
    (u * 2^32) ||| v = u * 2^32 + v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have hsh : u * 2^32 = u <<< 32 := by rw [Nat.shiftLeft_eq]
  rw [hsh, Nat.testBit_shiftLeft, ← hsh]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 32
  · have h1 : decide (32 ≤ i) = false := by simp; omega
    simp only [h1, Bool.false_and, Bool.false_or]
    have hdiv : 2^i ∣ 2^32 := Nat.pow_dvd_pow 2 (by omega)
    rcases hdiv with ⟨q, hq⟩
    have h2 : (u * 2^32 + v) / 2^i = u * q + v / 2^i := by
      have : u * 2^32 + v = v + (u * q) * 2^i := by rw [hq]; grind
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]; omega
    have hq_even : 2 ∣ q := by
      have hpow : 2^(i+1) ∣ 2^32 := Nat.pow_dvd_pow 2 (by omega)
      rcases hpow with ⟨q', hq'⟩
      have : 2^i * q = 2^i * (2 * q') := by rw [← hq, hq', Nat.pow_succ]; grind
      exact ⟨q', Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) this⟩
    rcases hq_even with ⟨q2, rfl⟩
    rw [h2]
    have heven : u * (2 * q2) = 2 * (u * q2) := by grind
    rw [heven, Nat.mul_add_mod_self_left]
  · have hv0 : v / 2^i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1 : decide (32 ≤ i) = true := by simp; omega
    simp only [h1, Bool.true_and, hv0, Nat.zero_mod,
      show decide (0 = 1) = false by rfl, Bool.or_false]
    have hpow : 2^i = 2^32 * 2^(i - 32) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hmul : (u * 2^32 + v) / 2^32 = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hv, Nat.zero_add]
    rw [hmul]

theorem multiplyUInt64_exact (a b : UInt64) :
    (multiplyUInt64 a b).hi.toNat * 2^64 + (multiplyUInt64 a b).lo.toNat =
      a.toNat * b.toNat := by
  unfold multiplyUInt64
  have hMod : ∀ x : UInt64, (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2^32 := by
    intro x
    have h1 : (0xFFFFFFFF : UInt64).toNat = 2^32 - 1 := by decide
    rw [UInt64.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  have hShiftR : ∀ x : UInt64, (x >>> (32 : UInt64)).toNat = x.toNat / 2^32 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  have hOrDisjoint : ∀ u v : UInt64,
      u.toNat < 2^32 → v.toNat < 2^32 →
      ((u <<< (32 : UInt64)) ||| v).toNat = u.toNat * 2^32 + v.toNat := by
    intro u v hu hv
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    simp only [h32, Nat.shiftLeft_eq]
    have hlt : u.toNat * 2^32 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact nat_mul_pow32_or_eq_add u.toNat v.toNat hv
  let a0 := a.toNat % 2^32
  let a1 := a.toNat / 2^32
  let b0 := b.toNat % 2^32
  let b1 := b.toNat / 2^32
  have ha_eq : a.toNat = a1 * 2^32 + a0 := by omega
  have hb_eq : b.toNat = b1 * 2^32 + b0 := by omega
  have ha0 : a0 < 2^32 := Nat.mod_lt _ (by decide)
  have hb0 : b0 < 2^32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2^32 := by
    have := a.toNat_lt_size; simp [UInt64.size] at this; omega
  have hb1 : b1 < 2^32 := by
    have := b.toNat_lt_size; simp [UInt64.size] at this; omega
  dsimp only
  let x1 : UInt64 := (a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))
  let x2 : UInt64 :=
    (a >>> (32 : UInt64)) * (b &&& (0xFFFFFFFF : UInt64)) + (x1 >>> (32 : UInt64))
  let x3 : UInt64 :=
    (a &&& (0xFFFFFFFF : UInt64)) * (b >>> (32 : UInt64)) + (x2 &&& (0xFFFFFFFF : UInt64))
  have hx1_val : x1.toNat = a0 * b0 := by
    show ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = a0 * b0
    rw [UInt64.toNat_mul, hMod, hMod]
    change (a0 * b0) % 2^64 = a0 * b0
    apply Nat.mod_eq_of_lt
    have : a0 * b0 ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hx1_hi : (x1 >>> (32 : UInt64)).toNat = (a0 * b0) / 2^32 := by
    rw [hShiftR, hx1_val]
  have hx1_lo : (x1 &&& (0xFFFFFFFF : UInt64)).toNat = (a0 * b0) % 2^32 := by
    rw [hMod, hx1_val]
  have hx1_hi_lt : (a0 * b0) / 2^32 < 2^32 := by
    have : a0 * b0 ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hx2_val : x2.toNat = a1 * b0 + (a0 * b0) / 2^32 := by
    show ((a >>> (32 : UInt64)) * (b &&& (0xFFFFFFFF : UInt64)) +
          (x1 >>> (32 : UInt64))).toNat = a1 * b0 + (a0 * b0) / 2^32
    rw [UInt64.toNat_add, UInt64.toNat_mul, hShiftR, hMod, hx1_hi]
    change (a1 * b0 % 2^64 + (a0 * b0) / 2^32) % 2^64 = a1 * b0 + (a0 * b0) / 2^32
    have hmul_le : a1 * b0 ≤ (2^32 - 1) * (2^32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : a1 * b0 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hx2_hi :
      (x2 >>> (32 : UInt64)).toNat = (a1 * b0 + (a0 * b0) / 2^32) / 2^32 := by
    rw [hShiftR, hx2_val]
  have hx2_lo :
      (x2 &&& (0xFFFFFFFF : UInt64)).toNat = (a1 * b0 + (a0 * b0) / 2^32) % 2^32 := by
    rw [hMod, hx2_val]
  have hx2_hi_lt : (a1 * b0 + (a0 * b0) / 2^32) / 2^32 < 2^32 := by
    have : a1 * b0 ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hx3_val : x3.toNat = a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32 := by
    show ((a &&& (0xFFFFFFFF : UInt64)) * (b >>> (32 : UInt64)) +
          (x2 &&& (0xFFFFFFFF : UInt64))).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_mul, hMod, hShiftR, hx2_lo]
    change (a0 * b1 % 2^64 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) % 2^64 = _
    have hmul_le : a0 * b1 ≤ (2^32 - 1) * (2^32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hrem_lt : (a1 * b0 + (a0 * b0) / 2^32) % 2^32 < 2^32 :=
      Nat.mod_lt _ (by decide)
    have h1 : a0 * b1 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hx3_hi :
      (x3 >>> (32 : UInt64)).toNat =
        (a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) / 2^32 := by
    rw [hShiftR, hx3_val]
  have hx3_lo :
      (x3 &&& (0xFFFFFFFF : UInt64)).toNat =
        (a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) % 2^32 := by
    rw [hMod, hx3_val]
  have hx3_hi_lt :
      (a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) / 2^32 < 2^32 := by
    have : a0 * b1 ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have : (a1 * b0 + (a0 * b0) / 2^32) % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
    omega
  have hlo_val :
      (((x3 &&& (0xFFFFFFFF : UInt64)) <<< (32 : UInt64)) |||
        (x1 &&& (0xFFFFFFFF : UInt64))).toNat =
      ((a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) % 2^32) * 2^32 +
      (a0 * b0) % 2^32 := by
    rw [hOrDisjoint]
    · rw [hx3_lo, hx1_lo]
    · rw [hx3_lo]; exact Nat.mod_lt _ (by decide)
    · rw [hx1_lo]; exact Nat.mod_lt _ (by decide)
  have hhi_val :
      ((a >>> (32 : UInt64)) * (b >>> (32 : UInt64)) +
        (x2 >>> (32 : UInt64)) + (x3 >>> (32 : UInt64))).toNat =
      a1 * b1 + (a1 * b0 + (a0 * b0) / 2^32) / 2^32 +
      (a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) / 2^32 := by
    have ha1b1 : a1 * b1 ≤ (2^32 - 1) * (2^32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
        hShiftR, hShiftR, hx2_hi, hx3_hi]
    change (((a1 * b1 % 2^64) + (a1 * b0 + (a0 * b0) / 2^32) / 2^32) % 2^64 +
            (a0 * b1 + (a1 * b0 + (a0 * b0) / 2^32) % 2^32) / 2^32) % 2^64 = _
    have h1 : a1 * b1 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : a1 * b1 + (a1 * b0 + (a0 * b0) / 2^32) / 2^32 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt h2]
    exact Nat.mod_eq_of_lt (by omega)
  change ((a >>> 32) * (b >>> 32) + (x2 >>> 32) + (x3 >>> 32)).toNat * 2^64 +
         (((x3 &&& 0xFFFFFFFF) <<< 32) ||| (x1 &&& 0xFFFFFFFF)).toNat = a.toNat * b.toNat
  rw [hhi_val, hlo_val, ha_eq, hb_eq]
  have h64 : (2^64 : Nat) = 2^32 * 2^32 := by decide
  rw [h64]
  grind

private theorem uint128_eq_iff (u v : UInt128Struct) :
    (u == v) = true ↔
      u.hi.toNat * 2^64 + u.lo.toNat = v.hi.toNat * 2^64 + v.lo.toNat := by
  have hu : u.lo.toNat < 2^64 := u.lo.toNat_lt_size
  have hv : v.lo.toNat < 2^64 := v.lo.toNat_lt_size
  constructor
  · intro h
    have heq : u = v := beq_iff_eq.mp h
    rw [heq]
  · intro h
    have hhi : u.hi = v.hi := UInt64.toNat_inj.mp (by omega)
    have hlo : u.lo = v.lo := UInt64.toNat_inj.mp (by omega)
    cases u; cases v; simp_all

private theorem absUInt64_toNat {x : Int} (hx : x.natAbs < 2^64) :
    (absUInt64 x).toNat = x.natAbs := by
  unfold absUInt64
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

private theorem triSign_mul (a b : Int) : triSign a * triSign b = triSign (a * b) := by
  unfold triSign
  by_cases ha : a > 0
  · by_cases hb : b > 0
    · have hp : a * b > 0 := Int.mul_pos ha hb; simp [ha, hb, hp]
    · by_cases hb0 : b < 0
      · have hn : a * b < 0 := Int.mul_neg_of_pos_of_neg ha hb0
        have hng : ¬ a * b > 0 := by omega
        simp [ha, hb, hb0, hng, hn]
      · have hbEq : b = 0 := by omega
        subst hbEq; simp
  · by_cases ha0 : a < 0
    · by_cases hb : b > 0
      · have hn : a * b < 0 := Int.mul_neg_of_neg_of_pos ha0 hb
        have hng : ¬ a * b > 0 := by omega
        simp [ha, ha0, hb, hng, hn]
      · by_cases hb0 : b < 0
        · have hp : a * b > 0 := Int.mul_pos_of_neg_of_neg ha0 hb0
          simp [ha, ha0, hb, hb0, hp]
        · have hbEq : b = 0 := by omega
          subst hbEq; simp
    · have haEq : a = 0 := by omega
      subst haEq; simp

private theorem int_eq_of_sign_natAbs {x y : Int}
    (hs : triSign x = triSign y) (hn : x.natAbs = y.natAbs) : x = y := by
  unfold triSign at hs
  split at hs <;> split at hs <;> omega

theorem productsAreEqualFallback_iff {a b c d : Int}
    (ha : a.natAbs < 2^64) (hb : b.natAbs < 2^64)
    (hc : c.natAbs < 2^64) (hd : d.natAbs < 2^64) :
    productsAreEqualFallback a b c d = true ↔ a * b = c * d := by
  unfold productsAreEqualFallback
  rw [Bool.and_eq_true, uint128_eq_iff, beq_iff_eq]
  rw [multiplyUInt64_exact, multiplyUInt64_exact]
  rw [absUInt64_toNat ha, absUInt64_toNat hb, absUInt64_toNat hc, absUInt64_toNat hd]
  rw [triSign_mul, triSign_mul, ← Int.natAbs_mul, ← Int.natAbs_mul]
  constructor
  · intro ⟨habs, hsgn⟩; exact int_eq_of_sign_natAbs hsgn habs
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

theorem crossProductSign64_exact (pt1 pt2 pt3 : Point64) :
    crossProductSign64 pt1 pt2 pt3 = triSign (cross2 pt1 pt2 pt3) := by
  unfold crossProductSign64 cross2 triSign
  dsimp only
  split <;> split <;> omega

private theorem validCoord_diff_bound {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    (u - v).natAbs < 2^64 := by
  unfold ValidCoord MIN_COORD MAX_COORD at *
  omega

theorem crossProductSign64Fallback_eq (pt1 pt2 pt3 : Point64)
    (h1 : ValidPoint pt1) (h2 : ValidPoint pt2) (h3 : ValidPoint pt3) :
    crossProductSign64Fallback pt1 pt2 pt3 = crossProductSign64 pt1 pt2 pt3 := by
  have ha := validCoord_diff_bound h2.1 h1.1
  have hb := validCoord_diff_bound h3.2 h2.2
  have hc := validCoord_diff_bound h2.2 h1.2
  have hd := validCoord_diff_bound h3.1 h2.1
  rw [crossProductSign64_exact]
  unfold crossProductSign64Fallback cross2
  dsimp only
  generalize ha_eq : pt2.x - pt1.x = a at ha ⊢
  generalize hb_eq : pt3.y - pt2.y = b at hb ⊢
  generalize hc_eq : pt2.y - pt1.y = c at hc ⊢
  generalize hd_eq : pt3.x - pt2.x = d at hd ⊢
  have hab_val : (multiplyUInt64 (absUInt64 a) (absUInt64 b)).hi.toNat * 2^64 +
      (multiplyUInt64 (absUInt64 a) (absUInt64 b)).lo.toNat = (a * b).natAbs := by
    rw [multiplyUInt64_exact, absUInt64_toNat ha, absUInt64_toNat hb, Int.natAbs_mul]
  have hcd_val : (multiplyUInt64 (absUInt64 c) (absUInt64 d)).hi.toNat * 2^64 +
      (multiplyUInt64 (absUInt64 c) (absUInt64 d)).lo.toNat = (c * d).natAbs := by
    rw [multiplyUInt64_exact, absUInt64_toNat hc, absUInt64_toNat hd, Int.natAbs_mul]
  have hab_lo_lt : (multiplyUInt64 (absUInt64 a) (absUInt64 b)).lo.toNat < 2^64 :=
    (multiplyUInt64 (absUInt64 a) (absUInt64 b)).lo.toNat_lt_size
  have hcd_lo_lt : (multiplyUInt64 (absUInt64 c) (absUInt64 d)).lo.toNat < 2^64 :=
    (multiplyUInt64 (absUInt64 c) (absUInt64 d)).lo.toNat_lt_size
  rw [triSign_mul, triSign_mul]
  generalize hp1 : a * b = p1 at hab_val ⊢
  generalize hp2 : c * d = p2 at hcd_val ⊢
  generalize hab_g :
    multiplyUInt64 (absUInt64 a) (absUInt64 b) = ab at hab_val hab_lo_lt ⊢
  generalize hcd_g :
    multiplyUInt64 (absUInt64 c) (absUInt64 d) = cd at hcd_val hcd_lo_lt ⊢
  unfold triSign
  by_cases hs : (if p1 > 0 then (1 : Int) else if p1 < 0 then -1 else 0) =
                (if p2 > 0 then (1 : Int) else if p2 < 0 then -1 else 0)
  · simp only [hs, beq_self_eq_true, ↓reduceIte]
    by_cases hhi : ab.hi = cd.hi
    · simp only [hhi, beq_self_eq_true, ↓reduceIte]
      have hhiN : ab.hi.toNat = cd.hi.toNat := congrArg UInt64.toNat hhi
      by_cases hlo : ab.lo = cd.lo
      · simp only [hlo, beq_self_eq_true, ↓reduceIte]
        have hloN : ab.lo.toNat = cd.lo.toNat := congrArg UInt64.toNat hlo
        split <;> split at hs <;> omega
      · have hloB : (ab.lo == cd.lo) = false := beq_false_of_ne hlo
        simp only [hloB, Bool.false_eq_true, ↓reduceIte]
        have hloNe : ab.lo.toNat ≠ cd.lo.toNat := fun h => hlo (UInt64.toNat_inj.mp h)
        by_cases hgt : ab.lo > cd.lo
        · have hgtN : ab.lo.toNat > cd.lo.toNat := UInt64.lt_iff_toNat_lt.mp hgt
          simp only [hgt, ↓reduceIte]
          split <;> split at hs <;> omega
        · have hltN : ab.lo.toNat < cd.lo.toNat := by
            have := mt UInt64.lt_iff_toNat_lt.mpr hgt; omega
          simp only [hgt, ↓reduceIte]
          split <;> split at hs <;> omega
    · have hhiB : (ab.hi == cd.hi) = false := beq_false_of_ne hhi
      simp only [hhiB, Bool.false_eq_true, ↓reduceIte]
      have hhiNe : ab.hi.toNat ≠ cd.hi.toNat := fun h => hhi (UInt64.toNat_inj.mp h)
      by_cases hgt : ab.hi > cd.hi
      · have hgtN : ab.hi.toNat > cd.hi.toNat := UInt64.lt_iff_toNat_lt.mp hgt
        simp only [hgt, ↓reduceIte]
        split <;> split at hs <;> omega
      · have hltN : ab.hi.toNat < cd.hi.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hgt; omega
        simp only [hgt, ↓reduceIte]
        split <;> split at hs <;> omega
  · have hsB : ((if p1 > 0 then (1 : Int) else if p1 < 0 then -1 else 0) ==
                (if p2 > 0 then (1 : Int) else if p2 < 0 then -1 else 0)) = false :=
      beq_false_of_ne hs
    simp only [hsB, Bool.false_eq_true, ↓reduceIte]
    split <;> split at hs <;> omega

theorem isCollinear64_iff (p1 p2 p3 : Point64) :
    isCollinear64 p1 p2 p3 = true ↔ cross2 p1 p2 p3 = 0 := by
  unfold isCollinear64 productsAreEqual cross2
  simp [beq_iff_eq]; omega

theorem cross2_swap23 (p1 p2 p3 : Point64) : cross2 p1 p3 p2 = -cross2 p1 p2 p3 := by
  unfold cross2; grind

/-! ## 2. Exact rational SegmentsIntersect correctness & original bug counterexample -/

private theorem cramer_x (a b c d : Point64) :
    let dx1 := b.x - a.x
    let dy1 := b.y - a.y
    let dx2 := d.x - c.x
    let dy2 := d.y - c.y
    let det := dy1 * dx2 - dy2 * dx1
    a.x * det + (-cross2 c d a) * dx1 = c.x * det + (cross2 a b c) * dx2 := by
  dsimp only [cross2]; grind

private theorem cramer_y (a b c d : Point64) :
    let dx1 := b.x - a.x
    let dy1 := b.y - a.y
    let dx2 := d.x - c.x
    let dy2 := d.y - c.y
    let det := dy1 * dx2 - dy2 * dx1
    a.y * det + (-cross2 c d a) * dy1 = c.y * det + (cross2 a b c) * dy2 := by
  dsimp only [cross2]; grind

private theorem cramer_int_unique {a b c d : Point64} {n1 n2 : Int}
    (hdet : (b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x) ≠ 0)
    (hx : a.x * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) +
          n1 * (b.x - a.x) =
          c.x * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) +
          n2 * (d.x - c.x))
    (hy : a.y * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) +
          n1 * (b.y - a.y) =
          c.y * ((b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)) +
          n2 * (d.y - c.y)) :
    n1 = -cross2 c d a ∧ n2 = cross2 a b c := by
  let det := (b.y - a.y) * (d.x - c.x) - (d.y - c.y) * (b.x - a.x)
  have h1 : (n1 - (-cross2 c d a)) * det = 0 := by
    have hcx := cramer_x a b c d
    have hcy := cramer_y a b c d
    dsimp only [cross2, det] at *
    grind
  have h2 : (n2 - cross2 a b c) * det = 0 := by
    have hcx := cramer_x a b c d
    have hcy := cramer_y a b c d
    dsimp only [cross2, det] at *
    grind
  have h1' : n1 - (-cross2 c d a) = 0 := (Int.mul_eq_zero.mp h1).resolve_right hdet
  have h2' : n2 - cross2 a b c = 0 := (Int.mul_eq_zero.mp h2).resolve_right hdet
  omega

/--
  MAIN THEOREM FOR FIX C2:
  `segmentsIntersect a b c d inclusive = true` holds IF AND ONLY IF the two segments are
  non-parallel and intersect over `ℚ` (closed `[0,1]` if `inclusive`, open `(0,1)` otherwise).
-/
theorem segmentsIntersect_iff_exact (a b c d : Point64) (inclusive : Bool) :
    segmentsIntersect a b c d inclusive = true ↔ SegsIntersectSpecQ a b c d inclusive := by
  unfold segmentsIntersect SegsIntersectSpecQ
  rw [crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, crossProductSign64_exact]
  dsimp only
  let dx1 := b.x - a.x
  let dy1 := b.y - a.y
  let dx2 := d.x - c.x
  let dy2 := d.y - c.y
  let det := dy1 * dx2 - dy2 * dx1
  let α := cross2 a b c
  let β := cross2 a b d
  let γ := cross2 c d a
  let δ := cross2 c d b
  have hba : α - β = det := by
    dsimp only [α, β, det, dx1, dy1, dx2, dy2, cross2]; grind
  have hdg : (-γ) - (-δ) = det := by
    dsimp only [γ, δ, det, dx1, dy1, dx2, dy2, cross2]; grind
  have hSgnRange : ∀ (u v : Int),
      ((triSign u ≠ 0 ∨ triSign v ≠ 0) ∧ triSign u * triSign v ≤ 0) ↔
        ((u - v > 0 ∧ 0 ≤ u ∧ u ≤ u - v) ∨ (u - v < 0 ∧ u - v ≤ u ∧ u ≤ 0)) := by
    intro u v; unfold triSign; split <;> split <;> omega
  have hSgnStrict : ∀ (u v : Int),
      (triSign u * triSign v < 0) ↔
        ((u - v > 0 ∧ 0 < u ∧ u < u - v) ∨ (u - v < 0 ∧ u - v < u ∧ u < 0)) := by
    intro u v; unfold triSign; split <;> split <;> omega
  have hneg : ∀ x : Int, triSign (-x) = -triSign x := by
    intro x; unfold triSign; split <;> split <;> omega
  cases inclusive
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      have hcond : triSign α * triSign β < 0 ∧ triSign γ * triSign δ < 0 := by
        split at h
        · contradiction
        · next hge =>
          simp only [decide_eq_true_eq] at h
          exact ⟨by dsimp only [α, β] at hge ⊢; omega, h⟩
      have h2 := (hSgnStrict α β).mp hcond.1
      have h1 := (hSgnStrict (-γ) (-δ)).mp (by rw [hneg, hneg]; grind)
      rw [hba] at h2; rw [hdg] at h1
      have hdet : det ≠ 0 := by rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
      refine ⟨hdet, -γ, α, cramer_x a b c d, cramer_y a b c d, ?_⟩
      rcases h1 with ⟨hp, h1a, h1b⟩ | ⟨hn, h1a, h1b⟩ <;>
      rcases h2 with ⟨hp2, h2a, h2b⟩ | ⟨hn2, h2a, h2b⟩
      · exact Or.inl ⟨hp, h1a, h1b, h2a, h2b⟩
      · omega
      · omega
      · exact Or.inr ⟨hn, h1a, h1b, h2a, h2b⟩
    · intro ⟨hdet, n1, n2, hx, hy, hrange⟩
      have ⟨hn1, hn2⟩ := cramer_int_unique hdet hx hy
      rw [hn1, hn2] at hrange
      have h1 : (det > 0 ∧ 0 < -γ ∧ -γ < det) ∨ (det < 0 ∧ det < -γ ∧ -γ < 0) := by
        rcases hrange with ⟨hp, a1, a2, _, _⟩ | ⟨hn, a1, a2, _, _⟩
        · exact Or.inl ⟨hp, a1, a2⟩
        · exact Or.inr ⟨hn, a1, a2⟩
      have h2 : (det > 0 ∧ 0 < α ∧ α < det) ∨ (det < 0 ∧ det < α ∧ α < 0) := by
        rcases hrange with ⟨hp, _, _, b1, b2⟩ | ⟨hn, _, _, b1, b2⟩
        · exact Or.inl ⟨hp, b1, b2⟩
        · exact Or.inr ⟨hn, b1, b2⟩
      rw [← hba] at h2; rw [← hdg] at h1
      have hc2 := (hSgnStrict α β).mpr h2
      have hc1 := (hSgnStrict (-γ) (-δ)).mpr h1
      rw [hneg, hneg] at hc1
      split
      · next hge => dsimp only [α, β] at hc2; omega
      · simp only [decide_eq_true_eq]; dsimp only [γ, δ] at hc1; grind
  · simp only [↓reduceIte]
    constructor
    · intro h
      have hcond :
          ((triSign α ≠ 0 ∨ triSign β ≠ 0) ∧ triSign α * triSign β ≤ 0) ∧
          ((triSign γ ≠ 0 ∨ triSign δ ≠ 0) ∧ triSign γ * triSign δ ≤ 0) := by
        split at h
        · contradiction
        · next h1 =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                     beq_eq_false_iff_ne, decide_eq_true_eq] at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                     decide_eq_true_eq] at h1
          refine ⟨⟨?_, ?_⟩, ⟨?_, h.2⟩⟩
          · by_cases hα : triSign α = 0
            · by_cases hβ : triSign β = 0
              · exact absurd (Or.inl ⟨hα, hβ⟩) h1
              · exact Or.inr hβ
            · exact Or.inl hα
          · by_cases hgt : triSign α * triSign β > 0
            · exact absurd (Or.inr hgt) h1
            · omega
          · rcases h.1 with hne | hne
            · exact Or.inl hne
            · exact Or.inr hne
      have h2 := (hSgnRange α β).mp hcond.1
      have h1 := (hSgnRange (-γ) (-δ)).mp (by
        rw [hneg, hneg]
        refine ⟨?_, by grind⟩
        rcases hcond.2.1 with hne | hne
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
      rw [hba] at h2; rw [hdg] at h1
      have hdet : det ≠ 0 := by rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
      refine ⟨hdet, -γ, α, cramer_x a b c d, cramer_y a b c d, ?_⟩
      rcases h1 with ⟨hp, h1a, h1b⟩ | ⟨hn, h1a, h1b⟩ <;>
      rcases h2 with ⟨hp2, h2a, h2b⟩ | ⟨hn2, h2a, h2b⟩
      · exact Or.inl ⟨hp, h1a, h1b, h2a, h2b⟩
      · omega
      · omega
      · exact Or.inr ⟨hn, h1a, h1b, h2a, h2b⟩
    · intro ⟨hdet, n1, n2, hx, hy, hrange⟩
      have ⟨hn1, hn2⟩ := cramer_int_unique hdet hx hy
      rw [hn1, hn2] at hrange
      have h1 : (det > 0 ∧ 0 ≤ -γ ∧ -γ ≤ det) ∨ (det < 0 ∧ det ≤ -γ ∧ -γ ≤ 0) := by
        rcases hrange with ⟨hp, a1, a2, _, _⟩ | ⟨hn, a1, a2, _, _⟩
        · exact Or.inl ⟨hp, a1, a2⟩
        · exact Or.inr ⟨hn, a1, a2⟩
      have h2 : (det > 0 ∧ 0 ≤ α ∧ α ≤ det) ∨ (det < 0 ∧ det ≤ α ∧ α ≤ 0) := by
        rcases hrange with ⟨hp, _, _, b1, b2⟩ | ⟨hn, _, _, b1, b2⟩
        · exact Or.inl ⟨hp, b1, b2⟩
        · exact Or.inr ⟨hn, b1, b2⟩
      rw [← hba] at h2; rw [← hdg] at h1
      have hc2 := (hSgnRange α β).mpr h2
      have hc1 := (hSgnRange (-γ) (-δ)).mpr h1
      rw [hneg, hneg] at hc1
      split
      · next hif =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                   decide_eq_true_eq] at hif
        dsimp only [α, β] at hc2
        rcases hif with ⟨hα0, hβ0⟩ | hgt
        · rcases hc2.1 with hne | hne <;> contradiction
        · omega
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                   beq_eq_false_iff_ne, decide_eq_true_eq]
        dsimp only [γ, δ] at hc1
        refine ⟨?_, by grind⟩
        rcases hc1.1 with hne | hne
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)

/-- Counterexample proving original C++ & C# `SegmentsIntersect(..., true)` was unsound. -/
theorem segmentsIntersectBuggyOrig_unsound :
    let a : Point64 := ⟨0, 0, 0⟩
    let b : Point64 := ⟨10, 0, 0⟩
    let c : Point64 := ⟨0, 5, 0⟩
    let d : Point64 := ⟨0, 10, 0⟩
    segmentsIntersectBuggyOrig a b c d = true ∧
    segmentsIntersect a b c d true = false ∧
    ¬ SegsIntersectSpecQ a b c d true := by
  refine ⟨by decide, by decide, ?_⟩
  rw [← segmentsIntersect_iff_exact]
  decide

/-! ## 3. Nearest-integer rounding and GetLineIntersectPt correctness (Fix C3 / #1084, #1095) -/

private theorem rat_ne_of_gt {a b : Rat} (h : a < b) : b ≠ a := by
  intro heq; rw [heq] at h; exact Rat.lt_irrefl h

private theorem rat_le_iff_int {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) ↔ a * d ≤ c * b := by
  have hpos_b : (0 : Rat) < (b : Rat) := Rat.intCast_pos.mpr hb
  have hpos_d : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
  have hne_b : (b : Rat) ≠ 0 := rat_ne_of_gt hpos_b
  have hne_d : (d : Rat) ≠ 0 := rat_ne_of_gt hpos_d
  have hsub : (c : Rat) / (d : Rat) - (a : Rat) / (b : Rat) =
      ((c * b - a * d : Int) : Rat) / ((d * b : Int) : Rat) := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]
    grind
  rw [Rat.le_iff_sub_nonneg, hsub]
  have hdb_pos : (0 : Int) < d * b := Int.mul_pos hd hb
  have hdiv_nonneg : ∀ (u v : Int), 0 < v → (0 ≤ (u : Rat) / (v : Rat) ↔ 0 ≤ u) := by
    intro u v hv
    have hvQ : (0 : Rat) < (v : Rat) := Rat.intCast_pos.mpr hv
    constructor
    · intro h
      have hmul : 0 ≤ ((u : Rat) / (v : Rat)) * (v : Rat) :=
        Rat.mul_nonneg h (Rat.le_of_lt hvQ)
      rw [Rat.div_mul_cancel (rat_ne_of_gt hvQ)] at hmul
      exact Rat.intCast_nonneg.mp hmul
    · intro hu
      have huQ : (0 : Rat) ≤ (u : Rat) := Rat.intCast_nonneg.mpr hu
      rw [Rat.div_def]
      exact Rat.mul_nonneg huQ (Rat.le_of_lt (Rat.inv_pos.mpr hvQ))
  rw [hdiv_nonneg _ _ hdb_pos]
  omega

/-- `roundRat q` is within `1/2` of `q` in exact rational arithmetic. -/
theorem roundRat_error_le_half (q : Rat) :
    -((1 : Rat) / 2) ≤ (roundRat q : Rat) - q ∧
    (roundRat q : Rat) - q ≤ (1 : Rat) / 2 := by
  unfold roundRat
  have hd_pos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
  have hq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have := Rat.mkRat_self q
    rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at this
    exact this.symm
  have h_half_lo : ∀ k : Int, -((1 : Rat) / 2) ≤ (k : Rat) - q ↔
      2 * q.num - (q.den : Int) ≤ 2 * (q.den : Int) * k := by
    intro k
    rw [hq]
    have hne : ((q.den : Int) : Rat) ≠ 0 := rat_ne_of_gt (Rat.intCast_pos.mpr hd_pos)
    have h1 : (k : Rat) - (q.num : Rat) / ((q.den : Int) : Rat) =
        ((k * (q.den : Int) - q.num : Int) : Rat) / ((q.den : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_mul]; grind
    have h2 : -((1 : Rat) / 2) = ((-1 : Int) : Rat) / ((2 : Int) : Rat) := by grind
    rw [h1, h2, rat_le_iff_int (by omega) hd_pos]
    grind
  have h_half_hi : ∀ k : Int, (k : Rat) - q ≤ (1 : Rat) / 2 ↔
      2 * (q.den : Int) * k ≤ 2 * q.num + (q.den : Int) := by
    intro k
    rw [hq]
    have hne : ((q.den : Int) : Rat) ≠ 0 := rat_ne_of_gt (Rat.intCast_pos.mpr hd_pos)
    have h1 : (k : Rat) - (q.num : Rat) / ((q.den : Int) : Rat) =
        ((k * (q.den : Int) - q.num : Int) : Rat) / ((q.den : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_mul]; grind
    have h2 : (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) := by grind
    rw [h1, h2, rat_le_iff_int hd_pos (by omega)]
    grind
  by_cases hn : q.num ≥ 0
  · simp only [hn, ↓reduceIte, h_half_lo, h_half_hi]
    have hdiv := Int.mul_ediv_add_emod (2 * q.num + (q.den : Int)) (2 * (q.den : Int))
    have hrem_lo := Int.emod_nonneg (2 * q.num + (q.den : Int))
      (show (2 * (q.den : Int)) ≠ 0 by omega)
    have hrem_hi := Int.emod_lt_of_pos (2 * q.num + (q.den : Int))
      (show 0 < 2 * (q.den : Int) by omega)
    omega
  · simp only [hn, ↓reduceIte, h_half_lo, h_half_hi]
    have hdiv := Int.mul_ediv_add_emod (2 * (-q.num) + (q.den : Int)) (2 * (q.den : Int))
    have hrem_lo := Int.emod_nonneg (2 * (-q.num) + (q.den : Int))
      (show (2 * (q.den : Int)) ≠ 0 by omega)
    have hrem_hi := Int.emod_lt_of_pos (2 * (-q.num) + (q.den : Int))
      (show 0 < 2 * (q.den : Int) by omega)
    have hneg_mul :
        2 * (q.den : Int) * -((2 * (-q.num) + (q.den : Int)) / (2 * (q.den : Int))) =
        -(2 * (q.den : Int) *
          ((2 * (-q.num) + (q.den : Int)) / (2 * (q.den : Int)))) := by grind
    omega

/-- `roundRat` preserves integer bounds `[lo, hi]`. -/
theorem roundRat_mono_bounds {lo hi : Int} {q : Rat}
    (hlo : (lo : Rat) ≤ q) (hhi : q ≤ (hi : Rat)) :
    lo ≤ roundRat q ∧ roundRat q ≤ hi := by
  have ⟨e1, e2⟩ := roundRat_error_le_half q
  have h1 : (lo : Rat) - (1 : Rat) / 2 ≤ (roundRat q : Rat) := by
    rw [Rat.le_iff_sub_nonneg] at hlo e1 ⊢
    have : (roundRat q : Rat) - ((lo : Rat) - (1 : Rat) / 2) =
        ((roundRat q : Rat) - q - (-((1 : Rat) / 2))) + (q - (lo : Rat)) := by grind
    rw [this]; exact Rat.add_nonneg e1 hlo
  have h2 : (roundRat q : Rat) ≤ (hi : Rat) + (1 : Rat) / 2 := by
    rw [Rat.le_iff_sub_nonneg] at hhi e2 ⊢
    have : ((hi : Rat) + (1 : Rat) / 2) - (roundRat q : Rat) =
        ((1 : Rat) / 2 - ((roundRat q : Rat) - q)) + ((hi : Rat) - q) := by grind
    rw [this]; exact Rat.add_nonneg e2 hhi
  have h1_int : 2 * lo - 1 ≤ 2 * roundRat q := by
    have ha : (lo : Rat) - (1 : Rat) / 2 =
        ((2 * lo - 1 : Int) : Rat) / ((2 : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_mul]
      have h20 : ((2 : Int) : Rat) = 2 := by grind
      have h10 : ((1 : Int) : Rat) = 1 := by grind
      rw [h20, h10]; grind
    have hb : (roundRat q : Rat) =
        ((roundRat q : Int) : Rat) / ((1 : Int) : Rat) := by grind
    rw [ha, hb, rat_le_iff_int (by omega) (by omega)] at h1
    omega
  have h2_int : 2 * roundRat q ≤ 2 * hi + 1 := by
    have ha : (hi : Rat) + (1 : Rat) / 2 =
        ((2 * hi + 1 : Int) : Rat) / ((2 : Int) : Rat) := by
      rw [Rat.intCast_add, Rat.intCast_mul]
      have h20 : ((2 : Int) : Rat) = 2 := by grind
      have h10 : ((1 : Int) : Rat) = 1 := by grind
      rw [h20, h10]; grind
    have hb : (roundRat q : Rat) =
        ((roundRat q : Int) : Rat) / ((1 : Int) : Rat) := by grind
    rw [hb, ha, rat_le_iff_int (by omega) (by omega)] at h2
    omega
  omega

/--
  MAIN THEOREM FOR FIX C3 (Issues #1084 & #1095):
  Complete specification of `getLineIntersectPt64`:
  1. Returns `none` iff lines are parallel (`det = 0`).
  2. When `some ip`, `ip` is within `1/2` of the clamped exact rational intersection `p*`,
     lies inside the bounding box of `ln1`, AND if `ln2` is axis-aligned and `0 < t < 1`,
     pins `ip.x = ln2a.x` (vertical) or `ip.y = ln2a.y` (horizontal) EXACTLY.
-/
theorem getLineIntersectPt64_spec (ln1a ln1b ln2a ln2b : Point64) :
    let dx1 := ln1b.x - ln1a.x
    let dy1 := ln1b.y - ln1a.y
    let dx2 := ln2b.x - ln2a.x
    let dy2 := ln2b.y - ln2a.y
    let det := dy1 * dx2 - dy2 * dx1
    match getLineIntersectPt64 ln1a ln1b ln2a ln2b with
    | none => det = 0
    | some ip =>
      det ≠ 0 ∧
      let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
      let tRaw : Rat := (num : Rat) / (det : Rat)
      let tClamp : Rat := if tRaw ≤ 0 then 0 else if tRaw ≥ 1 then 1 else tRaw
      let px : Rat := (ln1a.x : Rat) + tClamp * (dx1 : Rat)
      let py : Rat := (ln1a.y : Rat) + tClamp * (dy1 : Rat)
      (-((1 : Rat) / 2) ≤ (ip.x : Rat) - px ∧ (ip.x : Rat) - px ≤ (1 : Rat) / 2) ∧
      (-((1 : Rat) / 2) ≤ (ip.y : Rat) - py ∧ (ip.y : Rat) - py ≤ (1 : Rat) / 2) ∧
      (min ln1a.x ln1b.x ≤ ip.x ∧ ip.x ≤ max ln1a.x ln1b.x) ∧
      (min ln1a.y ln1b.y ≤ ip.y ∧ ip.y ≤ max ln1a.y ln1b.y) ∧
      (0 < tRaw ∧ tRaw < 1 ∧ ln2a.x = ln2b.x → ip.x = ln2a.x) ∧
      (0 < tRaw ∧ tRaw < 1 ∧ ln2a.y = ln2b.y → ip.y = ln2a.y) := by
  unfold getLineIntersectPt64
  dsimp only
  let dx1 := ln1b.x - ln1a.x
  let dy1 := ln1b.y - ln1a.y
  let dx2 := ln2b.x - ln2a.x
  let dy2 := ln2b.y - ln2a.y
  let det := dy1 * dx2 - dy2 * dx1
  by_cases hdet : det = 0
  · simp [det, dx1, dy1, dx2, dy2, hdet]
  · have hdetB : (det == 0) = false := beq_false_of_ne hdet
    simp only [show ((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
                     (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) == 0) = false
               from hdetB, Bool.false_eq_true, ↓reduceIte]
    let num := (ln1a.x - ln2a.x) * dy2 - (ln1a.y - ln2a.y) * dx2
    let tRaw : Rat := (num : Rat) / (det : Rat)
    have h0half : -((1 : Rat) / 2) ≤ 0 ∧ (0 : Rat) ≤ (1 : Rat) / 2 := by
      have h1 : -((1 : Rat) / 2) = ((-1 : Int) : Rat) / ((2 : Int) : Rat) := by grind
      have h2 : (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) := by grind
      have h3 : (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) := by grind
      constructor
      · rw [h1, h2, rat_le_iff_int (by omega) (by omega)]; omega
      · rw [h2, h3, rat_le_iff_int (by omega) (by omega)]; omega
    by_cases ht0 : tRaw ≤ 0
    · simp only [num, tRaw, dx1, dy1, dx2, dy2, det] at ht0 ⊢
      simp only [ht0, ↓reduceIte]
      have hz : ∀ v : Rat,
          v - (v + 0 * (((ln1b.x - ln1a.x : Int) : Rat))) = 0 := fun v => by grind
      have hz2 : ∀ v : Rat,
          v - (v + 0 * (((ln1b.y - ln1a.y : Int) : Rat))) = 0 := fun v => by grind
      refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz]; exact h0half
      · rw [hz2]; exact h0half
      · omega
      · omega
      · intro ⟨hpos, _, _⟩; exact absurd hpos (Rat.not_lt.mpr ht0)
      · intro ⟨hpos, _, _⟩; exact absurd hpos (Rat.not_lt.mpr ht0)
    · by_cases ht1 : tRaw ≥ 1
      · simp only [num, tRaw, dx1, dy1, dx2, dy2, det] at ht0 ht1 ⊢
        simp only [ht0, ht1, ↓reduceIte]
        have hx : (ln1b.x : Rat) -
            ((ln1a.x : Rat) + 1 * ((ln1b.x - ln1a.x : Int) : Rat)) = 0 := by
          rw [Rat.intCast_sub]; grind
        have hy : (ln1b.y : Rat) -
            ((ln1a.y : Rat) + 1 * ((ln1b.y - ln1a.y : Int) : Rat)) = 0 := by
          rw [Rat.intCast_sub]; grind
        refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hx]; exact h0half
        · rw [hy]; exact h0half
        · omega
        · omega
        · intro ⟨_, hlt, _⟩; exact absurd hlt (Rat.not_lt.mpr ht1)
        · intro ⟨_, hlt, _⟩; exact absurd hlt (Rat.not_lt.mpr ht1)
      · have ht_pos : (0 : Rat) < tRaw := Rat.not_le.mp ht0
        have ht_lt1 : tRaw < (1 : Rat) := Rat.not_le.mp ht1
        have hVert :
            ln2a.x = ln2b.x → (ln1a.x : Rat) + tRaw * (dx1 : Rat) = (ln2a.x : Rat) := by
          intro hv
          have hdx2 : dx2 = 0 := by dsimp only [dx2]; omega
          have hdet_eq : det = -(dy2 * dx1) := by dsimp only [det]; rw [hdx2]; grind
          have hnum_eq : num = (ln1a.x - ln2a.x) * dy2 := by
            dsimp only [num]; rw [hdx2]; grind
          have hdy2_ne : dy2 ≠ 0 := by
            intro hz; rw [hz] at hdet_eq; simp at hdet_eq; exact hdet hdet_eq
          have hdy2Q : (dy2 : Rat) ≠ 0 :=
            fun hz => hdy2_ne (Rat.intCast_inj.mp (by simpa using hz))
          have hdx1_ne : dx1 ≠ 0 := by
            intro hz; rw [hz] at hdet_eq; simp at hdet_eq; exact hdet hdet_eq
          have hdx1Q : (dx1 : Rat) ≠ 0 :=
            fun hz => hdx1_ne (Rat.intCast_inj.mp (by simpa using hz))
          dsimp only [tRaw]
          rw [hnum_eq, hdet_eq, Rat.intCast_mul, Rat.intCast_sub,
              Rat.intCast_neg, Rat.intCast_mul]
          grind
        have hHorz :
            ln2a.y = ln2b.y → (ln1a.y : Rat) + tRaw * (dy1 : Rat) = (ln2a.y : Rat) := by
          intro hh
          have hdy2 : dy2 = 0 := by dsimp only [dy2]; omega
          have hdet_eq : det = dy1 * dx2 := by dsimp only [det]; rw [hdy2]; grind
          have hnum_eq : num = -((ln1a.y - ln2a.y) * dx2) := by
            dsimp only [num]; rw [hdy2]; grind
          have hdx2_ne : dx2 ≠ 0 := by
            intro hz; rw [hz] at hdet_eq; simp at hdet_eq; exact hdet hdet_eq
          have hdx2Q : (dx2 : Rat) ≠ 0 :=
            fun hz => hdx2_ne (Rat.intCast_inj.mp (by simpa using hz))
          have hdy1_ne : dy1 ≠ 0 := by
            intro hz; rw [hz] at hdet_eq; simp at hdet_eq; exact hdet hdet_eq
          have hdy1Q : (dy1 : Rat) ≠ 0 :=
            fun hz => hdy1_ne (Rat.intCast_inj.mp (by simpa using hz))
          dsimp only [tRaw]
          rw [hnum_eq, hdet_eq, Rat.intCast_neg, Rat.intCast_mul,
              Rat.intCast_sub, Rat.intCast_mul]
          grind
        have hmul_bounds : ∀ d : Int,
            ((min 0 d : Int) : Rat) ≤ tRaw * (d : Rat) ∧
            tRaw * (d : Rat) ≤ ((max 0 d : Int) : Rat) := by
          intro d
          by_cases hd : 0 ≤ d
          · have hmin : min 0 d = 0 := by omega
            have hmax : max 0 d = d := by omega
            rw [hmin, hmax]
            have hdQ : (0 : Rat) ≤ (d : Rat) := Rat.intCast_nonneg.mpr hd
            constructor
            · exact Rat.mul_nonneg (Rat.le_of_lt ht_pos) hdQ
            · have : (d : Rat) - tRaw * (d : Rat) = (1 - tRaw) * (d : Rat) := by grind
              rw [Rat.le_iff_sub_nonneg, this]
              exact Rat.mul_nonneg (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp ht_lt1)) hdQ
          · have hmin : min 0 d = d := by omega
            have hmax : max 0 d = 0 := by omega
            rw [hmin, hmax]
            have hndQ : (0 : Rat) ≤ ((-d : Int) : Rat) :=
              Rat.intCast_nonneg.mpr (by omega)
            constructor
            · have : tRaw * (d : Rat) - (d : Rat) = (1 - tRaw) * ((-d : Int) : Rat) := by
                rw [Rat.intCast_neg]; grind
              rw [Rat.le_iff_sub_nonneg, this]
              exact Rat.mul_nonneg
                (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp ht_lt1)) hndQ
            · have : ((0 : Int) : Rat) - tRaw * (d : Rat) = tRaw * ((-d : Int) : Rat) := by
                rw [Rat.intCast_neg]; grind
              rw [Rat.le_iff_sub_nonneg, this]
              exact Rat.mul_nonneg (Rat.le_of_lt ht_pos) hndQ
        simp only [show ¬ ((((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) -
                            (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
                           (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
                            (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat) ≤ 0)
                   from ht0,
                   show ¬ ((((ln1a.x - ln2a.x) * (ln2b.y - ln2a.y) -
                            (ln1a.y - ln2a.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
                           (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
                            (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat) ≥ 1)
                   from ht1,
                   ↓reduceIte]
        refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases hv : ln2a.x = ln2b.x
          · simp only [hv, beq_self_eq_true, ↓reduceIte]
            have hsub0 : (ln2b.x : Rat) - ((ln1a.x : Rat) + tRaw * (dx1 : Rat)) = 0 := by
              rw [hVert hv, hv]; grind
            rw [show ((ln2b.x : Rat) - ((ln1a.x : Rat) +
                (((ln1a.x - ln2b.x) * (ln2b.y - ln2a.y) -
                  (ln1a.y - ln2a.y) * (ln2b.x - ln2b.x) : Int) : Rat) /
                (((ln1b.y - ln1a.y) * (ln2b.x - ln2b.x) -
                  (ln2b.y - ln2a.y) * (ln1b.x - ln1a.x) : Int) : Rat) *
                ((ln1b.x - ln1a.x : Int) : Rat))) = 0
                by simpa [tRaw, num, det, dx1, dy1, dx2, dy2, hv] using hsub0]
            exact h0half
          · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
            have he := roundRat_error_le_half (tRaw * (dx1 : Rat))
            rw [Rat.intCast_add]
            have : (ln1a.x : Rat) + (roundRat (tRaw * (dx1 : Rat)) : Rat) -
                ((ln1a.x : Rat) + tRaw * (dx1 : Rat)) =
                (roundRat (tRaw * (dx1 : Rat)) : Rat) - tRaw * (dx1 : Rat) := by grind
            rw [this]; exact he
        · by_cases hh : ln2a.y = ln2b.y
          · simp only [hh, beq_self_eq_true, ↓reduceIte]
            have hsub0 : (ln2b.y : Rat) - ((ln1a.y : Rat) + tRaw * (dy1 : Rat)) = 0 := by
              rw [hHorz hh, hh]; grind
            rw [show ((ln2b.y : Rat) - ((ln1a.y : Rat) +
                (((ln1a.x - ln2a.x) * (ln2b.y - ln2b.y) -
                  (ln1a.y - ln2b.y) * (ln2b.x - ln2a.x) : Int) : Rat) /
                (((ln1b.y - ln1a.y) * (ln2b.x - ln2a.x) -
                  (ln2b.y - ln2b.y) * (ln1b.x - ln1a.x) : Int) : Rat) *
                ((ln1b.y - ln1a.y : Int) : Rat))) = 0
                by simpa [tRaw, num, det, dx1, dy1, dx2, dy2, hh] using hsub0]
            exact h0half
          · simp only [beq_false_of_ne hh, Bool.false_eq_true, ↓reduceIte]
            have he := roundRat_error_le_half (tRaw * (dy1 : Rat))
            rw [Rat.intCast_add]
            have : (ln1a.y : Rat) + (roundRat (tRaw * (dy1 : Rat)) : Rat) -
                ((ln1a.y : Rat) + tRaw * (dy1 : Rat)) =
                (roundRat (tRaw * (dy1 : Rat)) : Rat) - tRaw * (dy1 : Rat) := by grind
            rw [this]; exact he
        · by_cases hv : ln2a.x = ln2b.x
          · simp only [hv, beq_self_eq_true, ↓reduceIte]
            have hEq := hVert hv
            have ⟨hb1, hb2⟩ := hmul_bounds dx1
            have hloQ : ((min ln1a.x ln1b.x : Int) : Rat) ≤ (ln2a.x : Rat) := by
              rw [← hEq]
              have hmin_eq : min ln1a.x ln1b.x = ln1a.x + min 0 dx1 := by
                dsimp only [dx1]; omega
              rw [hmin_eq, Rat.intCast_add, Rat.le_iff_sub_nonneg]
              have : (ln1a.x : Rat) + tRaw * (dx1 : Rat) -
                  ((ln1a.x : Rat) + ((min 0 dx1 : Int) : Rat)) =
                  tRaw * (dx1 : Rat) - ((min 0 dx1 : Int) : Rat) := by grind
              rw [this]; exact (Rat.le_iff_sub_nonneg _ _).mp hb1
            have hhiQ : (ln2a.x : Rat) ≤ ((max ln1a.x ln1b.x : Int) : Rat) := by
              rw [← hEq]
              have hmax_eq : max ln1a.x ln1b.x = ln1a.x + max 0 dx1 := by
                dsimp only [dx1]; omega
              rw [hmax_eq, Rat.intCast_add, Rat.le_iff_sub_nonneg]
              have : (ln1a.x : Rat) + ((max 0 dx1 : Int) : Rat) -
                  ((ln1a.x : Rat) + tRaw * (dx1 : Rat)) =
                  ((max 0 dx1 : Int) : Rat) - tRaw * (dx1 : Rat) := by grind
              rw [this]; exact (Rat.le_iff_sub_nonneg _ _).mp hb2
            rw [← hv]
            exact ⟨Rat.intCast_le_intCast.mp hloQ, Rat.intCast_le_intCast.mp hhiQ⟩
          · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
            have ⟨hb1, hb2⟩ := hmul_bounds dx1
            have ⟨hr1, hr2⟩ := roundRat_mono_bounds hb1 hb2
            change min ln1a.x ln1b.x ≤ ln1a.x + roundRat (tRaw * (dx1 : Rat)) ∧
                   ln1a.x + roundRat (tRaw * (dx1 : Rat)) ≤ max ln1a.x ln1b.x
            dsimp only [dx1] at hr1 hr2 ⊢; omega
        · by_cases hh : ln2a.y = ln2b.y
          · simp only [hh, beq_self_eq_true, ↓reduceIte]
            have hEq := hHorz hh
            have ⟨hb1, hb2⟩ := hmul_bounds dy1
            have hloQ : ((min ln1a.y ln1b.y : Int) : Rat) ≤ (ln2a.y : Rat) := by
              rw [← hEq]
              have hmin_eq : min ln1a.y ln1b.y = ln1a.y + min 0 dy1 := by
                dsimp only [dy1]; omega
              rw [hmin_eq, Rat.intCast_add, Rat.le_iff_sub_nonneg]
              have : (ln1a.y : Rat) + tRaw * (dy1 : Rat) -
                  ((ln1a.y : Rat) + ((min 0 dy1 : Int) : Rat)) =
                  tRaw * (dy1 : Rat) - ((min 0 dy1 : Int) : Rat) := by grind
              rw [this]; exact (Rat.le_iff_sub_nonneg _ _).mp hb1
            have hhiQ : (ln2a.y : Rat) ≤ ((max ln1a.y ln1b.y : Int) : Rat) := by
              rw [← hEq]
              have hmax_eq : max ln1a.y ln1b.y = ln1a.y + max 0 dy1 := by
                dsimp only [dy1]; omega
              rw [hmax_eq, Rat.intCast_add, Rat.le_iff_sub_nonneg]
              have : (ln1a.y : Rat) + ((max 0 dy1 : Int) : Rat) -
                  ((ln1a.y : Rat) + tRaw * (dy1 : Rat)) =
                  ((max 0 dy1 : Int) : Rat) - tRaw * (dy1 : Rat) := by grind
              rw [this]; exact (Rat.le_iff_sub_nonneg _ _).mp hb2
            rw [← hh]
            exact ⟨Rat.intCast_le_intCast.mp hloQ, Rat.intCast_le_intCast.mp hhiQ⟩
          · simp only [beq_false_of_ne hh, Bool.false_eq_true, ↓reduceIte]
            have ⟨hb1, hb2⟩ := hmul_bounds dy1
            have ⟨hr1, hr2⟩ := roundRat_mono_bounds hb1 hb2
            change min ln1a.y ln1b.y ≤ ln1a.y + roundRat (tRaw * (dy1 : Rat)) ∧
                   ln1a.y + roundRat (tRaw * (dy1 : Rat)) ≤ max ln1a.y ln1b.y
            dsimp only [dy1] at hr1 hr2 ⊢; omega
        · intro ⟨_, _, hv⟩; simp [hv]
        · intro ⟨_, _, hh⟩; simp [hh]

/--
  Concrete verification on Issue #1095's diagonal edge vs vertical rect boundary `x = 24669914`.
-/
theorem issue1095_exact_boundary_pin :
    let e1a : Point64 := ⟨8821540, -379573701, 0⟩
    let e1b : Point64 := ⟨54494616, -398026821, 0⟩
    let rRightA : Point64 := ⟨24669914, -390330085, 0⟩
    let rRightB : Point64 := ⟨24669914, -385330085, 0⟩
    (getLineIntersectPt64 e1a e1b rRightA rRightB).map (·.x) = some 24669914 := by
  dsimp only
  have hdet_ne :
      ((⟨54494616, -398026821, 0⟩ : Point64).y - (⟨8821540, -379573701, 0⟩ : Point64).y) *
      ((⟨24669914, -385330085, 0⟩ : Point64).x - (⟨24669914, -390330085, 0⟩ : Point64).x) -
      ((⟨24669914, -385330085, 0⟩ : Point64).y - (⟨24669914, -390330085, 0⟩ : Point64).y) *
      ((⟨54494616, -398026821, 0⟩ : Point64).x - (⟨8821540, -379573701, 0⟩ : Point64).x) ≠
      0 := by
    dsimp only; omega
  have hspec := getLineIntersectPt64_spec
    ⟨8821540, -379573701, 0⟩ ⟨54494616, -398026821, 0⟩
    ⟨24669914, -390330085, 0⟩ ⟨24669914, -385330085, 0⟩
  cases hgi : getLineIntersectPt64
      ⟨8821540, -379573701, 0⟩ ⟨54494616, -398026821, 0⟩
      ⟨24669914, -390330085, 0⟩ ⟨24669914, -385330085, 0⟩ with
  | none =>
    rw [hgi] at hspec
    exact absurd hspec hdet_ne
  | some ip =>
    rw [hgi] at hspec
    rcases hspec with ⟨_, _, _, _, _, hv, _⟩
    simp only [Option.map_some, Option.some.injEq]
    have hnum_neg : (((8821540 : Int) - 24669914) * (-385330085 - -390330085) -
        (-379573701 - -390330085) * (24669914 - 24669914) : Int) < 0 := by omega
    have hdet_lt_num : (((-398026821 : Int) - -379573701) * (24669914 - 24669914) -
        (-385330085 - -390330085) * (54494616 - 8821540) : Int) <
        (((8821540 : Int) - 24669914) * (-385330085 - -390330085) -
        (-379573701 - -390330085) * (24669914 - 24669914) : Int) := by omega
    have hdiv_bounds : ∀ (a b : Int), b < a → a < 0 →
        (0 : Rat) < (a : Rat) / (b : Rat) ∧ (a : Rat) / (b : Rat) < 1 := by
      intro a b hba ha
      have hnb : (0 : Int) < -b := by omega
      have hna : (0 : Int) < -a := by omega
      have hnab : -a < -b := by omega
      have hb_ne : (b : Rat) ≠ 0 := fun h => by
        have : b = 0 := Rat.intCast_inj.mp (by simpa using h); omega
      have hnb_ne : ((-b : Int) : Rat) ≠ 0 := fun h => by
        have : -b = 0 := Rat.intCast_inj.mp (by simpa using h); omega
      have hpos_div : (a : Rat) / (b : Rat) = ((-a : Int) : Rat) / ((-b : Int) : Rat) := by
        have hmul : ((a : Rat) / (b : Rat)) * ((-b : Int) : Rat) = ((-a : Int) : Rat) := by
          have h1 : ((-b : Int) : Rat) = -(b : Rat) := by rw [Rat.intCast_neg]
          have h2 : ((-a : Int) : Rat) = -(a : Rat) := by rw [Rat.intCast_neg]
          rw [h1, h2, Rat.div_def]
          have h3 : (a : Rat) * (b : Rat)⁻¹ * -(b : Rat) =
              -((a : Rat) * ((b : Rat)⁻¹ * (b : Rat))) := by grind
          rw [h3, Rat.inv_mul_cancel _ hb_ne]; grind
        have h4 : (((a : Rat) / (b : Rat)) * ((-b : Int) : Rat)) * ((-b : Int) : Rat)⁻¹ =
            ((-a : Int) : Rat) * ((-b : Int) : Rat)⁻¹ := by rw [hmul]
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnb_ne, Rat.mul_one, ← Rat.div_def] at h4
        exact h4
      rw [hpos_div]
      constructor
      · apply Rat.not_le.mp
        intro hle
        have h0 : (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) := by grind
        rw [h0, rat_le_iff_int hnb (by omega)] at hle
        omega
      · apply Rat.not_le.mp
        intro hle
        have h1 : (1 : Rat) = ((1 : Int) : Rat) / ((1 : Int) : Rat) := by grind
        rw [h1, rat_le_iff_int (by omega) hnb] at hle
        omega
    have ⟨ht0, ht1⟩ := hdiv_bounds _ _ hdet_lt_num hnum_neg
    exact hv ⟨ht0, ht1, rfl⟩

/-! ## 4. Unrolled Area == Mathematical Shoelace Formula -/

private def area2Prefix (path : Path64) (m : Nat) : Int :=
  let n := path.size
  (List.range m).foldl (fun acc i =>
    let prev := path[(i + n - 1) % n]!
    let curr := path[i]!
    acc + (prev.y + curr.y) * (prev.x - curr.x)) 0

private theorem area2Prefix_succ (path : Path64) (m : Nat) :
    area2Prefix path (m + 1) =
      area2Prefix path m +
      (path[(m + path.size - 1) % path.size]!.y + path[m]!.y) *
      (path[(m + path.size - 1) % path.size]!.x - path[m]!.x) := by
  unfold area2Prefix
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem area2UnrolledAux_inv (path : Path64) (pairs : Nat)
    (hn : 3 ≤ path.size) (hpairs : 2 * pairs ≤ path.size) :
    ∀ rem acc it2, rem ≤ pairs →
      it2 = (if pairs - rem = 0 then path.size - 1 else 2 * (pairs - rem) - 1) →
      area2UnrolledAux path pairs rem acc it2 =
        (acc + (area2Prefix path (2 * pairs) - area2Prefix path (2 * (pairs - rem))),
         if pairs = 0 then path.size - 1 else 2 * pairs - 1) := by
  intro rem
  induction rem with
  | zero =>
    intro acc it2 _ hit2
    simp only [Nat.sub_zero] at hit2 ⊢
    unfold area2UnrolledAux
    rw [hit2]; simp
  | succ r ih =>
    intro acc it2 hle hit2
    unfold area2UnrolledAux
    let done := pairs - (r + 1)
    have hdone_eq : pairs - r = done + 1 := by omega
    have h1 : (2 * done + path.size - 1) % path.size = it2 := by
      rw [hit2]
      by_cases hd0 : done = 0
      · simp only [show pairs - (r + 1) = 0 from hd0, ↓reduceIte]
        have : 2 * done + path.size - 1 = path.size - 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [show pairs - (r + 1) ≠ 0 from hd0, ↓reduceIte]
        have : 2 * done + path.size - 1 =
            path.size + (2 * (pairs - (r + 1)) - 1) := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * done + 1 + path.size - 1) % path.size = 2 * done := by
      have : 2 * done + 1 + path.size - 1 = path.size + 2 * done := by omega
      rw [this, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hstep := ih
      (acc + (path[it2]!.y + path[2 * done]!.y) * (path[it2]!.x - path[2 * done]!.x)
           + (path[2 * done]!.y + path[2 * done + 1]!.y) *
             (path[2 * done]!.x - path[2 * done + 1]!.x))
      (2 * done + 1) (by omega) (by rw [hdone_eq]; simp; omega)
    rw [hstep, hdone_eq]
    have hpref1 := area2Prefix_succ path (2 * done)
    have hpref2 := area2Prefix_succ path (2 * done + 1)
    rw [h1] at hpref1
    rw [h2] at hpref2
    have hmul : 2 * (done + 1) = 2 * done + 1 + 1 := by omega
    rw [hmul, hpref2, hpref1]
    grind

theorem area2Unrolled_eq_area2Spec (path : Path64) :
    area2Unrolled path = area2Spec path := by
  unfold area2Unrolled area2Spec
  by_cases hn : path.size < 3
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn3 : 3 ≤ path.size := by omega
    have hpairs : 2 * (path.size / 2) ≤ path.size := by omega
    have hpairs_pos : path.size / 2 ≠ 0 := by omega
    have haux := area2UnrolledAux_inv path (path.size / 2) hn3 hpairs
      (path.size / 2) 0 (path.size - 1) (Nat.le_refl _) (by simp)
    simp only [Nat.sub_self, Nat.mul_zero, hpairs_pos, ↓reduceIte] at haux
    have hpref0 : area2Prefix path 0 = 0 := rfl
    rw [hpref0] at haux
    rw [haux]
    by_cases hodd : path.size % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      have hn_eq : path.size = 2 * (path.size / 2) + 1 := by omega
      have hspec : (List.range path.size).foldl (fun acc i =>
          let prev := path[(i + path.size - 1) % path.size]!
          let curr := path[i]!
          acc + (prev.y + curr.y) * (prev.x - curr.x)) 0 =
          area2Prefix path path.size := rfl
      rw [hspec]
      conv => rhs; rw [hn_eq]
      rw [area2Prefix_succ]
      have hidx :
          (2 * (path.size / 2) + path.size - 1) % path.size = 2 * (path.size / 2) - 1 := by
        have : 2 * (path.size / 2) + path.size - 1 =
            path.size + (2 * (path.size / 2) - 1) := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hlast : path.size - 1 = 2 * (path.size / 2) := by omega
      rw [hidx, hlast]
      omega
    · have hbe : (path.size % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hn_eq : 2 * (path.size / 2) = path.size := by omega
      rw [hn_eq]
      change 0 + (area2Prefix path path.size - 0) = area2Prefix path path.size
      omega

private def shoelacePrefix (path : Path64) (m : Nat) : Int :=
  let n := path.size
  (List.range m).foldl (fun acc i =>
    let prev := path[(i + n - 1) % n]!
    let curr := path[i]!
    acc + (prev.x * curr.y - prev.y * curr.x)) 0

private theorem area2Prefix_sub_shoelace (path : Path64) (hn : 1 ≤ path.size) :
    ∀ m, m ≤ path.size →
      area2Prefix path m - shoelacePrefix path m =
        if m = 0 then 0
        else path[path.size - 1]!.x * path[path.size - 1]!.y -
             path[m - 1]!.x * path[m - 1]!.y := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hk := ih (by omega)
    have ha := area2Prefix_succ path k
    have hs : shoelacePrefix path (k + 1) =
        shoelacePrefix path k +
        (path[(k + path.size - 1) % path.size]!.x * path[k]!.y -
         path[(k + path.size - 1) % path.size]!.y * path[k]!.x) := by
      unfold shoelacePrefix
      rw [List.range_succ, List.foldl_append]; rfl
    rw [ha, hs]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.zero_add] at hk ⊢
      have hmod : (path.size - 1) % path.size = path.size - 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      grind
    · simp only [hk0, ↓reduceIte, Nat.add_sub_cancel] at hk ⊢
      have hmod : (k + path.size - 1) % path.size = k - 1 := by
        have : k + path.size - 1 = path.size + (k - 1) := by omega
        rw [this, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      grind

/-- Full equivalence between Clipper2's unrolled `Area` and the standard shoelace formula. -/
theorem area2Unrolled_eq_shoelace2 (path : Path64) :
    area2Unrolled path = shoelace2 path := by
  rw [area2Unrolled_eq_area2Spec]
  unfold area2Spec shoelace2
  by_cases hn : path.size < 3
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hdiff := area2Prefix_sub_shoelace path (by omega) path.size (Nat.le_refl _)
    have hne : path.size ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hdiff
    change area2Prefix path path.size = shoelacePrefix path path.size
    omega

/-! ## 5. Bounds & ScalePaths safety (Fix C4) -/

theorem getBoundsPath_contains (path : Path64) (r : Rect64) (hr : getBoundsPath path = some r)
    (i : Nat) (hi : i < path.size) :
    r.left ≤ path[i].x ∧ path[i].x ≤ r.right ∧ r.top ≤ path[i].y ∧ path[i].y ≤ r.bottom := by
  unfold getBoundsPath at hr
  have hne : path.size ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, Option.some.injEq] at hr
  rw [← hr]
  have hfold : ∀ (l : List Point64) (init : Rect64) (p : Point64),
      p ∈ l →
      let res := l.foldl (fun (acc : Rect64) q =>
        { left := min acc.left q.x, top := min acc.top q.y,
          right := max acc.right q.x, bottom := max acc.bottom q.y }) init
      res.left ≤ p.x ∧ p.x ≤ res.right ∧ res.top ≤ p.y ∧ p.y ≤ res.bottom := by
    intro l
    induction l with
    | nil => intro _ _ hp; cases hp
    | cons hd tl ih =>
      intro init p hp
      simp only [List.foldl_cons]
      have hmono : ∀ (xs : List Point64) (acc : Rect64),
          let res := xs.foldl (fun (a : Rect64) q =>
            { left := min a.left q.x, top := min a.top q.y,
              right := max a.right q.x, bottom := max a.bottom q.y }) acc
          res.left ≤ acc.left ∧ acc.right ≤ res.right ∧
          res.top ≤ acc.top ∧ acc.bottom ≤ res.bottom := by
        intro xs
        induction xs with
        | nil =>
          intro acc
          exact ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩
        | cons x xs' ihx =>
          intro acc
          simp only [List.foldl_cons]
          have h := ihx { left := min acc.left x.x, top := min acc.top x.y,
                          right := max acc.right x.x, bottom := max acc.bottom x.y }
          dsimp only at h ⊢
          omega
      rcases List.mem_cons.mp hp with rfl | hmem
      · have hm := hmono tl { left := min init.left p.x, top := min init.top p.y,
                              right := max init.right p.x, bottom := max init.bottom p.y }
        dsimp only at hm ⊢
        omega
      · exact ih _ p hmem
  rw [← Array.foldl_toList]
  exact hfold path.toList _ path[i] (Array.getElem_mem_toList hi)

private theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact Rat.le_of_lt (Rat.not_le.mp h)

theorem scaleBoundsInRange_sound (path : Path64) (sx sy : Rat)
    (hok : scaleBoundsInRange (getBoundsPath path) sx sy = true)
    (i : Nat) (hi : i < path.size) :
    (MIN_COORD : Rat) ≤ (path[i].x : Rat) * sx ∧
    (path[i].x : Rat) * sx ≤ (MAX_COORD : Rat) ∧
    (MIN_COORD : Rat) ≤ (path[i].y : Rat) * sy ∧
    (path[i].y : Rat) * sy ≤ (MAX_COORD : Rat) := by
  cases hr : getBoundsPath path with
  | none =>
    unfold getBoundsPath at hr
    have hne : path.size ≠ 0 := by omega
    simp [hne] at hr
  | some b =>
    rw [hr] at hok
    unfold scaleBoundsInRange at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have ⟨⟨⟨hxlo, hxhi⟩, hylo⟩, hyhi⟩ := hok
    have ⟨hbl, hbr, hbt, hbb⟩ := getBoundsPath_contains path b hr i hi
    have hlin : ∀ (lo v hi : Int) (s : Rat), lo ≤ v → v ≤ hi →
        min ((lo : Rat) * s) ((hi : Rat) * s) ≤ (v : Rat) * s ∧
        (v : Rat) * s ≤ max ((lo : Rat) * s) ((hi : Rat) * s) := by
      intro lo v hi s h1 h2
      by_cases hs : (0 : Rat) ≤ s
      · have h1Q : (lo : Rat) * s ≤ (v : Rat) * s := by
          rw [Rat.le_iff_sub_nonneg]
          have : (v : Rat) * s - (lo : Rat) * s = ((v - lo : Int) : Rat) * s := by
            rw [Rat.intCast_sub]; grind
          rw [this]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) hs
        have h2Q : (v : Rat) * s ≤ (hi : Rat) * s := by
          rw [Rat.le_iff_sub_nonneg]
          have : (hi : Rat) * s - (v : Rat) * s = ((hi - v : Int) : Rat) * s := by
            rw [Rat.intCast_sub]; grind
          rw [this]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) hs
        exact ⟨Rat.le_trans (rat_min_le_left _ _) h1Q,
               Rat.le_trans h2Q (rat_le_max_right _ _)⟩
      · have hns : (0 : Rat) ≤ -s := by
          have hlt : s < 0 := Rat.not_le.mp hs
          have hsub := (Rat.lt_iff_sub_pos _ _).mp hlt
          have h0s : (0 : Rat) - s = -s := by grind
          rw [h0s] at hsub; exact Rat.le_of_lt hsub
        have h1Q : (hi : Rat) * s ≤ (v : Rat) * s := by
          rw [Rat.le_iff_sub_nonneg]
          have : (v : Rat) * s - (hi : Rat) * s = ((hi - v : Int) : Rat) * (-s) := by
            rw [Rat.intCast_sub]; grind
          rw [this]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) hns
        have h2Q : (v : Rat) * s ≤ (lo : Rat) * s := by
          rw [Rat.le_iff_sub_nonneg]
          have : (lo : Rat) * s - (v : Rat) * s = ((v - lo : Int) : Rat) * (-s) := by
            rw [Rat.intCast_sub]; grind
          rw [this]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) hns
        exact ⟨Rat.le_trans (rat_min_le_right _ _) h1Q,
               Rat.le_trans h2Q (rat_le_max_left _ _)⟩
    have ⟨hx1, hx2⟩ := hlin b.left path[i].x b.right sx hbl hbr
    have ⟨hy1, hy2⟩ := hlin b.top path[i].y b.bottom sy hbt hbb
    exact ⟨Rat.le_trans hxlo hx1, Rat.le_trans hx2 hxhi,
           Rat.le_trans hylo hy1, Rat.le_trans hy2 hyhi⟩

/-- `inCoordRange pt = true` is equivalent to `ValidPoint pt`. -/
theorem inCoordRange_iff_validPoint (pt : Point64) :
    inCoordRange pt = true ↔ ValidPoint pt := by
  unfold inCoordRange ValidPoint ValidCoord
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
         fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩

/--
  Bounded coordinate subtraction safety (Fix C4):
  If `inCoordRange p1 = true` and `inCoordRange p2 = true` (coordinates in `±(2^61 - 1)`),
  then both `p2.x - p1.x` and `p2.y - p1.y` lie in `[-(2^62 - 2), 2^62 - 2]`, strictly inside
  signed 64-bit `[-2^63, 2^63 - 1]` with zero integer overflow in coordinate subtraction.
-/
theorem inCoordRange_diff_no_int64_overflow (p1 p2 : Point64)
    (h1 : inCoordRange p1 = true) (h2 : inCoordRange p2 = true) :
    -(2^62 - 2 : Int) ≤ p2.x - p1.x ∧ p2.x - p1.x ≤ 2^62 - 2 ∧
    -(2^62 - 2 : Int) ≤ p2.y - p1.y ∧ p2.y - p1.y ≤ 2^62 - 2 ∧
    -(2^63 : Int) ≤ p2.x - p1.x ∧ p2.x - p1.x ≤ 2^63 - 1 ∧
    -(2^63 : Int) ≤ p2.y - p1.y ∧ p2.y - p1.y ≤ 2^63 - 1 := by
  unfold inCoordRange MIN_COORD MAX_COORD at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  omega

/--
  2-arg `CrossProduct(vec1, vec2)` casting operands before multiplying matches the 3-arg
  overload at the origin (`cross3DblSpec origin vec2 vec1 = -cross3DblSpec origin vec1 vec2`)
  and equals the exact rational product across all `±MAX_COORD` inputs.
  Note: `int64_t` multiply overflows at `|c| ≥ 2^31.5 ≈ 3.04e9 << MAX_COORD`, whereas casting
  each operand to `double` before multiplying matches the 3-arg overload with zero big-integer
  work and zero signed `int64_t` overflow UB.
-/
theorem cross2Arg_eq_cross3Arg_origin (vec1 vec2 : Point64) :
    let origin : Point64 := ⟨0, 0, 0⟩
    cross2DblSpec vec1 vec2 = cross3DblSpec origin vec2 vec1 ∧
    cross2DblSpec vec1 vec2 = -cross3DblSpec origin vec1 vec2 ∧
    cross2DblSpec vec1 vec2 = ((vec1.y * vec2.x - vec2.y * vec1.x : Int) : Rat) := by
  unfold cross2DblSpec cross3DblSpec
  simp only [Rat.intCast_sub, Rat.intCast_mul]
  grind

/--
  2-arg `DotProduct(vec1, vec2)` casting operands before multiplying matches the 3-arg
  overload through the origin (`dot3DblSpec (-vec1) origin vec2` and
  `dot3DblSpec origin vec1 (vec1 + vec2)`) and equals the exact rational product across all
  `±MAX_COORD` inputs.
  Note: `int64_t` multiply overflows at `|c| ≥ 2^31.5 ≈ 3.04e9 << MAX_COORD`, whereas casting
  each operand to `double` before multiplying matches the 3-arg overload with zero big-integer
  work and zero signed `int64_t` overflow UB.
-/
theorem dot2Arg_eq_dot3Arg_origin (vec1 vec2 : Point64) :
    let origin : Point64 := ⟨0, 0, 0⟩
    let neg1 : Point64 := ⟨-vec1.x, -vec1.y, 0⟩
    let sum12 : Point64 := ⟨vec1.x + vec2.x, vec1.y + vec2.y, 0⟩
    dot2DblSpec vec1 vec2 = dot3DblSpec neg1 origin vec2 ∧
    dot2DblSpec vec1 vec2 = dot3DblSpec origin vec1 sum12 ∧
    dot2DblSpec vec1 vec2 = ((vec1.x * vec2.x + vec1.y * vec2.y : Int) : Rat) := by
  unfold dot2DblSpec dot3DblSpec
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_mul]
  grind

/--
  `ScalePaths` range-check soundness (Fix C4) handling both Clipper2's `sx = 0 ↦ 1` /
  `sy = 0 ↦ 1` zero fallback and arbitrary negative scale factors (`sx < 0` or `sy < 0`).
-/
theorem scaleBoundsInRangeWithFallback_sound (path : Path64) (sx sy : Rat)
    (hok : scaleBoundsInRangeWithFallback (getBoundsPath path) sx sy = true)
    (i : Nat) (hi : i < path.size) :
    let sx' := if sx = 0 then (1 : Rat) else sx
    let sy' := if sy = 0 then (1 : Rat) else sy
    (MIN_COORD : Rat) ≤ (path[i].x : Rat) * sx' ∧
    (path[i].x : Rat) * sx' ≤ (MAX_COORD : Rat) ∧
    (MIN_COORD : Rat) ≤ (path[i].y : Rat) * sy' ∧
    (path[i].y : Rat) * sy' ≤ (MAX_COORD : Rat) := by
  unfold scaleBoundsInRangeWithFallback normalizeScaleFactor at hok
  have hnorm : ∀ s : Rat, (if (s == 0) = true then (1 : Rat) else s) =
      (if s = 0 then (1 : Rat) else s) := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, beq_false_of_ne hs]
  rw [hnorm sx, hnorm sy] at hok
  exact scaleBoundsInRange_sound path _ _ hok i hi

end

end LeanQbe.T.Examples.Clipper2.Proofs
