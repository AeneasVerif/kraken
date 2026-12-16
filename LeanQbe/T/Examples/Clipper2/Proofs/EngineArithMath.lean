/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.EngineArithMath: Track B machine-checked fixed-width
  `Int64`/`Int128` correctness proofs for `LeanQbe.T.Examples.Clipper2.Ref.Engine` (IEEE-754
  `TopX` and `CheckJoin` float proofs live in `LeanQbe.T.Examples.Clipper2.Proofs.EngineFloatMath`):
  1. `Int128Parts` exactness (`addInt128Parts_exact`, `negInt128Parts_exact`,
     `cross128Parts_exact`).
  2. `exactXDecomp128_spec` & `exactXLess128_exact_no_overflow`: 128-bit floor-quotient +
     remainder `ExactXDecomp` / `IsExactXLess` exactness with `< 2^124 < 2^128` bit-width bounds
     (zero 192-bit overflow).
  3. `div3FloorTdiv64_eq_div3Floor`, `div3Floor_validCoord`, and
     `div3FloorTdiv64_and_signCrossCentroid3_128_exact`: PolyClipping `#27` truncated
     `Int.tdiv`/`Int.tmod` + `rsum` normalization + 128-bit `sign_cross_c3` exactness and
     `< 2^127 - 1` non-overflow across all `ValidPoint`.

  Pure Lean 4 (`Init` only), `0 omega`, `0 grind`, `0 sorry`, `0 native_decide`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Zero-`omega`, Zero-`grind` Fixed-Width & Ring Micro-Helpers -/

local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem i_natAbs_le_of_bounds {x : Int} {B : Nat}
    (hlo : -(B : Int) ≤ x) (hhi : x ≤ (B : Int)) : x.natAbs ≤ B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hx ▸ hhi)
  · have hle : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    have h1 : -x ≤ (B : Int) := by have := Int.neg_le_neg hlo; rwa [Int.neg_neg] at this
    exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos hle ▸ h1)

private theorem i_bounds_of_natAbs_lt {x : Int} {B : Nat} (h : x.natAbs < B) :
    -(B : Int) < x ∧ x < (B : Int) := by
  have hB : (x.natAbs : Int) < (B : Int) := Int.ofNat_lt.mpr h
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx] at hB
    exact ⟨Int.lt_of_lt_of_le (Int.neg_neg_of_pos (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt
      (Nat.zero_le _) h))) hx, hB⟩
  · have hlt : x < 0 := Int.not_le.mp hx
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt)] at hB
    have hlo : -(B : Int) < x := by have := Int.neg_lt_neg hB; rwa [Int.neg_neg] at this
    exact ⟨hlo, Int.lt_of_lt_of_le hlt (Int.natCast_nonneg B)⟩

private theorem validCoord_diff_bounds {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    -(2^62 - 2 : Int) ≤ u - v ∧ u - v ≤ (2^62 - 2 : Int) ∧ (u - v).natAbs ≤ 2^62 - 2 := by
  have h1 := validCoord_bounds hu; have h2 := validCoord_bounds hv
  have hlo : -(2^62 - 2 : Int) ≤ u - v := by
    rw [Int.sub_eq_add_neg]
    exact Int.le_trans (by decide) (Int.add_le_add h1.1 (Int.neg_le_neg h2.2))
  have hhi : u - v ≤ (2^62 - 2 : Int) := by
    rw [Int.sub_eq_add_neg]
    exact Int.le_trans (Int.add_le_add h1.2 (Int.neg_le_neg h2.1)) (by decide)
  have hcast : ((2^62 - 2 : Nat) : Int) = (2^62 - 2 : Int) := by decide
  exact ⟨hlo, hhi, i_natAbs_le_of_bounds (hcast ▸ hlo) (hcast ▸ hhi)⟩

private theorem validCoord_diff_i64 {u v : Int} (hu : ValidCoord u) (hv : ValidCoord v) :
    (Int64.ofInt (u - v)).toInt = u - v := by
  have hd := validCoord_diff_bounds hu hv
  exact int64_ofInt_toInt_exact (Int.le_trans (by decide) hd.1)
    (Int.lt_of_le_of_lt hd.2.1 (by decide))

private theorem u64_add_carry_int (a b : UInt64) :
    ((a + b).toNat : Int) + (if a + b < a then (1 : Int) else 0) * 2^64 =
      (a.toNat : Int) + (b.toNat : Int) := by
  have ha := u64_lt_pow64 a; have hb := u64_lt_pow64 b
  by_cases hsum : a.toNat + b.toNat < 2^64
  · have hadd : (a + b).toNat = a.toNat + b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    have hnot : ¬ a + b < a := fun hc =>
      Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp hc) (hadd ▸ Nat.le_add_right _ _)
    rw [ite_eq_right hnot, Int.zero_mul, Int.add_zero, hadd, Int.natCast_add]
  · have hge : 2^64 ≤ a.toNat + b.toNat := Nat.not_lt.mp hsum
    have hsub_lt : a.toNat + b.toNat - 2^64 < 2^64 := by
      apply Nat.lt_of_add_lt_add_right (n := 2^64)
      rw [Nat.sub_add_cancel hge]; exact Nat.add_lt_add ha hb
    have hadd : (a + b).toNat = a.toNat + b.toNat - 2^64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
    have hltN : (a + b).toNat < a.toNat := by
      rw [hadd]; apply Nat.lt_of_add_lt_add_right (n := 2^64)
      rw [Nat.sub_add_cancel hge]; exact Nat.add_lt_add_left hb a.toNat
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hltN), Int.one_mul, hadd,
        Int.ofNat_sub hge, Int.natCast_add, i_cast_pow2 64, Int.sub_add_cancel]

private theorem u64_sub_borrow_int (a b : UInt64) :
    ((a - b).toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) + (if a < b then (1 : Int) else 0) * 2^64 := by
  have hb := u64_lt_pow64 b
  by_cases hlt : a < b
  · have hltN : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hle : b.toNat ≤ 2^64 := Nat.le_of_lt hb
    have hsub_lt : 2^64 - b.toNat + a.toNat < 2^64 := by
      apply Nat.lt_of_add_lt_add_right (n := b.toNat)
      rw [Nat.add_right_comm, Nat.sub_add_cancel hle]; exact Nat.add_lt_add_left hltN (2^64)
    have hsub : (a - b).toNat = 2^64 - b.toNat + a.toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt hsub_lt]
    rw [ite_eq_left hlt, Int.one_mul, hsub, Int.natCast_add, Int.ofNat_sub hle, i_cast_pow2 64]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
  · have hle : b.toNat ≤ a.toNat := Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hlt)
    rw [ite_eq_right hlt, Int.zero_mul, Int.add_zero,
        UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hle),
        Int.ofNat_sub hle]

private theorem i128_hi_bounds {h lo : Int}
    (hlo0 : 0 ≤ lo) (hlo64 : lo < 2^64)
    (hmin : -(2^127 : Int) ≤ h * 2^64 + lo) (hmax : h * 2^64 + lo < (2^127 : Int)) :
    -(2^63 : Int) ≤ h ∧ h < (2^63 : Int) := by
  refine ⟨Classical.byContradiction fun hlt => ?_, Classical.byContradiction fun hge => ?_⟩
  · have hle : h + 1 ≤ -(2^63 : Int) := Int.lt_iff_add_one_le.mp (Int.not_le.mp hlt)
    have hm := Int.mul_le_mul_of_nonneg_right hle (by decide : (0 : Int) ≤ 2^64)
    rw [Int.add_mul, Int.one_mul, show (-(2^63 : Int)) * 2^64 = -(2^127 : Int) from by decide] at hm
    have hlt2 : h * 2^64 + lo < h * 2^64 + 2^64 := Int.add_lt_add_left hlo64 _
    exact Int.not_le.mpr (Int.lt_of_lt_of_le hlt2 hm) hmin
  · have hm := Int.mul_le_mul_of_nonneg_right (Int.not_lt.mp hge) (by decide : (0 : Int) ≤ 2^64)
    rw [show (2^63 : Int) * 2^64 = (2^127 : Int) from by decide] at hm
    have hle2 : h * 2^64 ≤ h * 2^64 + lo := Int.le_add_of_nonneg_right hlo0
    exact Int.not_le.mpr hmax (Int.le_trans hm hle2)

/-! ## 1. Fixed-Width `Int128Parts` Arithmetic Exactness -/

private theorem addInt128Parts_exact (lhs rhs : Int128Parts)
    (hlo : -(2^127 : Int) ≤ lhs.toInt + rhs.toInt)
    (hhi : lhs.toInt + rhs.toInt < (2^127 : Int)) :
    (addInt128Parts lhs rhs).toInt = lhs.toInt + rhs.toInt := by
  unfold addInt128Parts Int128Parts.toInt at *
  dsimp only
  let c : Int := if lhs.lo + rhs.lo < lhs.lo then 1 else 0
  have hc_toInt : (if lhs.lo + rhs.lo < lhs.lo then (1 : Int64) else 0).toInt = c := by
    dsimp only [c]; split <;> rfl
  have hcarry := u64_add_carry_int lhs.lo rhs.lo
  have hsum : (lhs.hi.toInt + rhs.hi.toInt + c) * 2^64 + ((lhs.lo + rhs.lo).toNat : Int) =
      lhs.hi.toInt * 2^64 + (lhs.lo.toNat : Int) +
      (rhs.hi.toInt * 2^64 + (rhs.lo.toNat : Int)) := by
    rw [Int.add_mul, Int.add_mul]
    calc lhs.hi.toInt * 2^64 + rhs.hi.toInt * 2^64 + c * 2^64 + ((lhs.lo + rhs.lo).toNat : Int)
        = lhs.hi.toInt * 2^64 + rhs.hi.toInt * 2^64 +
            (((lhs.lo + rhs.lo).toNat : Int) + c * 2^64) := by ac_rfl
      _ = lhs.hi.toInt * 2^64 + rhs.hi.toInt * 2^64 +
            ((lhs.lo.toNat : Int) + (rhs.lo.toNat : Int)) := by rw [hcarry]
      _ = _ := by ac_rfl
  have hloLt : ((lhs.lo + rhs.lo).toNat : Int) < 2^64 := by
    rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 _)
  have hb := i128_hi_bounds (Int.natCast_nonneg _) hloLt (hsum.symm ▸ hlo) (hsum.symm ▸ hhi)
  have hhi_eq : (lhs.hi + rhs.hi + (if lhs.lo + rhs.lo < lhs.lo then (1 : Int64) else 0)).toInt =
      lhs.hi.toInt + rhs.hi.toInt + c := by
    rw [Int64.toInt_add, Int64.toInt_add, hc_toInt, bmod_pow64_add_left]
    exact bmod_pow64_eq hb.1 hb.2
  rw [hhi_eq, hsum]

private theorem negInt128Parts_exact (v : Int128Parts)
    (hlo : -(2^127 : Int) < v.toInt) :
    (negInt128Parts v).toInt = -v.toInt := by
  unfold negInt128Parts Int128Parts.toInt at *
  dsimp only
  let b : Int := if v.lo == 0 then 0 else 1
  have hb_toInt : (if v.lo == 0 then (0 : Int64) else 1).toInt = b := by
    dsimp only [b]; split <;> rfl
  have hborrow := u64_sub_borrow_int (0 : UInt64) v.lo
  have h0u : ((0 : UInt64).toNat : Int) = 0 := rfl
  have hcond : (if (0 : UInt64) < v.lo then (1 : Int) else 0) = b := by
    dsimp only [b]
    by_cases hz : v.lo == 0
    · have heq : v.lo = 0 := beq_iff_eq.mp hz
      rw [ite_eq_left hz, heq]; rfl
    · have hpos : (0 : UInt64).toNat < v.lo.toNat :=
        Nat.pos_of_ne_zero fun h => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
      rw [ite_eq_right hz, ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hpos)]
  rw [h0u, Int.zero_sub, hcond] at hborrow
  have hneg : (-v.hi.toInt - b) * 2^64 + (((0 : UInt64) - v.lo).toNat : Int) =
      -(v.hi.toInt * 2^64 + (v.lo.toNat : Int)) := by
    rw [hborrow, Int.sub_mul, Int.neg_mul, Int.neg_add, Int.sub_eq_add_neg,
        Int.add_assoc (-(v.hi.toInt * 2^64)),
        Int.add_left_comm (-(b * 2^64)) (-(v.lo.toNat : Int)) (b * 2^64),
        Int.add_left_neg, Int.add_zero]
  have hv_lt : v.hi.toInt * 2^64 + (v.lo.toNat : Int) < 2^127 := by
    have h1 : v.hi.toInt ≤ 2^63 - 1 :=
      Int.le_sub_one_of_lt v.hi.toInt_lt
    have hm := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ 2^64)
    have h2 : ((v.lo.toNat : Int)) < 2^64 := by
      rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 v.lo)
    exact Int.lt_of_lt_of_le (Int.add_lt_add_of_le_of_lt hm h2) (by decide)
  have hloLt : (((0 : UInt64) - v.lo).toNat : Int) < 2^64 := by
    rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 _)
  have hbnd := i128_hi_bounds (Int.natCast_nonneg _) hloLt
    (hneg.symm ▸ Int.le_of_lt (Int.neg_lt_neg hv_lt)) (hneg.symm ▸ Int.neg_lt_neg hlo)
  have hhi_eq : ((0 : Int64) - v.hi - (if v.lo == 0 then 0 else 1)).toInt = -v.hi.toInt - b := by
    rw [Int64.toInt_sub, Int64.toInt_sub, show (0 : Int64).toInt = 0 from rfl,
        Int.zero_sub, hb_toInt, bmod_pow64_sub_left]
    exact bmod_pow64_eq hbnd.1 hbnd.2
  rw [hhi_eq, hneg]

public theorem cross128Parts_exact (pt line1 line2 : Point64)
    (hp : ValidPoint pt) (h1 : ValidPoint line1) (h2 : ValidPoint line2) :
    (cross128Parts pt line1 line2).toInt =
      (pt.x - line1.x) * (line2.y - line1.y) - (line2.x - line1.x) * (pt.y - line1.y) ∧
    ((cross128Parts pt line1 line2).toInt).natAbs ≤ 2 * (2^62 - 2) * (2^62 - 2) := by
  have hda := validCoord_diff_bounds hp.1 h1.1; have hdb := validCoord_diff_bounds hp.2 h1.2
  have hdc := validCoord_diff_bounds h2.1 h1.1; have hdd := validCoord_diff_bounds h2.2 h1.2
  let a := Int64.ofInt (pt.x - line1.x); let b := Int64.ofInt (pt.y - line1.y)
  let c := Int64.ofInt (line2.x - line1.x); let d := Int64.ofInt (line2.y - line1.y)
  let ad := multiplyInt64Portable a d; let cb := multiplyInt64Portable c b
  have had : ad.toInt = (pt.x - line1.x) * (line2.y - line1.y) := by
    rw [multiplyInt64Portable_exact, validCoord_diff_i64 hp.1 h1.1, validCoord_diff_i64 h2.2 h1.2]
  have hcb : cb.toInt = (line2.x - line1.x) * (pt.y - line1.y) := by
    rw [multiplyInt64Portable_exact, validCoord_diff_i64 h2.1 h1.1, validCoord_diff_i64 hp.2 h1.2]
  have habs : ((pt.x - line1.x) * (line2.y - line1.y) -
      (line2.x - line1.x) * (pt.y - line1.y)).natAbs ≤ 2 * (2^62 - 2) * (2^62 - 2) := by
    have h1' : ((pt.x - line1.x) * (line2.y - line1.y)).natAbs ≤ (2^62 - 2) * (2^62 - 2) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hda.2.2 hdd.2.2
    have h2' : ((line2.x - line1.x) * (pt.y - line1.y)).natAbs ≤ (2^62 - 2) * (2^62 - 2) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdc.2.2 hdb.2.2
    have hsum := Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add h1' h2')
    have htwo : (2^62 - 2) * (2^62 - 2) + (2^62 - 2) * (2^62 - 2) =
        2 * (2^62 - 2) * (2^62 - 2) := by decide
    rwa [htwo] at hsum
  have hdiff127 := i_bounds_of_natAbs_lt (Nat.lt_of_le_of_lt habs (by decide : _ < 2^127))
  rw [i_cast_pow2 127] at hdiff127
  unfold cross128Parts Int128Parts.toInt at *
  change ((ad.hi - cb.hi - (if ad.lo < cb.lo then 1 else 0)).toInt * 2^64 +
      ((ad.lo - cb.lo).toNat : Int) = _) ∧ _
  let br : Int := if ad.lo < cb.lo then 1 else 0
  have hbr_toInt : (if ad.lo < cb.lo then (1 : Int64) else 0).toInt = br := by
    dsimp only [br]; split <;> rfl
  have hborrow := u64_sub_borrow_int ad.lo cb.lo
  have hsub : (ad.hi.toInt - cb.hi.toInt - br) * 2^64 + ((ad.lo - cb.lo).toNat : Int) =
      (pt.x - line1.x) * (line2.y - line1.y) - (line2.x - line1.x) * (pt.y - line1.y) := by
    rw [← had, ← hcb, hborrow, Int.sub_mul, Int.sub_mul]
    dsimp only [br]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add]
    calc ad.hi.toInt * 2^64 + -(cb.hi.toInt * 2^64) +
            -((if ad.lo < cb.lo then (1 : Int) else 0) * 2^64) +
            ((ad.lo.toNat : Int) + -(cb.lo.toNat : Int) +
             (if ad.lo < cb.lo then (1 : Int) else 0) * 2^64)
        = ad.hi.toInt * 2^64 + (ad.lo.toNat : Int) +
            (-(cb.hi.toInt * 2^64) + -(cb.lo.toNat : Int)) +
            (-((if ad.lo < cb.lo then (1 : Int) else 0) * 2^64) +
             (if ad.lo < cb.lo then (1 : Int) else 0) * 2^64) := by ac_rfl
      _ = _ := by rw [Int.add_left_neg, Int.add_zero]
  have hloLt : ((ad.lo - cb.lo).toNat : Int) < 2^64 := by
    rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 _)
  have hbnd := i128_hi_bounds (Int.natCast_nonneg _) hloLt
    (hsub.symm ▸ Int.le_of_lt hdiff127.1) (hsub.symm ▸ hdiff127.2)
  have hhi_eq : (ad.hi - cb.hi - (if ad.lo < cb.lo then 1 else 0)).toInt =
      ad.hi.toInt - cb.hi.toInt - br := by
    rw [Int64.toInt_sub, Int64.toInt_sub, hbr_toInt, bmod_pow64_sub_left]
    exact bmod_pow64_eq hbnd.1 hbnd.2
  rw [hhi_eq, hsub]
  exact ⟨rfl, habs⟩

/-! ## 2. Exact 128-Bit `ExactXDecomp` & `IsExactXLess` Without 192-Bit Overflow -/

private theorem r_zero_div (d : Rat) : (0 : Rat) / d = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem validCoord_between_x {bx tx x : Int} (hb : ValidCoord bx) (ht : ValidCoord tx)
    (h : (bx ≤ x ∧ x ≤ tx) ∨ (tx ≤ x ∧ x ≤ bx)) : ValidCoord x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Int.le_trans hb.1 h1, Int.le_trans h2 ht.2⟩
  · exact ⟨Int.le_trans ht.1 h1, Int.le_trans h2 hb.2⟩

private theorem exactXDecomp128_interior_spec (e : ActiveEdge) (y : Int)
    (hbot : ValidPoint e.bot) (htop : ValidPoint e.top)
    (hy_lo : e.top.y < y) (hy_hi : y < e.bot.y) (hx_ne : e.top.x ≠ e.bot.x) :
    let p := exactXDecomp128 e y
    0 < p.dy.toNat ∧ p.dy.toNat < 2^62 ∧ p.r.toNat < p.dy.toNat ∧
    ValidCoord p.q.toInt ∧
    exactX e y = (p.q.toInt : Rat) + (p.r.toNat : Rat) / (p.dy.toNat : Rat) := by
  have hbx := validCoord_bounds hbot.1
  have hdyB := validCoord_diff_bounds hbot.2 htop.2
  have hdxB := validCoord_diff_bounds htop.1 hbot.1
  have hnhB : e.isHorizontal = false :=
    beq_false_of_ne (Int.ne_of_lt (Int.lt_trans hy_lo hy_hi))
  have h1 : (y == e.bot.y) = false := beq_false_of_ne (Int.ne_of_lt hy_hi)
  have h2 : (e.top.x == e.bot.x) = false := beq_false_of_ne hx_ne
  have h3 : (y == e.top.y) = false := beq_false_of_ne (Int.ne_of_gt hy_lo)
  unfold exactXDecomp128
  simp only [hnhB, h1, h2, h3, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  let dyN : Nat := (e.bot.y - e.top.y).natAbs
  let uyN : Nat := (e.bot.y - y).natAbs
  let dx : Int := e.top.x - e.bot.x
  let udxN : Nat := dx.natAbs
  have hdy_posI : 0 < e.bot.y - e.top.y := Int.sub_pos.mpr (Int.lt_trans hy_lo hy_hi)
  have huy_posI : 0 < e.bot.y - y := Int.sub_pos.mpr hy_hi
  have huy_lt_dyI : e.bot.y - y < e.bot.y - e.top.y :=
    Int.add_lt_add_left (Int.neg_lt_neg hy_lo) e.bot.y
  have hdy_cast : (dyN : Int) = e.bot.y - e.top.y := Int.natAbs_of_nonneg (Int.le_of_lt hdy_posI)
  have huy_cast : (uyN : Int) = e.bot.y - y := Int.natAbs_of_nonneg (Int.le_of_lt huy_posI)
  have hdy_lt : dyN < 2^62 := Nat.lt_of_le_of_lt hdyB.2.2 (by decide)
  have hdy_pos : 0 < dyN := Int.ofNat_lt.mp (hdy_cast.symm ▸ hdy_posI)
  have huy_lt : uyN < dyN := Int.ofNat_lt.mp (by rw [huy_cast, hdy_cast]; exact huy_lt_dyI)
  have hudx_lt : udxN < 2^62 := Nat.lt_of_le_of_lt hdxB.2.2 (by decide)
  have hdyU : (UInt64.ofNat dyN).toNat = dyN :=
    uint64_ofNat_toNat_exact (Nat.lt_trans hdy_lt (by decide))
  have huyU : (UInt64.ofNat uyN).toNat = uyN :=
    uint64_ofNat_toNat_exact (Nat.lt_trans (Nat.lt_trans huy_lt hdy_lt) (by decide))
  have hudxU : (UInt64.ofNat udxN).toNat = udxN :=
    uint64_ofNat_toNat_exact (Nat.lt_trans hudx_lt (by decide))
  let prodNat :=
    (multiplyUInt64 (UInt64.ofNat udxN) (UInt64.ofNat uyN)).hi.toNat * 2^64 +
    (multiplyUInt64 (UInt64.ofNat udxN) (UInt64.ofNat uyN)).lo.toNat
  have hpN : prodNat = udxN * uyN := by
    dsimp only [prodNat]; rw [multiplyUInt64_exact, hudxU, huyU]
  have hudx_pos : 0 < udxN := Int.natAbs_pos.mpr (fun h => hx_ne (Int.eq_of_sub_eq_zero h))
  have huq_lt_udx : prodNat / dyN < udxN := by
    rw [hpN]; apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm dyN udxN]; exact Nat.mul_lt_mul_of_pos_left huy_lt hudx_pos
  have hur_lt : prodNat % dyN < dyN := Nat.mod_lt _ hdy_pos
  have huq_lt62 : prodNat / dyN < 2^62 := Nat.lt_trans huq_lt_udx hudx_lt
  have huqU : (UInt64.ofNat (prodNat / dyN)).toNat = prodNat / dyN :=
    uint64_ofNat_toNat_exact (Nat.lt_trans huq_lt62 (by decide))
  have hurU : (UInt64.ofNat (prodNat % dyN)).toNat = prodNat % dyN :=
    uint64_ofNat_toNat_exact (Nat.lt_trans hur_lt (Nat.lt_trans hdy_lt (by decide)))
  have hbx64 : (Int64.ofInt e.bot.x).toInt = e.bot.x :=
    int64_ofInt_toInt_exact (Int.le_trans (by decide) hbx.1) (Int.lt_of_le_of_lt hbx.2 (by decide))
  have hdiv_mod : (prodNat / dyN) * dyN + (prodNat % dyN) = udxN * uyN := by
    have h := Nat.div_add_mod prodNat dyN; rw [Nat.mul_comm] at h; exact h.trans hpN
  have hdyQ_ne : ((dyN : Int) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.intCast_pos.mpr (hdy_cast ▸ hdy_posI))
  change let dyU := UInt64.ofNat dyN; _; dsimp only; rw [hdyU]
  generalize prodNat / dyN = uq at huq_lt_udx huq_lt62 huqU hdiv_mod ⊢
  generalize prodNat % dyN = ur at hur_lt hurU hdiv_mod ⊢
  have huq_i : (UInt64.ofNat uq).toInt64.toInt = (uq : Int) := by
    rw [uint64_toInt64_toInt, huqU, ite_eq_left (Nat.lt_trans huq_lt62 (by decide))]
  have hdiv_modI : (uq : Int) * (dyN : Int) + (ur : Int) = (udxN : Int) * (uyN : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hdiv_mod
    simpa only [Int.natCast_add, Int.natCast_mul] using h
  by_cases hdx_ge : e.top.x - e.bot.x ≥ 0
  · simp only [hdx_ge, ↓reduceIte]
    have hudx_cast : (udxN : Int) = e.top.x - e.bot.x := Int.natAbs_of_nonneg hdx_ge
    have huq_le_dx : (uq : Int) ≤ e.top.x - e.bot.x :=
      hudx_cast ▸ Int.ofNat_le.mpr (Nat.le_of_lt huq_lt_udx)
    have hqv : ValidCoord (e.bot.x + (uq : Int)) := validCoord_between_x hbot.1 htop.1 (Or.inl
      ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg uq),
       by have h := Int.add_le_add_right huq_le_dx e.bot.x
          rwa [Int.add_comm (uq : Int), Int.sub_add_cancel] at h⟩)
    have hq_b := validCoord_bounds hqv
    have hq_val :
        (Int64.ofInt e.bot.x + (UInt64.ofNat uq).toInt64).toInt = e.bot.x + (uq : Int) := by
      rw [Int64.toInt_add, hbx64, huq_i]
      exact bmod_pow64_eq (Int.le_trans (by decide) hq_b.1) (Int.lt_of_le_of_lt hq_b.2 (by decide))
    refine ⟨by rw [hdyU]; exact hdy_pos, by rw [hdyU]; exact hdy_lt,
      by rw [hdyU, hurU]; exact hur_lt, by rw [hq_val]; exact hqv, ?_⟩
    rw [hdyU, hq_val, hurU]; unfold exactX
    rw [← hdy_cast, ← huy_cast, ← hudx_cast, ← hdiv_modI]
    simp only [← Rat.intCast_natCast, Rat.intCast_add, Rat.intCast_mul]
    rw [Rat.div_def ((uq : Int) * (dyN : Int) + _ : Rat), Rat.add_mul,
        Rat.mul_assoc ((uq : Int) : Rat), Rat.mul_inv_cancel _ hdyQ_ne, Rat.mul_one,
        ← Rat.div_def, Rat.add_assoc]
  · simp only [hdx_ge, ↓reduceIte]
    have hdx_neg : e.top.x - e.bot.x < 0 := Int.not_le.mp hdx_ge
    have hudx_cast : (udxN : Int) = -(e.top.x - e.bot.x) :=
      Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hdx_neg)
    have huq_lt_dx : (uq : Int) < -(e.top.x - e.bot.x) :=
      hudx_cast ▸ Int.ofNat_lt.mpr huq_lt_udx
    have hq1_ge_tx : e.top.x < e.bot.x - (uq : Int) := by
      have h := Int.add_lt_add_right (Int.neg_lt_neg huq_lt_dx) e.bot.x
      rwa [Int.neg_neg, Int.sub_add_cancel, Int.add_comm (-(uq : Int)) e.bot.x,
           ← Int.sub_eq_add_neg] at h
    have hq1_le_bx : e.bot.x - (uq : Int) ≤ e.bot.x :=
      Int.sub_le_self _ (Int.natCast_nonneg uq)
    have hq1v : ValidCoord (e.bot.x - (uq : Int)) :=
      validCoord_between_x hbot.1 htop.1 (Or.inr ⟨Int.le_of_lt hq1_ge_tx, hq1_le_bx⟩)
    have hq1_b := validCoord_bounds hq1v
    have hq1_val :
        (Int64.ofInt e.bot.x - (UInt64.ofNat uq).toInt64).toInt = e.bot.x - (uq : Int) := by
      rw [Int64.toInt_sub, hbx64, huq_i]
      exact bmod_pow64_eq (Int.le_trans (by decide) hq1_b.1)
        (Int.lt_of_le_of_lt hq1_b.2 (by decide))
    have hdx_eq : e.top.x - e.bot.x = -(udxN : Int) := by
      rw [hudx_cast, Int.neg_neg]
    by_cases hur0 : (UInt64.ofNat ur == 0) = true
    · simp only [hur0, ↓reduceIte]
      have hrem0 : ur = 0 := by
        have h := congrArg UInt64.toNat (beq_iff_eq.mp hur0); rwa [hurU] at h
      have h0u : (0 : UInt64).toNat = 0 := rfl
      refine ⟨by rw [hdyU]; exact hdy_pos, by rw [hdyU]; exact hdy_lt,
        by rw [hdyU, h0u]; exact hdy_pos, by rw [hq1_val]; exact hq1v, ?_⟩
      rw [hdyU, hq1_val, h0u]; unfold exactX; dsimp only
      have hnum : (e.top.x - e.bot.x) * (e.bot.y - y) = -((uq : Int) : Int) * (dyN : Int) := by
        rw [hdx_eq, ← huy_cast, Int.neg_mul, ← hdiv_modI, hrem0, Int.natCast_zero,
            Int.add_zero, Int.neg_mul]
      rw [← hdy_cast, hnum, Rat.intCast_mul, Rat.mul_div_cancel hdyQ_ne,
          show ((0 : Nat) : Rat) = 0 from rfl, r_zero_div, Rat.add_zero,
          Rat.intCast_sub, Rat.intCast_neg, Rat.sub_eq_add_neg]
    · simp only [hur0, Bool.false_eq_true, ↓reduceIte]
      have hrem_pos : 0 < ur :=
        Nat.pos_of_ne_zero fun hz => hur0 (by rw [hz]; rfl)
      have hsub_r : (UInt64.ofNat dyN - UInt64.ofNat ur).toNat = dyN - ur := by
        have hleU : UInt64.ofNat ur ≤ UInt64.ofNat dyN :=
          UInt64.le_iff_toNat_le.mpr (by rw [hurU, hdyU]; exact Nat.le_of_lt hur_lt)
        rw [UInt64.toNat_sub_of_le _ _ hleU, hdyU, hurU]
      have hqv : ValidCoord (e.bot.x - (uq : Int) - 1) := validCoord_between_x hbot.1 htop.1
        (Or.inr ⟨Int.le_sub_one_of_lt hq1_ge_tx,
          Int.le_trans (Int.sub_le_self _ (by decide)) hq1_le_bx⟩)
      have hq_b := validCoord_bounds hqv
      have hq_val : (Int64.ofInt e.bot.x - (UInt64.ofNat uq).toInt64 - 1).toInt =
          e.bot.x - (uq : Int) - 1 := by
        rw [Int64.toInt_sub, hq1_val, show (1 : Int64).toInt = 1 from rfl]
        exact bmod_pow64_eq (Int.le_trans (by decide) hq_b.1)
          (Int.lt_of_le_of_lt hq_b.2 (by decide))
      refine ⟨by rw [hdyU]; exact hdy_pos, by rw [hdyU]; exact hdy_lt,
        by rw [hdyU, hsub_r]; exact Nat.sub_lt hdy_pos hrem_pos,
        by rw [hq_val]; exact hqv, ?_⟩
      rw [hdyU, hq_val, hsub_r]; unfold exactX; dsimp only
      have hnum : (e.top.x - e.bot.x) * (e.bot.y - y) =
          (-(uq : Int) - 1) * (dyN : Int) + ((dyN - ur : Nat) : Int) := by
        calc (e.top.x - e.bot.x) * (e.bot.y - y)
            = -((udxN : Int) * (uyN : Int)) := by rw [hdx_eq, ← huy_cast, Int.neg_mul]
          _ = -((uq : Int) * (dyN : Int) + (ur : Int)) := by rw [← hdiv_modI]
          _ = -(uq : Int) * (dyN : Int) - (dyN : Int) + ((dyN : Int) - (ur : Int)) := by
                rw [Int.neg_add, Int.neg_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
                    Int.add_assoc (-((uq : Int) * (dyN : Int))),
                    Int.add_left_comm (-(dyN : Int)) (dyN : Int),
                    ← Int.add_assoc (dyN : Int), Int.add_right_neg, Int.zero_add]
          _ = (-(uq : Int) - 1) * (dyN : Int) + ((dyN - ur : Nat) : Int) := by
                rw [Int.ofNat_sub (Nat.le_of_lt hur_lt), Int.sub_mul, Int.one_mul]
      rw [← hdy_cast, hnum, Rat.intCast_add, Rat.intCast_mul,
          Rat.div_def (((-(uq : Int) - 1 : Int) : Rat) * _ + _), Rat.add_mul,
          Rat.mul_assoc (((-(uq : Int) - 1 : Int) : Rat)), Rat.mul_inv_cancel _ hdyQ_ne,
          Rat.mul_one, ← Rat.div_def, ← Rat.intCast_natCast, ← Rat.intCast_natCast,
          Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      ac_rfl

public theorem exactXDecomp128_spec (e : ActiveEdge) (y : Int)
    (hbot : ValidPoint e.bot) (htop : ValidPoint e.top)
    (hy_lo : e.top.y ≤ y) (hy_hi : y ≤ e.bot.y) (hnh : e.top.y < e.bot.y) :
    let p := exactXDecomp128 e y
    0 < p.dy.toNat ∧ p.dy.toNat < 2^62 ∧ p.r.toNat < p.dy.toNat ∧
    ValidCoord p.q.toInt ∧
    exactX e y = (p.q.toInt : Rat) + (p.r.toNat : Rat) / (p.dy.toNat : Rat) := by
  have hnhB : e.isHorizontal = false := beq_false_of_ne (Int.ne_of_lt hnh)
  have hne_yb : (e.bot.y == e.top.y) = false := beq_false_of_ne (Int.ne_of_gt hnh)
  by_cases hc1 : y = e.bot.y ∨ e.top.x = e.bot.x
  · have hcond : (e.isHorizontal || y == e.bot.y || e.top.x == e.bot.x) = true := by
      rcases hc1 with rfl | hxeq <;> simp [*]
    have hdecomp : exactXDecomp128 e y =
        { q := Int64.ofInt (if (y == e.top.y) = true then e.top.x else e.bot.x)
          r := 0, dy := 1 } := by
      unfold exactXDecomp128; rw [hcond]; simp [hnhB]
    dsimp only; rw [hdecomp]; dsimp only
    have hqv_valid : ValidCoord (if y == e.top.y then e.top.x else e.bot.x) := by
      split
      · exact htop.1
      · exact hbot.1
    have hqv_b := validCoord_bounds hqv_valid
    have hq_eq : (Int64.ofInt (if y == e.top.y then e.top.x else e.bot.x)).toInt =
        if y == e.top.y then e.top.x else e.bot.x :=
      int64_ofInt_toInt_exact (Int.le_trans (by decide) hqv_b.1)
        (Int.lt_of_le_of_lt hqv_b.2 (by decide))
    refine ⟨by decide, by decide, by decide, by rw [hq_eq]; exact hqv_valid, ?_⟩
    rw [hq_eq, show ((0 : UInt64).toNat : Rat) = 0 from rfl, r_zero_div, Rat.add_zero]
    unfold exactX; dsimp only
    rcases hc1 with rfl | hxeq
    · rw [hne_yb]; simp [Int.sub_self, r_zero_div, Rat.add_zero]
    · rw [hxeq, Int.sub_self, Int.zero_mul, Rat.intCast_zero, r_zero_div, Rat.add_zero]
      split <;> rfl
  · have hy_lt : y < e.bot.y := i_lt_of_le_ne hy_hi (fun h => hc1 (Or.inl h))
    have hx_ne : e.top.x ≠ e.bot.x := fun h => hc1 (Or.inr h)
    by_cases hc2 : y = e.top.y
    · subst hc2
      have h2 : (e.top.x == e.bot.x) = false := beq_false_of_ne hx_ne
      have hdecomp : exactXDecomp128 e e.top.y = { q := Int64.ofInt e.top.x, r := 0, dy := 1 } := by
        unfold exactXDecomp128
        unfold ActiveEdge.isHorizontal at hnhB
        simp [ActiveEdge.isHorizontal, hnhB, h2]
      dsimp only; rw [hdecomp]; dsimp only
      have htx := validCoord_bounds htop.1
      have hq_eq : (Int64.ofInt e.top.x).toInt = e.top.x :=
        int64_ofInt_toInt_exact (Int.le_trans (by decide) htx.1)
          (Int.lt_of_le_of_lt htx.2 (by decide))
      refine ⟨by decide, by decide, by decide, by rw [hq_eq]; exact htop.1, ?_⟩
      rw [hq_eq, show ((0 : UInt64).toNat : Rat) = 0 from rfl, r_zero_div, Rat.add_zero]
      unfold exactX; dsimp only
      have hdy_ne := rat_ne_zero_of_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr hnh))
      rw [Rat.intCast_mul, Rat.mul_div_cancel hdy_ne, Rat.intCast_sub,
          Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm (e.bot.x : Rat) (e.top.x : Rat),
          Rat.add_assoc, ← Rat.sub_eq_add_neg, Rat.sub_self, Rat.add_zero]
    · exact exactXDecomp128_interior_spec e y hbot htop
        (i_lt_of_le_ne hy_lo (Ne.symm hc2)) hy_lt hx_ne

/--
  HEADLINE TRACK-B THEOREM 1:
  `exactXLess128` decides `exactX eR y < exactX eL y` with ZERO error across ALL `ValidPoint`
  edges spanning `y`, while keeping every 128-bit product `< 2^124 < 2^128` (avoiding 192-bit
  overflow).
-/
public theorem exactXLess128_exact_no_overflow (eR eL : ActiveEdge) (y : Int)
    (heR : ValidPoint eR.bot ∧ ValidPoint eR.top ∧
      eR.top.y ≤ y ∧ y ≤ eR.bot.y ∧ eR.top.y < eR.bot.y)
    (heL : ValidPoint eL.bot ∧ ValidPoint eL.top ∧
      eL.top.y ≤ y ∧ y ≤ eL.bot.y ∧ eL.top.y < eL.bot.y) :
    let pR := exactXDecomp128 eR y
    let pL := exactXDecomp128 eL y
    pR.r.toNat * pL.dy.toNat < 2^124 ∧
    pL.r.toNat * pR.dy.toNat < 2^124 ∧
    (exactXLess128 eR eL y = true ↔ exactX eR y < exactX eL y) := by
  rcases exactXDecomp128_spec eR y heR.1 heR.2.1 heR.2.2.1 heR.2.2.2.1 heR.2.2.2.2 with
    ⟨hdyR_pos, hdyR_lt, hrR_lt, _, hxR⟩
  rcases exactXDecomp128_spec eL y heL.1 heL.2.1 heL.2.2.1 heL.2.2.2.1 heL.2.2.2.2 with
    ⟨hdyL_pos, hdyL_lt, hrL_lt, _, hxL⟩
  let pR := exactXDecomp128 eR y
  let pL := exactXDecomp128 eL y
  have h124 : (2^62 : Nat) * 2^62 = 2^124 := by decide
  have hprodR : pR.r.toNat * pL.dy.toNat < 2^124 :=
    h124 ▸ Nat.mul_lt_mul'' (Nat.lt_trans hrR_lt hdyR_lt) hdyL_lt
  have hprodL : pL.r.toNat * pR.dy.toNat < 2^124 :=
    h124 ▸ Nat.mul_lt_mul'' (Nat.lt_trans hrL_lt hdyL_lt) hdyR_lt
  refine ⟨hprodR, hprodL, ?_⟩
  have hnhR : eR.isHorizontal = false := beq_false_of_ne (Int.ne_of_lt heR.2.2.2.2)
  have hnhL : eL.isHorizontal = false := beq_false_of_ne (Int.ne_of_lt heL.2.2.2.2)
  unfold exactXLess128
  simp only [hnhR, hnhL, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  change (if (pR.q != pL.q) = true then decide (pR.q < pL.q)
          else if (pR.r == 0 && pL.r == 0) = true then false
          else let lhs := multiplyUInt64 pR.r pL.dy
               let rhs := multiplyUInt64 pL.r pR.dy
               if (lhs.hi != rhs.hi) = true then decide (lhs.hi < rhs.hi)
               else decide (lhs.lo < rhs.lo)) = true ↔ exactX eR y < exactX eL y
  rw [hxR, hxL]
  have hdyRQ : (0 : Rat) < (pR.dy.toNat : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_pos.mpr (Int.natCast_pos.mpr hdyR_pos)
  have hdyLQ : (0 : Rat) < (pL.dy.toNat : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_pos.mpr (Int.natCast_pos.mpr hdyL_pos)
  have hfrac_bounds : ∀ (r dy : Nat), r < dy →
      (0 : Rat) ≤ (r : Rat) / (dy : Rat) ∧ (r : Rat) / (dy : Rat) < 1 := by
    intro r dy hrd
    have hdp : (0 : Rat) < (dy : Rat) := by
      rw [← Rat.intCast_natCast]
      exact Rat.intCast_pos.mpr (Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le r) hrd))
    have hne := rat_ne_zero_of_pos hdp
    refine ⟨?_, ?_⟩
    · rw [Rat.div_def, ← Rat.intCast_natCast]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg r))
        (Rat.le_of_lt (Rat.inv_pos.mpr hdp))
    · rw [Rat.lt_iff_sub_pos]
      have hsub : (1 : Rat) - (r : Rat) / (dy : Rat) =
          (((dy - r : Nat) : Int) : Rat) * (dy : Rat)⁻¹ := by
        rw [Int.ofNat_sub (Nat.le_of_lt hrd), Rat.intCast_sub, Rat.intCast_natCast,
            Rat.intCast_natCast, Rat.sub_eq_add_neg ((dy : Rat)), Rat.add_mul,
            Rat.mul_inv_cancel _ hne, Rat.neg_mul, ← Rat.div_def, ← Rat.sub_eq_add_neg]
      rw [hsub]
      exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.natCast_pos.mpr (Nat.sub_pos_of_lt hrd)))
        (Rat.inv_pos.mpr hdp)
  rcases hfrac_bounds pR.r.toNat pR.dy.toNat hrR_lt with ⟨hfracR_ge, hfracR_lt⟩
  rcases hfrac_bounds pL.r.toNat pL.dy.toNat hrL_lt with ⟨hfracL_ge, hfracL_lt⟩
  have hfloor_lt : ∀ (q1 q2 : Int) (f1 f2 : Rat), q1 < q2 → f1 < 1 → 0 ≤ f2 →
      (q1 : Rat) + f1 < (q2 : Rat) + f2 := fun q1 q2 f1 f2 hq hf11 hf20 => by
    have hq1 : (q1 : Rat) + 1 ≤ (q2 : Rat) := by
      have h := rat_intCast_le (Int.lt_iff_add_one_le.mp hq)
      rwa [Rat.intCast_add] at h
    have hlt1 : (q1 : Rat) + f1 < (q1 : Rat) + 1 := by
      rw [Rat.lt_iff_sub_pos]
      have heq : ((q1 : Rat) + 1) - ((q1 : Rat) + f1) = 1 - f1 := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
            Rat.add_comm ((q1 : Rat)) 1, Rat.add_assoc (1 : Rat),
            ← Rat.sub_eq_add_neg (q1 : Rat), Rat.sub_self, Rat.add_zero, ← Rat.sub_eq_add_neg]
      rw [heq]; exact (Rat.lt_iff_sub_pos f1 1).mp hf11
    have hle2 : (q2 : Rat) ≤ (q2 : Rat) + f2 := by
      have h := (Rat.add_le_add_right (c := (q2 : Rat))).mpr hf20
      rwa [Rat.zero_add, Rat.add_comm] at h
    exact rat_lt_of_lt_of_le hlt1 (Rat.le_trans hq1 hle2)
  by_cases hq : pR.q ≠ pL.q
  · have hqB : (pR.q != pL.q) = true := bne_iff_ne.mpr hq
    simp only [hqB, ↓reduceIte, decide_eq_true_eq, Int64.lt_iff_toInt_lt]
    have hq_int_ne : pR.q.toInt ≠ pL.q.toInt := fun h => hq (Int64.toInt_inj.mp h)
    constructor
    · intro hlt; exact hfloor_lt _ _ _ _ hlt hfracR_lt hfracL_ge
    · intro hlt
      by_cases hltI : pR.q.toInt < pL.q.toInt
      · exact hltI
      · have hgtI : pL.q.toInt < pR.q.toInt :=
          i_lt_of_le_ne (Int.not_lt.mp hltI) hq_int_ne.symm
        exact False.elim
          (Rat.lt_irrefl (rat_lt_trans hlt (hfloor_lt _ _ _ _ hgtI hfracL_lt hfracR_ge)))
  · have hqeq : pR.q = pL.q := Classical.byContradiction hq
    rw [show (pR.q != pL.q) = false by simp [hqeq], hqeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfrac_iff :
        (pL.q.toInt : Rat) + (pR.r.toNat : Rat) / (pR.dy.toNat : Rat) <
        (pL.q.toInt : Rat) + (pL.r.toNat : Rat) / (pL.dy.toNat : Rat) ↔
        pR.r.toNat * pL.dy.toNat < pL.r.toNat * pR.dy.toNat := by
      rw [Rat.lt_iff_sub_pos]
      have hcancel : ((pL.q.toInt : Rat) + (pL.r.toNat : Rat) / (pL.dy.toNat : Rat)) -
          ((pL.q.toInt : Rat) + (pR.r.toNat : Rat) / (pR.dy.toNat : Rat)) =
          (pL.r.toNat : Rat) / (pL.dy.toNat : Rat) - (pR.r.toNat : Rat) / (pR.dy.toNat : Rat) := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
            Rat.add_comm (pL.q.toInt : Rat), Rat.add_assoc (_ / _),
            ← Rat.sub_eq_add_neg (pL.q.toInt : Rat), Rat.sub_self, Rat.add_zero,
            ← Rat.sub_eq_add_neg]
      rw [hcancel, r_div_sub_div (rat_ne_zero_of_pos hdyLQ) (rat_ne_zero_of_pos hdyRQ)]
      have hnum : (pL.r.toNat : Rat) * (pR.dy.toNat : Rat) -
          (pR.r.toNat : Rat) * (pL.dy.toNat : Rat) =
          (((pL.r.toNat * pR.dy.toNat : Nat) : Int) -
            ((pR.r.toNat * pL.dy.toNat : Nat) : Int) : Int) := by
        simp only [Rat.intCast_sub, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      rw [hnum]
      have hd_pos : (0 : Rat) < (pL.dy.toNat : Rat) * (pR.dy.toNat : Rat) :=
        Rat.mul_pos hdyLQ hdyRQ
      constructor
      · intro hpos
        have hm := Rat.mul_pos hpos hd_pos
        rw [Rat.div_mul_cancel (rat_ne_zero_of_pos hd_pos)] at hm
        exact Int.ofNat_lt.mp (Int.sub_pos.mp (Rat.intCast_pos.mp hm))
      · intro hlt
        rw [Rat.div_def]
        exact Rat.mul_pos (Rat.intCast_pos.mpr (Int.sub_pos.mpr (Int.ofNat_lt.mpr hlt)))
          (Rat.inv_pos.mpr hd_pos)
    rw [hfrac_iff]
    by_cases h00 : (pR.r == 0 && pL.r == 0) = true
    · simp only [h00, ↓reduceIte, Bool.false_eq_true]
      simp only [Bool.and_eq_true, beq_iff_eq] at h00
      rw [show pR.r.toNat = 0 by rw [h00.1]; rfl, show pL.r.toNat = 0 by rw [h00.2]; rfl]
      simp
    · simp only [h00, Bool.false_eq_true, ↓reduceIte]
      have hlhs := multiplyUInt64_exact pR.r pL.dy
      have hrhs := multiplyUInt64_exact pL.r pR.dy
      generalize multiplyUInt64 pR.r pL.dy = lhs at hlhs ⊢
      generalize multiplyUInt64 pL.r pR.dy = rhs at hrhs ⊢
      have hllo := u64_lt_pow64 lhs.lo
      have hrlo := u64_lt_pow64 rhs.lo
      by_cases hhi : lhs.hi ≠ rhs.hi
      · simp only [bne_iff_ne.mpr hhi, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
        have hhiN : lhs.hi.toNat ≠ rhs.hi.toNat := fun h => hhi (UInt64.toNat_inj.mp h)
        constructor
        · intro hlt
          rw [← hlhs, ← hrhs]
          have hm := Nat.mul_le_mul_right (2^64) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at hm
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hllo _)
            (Nat.le_trans hm (Nat.le_add_right _ _))
        · intro hlt
          exact Nat.lt_of_not_ge fun hge => by
            have hgt := Nat.lt_of_le_of_ne hge hhiN.symm
            have hm := Nat.mul_le_mul_right (2^64) (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_mul] at hm
            have hgtP : rhs.hi.toNat * 2^64 + rhs.lo.toNat < lhs.hi.toNat * 2^64 + lhs.lo.toNat :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrlo _)
                (Nat.le_trans hm (Nat.le_add_right _ _))
            rw [hlhs, hrhs] at hgtP
            exact Nat.lt_irrefl _ (Nat.lt_trans hlt hgtP)
      · have hhieq : lhs.hi = rhs.hi := Classical.byContradiction hhi
        simp only [show (lhs.hi != rhs.hi) = false by simp [hhieq], Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
        rw [← hlhs, ← hrhs, hhieq]
        exact ⟨fun h => Nat.add_lt_add_left h _, Nat.lt_of_add_lt_add_left⟩

/-! ## 3. PolyClipping `#27`: Truncated `div3FloorTdiv64` & 128-Bit `signCrossCentroid3_128` -/

private theorem div3Floor_spec_local (s0 s1 s2 : Int) :
    let (q, r) := div3Floor s0 s1 s2
    s0 + s1 + s2 = 3 * q + r ∧ 0 ≤ r ∧ r < 3 := by
  unfold div3Floor
  dsimp only
  let rsum := s0 % 3 + s1 % 3 + s2 % 3
  have h0 := Int.mul_ediv_add_emod s0 3
  have h1 := Int.mul_ediv_add_emod s1 3
  have h2 := Int.mul_ediv_add_emod s2 3
  have hr := Int.mul_ediv_add_emod rsum 3
  refine ⟨?_, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  calc s0 + s1 + s2
      = (3 * (s0 / 3) + s0 % 3) + (3 * (s1 / 3) + s1 % 3) + (3 * (s2 / 3) + s2 % 3) := by
          rw [h0, h1, h2]
    _ = 3 * (s0 / 3 + s1 / 3 + s2 / 3) + rsum := by
          dsimp only [rsum]; simp only [Int.mul_add]; ac_rfl
    _ = 3 * (s0 / 3 + s1 / 3 + s2 / 3) + (3 * (rsum / 3) + rsum % 3) := by rw [hr]
    _ = 3 * (s0 / 3 + s1 / 3 + s2 / 3 + rsum / 3) + rsum % 3 := by
          simp only [Int.mul_add]; ac_rfl

private theorem div3_unique {q1 r1 q2 r2 : Int}
    (h : 3 * q1 + r1 = 3 * q2 + r2) (hr1 : 0 ≤ r1 ∧ r1 < 3) (hr2 : 0 ≤ r2 ∧ r2 < 3) :
    (q1, r1) = (q2, r2) := by
  have h' : r1 + q1 * 3 = r2 + q2 * 3 := by
    calc r1 + q1 * 3 = 3 * q1 + r1 := by ac_rfl
      _ = 3 * q2 + r2 := h
      _ = r2 + q2 * 3 := by ac_rfl
  have hrem := congrArg (· % 3) h'
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt hr1.1 hr1.2, Int.emod_eq_of_lt hr2.1 hr2.2] at hrem
  have hquot := congrArg (· / 3) h'
  rw [Int.add_mul_ediv_right _ _ (by decide), Int.add_mul_ediv_right _ _ (by decide),
      Int.ediv_eq_zero_of_lt hr1.1 hr1.2, Int.ediv_eq_zero_of_lt hr2.1 hr2.2,
      Int.zero_add, Int.zero_add] at hquot
  exact Prod.ext hquot hrem

private theorem normDiv3Step_inv (q r : Int) :
    3 * (normDiv3Step q r).1 + (normDiv3Step q r).2 = 3 * q + r := by
  unfold normDiv3Step
  by_cases h1 : r < 0
  · rw [ite_eq_left h1]; dsimp only
    rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg,
        Int.add_assoc (3 * q), Int.add_left_comm (-3) r 3, Int.add_left_neg, Int.add_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : r ≥ 3
    · rw [ite_eq_left h2]; dsimp only
      rw [Int.mul_add, Int.mul_one, Int.sub_eq_add_neg,
          Int.add_assoc (3 * q), Int.add_left_comm 3 r (-3), Int.add_right_neg, Int.add_zero]
    · rw [ite_eq_right h2]

public theorem div3FloorTdiv64_eq_div3Floor (s0 s1 s2 : Int) :
    div3FloorTdiv64 s0 s1 s2 = div3Floor s0 s1 s2 := by
  have hs := div3Floor_spec_local s0 s1 s2
  unfold div3FloorTdiv64
  let qsum := s0.tdiv 3 + s1.tdiv 3 + s2.tdiv 3
  let rsum := s0.tmod 3 + s1.tmod 3 + s2.tmod 3
  have ht : ∀ s : Int, -2 ≤ s.tmod 3 ∧ s.tmod 3 ≤ 2 := fun s =>
    ⟨Int.lt_iff_add_one_le.mp (Int.lt_tmod_of_pos s (by decide)),
     Int.le_sub_one_of_lt (Int.tmod_lt_of_pos s (by decide))⟩
  have hrsum_lo : -6 ≤ rsum :=
    Int.add_le_add (Int.add_le_add (ht s0).1 (ht s1).1) (ht s2).1
  have hrsum_hi : rsum ≤ 6 :=
    Int.add_le_add (Int.add_le_add (ht s0).2 (ht s1).2) (ht s2).2
  have hsum_eq : 3 * qsum + rsum = s0 + s1 + s2 := by
    dsimp only [qsum, rsum]
    calc 3 * (s0.tdiv 3 + s1.tdiv 3 + s2.tdiv 3) + (s0.tmod 3 + s1.tmod 3 + s2.tmod 3)
        = (3 * s0.tdiv 3 + s0.tmod 3) + (3 * s1.tdiv 3 + s1.tmod 3) +
            (3 * s2.tdiv 3 + s2.tmod 3) := by simp only [Int.mul_add]; ac_rfl
      _ = s0 + s1 + s2 := by
            rw [Int.mul_tdiv_add_tmod, Int.mul_tdiv_add_tmod, Int.mul_tdiv_add_tmod]
  have hr1_bounds : -3 ≤ (normDiv3Step qsum rsum).2 ∧ (normDiv3Step qsum rsum).2 ≤ 3 := by
    unfold normDiv3Step
    by_cases h1 : rsum < 0
    · rw [ite_eq_left h1]; dsimp only
      exact ⟨Int.add_le_add_right hrsum_lo 3,
             Int.le_trans (Int.add_le_add_right (Int.le_sub_one_of_lt h1) 3) (by decide)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : rsum ≥ 3
      · rw [ite_eq_left h2]; dsimp only
        exact ⟨Int.le_trans (by decide) (Int.sub_nonneg.mpr h2),
               Int.add_le_add_right hrsum_hi (-3)⟩
      · rw [ite_eq_right h2]; dsimp only
        exact ⟨Int.le_trans (by decide) (Int.not_lt.mp h1),
               Int.le_trans (Int.le_sub_one_of_lt (Int.not_le.mp h2)) (by decide)⟩
  have hr2_bounds : 0 ≤ (normDiv3Step (normDiv3Step qsum rsum).1 (normDiv3Step qsum rsum).2).2 ∧
      (normDiv3Step (normDiv3Step qsum rsum).1 (normDiv3Step qsum rsum).2).2 < 3 := by
    generalize (normDiv3Step qsum rsum).1 = q1
    generalize (normDiv3Step qsum rsum).2 = r1 at hr1_bounds
    unfold normDiv3Step
    by_cases h1 : r1 < 0
    · rw [ite_eq_left h1]; dsimp only
      exact ⟨Int.add_le_add_right hr1_bounds.1 3, Int.add_lt_add_right h1 3⟩
    · rw [ite_eq_right h1]
      by_cases h2 : r1 ≥ 3
      · rw [ite_eq_left h2]; dsimp only
        have hr1_eq : r1 = 3 := Int.le_antisymm hr1_bounds.2 h2
        rw [hr1_eq]; exact ⟨by decide, by decide⟩
      · rw [ite_eq_right h2]; dsimp only
        exact ⟨Int.not_lt.mp h1, Int.not_le.mp h2⟩
  have hinv := (normDiv3Step_inv (normDiv3Step qsum rsum).1 (normDiv3Step qsum rsum).2).trans
    ((normDiv3Step_inv qsum rsum).trans (hsum_eq.trans hs.1))
  exact div3_unique hinv hr2_bounds hs.2

public theorem div3Floor_validCoord {s0 s1 s2 : Int}
    (h0 : ValidCoord s0) (h1 : ValidCoord s1) (h2 : ValidCoord s2) :
    ValidCoord (div3Floor s0 s1 s2).1 := by
  have hb0 := validCoord_bounds h0
  have hb1 := validCoord_bounds h1
  have hb2 := validCoord_bounds h2
  have hs := div3Floor_spec_local s0 s1 s2
  dsimp only at hs
  let q := (div3Floor s0 s1 s2).1
  let r := (div3Floor s0 s1 s2).2
  change ValidCoord q
  unfold ValidCoord MIN_COORD MAX_COORD
  have hsum_lo : -3 * (2^61 - 1 : Int) ≤ 3 * q + r :=
    hs.1 ▸ Int.le_trans (by decide) (Int.add_le_add (Int.add_le_add hb0.1 hb1.1) hb2.1)
  have hsum_hi : 3 * q + r ≤ 3 * (2^61 - 1 : Int) :=
    hs.1 ▸ Int.le_trans (Int.add_le_add (Int.add_le_add hb0.2 hb1.2) hb2.2) (by decide)
  refine ⟨Classical.byContradiction fun hlt => ?_, Classical.byContradiction fun hgt => ?_⟩
  · have hq_le : q ≤ -(2^61 - 1 : Int) - 1 := Int.le_sub_one_of_lt (Int.not_le.mp hlt)
    have hm := Int.mul_le_mul_of_nonneg_left hq_le (by decide : (0 : Int) ≤ 3)
    have hr_le : r ≤ 2 := Int.le_sub_one_of_lt hs.2.2
    have hbad := Int.add_le_add hm hr_le
    exact Int.not_lt.mpr (Int.le_trans hsum_lo hbad) (by decide)
  · have hq_ge : (2^61 - 1 : Int) + 1 ≤ q := Int.lt_iff_add_one_le.mp (Int.not_le.mp hgt)
    have hm := Int.mul_le_mul_of_nonneg_left hq_ge (by decide : (0 : Int) ≤ 3)
    have hbad := Int.add_le_add hm hs.2.1
    exact Int.not_lt.mpr (Int.le_trans hbad hsum_hi) (by decide)

/--
  HEADLINE TRACK-B THEOREM 2 (PolyClipping `#27`):
  Truncated C++ `div3FloorTdiv64` matches exact `div3Floor`, `signCrossCentroid3_128` executes
  without 64-bit or signed 128-bit overflow (`|c3| < 2^127 - 1`) across ALL `ValidPoint`,
  and equals `triSign (crossCentroid3 pa pb c0 c1 c2)`.
-/
public theorem div3FloorTdiv64_and_signCrossCentroid3_128_exact
    (pa pb c0 c1 c2 : Point64)
    (hpa : ValidPoint pa) (hpb : ValidPoint pb)
    (hc0 : ValidPoint c0) (hc1 : ValidPoint c1) (hc2 : ValidPoint c2) :
    div3FloorTdiv64 c0.x c1.x c2.x = div3Floor c0.x c1.x c2.x ∧
    div3FloorTdiv64 c0.y c1.y c2.y = div3Floor c0.y c1.y c2.y ∧
    (crossCentroid3 pa pb c0 c1 c2).natAbs < 2^127 - 1 ∧
    signCrossCentroid3_128 pa pb c0 c1 c2 = triSign (crossCentroid3 pa pb c0 c1 c2) := by
  have hx_eq := div3FloorTdiv64_eq_div3Floor c0.x c1.x c2.x
  have hy_eq := div3FloorTdiv64_eq_div3Floor c0.y c1.y c2.y
  have hxs := div3Floor_spec_local c0.x c1.x c2.x
  have hys := div3Floor_spec_local c0.y c1.y c2.y
  dsimp only at hxs hys
  let qx := (div3Floor c0.x c1.x c2.x).1
  let rx := (div3Floor c0.x c1.x c2.x).2
  let qy := (div3Floor c0.y c1.y c2.y).1
  let ry := (div3Floor c0.y c1.y c2.y).2
  have hqxV := div3Floor_validCoord hc0.1 hc1.1 hc2.1
  have hqyV := div3Floor_validCoord hc0.2 hc1.2 hc2.2
  have hdxB := validCoord_diff_bounds hpb.1 hpa.1
  have hdyB := validCoord_diff_bounds hpb.2 hpa.2
  have hpxB := validCoord_diff_bounds hqxV hpa.1
  have hpyB := validCoord_diff_bounds hqyV hpa.2
  let dxI := pb.x - pa.x; let dyI := pb.y - pa.y
  let pxI := qx - pa.x;   let pyI := qy - pa.y
  have hrx_abs : rx.natAbs ≤ 2 := i_natAbs_le_of_bounds
    (Int.le_trans (by decide) hxs.2.1) (Int.le_sub_one_of_lt hxs.2.2)
  have hry_abs : ry.natAbs ≤ 2 := i_natAbs_le_of_bounds
    (Int.le_trans (by decide) hys.2.1) (Int.le_sub_one_of_lt hys.2.2)
  have ht1_abs : (dxI * pyI).natAbs ≤ (2^62 - 2) * (2^62 - 2) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdxB.2.2 hpyB.2.2
  have ht2_abs : (dyI * pxI).natAbs ≤ (2^62 - 2) * (2^62 - 2) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdyB.2.2 hpxB.2.2
  have hcr_abs : (dxI * pyI - dyI * pxI).natAbs ≤ 2 * (2^62 - 2) * (2^62 - 2) := by
    have hs := Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ht1_abs ht2_abs)
    rwa [show (2^62 - 2) * (2^62 - 2) + (2^62 - 2) * (2^62 - 2) =
        2 * (2^62 - 2) * (2^62 - 2) from by decide] at hs
  have hdry_abs : (dxI * ry).natAbs ≤ (2^62 - 2) * 2 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdxB.2.2 hry_abs
  have hdrx_abs : (dyI * rx).natAbs ≤ (2^62 - 2) * 2 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdyB.2.2 hrx_abs
  have hc3_eq : crossCentroid3 pa pb c0 c1 c2 =
      3 * (dxI * pyI - dyI * pxI) + dxI * ry - dyI * rx := by
    unfold crossCentroid3
    change dxI * ((c0.y + c1.y + c2.y) - 3 * pa.y) - dyI * ((c0.x + c1.x + c2.x) - 3 * pa.x) = _
    rw [hxs.1, hys.1]
    dsimp only [qx, rx, qy, ry, pxI, pyI]
    have h1 : (3 * (div3Floor c0.y c1.y c2.y).1 + (div3Floor c0.y c1.y c2.y).2) - 3 * pa.y =
        3 * ((div3Floor c0.y c1.y c2.y).1 - pa.y) + (div3Floor c0.y c1.y c2.y).2 := by
      rw [Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
    have h2 : (3 * (div3Floor c0.x c1.x c2.x).1 + (div3Floor c0.x c1.x c2.x).2) - 3 * pa.x =
        3 * ((div3Floor c0.x c1.x c2.x).1 - pa.x) + (div3Floor c0.x c1.x c2.x).2 := by
      rw [Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
    rw [h1, h2, Int.mul_add, Int.mul_add,
        ← Int.mul_assoc dxI 3, Int.mul_comm dxI 3, Int.mul_assoc 3 dxI,
        ← Int.mul_assoc dyI 3, Int.mul_comm dyI 3, Int.mul_assoc 3 dyI,
        Int.mul_sub 3]
    simp only [Int.sub_eq_add_neg, Int.neg_add]
    ac_rfl
  have hacc1_abs : (3 * (dxI * pyI - dyI * pxI) + dxI * ry).natAbs ≤
      3 * (2 * (2^62 - 2) * (2^62 - 2)) + (2^62 - 2) * 2 := by
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ hdry_abs)
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 3 hcr_abs
  have hc3_lt : (crossCentroid3 pa pb c0 c1 c2).natAbs < 2^127 - 1 := by
    rw [hc3_eq]
    exact Nat.lt_of_le_of_lt
      (Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add hacc1_abs hdrx_abs)) (by decide)
  refine ⟨hx_eq, hy_eq, hc3_lt, ?_⟩
  unfold signCrossCentroid3_128; rw [hx_eq, hy_eq]; dsimp only
  let dx := Int64.ofInt dxI; let dy := Int64.ofInt dyI
  let px := Int64.ofInt pxI; let py := Int64.ofInt pyI
  have hdx : dx.toInt = dxI := validCoord_diff_i64 hpb.1 hpa.1
  have hdy : dy.toInt = dyI := validCoord_diff_i64 hpb.2 hpa.2
  have hpx : px.toInt = pxI := validCoord_diff_i64 hqxV hpa.1
  have hpy : py.toInt = pyI := validCoord_diff_i64 hqyV hpa.2
  have hry64 : (Int64.ofInt ry).toInt = ry :=
    int64_ofInt_toInt_exact (Int.le_trans (by decide) hys.2.1)
      (Int.lt_trans hys.2.2 (by decide))
  have hrx64 : (Int64.ofInt rx).toInt = rx :=
    int64_ofInt_toInt_exact (Int.le_trans (by decide) hxs.2.1)
      (Int.lt_trans hxs.2.2 (by decide))
  have hb127 : ∀ {z : Int}, z.natAbs < 2^127 → -(2^127 : Int) < z ∧ z < (2^127 : Int) :=
    fun h => by have hb := i_bounds_of_natAbs_lt h; rwa [i_cast_pow2 127] at hb
  let t1 := multiplyInt64Portable dx py
  let t2m := multiplyInt64Portable dy px
  let t2 := negInt128Parts t2m
  let cr := addInt128Parts t1 t2
  let cr2 := addInt128Parts cr cr
  let acc0 := addInt128Parts cr2 cr
  let tryP := multiplyInt64Portable dx (Int64.ofInt ry)
  let acc1 := addInt128Parts acc0 tryP
  let trxM := multiplyInt64Portable dy (Int64.ofInt rx)
  let trx := negInt128Parts trxM
  let acc2 := addInt128Parts acc1 trx
  have ht1 : t1.toInt = dxI * pyI := by rw [multiplyInt64Portable_exact, hdx, hpy]
  have ht2m : t2m.toInt = dyI * pxI := by rw [multiplyInt64Portable_exact, hdy, hpx]
  have ht2 : t2.toInt = -(dyI * pxI) := by
    rw [negInt128Parts_exact t2m
      (ht2m.symm ▸ (hb127 (Nat.lt_of_le_of_lt ht2_abs (by decide))).1), ht2m]
  have hcr : cr.toInt = dxI * pyI - dyI * pxI := by
    have hb := hb127 (Nat.lt_of_le_of_lt hcr_abs (by decide))
    rw [Int.sub_eq_add_neg] at hb ⊢
    rw [addInt128Parts_exact t1 t2 (by rw [ht1, ht2]; exact Int.le_of_lt hb.1)
      (by rw [ht1, ht2]; exact hb.2), ht1, ht2]
  have hcr2 : cr2.toInt = 2 * (dxI * pyI - dyI * pxI) := by
    have h2 : (cr.toInt + cr.toInt).natAbs < 2^127 :=
      Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
        (by rw [hcr]; exact Nat.lt_of_le_of_lt (Nat.add_le_add hcr_abs hcr_abs) (by decide))
    have hb := hb127 h2
    rw [addInt128Parts_exact cr cr (Int.le_of_lt hb.1) hb.2, hcr,
        show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  have hacc0 : acc0.toInt = 3 * (dxI * pyI - dyI * pxI) := by
    have h3 : (cr2.toInt + cr.toInt).natAbs < 2^127 := by
      rw [hcr2, hcr, show 2 * (dxI * pyI - dyI * pxI) + (dxI * pyI - dyI * pxI) =
          3 * (dxI * pyI - dyI * pxI) by
            rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]]
      rw [Int.natAbs_mul]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hcr_abs) (by decide)
    have hb := hb127 h3
    rw [addInt128Parts_exact cr2 cr (Int.le_of_lt hb.1) hb.2, hcr2, hcr,
        show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
  have htryP : tryP.toInt = dxI * ry := by rw [multiplyInt64Portable_exact, hdx, hry64]
  have hacc1 : acc1.toInt = 3 * (dxI * pyI - dyI * pxI) + dxI * ry := by
    have hb := hb127 (Nat.lt_of_le_of_lt hacc1_abs (by decide))
    rw [addInt128Parts_exact acc0 tryP (by rw [hacc0, htryP]; exact Int.le_of_lt hb.1)
      (by rw [hacc0, htryP]; exact hb.2), hacc0, htryP]
  have htrxM : trxM.toInt = dyI * rx := by rw [multiplyInt64Portable_exact, hdy, hrx64]
  have htrx : trx.toInt = -(dyI * rx) := by
    rw [negInt128Parts_exact trxM
      (htrxM.symm ▸ (hb127 (Nat.lt_of_le_of_lt hdrx_abs (by decide))).1), htrxM]
  have hacc2 : acc2.toInt = crossCentroid3 pa pb c0 c1 c2 := by
    have hb := hb127 (Nat.lt_trans hc3_lt (by decide))
    have hsum_eq : acc1.toInt + trx.toInt = crossCentroid3 pa pb c0 c1 c2 := by
      rw [hacc1, htrx, hc3_eq, ← Int.sub_eq_add_neg]
    rw [addInt128Parts_exact acc1 trx (hsum_eq ▸ Int.le_of_lt hb.1) (hsum_eq ▸ hb.2), hsum_eq]
  change (if acc2.hi > 0 then (1 : Int) else if acc2.hi < 0 then -1
          else if acc2.lo > 0 then 1 else 0) = triSign (crossCentroid3 pa pb c0 c1 c2)
  rw [← hacc2]; unfold Int128Parts.toInt triSign
  have hlo64 : (acc2.lo.toNat : Int) < 2^64 := by
    rw [← i_cast_pow2 64]; exact Int.ofNat_lt.mpr (u64_lt_pow64 acc2.lo)
  by_cases hp : acc2.hi > 0
  · have hpi : 1 ≤ acc2.hi.toInt := Int.lt_iff_add_one_le.mp (Int64.lt_iff_toInt_lt.mp hp)
    have hpos : 0 < acc2.hi.toInt * 2^64 + (acc2.lo.toNat : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_right hpi (by decide : (0 : Int) ≤ 2^64)
      exact Int.lt_of_lt_of_le (by decide)
        (Int.le_trans hm (by simpa [Int.add_zero] using
          Int.add_le_add_left (Int.natCast_nonneg acc2.lo.toNat) _))
    rw [ite_eq_left hp, ite_eq_left hpos]
  · rw [ite_eq_right hp]
    by_cases hn : acc2.hi < 0
    · have hni : acc2.hi.toInt ≤ -1 := Int.le_sub_one_of_lt (Int64.lt_iff_toInt_lt.mp hn)
      have hneg : acc2.hi.toInt * 2^64 + (acc2.lo.toNat : Int) < 0 := by
        have hm := Int.mul_le_mul_of_nonneg_right hni (by decide : (0 : Int) ≤ 2^64)
        exact Int.lt_of_lt_of_le (Int.add_lt_add_of_le_of_lt hm hlo64) (by decide)
      rw [ite_eq_left hn, ite_eq_right (Int.not_lt.mpr (Int.le_of_lt hneg)), ite_eq_left hneg]
    · rw [ite_eq_right hn]
      have hhi0 : acc2.hi.toInt = 0 :=
        Int.le_antisymm (Int.not_lt.mp (fun h => hp (Int64.lt_iff_toInt_lt.mpr h)))
                        (Int.not_lt.mp (fun h => hn (Int64.lt_iff_toInt_lt.mpr h)))
      rw [hhi0, Int.zero_mul, Int.zero_add]
      by_cases hlp : acc2.lo > 0
      · have hlpi : (0 : Int) < (acc2.lo.toNat : Int) :=
          Int.natCast_pos.mpr (UInt64.lt_iff_toNat_lt.mp hlp)
        rw [ite_eq_left hlp, ite_eq_left hlpi]
      · have hlo0 : acc2.lo.toNat = 0 :=
          Nat.eq_zero_of_le_zero (Nat.not_lt.mp (fun h => hlp (UInt64.lt_iff_toNat_lt.mpr h)))
        rw [ite_eq_right hlp, hlo0]; rfl

end LeanQbe.T.Examples.Clipper2.Proofs
