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

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMathBig: Machine-checked bit-exact 192/256-bit
  geometry and `BigInt256` correctness proofs for `LeanQbe.T.Examples.Clipper2.Ref.CoreArith`
  (companion to `LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath`):
  - `getLineIntersectPtI64_192_correct`
  - `negInt128PartsBitwise_exact`, `addInt128To192_exact`, `area2I64_192_correct`
  - `bigInt256_*_exact`, `distSqrU128_exact`, `distSqPointSegLeOne256_iff`
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `native_decide`, zero extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact Local `Nat` / `Int` / `Rat` / `UInt64` Helpers -/

private theorem cab_lt_of_mul_add_lt {a b B C : Nat} (h : a * B + b < C * B) : a < C :=
  Nat.lt_of_not_ge fun hge =>
    Nat.not_le.mpr h (Nat.le_trans (Nat.mul_le_mul_right B hge) (Nat.le_add_right _ _))
private theorem cab_mul_add_lt {a b B C : Nat} (ha : a < C) (hb : b < B) : a * B + b < C * B := by
  have hm := Nat.mul_le_mul_right B ha; rw [Nat.succ_mul] at hm
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (a * B)) hm
private theorem n_add2_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a, Nat.add_left_comm b c, ← Nat.add_assoc a]
private theorem i_add2_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a, Int.add_left_comm b c, ← Int.add_assoc a]
private theorem i_mul2_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a, Int.mul_left_comm b c, ← Int.mul_assoc a]
private theorem r_add2_swap (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a, Rat.add_left_comm b c, ← Rat.add_assoc a]
private theorem r_mul2_swap (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a, ← Rat.mul_assoc b c, Rat.mul_comm b c, Rat.mul_assoc c b, ← Rat.mul_assoc a]
private theorem i_le_of_sub_nonpos {a b : Int} (h : a - b ≤ 0) : a ≤ b :=
  Int.sub_nonneg.mp (by rw [← Int.neg_sub]; exact Int.neg_nonneg_of_nonpos h)
private theorem i_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b :=
  Int.add_left_cancel (by rw [Int.add_comm c a, Int.add_comm c b]; exact h)
private theorem i_neg_natAbs_lt {x : Int} {B : Nat} (h : x.natAbs < B) : -(B : Int) < x := by
  have h1 : (-x : Int) ≤ (x.natAbs : Int) := by rw [← Int.natAbs_neg x]; exact Int.le_natAbs
  have h2 := Int.neg_lt_neg (Int.lt_of_le_of_lt h1 (Int.ofNat_lt.mpr h)); rwa [Int.neg_neg] at h2
private theorem ite_u64_toNat (p : Prop) [Decidable p] :
    (if p then (1 : UInt64) else 0).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]
private theorem ite_u64_le1 (p : Prop) [Decidable p] :
    (if p then (1 : UInt64) else 0).toNat ≤ 1 := by
  by_cases h : p <;> simp [h]
private theorem r_sub_mul' (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_div_neg_neg (a b : Rat) : (-a) / (-b) = a / b := by
  by_cases hb : b = 0
  · rw [hb, Rat.neg_zero, Rat.div_def, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
  · have hnb : -b ≠ 0 := fun h => hb (by rw [← Rat.neg_neg b, h, Rat.neg_zero])
    have hinv : (-b)⁻¹ = -(b⁻¹) := by
      have h1 : (-b) * -(b⁻¹) = 1 := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel _ hb]
      have h2 := congrArg ((-b)⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hnb, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [Rat.div_def, hinv, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.div_def]

public section

/-! ## 1. Exact 192-bit `GetLineIntersectPt`, `Int128Parts`, and `Area` -/

private theorem roundDiv192_axis_spec (a b : Int64) (num det : SignedInt128)
    (numInt detInt : Int) (ha : ValidCoord a.toInt) (hb : ValidCoord b.toInt)
    (hnmPos : 0 < num.magNat) (hnmLt : num.magNat < det.magNat)
    (ht : (numInt : Rat) / (detInt : Rat) = (num.magNat : Rat) / (det.magNat : Rat)) :
    let r := a + roundDivExact192 a num.lo num.hi (b - a) det.lo det.hi
    ValidCoord r.toInt ∧
    r.toInt = roundEvenRat ((a.toInt : Rat) +
      (numInt : Rat) / (detInt : Rat) * ((b.toInt - a.toInt : Int) : Rat)) := by
  have ⟨_, hdE⟩ := validCoord_sub_exact hb ha
  have hr := roundDivExact192_exact a num.lo num.hi (b - a) det.lo det.hi hnmPos hnmLt ha
    (by rw [hdE, Int.add_comm, Int.sub_add_cancel]; exact hb)
  exact ⟨hr.2.1, by rw [i64_add_toInt_of_no_ovf hr.1, hr.2.2, ht, hdE]; rfl⟩
private theorem getLineIntersect_core_spec (ln1a ln1b : PointI64)
    (det0 num0 : SignedInt128) (detInt numInt : Int)
    (hv1a : ValidI64 ln1a) (hv1b : ValidI64 ln1b)
    (hdetV : det0.toInt = detInt) (hnumV : num0.toInt = numInt)
    (hdetC : (det0.sign = -1 ∨ det0.sign = 0 ∨ det0.sign = 1) ∧ (det0.sign = 0 ↔ det0.magNat = 0))
    (hnumC : (num0.sign = -1 ∨ num0.sign = 0 ∨ num0.sign = 1) ∧ (num0.sign = 0 ↔ num0.magNat = 0)) :
    let res : Option PointI64 :=
      if det0.sign == 0 then none
      else
        let det := if det0.sign < 0 then { det0 with sign := 1 } else det0
        let num := if det0.sign < 0 then { num0 with sign := -num0.sign } else num0
        if num.sign ≤ 0 then some { ln1a with z := 0 }
        else if cmpUInt128 num.lo num.hi det.lo det.hi ≥ 0 then some { ln1b with z := 0 }
        else
          let ox := roundDivExact192 ln1a.x num.lo num.hi (ln1b.x - ln1a.x) det.lo det.hi
          let oy := roundDivExact192 ln1a.y num.lo num.hi (ln1b.y - ln1a.y) det.lo det.hi
          some { x := ln1a.x + ox, y := ln1a.y + oy, z := 0 }
    let exact : Option Point64 :=
      if detInt == 0 then none
      else
        let t : Rat := (numInt : Rat) / (detInt : Rat)
        if t ≤ 0 then some { ln1a.toPoint64 with z := 0 }
        else if t ≥ 1 then some { ln1b.toPoint64 with z := 0 }
        else
          some { x := roundEvenRat ((ln1a.x.toInt : Rat) +
                        t * ((ln1b.x.toInt - ln1a.x.toInt : Int) : Rat)),
                 y := roundEvenRat ((ln1a.y.toInt : Rat) +
                        t * ((ln1b.y.toInt - ln1a.y.toInt : Int) : Rat)), z := 0 }
    res = exact.map Point64.toPointI64 ∧ (∀ ip, res = some ip → ValidI64 ip) := by
  intro res exact
  have hpt : ∀ p : PointI64,
      ({ p.toPoint64 with z := 0 } : Point64).toPointI64 = { p with z := 0 } := fun p => by
    unfold Point64.toPointI64 PointI64.toPoint64
    rw [i64_ofInt_toInt_self, i64_ofInt_toInt_self]; rfl
  by_cases hdz : (det0.sign == 0) = true
  · have hdetZ : detInt = 0 := by
      rw [← hdetV]; unfold SignedInt128.toInt; rw [hdetC.2.mp (beq_iff_eq.mp hdz)]; simp
    rw [show res = none from ite_eq_left hdz,
        show exact = none from ite_eq_left (beq_iff_eq.mpr hdetZ), Option.map_none]
    exact ⟨rfl, fun _ h => by cases h⟩
  · have hdsNe : det0.sign ≠ 0 := fun h => hdz (beq_iff_eq.mpr h)
    have hdmPos := Nat.pos_of_ne_zero fun h => hdsNe (hdetC.2.mpr h)
    have hdetNe : detInt ≠ 0 := by
      rw [← hdetV]; unfold SignedInt128.toInt
      exact Int.mul_ne_zero hdsNe (Int.ne_of_gt (Int.natCast_pos.mpr hdmPos))
    let det := if det0.sign < 0 then { det0 with sign := 1 } else det0
    let num := if det0.sign < 0 then { num0 with sign := -num0.sign } else num0
    have hdet_pos : 0 < det.magNat := by
      dsimp only [det]; by_cases h : det0.sign < 0 <;> simp only [h, ↓reduceIte] <;> exact hdmPos
    have hnumC' : (num.sign = -1 ∨ num.sign = 0 ∨ num.sign = 1) ∧
        (num.sign = 0 ↔ num.magNat = 0) := by
      dsimp only [num]; by_cases h : det0.sign < 0
      · rw [ite_eq_left h]; dsimp only
        refine ⟨by rcases hnumC.1 with h1 | h1 | h1 <;> rw [h1] <;> decide, ?_⟩
        unfold SignedInt128.magNat at hnumC ⊢
        exact ⟨fun hz => hnumC.2.mp (by rw [← Int.neg_neg num0.sign, hz]; rfl),
          fun hz => by rw [hnumC.2.mpr hz]; rfl⟩
      · rw [ite_eq_right h]; exact hnumC
    have ht_eq : (numInt : Rat) / (detInt : Rat) =
        (num.toInt : Rat) / ((det.magNat : Int) : Rat) := by
      dsimp only [det, num]; by_cases hneg : det0.sign < 0
      · have hds : det0.sign = -1 := hdetC.1.elim id fun h => h.elim (fun h => absurd h hdsNe)
          fun h => absurd (h ▸ hneg) (by decide)
        rw [ite_eq_left hneg, ite_eq_left hneg]
        have hdE : ((({ det0 with sign := 1 } : SignedInt128).magNat : Int)) = -detInt := by
          rw [← hdetV]; unfold SignedInt128.toInt SignedInt128.magNat
          dsimp only; rw [hds, Int.neg_mul, Int.one_mul, Int.neg_neg]
        have hnE : ({ num0 with sign := -num0.sign } : SignedInt128).toInt = -numInt := by
          rw [← hnumV]; unfold SignedInt128.toInt SignedInt128.magNat; simp [Int.neg_mul]
        rw [hdE, hnE, Rat.intCast_neg, Rat.intCast_neg, r_div_neg_neg]
      · have hds : det0.sign = 1 := hdetC.1.elim
          (fun h => absurd (h ▸ (by decide : (-1 : Int) < 0)) hneg)
          fun h => h.elim (fun h => absurd h hdsNe) id
        rw [ite_eq_right hneg, ite_eq_right hneg, ← hdetV, ← hnumV]
        unfold SignedInt128.toInt; rw [hds, Int.one_mul]
    let t : Rat := (numInt : Rat) / (detInt : Rat)
    have hle0_iff : num.sign ≤ 0 ↔ t ≤ 0 := by
      dsimp only [t]; rw [ht_eq, show (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) from
        (r_div_one 0).symm, rat_le_iff_int' (Int.natCast_pos.mpr hdet_pos) (by decide),
        Int.mul_one, Int.zero_mul]; unfold SignedInt128.toInt
      rcases hnumC'.1 with h | h | h
      · rw [h, Int.neg_mul, Int.one_mul]
        exact ⟨fun _ => Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), fun _ => by decide⟩
      · rw [h]; simp
      · have hpos := Int.natCast_pos.mpr
          (Nat.pos_of_ne_zero fun hm => absurd (h ▸ hnumC'.2.mpr hm) (by decide))
        rw [h, Int.one_mul]
        exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 (Int.not_le.mpr hpos)⟩
    by_cases hle0 : num.sign ≤ 0
    · rw [show res = some { ln1a with z := 0 } by
            dsimp only [res]; rw [ite_eq_right hdz]; exact ite_eq_left hle0,
          show exact = some { ln1a.toPoint64 with z := 0 } by
            dsimp only [exact]; rw [beq_false_of_ne hdetNe, ite_eq_right Bool.false_ne_true]
            exact ite_eq_left (hle0_iff.mp hle0),
          Option.map_some, hpt]
      exact ⟨rfl, fun _ hip => by cases hip; exact hv1a⟩
    · have hns1 : num.sign = 1 := hnumC'.1.elim
        (fun h => absurd (h ▸ (by decide : (-1 : Int) ≤ 0)) hle0)
        fun h => h.elim (fun h => absurd (h ▸ Int.le_refl 0) hle0) id
      have hnmPos := Nat.pos_of_ne_zero fun h => absurd (hns1 ▸ hnumC'.2.mpr h) (by decide)
      have hnumI : num.toInt = (num.magNat : Int) := by
        unfold SignedInt128.toInt; rw [hns1, Int.one_mul]
      have hcmp := cmpUInt128_eq_triSign_mag num det
      have hge1_iff : cmpUInt128 num.lo num.hi det.lo det.hi ≥ 0 ↔ t ≥ 1 := by
        dsimp only [t]; rw [ht_eq, ge_iff_le, ge_iff_le,
            show (1 : Rat) = ((1 : Int) : Rat) / ((1 : Int) : Rat) from (r_div_one 1).symm,
            hnumI, rat_le_iff_int' (by decide) (Int.natCast_pos.mpr hdet_pos),
            Int.one_mul, Int.mul_one, hcmp, triSign_ge_zero_iff, Int.sub_nonneg]
      by_cases hge1 : cmpUInt128 num.lo num.hi det.lo det.hi ≥ 0
      · rw [show res = some { ln1b with z := 0 } by
              dsimp only [res]; rw [ite_eq_right hdz, ite_eq_right hle0]; exact ite_eq_left hge1,
            show exact = some { ln1b.toPoint64 with z := 0 } by
              dsimp only [exact]; rw [beq_false_of_ne hdetNe, ite_eq_right Bool.false_ne_true,
                ite_eq_right fun h => hle0 (hle0_iff.mpr h)]; exact ite_eq_left (hge1_iff.mp hge1),
            Option.map_some, hpt]
        exact ⟨rfl, fun _ hip => by cases hip; exact hv1b⟩
      · have hnmLt : num.magNat < det.magNat := by
          rw [ge_iff_le, hcmp, triSign_ge_zero_iff, Int.sub_nonneg, Int.ofNat_le] at hge1
          exact Nat.not_le.mp hge1
        have htR : (numInt : Rat) / (detInt : Rat) = (num.magNat : Rat) / (det.magNat : Rat) := by
          rw [ht_eq, hnumI]; rfl
        have ⟨hvx, hxE⟩ := roundDiv192_axis_spec ln1a.x ln1b.x num det numInt detInt
          hv1a.1 hv1b.1 hnmPos hnmLt htR
        have ⟨hvy, hyE⟩ := roundDiv192_axis_spec ln1a.y ln1b.y num det numInt detInt
          hv1a.2 hv1b.2 hnmPos hnmLt htR
        have hr : res = some {
            x := ln1a.x + roundDivExact192 ln1a.x num.lo num.hi (ln1b.x - ln1a.x) det.lo det.hi,
            y := ln1a.y + roundDivExact192 ln1a.y num.lo num.hi (ln1b.y - ln1a.y) det.lo det.hi,
            z := 0 } := by
          dsimp only [res]; rw [ite_eq_right hdz, ite_eq_right hle0, ite_eq_right hge1]
        have he : exact = some {
            x := roundEvenRat ((ln1a.x.toInt : Rat) +
                   t * ((ln1b.x.toInt - ln1a.x.toInt : Int) : Rat)),
            y := roundEvenRat ((ln1a.y.toInt : Rat) +
                   t * ((ln1b.y.toInt - ln1a.y.toInt : Int) : Rat)), z := 0 } := by
          dsimp only [exact]
          rw [beq_false_of_ne hdetNe, ite_eq_right Bool.false_ne_true,
              ite_eq_right fun h => hle0 (hle0_iff.mpr h),
              ite_eq_right fun h => hge1 (hge1_iff.mpr h)]
        rw [hr, he, Option.map_some]
        refine ⟨?_, fun _ hip => by cases hip; exact ⟨hvx, hvy⟩⟩
        unfold Point64.toPointI64; congr 1
        rw [← hxE, ← hyE, i64_ofInt_toInt_self, i64_ofInt_toInt_self]; rfl

/--
  `getLineIntersectPtI64_192` is 100% bit-exact against `getLineIntersectPtExact` across ALL
  `ValidI64` inputs (`±MAX_COORD`), with zero `Int64`/`Int128` overflow, and preserves `ValidI64`.
-/
theorem getLineIntersectPtI64_192_correct (s1a s1b s2a s2b : PointI64)
    (h1a : ValidI64 s1a) (h1b : ValidI64 s1b) (h2a : ValidI64 s2a) (h2b : ValidI64 s2b) :
    getLineIntersectPtI64_192 s1a s1b s2a s2b =
      (getLineIntersectPtExact s1a.toPoint64 s1b.toPoint64 s2a.toPoint64 s2b.toPoint64).map
        Point64.toPointI64 ∧
    (∀ ip, getLineIntersectPtI64_192 s1a s1b s2a s2b = some ip → ValidI64 ip) := by
  have hc1 := canonicalizeSegI64_spec s1a s1b h1a h1b
  have hc2 := canonicalizeSegI64_spec s2a s2b h2a h2b
  unfold getLineIntersectPtI64_192 getLineIntersectPtExact
  rcases hseg1 : canonicalizeSegI64 s1a s1b with ⟨ln1a, ln1b⟩
  rcases hseg2 : canonicalizeSegI64 s2a s2b with ⟨ln2a, ln2b⟩
  rw [hseg1] at hc1; rw [hseg2] at hc2
  rcases hc1 with ⟨hv1a, hv1b, heq1⟩; rcases hc2 with ⟨hv2a, hv2b, heq2⟩
  rw [← heq1, ← heq2]; dsimp only [PointI64.toPoint64]
  have hd := cross2_signed128_exact hv1b.2 hv1a.2 hv2b.1 hv2a.1 hv2b.2 hv2a.2 hv1b.1 hv1a.1
  have hn := cross2_signed128_exact hv1a.1 hv2a.1 hv2b.2 hv2a.2 hv1a.2 hv2a.2 hv2b.1 hv2a.1
  exact getLineIntersect_core_spec ln1a ln1b _ _ _ _ hv1a hv1b hd.1 hn.1 hd.2.2 hn.2.2
private theorem u64_toInt64_of_congr (w : UInt64) (z : Int)
    (hlo : -(2^63 : Int) ≤ z) (hhi : z < 2^63)
    (hc : (w.toNat : Int) = z ∨ (w.toNat : Int) = z + 2^64) : w.toInt64.toInt = z := by
  rw [uint64_toInt64_toInt]
  rcases hc with h | h
  · rw [ite_eq_left (Int.ofNat_lt.mp (by rw [h, i_cast_pow2 63]; exact hhi)), h]
  · have hge : 2^63 ≤ w.toNat := Int.ofNat_le.mp (by
      rw [h, i_cast_pow2 63]
      exact Int.le_trans (by decide) (Int.add_le_add_right hlo (2^64 : Int)))
    rw [ite_eq_right (Nat.not_lt.mpr hge), h, Int.add_sub_cancel]
private theorem u64_not_add_to_i64 (a : Int64) (k : Nat) (hk : k ≤ 1)
    (hgt : k = 1 → -(2^63 : Int) < a.toInt) :
    ((~~~ a.toUInt64) + (UInt64.ofNat k)).toInt64.toInt = -a.toInt - (1 - (k : Int)) := by
  have hhiLo := a.le_toInt; have hhiHi := a.toInt_lt; have huhi := int64_toUInt64_toNat a
  have huLt := u64_lt_pow64 a.toUInt64
  have hlo : -(2^63 : Int) ≤ -a.toInt - (1 - (k : Int)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have h1 := Int.neg_le_neg (Int.lt_iff_add_one_le.mp hhiHi)
      rw [Int.neg_add] at h1; rw [Int.natCast_zero, Int.sub_zero, Int.sub_eq_add_neg]; exact h1
    · rw [Int.natCast_one, Int.sub_self, Int.sub_zero]; exact Int.le_of_lt (Int.neg_lt_neg hhiHi)
  have hhi : -a.toInt - (1 - (k : Int)) < 2^63 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have h1 := Int.neg_le_neg hhiLo; rw [Int.neg_neg] at h1
      rw [Int.natCast_zero, Int.sub_zero, Int.sub_eq_add_neg]
      exact Int.lt_of_le_of_lt (Int.add_le_add_right h1 (-1 : Int)) (by decide)
    · rw [Int.natCast_one, Int.sub_self, Int.sub_zero]
      have h1 := Int.neg_lt_neg (hgt rfl); rwa [Int.neg_neg] at h1
  apply u64_toInt64_of_congr _ _ hlo hhi
  rw [UInt64.toNat_add, show (~~~ a.toUInt64).toNat = 2^64 - 1 - a.toUInt64.toNat from
        BitVec.toNat_not,
      show (UInt64.ofNat k).toNat = k by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))]
  have hcast : ∀ hlt : 2^64 - 1 - a.toUInt64.toNat + k < 2^64,
      (((2^64 - 1 - a.toUInt64.toNat + k) % 2^64 : Nat) : Int) =
        2^64 - (a.toUInt64.toNat : Int) - (1 - (k : Int)) := fun hlt => by
    rw [Nat.mod_eq_of_lt hlt, Int.natCast_add, Int.ofNat_sub (Nat.le_sub_one_of_lt huLt),
        Int.ofNat_sub (by decide : 1 ≤ 2^64), i_cast_pow2 64, Int.natCast_one]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc (2^64 : Int) (-1 : Int), Int.add_assoc (2^64 : Int),
        Int.add_comm (-1 : Int) (-(a.toUInt64.toNat : Int)),
        Int.add_assoc (-(a.toUInt64.toNat : Int)), ← Int.add_assoc (2^64 : Int)]
  by_cases hneg : a.toInt < 0
  · rw [ite_eq_left hneg] at huhi
    have hge1 : 1 ≤ a.toUInt64.toNat := Int.ofNat_le.mp (by
      rw [huhi]; exact Int.le_trans (by decide) (Int.add_le_add_right hhiLo (2^64 : Int)))
    have hlt : 2^64 - 1 - a.toUInt64.toNat + k < 2^64 := by
      have h1 := Nat.add_le_add_left hk (2^64 - a.toUInt64.toNat - 1)
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt huLt)] at h1; rw [Nat.sub_right_comm]
      exact Nat.lt_of_le_of_lt h1 (Nat.sub_lt (Nat.two_pow_pos 64) hge1)
    left; rw [hcast hlt, huhi]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_comm (-a.toInt), ← Int.add_assoc (2^64 : Int), Int.add_right_neg, Int.zero_add]
  · rw [ite_eq_right hneg] at huhi
    by_cases hwrap : a.toUInt64.toNat = 0 ∧ k = 1
    · left; rcases hwrap with ⟨hu0, rfl⟩; rw [hu0] at huhi ⊢; rw [← huhi]; rfl
    · have hlt : 2^64 - 1 - a.toUInt64.toNat + k < 2^64 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
        · rw [Nat.add_zero]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
        · rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt huLt)]
          exact Nat.sub_lt (Nat.two_pow_pos 64) (Nat.pos_of_ne_zero fun h0 => hwrap ⟨h0, rfl⟩)
      right; rw [hcast hlt, huhi]; simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_comm (2^64 : Int) (-a.toInt), Int.add_right_comm (-a.toInt) (2^64 : Int)]

/-- `negInt128PartsBitwise` is bit-exact for all `Int128Parts` strictly above `-2^127`. -/
theorem negInt128PartsBitwise_exact (p : Int128Parts) (hno : p.toInt > -(2^127 : Int)) :
    (negInt128PartsBitwise p).toInt = -p.toInt := by
  unfold negInt128PartsBitwise; unfold Int128Parts.toInt at hno ⊢
  have hloLt := u64_lt_pow64 p.lo
  have hnegLo : ((~~~ p.lo) + 1).toNat = (2^64 - p.lo.toNat) % 2^64 := by
    rw [UInt64.toNat_add, show (~~~ p.lo).toNat = 2^64 - 1 - p.lo.toNat from BitVec.toNat_not,
        show (1 : UInt64).toNat = 1 from rfl]
    congr 1; rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hloLt)]
  by_cases hlo0 : p.lo.toNat = 0
  · have hnl0 : (~~~ p.lo) + 1 = 0 := UInt64.toNat_inj.mp (by rw [hnegLo, hlo0]; rfl)
    dsimp only
    rw [beq_iff_eq.mpr hnl0, ite_eq_left rfl, hnl0, show (0 : UInt64).toNat = 0 from rfl, hlo0,
      Int.natCast_zero, Int.add_zero, Int.add_zero]
    have hhiGt : -(2^63 : Int) < p.hi.toInt := by
      rw [hlo0, Int.natCast_zero, Int.add_zero,
          show -(2^127 : Int) = (-(2^63 : Int)) * 2^64 by decide] at hno
      exact Int.lt_of_not_ge fun hle =>
        Int.not_le.mpr hno (Int.mul_le_mul_of_nonneg_right hle (by decide))
    have h1 := u64_not_add_to_i64 p.hi 1 (Nat.le_refl 1) (fun _ => hhiGt)
    rw [Int.natCast_one, Int.sub_self, Int.sub_zero] at h1
    change ((~~~ p.hi.toUInt64) + UInt64.ofNat 1).toInt64.toInt * 2^64 = -(p.hi.toInt * 2^64)
    rw [h1, Int.neg_mul]
  · have hnlPos : ((~~~ p.lo) + 1).toNat = 2^64 - p.lo.toNat := by
      rw [hnegLo]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 64) (Nat.pos_of_ne_zero hlo0))
    have hnlNe : ((~~~ p.lo) + 1 == 0) = false := beq_false_of_ne fun h =>
      Nat.ne_of_gt (Nat.sub_pos_of_lt hloLt)
        (by have h1 := congrArg UInt64.toNat h; rwa [hnlPos] at h1)
    dsimp only; rw [hnlNe, ite_eq_right Bool.false_ne_true]
    have h0 := u64_not_add_to_i64 p.hi 0 (Nat.zero_le 1) (fun h => absurd h (by decide))
    rw [Int.natCast_zero, Int.sub_zero] at h0
    change ((~~~ p.hi.toUInt64) + UInt64.ofNat 0).toInt64.toInt * 2^64 +
      (((~~~ p.lo) + 1).toNat : Int) = _
    rw [h0, hnlPos, Int.ofNat_sub (Nat.le_of_lt hloLt), i_cast_pow2 64, Int.sub_mul,
        Int.one_mul, Int.neg_mul, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc (-(p.hi.toInt * 2^64)), ← Int.add_assoc (-(2^64 : Int)),
        Int.add_left_neg, Int.zero_add]
private theorem limbs3_add_int_eq {s2 s1 s0 hi lo hiu sx c0 c1a c1b m1 s1' s0' B : Int}
    (hc0 : s0' + c0 * B = s0 + lo) (hc1a : m1 + c1a * B = s1 + hiu)
    (hc1b : s1' + c1b * B = m1 + c0) (hhi : hiu + sx * B = hi) :
    (s2 + sx + (c1a + c1b)) * (B * B) + s1' * B + s0' =
      (s2 * (B * B) + s1 * B + s0) + (hi * B + lo) := by
  have p1 : (s2 + sx + (c1a + c1b)) * (B * B) + s1' * B =
      (s2 + sx + c1a) * (B * B) + (s1' + c1b * B) * B := by
    rw [Int.add_mul (s2 + sx), Int.add_mul c1a c1b, Int.add_mul s1', ← Int.mul_assoc c1b B B,
        ← Int.add_assoc ((s2 + sx) * (B * B)), ← Int.add_mul (s2 + sx) c1a,
        Int.add_assoc ((s2 + sx + c1a) * (B * B)), Int.add_comm (c1b * B * B) (s1' * B)]
  have p2 : (s2 + sx + c1a) * (B * B) + (m1 + c0) * B + s0' =
      (s2 + sx) * (B * B) + (m1 + c1a * B) * B + (s0' + c0 * B) := by
    rw [Int.add_mul (s2 + sx) c1a, Int.add_mul m1 c0, Int.add_mul m1 (c1a * B),
        ← Int.mul_assoc c1a B B, Int.add_assoc ((s2 + sx) * (B * B)),
        ← Int.add_assoc (c1a * B * B), Int.add_comm (c1a * B * B) (m1 * B),
        ← Int.add_assoc ((s2 + sx) * (B * B)), Int.add_assoc ((s2 + sx) * (B * B) + _),
        Int.add_comm (c0 * B) s0']
  rw [p1, hc1b, p2, hc1a, hc0, Int.add_mul s2 sx, Int.add_mul s1 hiu,
      ← Int.mul_assoc sx B B, Int.add_assoc (s2 * (B * B)),
      Int.add_left_comm (sx * B * B) (s1 * B), ← Int.add_assoc (s2 * (B * B)),
      Int.add_comm (sx * B * B) (hiu * B), ← Int.add_mul hiu (sx * B), hhi,
      i_add2_swap (s2 * (B * B) + s1 * B) (hi * B) s0 lo]

/-- `addInt128To192` is bit-exact with zero `Int64` overflow when `s2 + sext` has carry headroom. -/
theorem addInt128To192_exact (acc : Int192Acc) (lo : UInt64) (hi : Int64)
    (hno : -(2^63 : Int) ≤ acc.s2.toInt + (if hi < 0 then -1 else 0) ∧
           acc.s2.toInt + (if hi < 0 then -1 else 0) + 2 < 2^63) :
    (addInt128To192 acc lo hi).toInt = acc.toInt + (Int128Parts.mk hi lo).toInt := by
  unfold addInt128To192 Int192Acc.toInt Int128Parts.toInt; dsimp only
  let c0 : UInt64 := if acc.s0 + lo < acc.s0 then 1 else 0
  let c1a : UInt64 := if acc.s1 + hi.toUInt64 < acc.s1 then 1 else 0
  let c1b : UInt64 := if acc.s1 + hi.toUInt64 + c0 < acc.s1 + hi.toUInt64 then 1 else 0
  have hsumLe2 : c1a.toNat + c1b.toNat ≤ 2 := Nat.add_le_add (ite_u64_le1 _) (ite_u64_le1 _)
  have hcarry : (c1a + c1b).toInt64.toInt = (c1a.toNat : Int) + (c1b.toNat : Int) := by
    have hlt63 : c1a.toNat + c1b.toNat < 2^63 := Nat.lt_of_le_of_lt hsumLe2 (by decide)
    rw [uint64_toInt64_toInt, u64_add_no_carry (Nat.lt_trans hlt63 (by decide)),
        ite_eq_left hlt63, Int.natCast_add]
  have hsext : (if hi < 0 then (-1 : Int64) else 0).toInt = if hi < 0 then -1 else 0 := by
    by_cases h : hi < 0 <;> simp [h]
  have hno1 : noInt64AddOverflow acc.s2 (if hi < 0 then (-1 : Int64) else 0) := by
    unfold noInt64AddOverflow; rw [hsext]
    exact ⟨hno.1, Int.lt_of_le_of_lt
      (by simpa [Int.add_zero] using Int.add_le_add_left (by decide : (0 : Int) ≤ 2) _) hno.2⟩
  have hno2 : noInt64AddOverflow (acc.s2 + if hi < 0 then (-1 : Int64) else 0)
      (c1a + c1b).toInt64 := by
    unfold noInt64AddOverflow; rw [i64_add_toInt_of_no_ovf hno1, hsext, hcarry]
    have hnn : (0 : Int) ≤ (c1a.toNat : Int) + (c1b.toNat : Int) :=
      Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hle2 : (c1a.toNat : Int) + (c1b.toNat : Int) ≤ 2 := by
      rw [← Int.natCast_add]; exact Int.ofNat_le.mpr hsumLe2
    exact ⟨Int.le_trans hno.1 (by simpa [Int.add_zero] using Int.add_le_add_left hnn _),
           Int.lt_of_le_of_lt (Int.add_le_add_left hle2 _) hno.2⟩
  have huhiI : (hi.toUInt64.toNat : Int) + (if hi < 0 then -1 else 0) * (2^64 : Int) =
      hi.toInt := by
    have huhi := int64_toUInt64_toNat hi
    by_cases hlt : hi < 0
    · rw [ite_eq_left ((i64_lt_zero_iff hi).mp hlt)] at huhi
      rw [ite_eq_left hlt, huhi, Int.neg_mul, Int.one_mul, Int.add_neg_cancel_right]
    · rw [ite_eq_right (fun h => hlt ((i64_lt_zero_iff hi).mpr h))] at huhi
      rw [ite_eq_right hlt, huhi, Int.zero_mul, Int.add_zero]
  have htoI : ∀ {x y z w : Nat}, x + y * 2^64 = z + w →
      (x : Int) + (y : Int) * 2^64 = (z : Int) + (w : Int) := fun h => by
    simpa only [Int.natCast_add, Int.natCast_mul, i_cast_pow2 64] using
      congrArg (fun n : Nat => (n : Int)) h
  change (acc.s2 + (if hi < 0 then (-1 : Int64) else 0) + (c1a + c1b).toInt64).toInt *
      (2^128 : Int) + ((acc.s1 + hi.toUInt64 + c0).toNat : Int) * (2^64 : Int) +
      ((acc.s0 + lo).toNat : Int) = _
  rw [i64_add_toInt_of_no_ovf hno2, i64_add_toInt_of_no_ovf hno1, hsext, hcarry,
      show (2^128 : Int) = 2^64 * 2^64 by decide]
  exact limbs3_add_int_eq
    (htoI ((ite_u64_toNat (acc.s0 + lo < acc.s0)).symm ▸ u64_add_carry acc.s0 lo))
    (htoI ((ite_u64_toNat (acc.s1 + hi.toUInt64 < acc.s1)).symm ▸ u64_add_carry acc.s1 hi.toUInt64))
    (htoI ((ite_u64_toNat (acc.s1 + hi.toUInt64 + c0 < acc.s1 + hi.toUInt64)).symm ▸
      u64_add_carry (acc.s1 + hi.toUInt64) c0)) huhiI
private theorem int192Acc_empty_toInt : ({} : Int192Acc).toInt = 0 := by
  unfold Int192Acc.toInt; have h0i : (0 : Int64).toInt = 0 := rfl; simp [h0i]
private theorem int192Acc_s2_headroom (a : Int192Acc) (h : Int64) (hb : a.toInt.natAbs < 2^185) :
    -(2^63 : Int) ≤ a.s2.toInt + (if h < 0 then -1 else 0) ∧
    a.s2.toInt + (if h < 0 then -1 else 0) + 2 < 2^63 := by
  unfold Int192Acc.toInt at hb
  have hrem_nn : (0 : Int) ≤ (a.s1.toNat : Int) * 2^64 + (a.s0.toNat : Int) :=
    Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by decide)) (Int.natCast_nonneg _)
  have hrem_lt : (a.s1.toNat : Int) * 2^64 + (a.s0.toNat : Int) < 2^128 := by
    have h2 := Int.ofNat_lt.mpr (cab_mul_add_lt (u64_lt_pow64 a.s1) (u64_lt_pow64 a.s0))
    simpa only [Int.natCast_add, Int.natCast_mul, i_cast_pow2 64,
      show (2^64 : Int) * 2^64 = 2^128 by decide] using h2
  have h185 : (2^57 : Int) * 2^128 = 2^185 := by decide
  have hs2Lo : -(2^57 : Int) ≤ a.s2.toInt := Int.not_lt.mp fun hlt => by
    have hle : a.s2.toInt ≤ -(2^57 : Int) - 1 := by
      have h2 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) (-1 : Int)
      rwa [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h2
    have hm := Int.mul_le_mul_of_nonneg_right hle (by decide : (0 : Int) ≤ 2^128)
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, h185] at hm
    have hsum := Int.add_lt_add_of_le_of_lt hm hrem_lt
    rw [Int.sub_add_cancel, ← Int.add_assoc] at hsum
    exact Int.not_le.mpr (i_cast_pow2 185 ▸ i_neg_natAbs_lt hb) (Int.le_of_lt hsum)
  have hs2Hi : a.s2.toInt < 2^57 := Int.lt_of_not_ge fun hge => by
    have hm := Int.mul_le_mul_of_nonneg_right hge (by decide : (0 : Int) ≤ 2^128); rw [h185] at hm
    have hsum := Int.add_le_add hm hrem_nn; rw [Int.add_zero, ← Int.add_assoc] at hsum
    exact Int.not_le.mpr (Int.lt_of_le_of_lt Int.le_natAbs (i_cast_pow2 185 ▸ Int.ofNat_lt.mpr hb))
      hsum
  have hsx : (-1 : Int) ≤ (if h < 0 then -1 else 0) ∧ (if h < 0 then -1 else 0) ≤ 0 := by
    by_cases hc : h < 0 <;> simp [hc]
  exact ⟨Int.le_trans (by decide) (Int.add_le_add hs2Lo hsx.1),
         Int.lt_trans (Int.add_lt_add_right (Int.add_lt_add_of_lt_of_le hs2Hi hsx.2) 2) (by decide)⟩
private def shiftedArea2Pref (path : Path64) (m : Nat) : Int :=
  let ox := path[0]!.x; let oy := path[0]!.y
  (List.range m).foldl (fun acc k =>
    acc + ((path[k + 1]!.x - ox) * (path[k + 2]!.y - oy) -
           (path[k + 1]!.y - oy) * (path[k + 2]!.x - ox))) 0
private theorem shifted_cross_step (ox oy px py cx cy : Int) :
    ((px - ox) * (cy - oy) - (py - oy) * (cx - ox)) =
      (px * cy - py * cx) + (cx * oy - cy * ox) - (px * oy - py * ox) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_comm ox cy, Int.mul_comm oy cx, Int.mul_comm oy ox]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [i_add2_swap (px * cy + -(px * oy)) (-(cy * ox) + ox * oy)
                  (-(py * cx) + py * ox) (cx * oy + -(ox * oy)),
      i_add2_swap (px * cy) (-(px * oy)) (-(py * cx)) (py * ox),
      i_add2_swap (-(cy * ox)) (ox * oy) (cx * oy) (-(ox * oy)),
      Int.add_right_neg, Int.add_zero, Int.add_comm (-(cy * ox)) (cx * oy),
      Int.add_assoc (px * cy + -(py * cx)),
      Int.add_comm (-(px * oy) + py * ox) (cx * oy + -(cy * ox)), ← Int.add_assoc]
private theorem shiftedArea2Pref_sub_shoelace (path : Path64) (hn : 3 ≤ path.size) :
    ∀ m, m ≤ path.size - 2 →
      shiftedArea2Pref path m +
        (path[path.size - 1]!.x * path[0]!.y - path[path.size - 1]!.y * path[0]!.x) =
      (List.range (m + 2)).foldl (fun acc i =>
        let prev := path[(i + path.size - 1) % path.size]!; let curr := path[i]!
        acc + (prev.x * curr.y - prev.y * curr.x)) 0 +
      (path[m + 1]!.x * path[0]!.y - path[m + 1]!.y * path[0]!.x) := by
  intro m; induction m with
  | zero =>
    intro _; unfold shiftedArea2Pref
    have hm0 : (0 + path.size - 1) % path.size = path.size - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) Nat.zero_lt_one)
    have hm1 : (1 + path.size - 1) % path.size = 0 := by
      rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.mod_self]
    simp only [List.range_zero, List.foldl_nil, show List.range 2 = [0, 1] by rfl,
      List.foldl_cons, hm0, hm1, Int.zero_add]
    have hanti : (path[0]!.x * path[1]!.y - path[0]!.y * path[1]!.x) +
        (path[1]!.x * path[0]!.y - path[1]!.y * path[0]!.x) = 0 := by
      rw [Int.mul_comm path[1]!.x path[0]!.y, Int.mul_comm path[1]!.y path[0]!.x,
          Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm (path[0]!.y * path[1]!.x),
          i_add2_swap, Int.add_right_neg, Int.add_left_neg, Int.add_zero]
    rw [Int.add_assoc, hanti, Int.add_zero]
  | succ k ih =>
    intro hle; have hk := ih (Nat.le_trans (Nat.le_succ k) hle)
    have hs : shiftedArea2Pref path (k + 1) = shiftedArea2Pref path k +
        ((path[k + 1]!.x - path[0]!.x) * (path[k + 2]!.y - path[0]!.y) -
         (path[k + 1]!.y - path[0]!.y) * (path[k + 2]!.x - path[0]!.x)) := by
      unfold shiftedArea2Pref; rw [List.range_succ, List.foldl_append]; rfl
    have hk1_lt : k + 1 < path.size := by
      have h1 := Nat.add_le_add_right hle 2
      rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hn)] at h1
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (k + 1))) h1
    have hmod : (k + 2 + path.size - 1) % path.size = k + 1 := by
      rw [show k + 2 + path.size - 1 = path.size + (k + 1) by
            rw [Nat.add_comm (k + 2), show k + 2 = (k + 1) + 1 from rfl, ← Nat.add_assoc,
                Nat.add_sub_cancel],
          Nat.add_mod_left, Nat.mod_eq_of_lt hk1_lt]
    rw [hs, show k + 1 + 2 = (k + 2) + 1 from rfl, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, hmod]
    rw [Int.add_right_comm (shiftedArea2Pref path k), hk,
        shifted_cross_step path[0]!.x path[0]!.y path[k + 1]!.x path[k + 1]!.y
          path[k + 2]!.x path[k + 2]!.y,
        Int.add_assoc, Int.add_comm (path[k + 1]!.x * path[0]!.y - path[k + 1]!.y * path[0]!.x),
        Int.sub_add_cancel, Int.add_assoc]
private theorem area2_step_exact (acc0 : Int192Acc) (p0 pi pj : PointI64) (k : Nat)
    (hv0 : ValidI64 p0) (hvi : ValidI64 pi) (hvj : ValidI64 pj)
    (hbd : acc0.toInt.natAbs ≤ k * 2^125) (hk : k + 1 < 2^60) :
    let p1 := multiplyInt64Portable (pi.x - p0.x) (pj.y - p0.y)
    let p2 := multiplyInt64Portable (pi.y - p0.y) (pj.x - p0.x)
    let np2 := negInt128PartsBitwise p2
    let acc2 := addInt128To192 (addInt128To192 acc0 p1.lo p1.hi) np2.lo np2.hi
    acc2.toInt = acc0.toInt +
      ((pi.x.toInt - p0.x.toInt) * (pj.y.toInt - p0.y.toInt) -
       (pi.y.toInt - p0.y.toInt) * (pj.x.toInt - p0.x.toInt)) ∧
    acc2.toInt.natAbs ≤ (k + 1) * 2^125 := by
  let p1 := multiplyInt64Portable (pi.x - p0.x) (pj.y - p0.y)
  let p2 := multiplyInt64Portable (pi.y - p0.y) (pj.x - p0.x)
  let np2 := negInt128PartsBitwise p2; let acc1 := addInt128To192 acc0 p1.lo p1.hi
  have hp1 := multiplyInt64Portable_exact (pi.x - p0.x) (pj.y - p0.y)
  have hp2 := multiplyInt64Portable_exact (pi.y - p0.y) (pj.x - p0.x)
  have hp1Lt : p1.toInt.natAbs < 2^124 := by
    rw [hp1, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt hvi.1 hv0.1)
      (validCoord_sub_natAbs_lt hvj.2 hv0.2)
  have hp2Lt : p2.toInt.natAbs < 2^124 := by
    rw [hp2, Int.natAbs_mul]
    exact mul_natAbs_lt_pow124 (validCoord_sub_natAbs_lt hvi.2 hv0.2)
      (validCoord_sub_natAbs_lt hvj.1 hv0.1)
  have hnp2 : np2.toInt = -p2.toInt := negInt128PartsBitwise_exact p2
    (i_cast_pow2 127 ▸ i_neg_natAbs_lt
      (Nat.lt_trans hp2Lt (Nat.pow_lt_pow_right (by decide) (show 124 < 127 by decide))))
  have hk1_lt : (k + 1) * 2^125 < 2^185 := by
    have := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos 125); rwa [← Nat.pow_add] at this
  have hacc1 : acc1.toInt = acc0.toInt + p1.toInt := addInt128To192_exact acc0 p1.lo p1.hi
    (int192Acc_s2_headroom acc0 p1.hi (Nat.lt_of_le_of_lt hbd
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.two_pow_pos 125))
        hk1_lt)))
  have hacc1_lt : acc1.toInt.natAbs < 2^185 := by
    rw [hacc1]
    have h1 := Nat.le_trans (Int.natAbs_add_le acc0.toInt p1.toInt)
      (Nat.add_le_add hbd (Nat.le_of_lt
        (Nat.lt_trans hp1Lt (Nat.pow_lt_pow_right (by decide) (show 124 < 125 by decide)))))
    rw [← Nat.succ_mul] at h1; exact Nat.lt_of_le_of_lt h1 hk1_lt
  have hacc2 : (addInt128To192 acc1 np2.lo np2.hi).toInt = acc1.toInt + np2.toInt :=
    addInt128To192_exact acc1 np2.lo np2.hi (int192Acc_s2_headroom acc1 np2.hi hacc1_lt)
  change (addInt128To192 acc1 np2.lo np2.hi).toInt = _ ∧
    (addInt128To192 acc1 np2.lo np2.hi).toInt.natAbs ≤ _
  rw [hacc2, hacc1, hnp2]
  refine ⟨?_, ?_⟩
  · rw [hp1, hp2, (validCoord_sub_exact hvi.1 hv0.1).2, (validCoord_sub_exact hvi.2 hv0.2).2,
        (validCoord_sub_exact hvj.1 hv0.1).2, (validCoord_sub_exact hvj.2 hv0.2).2,
        Int.add_assoc, ← Int.sub_eq_add_neg]
  · have h1 := Nat.le_trans (Int.natAbs_add_le (acc0.toInt + p1.toInt) (-p2.toInt))
      (Nat.add_le_add (Int.natAbs_add_le acc0.toInt p1.toInt)
        (by rw [Int.natAbs_neg]; exact Nat.le_refl _))
    have h2 : p1.toInt.natAbs + p2.toInt.natAbs ≤ 2^125 := by
      rw [Nat.pow_succ 2 124, Nat.mul_two]
      exact Nat.add_le_add (Nat.le_of_lt hp1Lt) (Nat.le_of_lt hp2Lt)
    rw [Nat.add_assoc] at h1
    exact Nat.le_trans h1 (by rw [Nat.succ_mul]; exact Nat.add_le_add hbd h2)

/--
  `area2I64_192` (`path[0]`-shifted 3-limb 192-bit accumulator) never overflows `s2 : Int64`
  for any `ValidI64` path with `path.size < 2^60` and equals exact `shoelace2` and `area2Spec`.
-/
theorem area2I64_192_correct (path : Array PointI64)
    (hvalid : ∀ p ∈ path, ValidI64 p) (hn : path.size < 2^60) :
    area2I64_192 path = shoelace2 (path.map PointI64.toPoint64) ∧
    area2I64_192 path = area2Spec (path.map PointI64.toPoint64) := by
  have heq : area2I64_192 path = shoelace2 (path.map PointI64.toPoint64) := by
    unfold area2I64_192 area2I64_192Acc shoelace2; simp only [Array.size_map]
    by_cases hlt3 : path.size < 3
    · rw [ite_eq_left hlt3, ite_eq_left hlt3, int192Acc_empty_toInt]
    · rw [ite_eq_right hlt3, ite_eq_right hlt3]
      have hge3 : 3 ≤ path.size := Nat.not_lt.mp hlt3
      have hv0 := array_getBang_valid path hvalid 0 (Nat.lt_of_lt_of_le (by decide) hge3)
      let step : Int192Acc → Nat → Int192Acc := fun acc k =>
        let p1 := multiplyInt64Portable (path[k + 1]!.x - path[0]!.x) (path[k + 2]!.y - path[0]!.y)
        let p2 := multiplyInt64Portable (path[k + 1]!.y - path[0]!.y) (path[k + 2]!.x - path[0]!.x)
        let np2 := negInt128PartsBitwise p2
        addInt128To192 (addInt128To192 acc p1.lo p1.hi) np2.lo np2.hi
      have hinv : ∀ m, m ≤ path.size - 2 →
          ((List.range m).foldl step {}).toInt = shiftedArea2Pref (path.map PointI64.toPoint64) m ∧
          ((List.range m).foldl step {}).toInt.natAbs ≤ m * 2^125 := by
        intro m; induction m with
        | zero => intro _; exact ⟨by simp [shiftedArea2Pref, int192Acc_empty_toInt],
            by simp [int192Acc_empty_toInt]⟩
        | succ k ih =>
          intro hle; have ⟨ihEq, ihBd⟩ := ih (Nat.le_trans (Nat.le_succ k) hle)
          have hk2_lt : k + 2 < path.size := by
            have h1 := Nat.add_le_add_right hle 2
            rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hge3)] at h1
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
          have hk1_lt : k + 1 < path.size := Nat.lt_trans (Nat.lt_succ_self _) hk2_lt
          have hst := area2_step_exact ((List.range k).foldl step {}) path[0]! path[k + 1]!
            path[k + 2]! k hv0 (array_getBang_valid path hvalid (k + 1) hk1_lt)
            (array_getBang_valid path hvalid (k + 2) hk2_lt) ihBd (Nat.lt_trans hk1_lt hn)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨?_, hst.2⟩; rw [hst.1, ihEq]; unfold shiftedArea2Pref
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              array_getBang_map_toPoint64 path 0 (Nat.lt_of_lt_of_le (by decide) hge3),
              array_getBang_map_toPoint64 path (k + 1) hk1_lt,
              array_getBang_map_toPoint64 path (k + 2) hk2_lt]; rfl
      have hsub := shiftedArea2Pref_sub_shoelace (path.map PointI64.toPoint64)
        (by rw [Array.size_map]; exact hge3) (path.size - 2)
        (by rw [Array.size_map]; exact Nat.le_refl _)
      have hsz2 : path.size - 2 + 2 = path.size :=
        Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hge3)
      have hsz1 : path.size - 2 + 1 = path.size - 1 := by
        rw [Nat.sub_add_eq (a := path.size) (b := 1) (c := 1),
            Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 ≤ 3) hge3))]
      simp only [Array.size_map, hsz2, hsz1] at hsub
      change ((List.range (path.size - 2)).foldl step {}).toInt = _
      rw [(hinv (path.size - 2) (Nat.le_refl _)).1]; exact i_add_right_cancel hsub
  exact ⟨heq, by rw [heq, ← area2Unrolled_eq_shoelace2, area2Unrolled_eq_area2Spec]⟩

/-! ## 2. Exact 256-bit `BigInt256`, `DistSqrU128`, and `DistSqPointSegLeOne256` -/

private theorem nat_or_eq_zero {x y : Nat} : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]; rfl⟩
  have htb : ∀ i, (x ||| y).testBit i = false := fun i => by rw [h]; exact Nat.zero_testBit i
  constructor <;> (apply Nat.eq_of_testBit_eq; intro i; have := htb i
                   rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; rw [Nat.zero_testBit])
  · exact this.1
  · exact this.2
private theorem bigInt256_isZero_iff (a : BigInt256) : a.isZero = true ↔ a.magNat = 0 := by
  unfold BigInt256.isZero BigInt256.magNat
  rw [beq_iff_eq, ← UInt64.toNat_inj, show (0 : UInt64).toNat = 0 from rfl,
    UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_or, nat_or_eq_zero, nat_or_eq_zero, nat_or_eq_zero]
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt (Nat.two_pow_pos 192),
    Nat.ne_of_gt (Nat.two_pow_pos 128), Nat.ne_of_gt (Nat.two_pow_pos 64), or_false]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨⟨⟨h3, h2⟩, h1⟩, h0⟩,
         fun ⟨⟨⟨h3, h2⟩, h1⟩, h0⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

/-- `BigInt256.fromInt64` is bit-exact for ALL `Int64`, including `INT64_MIN`. -/
theorem bigInt256_fromInt64_exact (v : Int64) :
    (BigInt256.fromInt64 v).toInt = v.toInt ∧ (BigInt256.fromInt64 v).magNat = v.toInt.natAbs := by
  unfold BigInt256.fromInt64 BigInt256.toInt BigInt256.magNat
  have hm : (0 : UInt64).toNat * 2^192 + (0 : UInt64).toNat * 2^128 +
      (0 : UInt64).toNat * 2^64 + (i64AbsU64 v).toNat = v.toInt.natAbs := by
    rw [show (0 : UInt64).toNat = 0 from rfl, i64AbsU64_toNat]; simp
  dsimp only; rw [hm]; refine ⟨?_, rfl⟩
  by_cases h : v < 0
  · simp only [h, decide_true, ↓reduceIte]
    rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt ((i64_lt_zero_iff v).mp h)), Int.neg_neg]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Int.natAbs_of_nonneg (Int.not_lt.mp (mt (i64_lt_zero_iff v).mpr h))
private theorem u64_lex_cmp (x y : UInt64) (rx ry B : Nat) (hrx : rx < B) (hry : ry < B) :
    (if x != y then if x > y then (1 : Int) else -1 else triSign ((rx : Int) - (ry : Int))) =
    triSign (((x.toNat * B + rx : Nat) : Int) - ((y.toNat * B + ry : Nat) : Int)) := by
  by_cases hne : (x != y) = true
  · have hneN : x.toNat ≠ y.toNat := fun h => (bne_iff_ne.mp hne) (UInt64.toNat_inj.mp h)
    rw [ite_eq_left hne]
    by_cases hgt : x > y
    · have hlt := Nat.lt_of_lt_of_le (cab_mul_add_lt (UInt64.lt_iff_toNat_lt.mp hgt) hry)
        (Nat.le_add_right _ rx)
      rw [ite_eq_left hgt, triSign_pos (Int.sub_pos.mpr (Int.ofNat_lt.mpr hlt))]
    · have hltN := Nat.lt_of_le_of_ne (Nat.not_lt.mp (mt UInt64.lt_iff_toNat_lt.mpr hgt)) hneN
      exact (ite_eq_right hgt).trans (triSign_of_neg (i_sub_neg (Int.ofNat_lt.mpr
        (Nat.lt_of_lt_of_le (cab_mul_add_lt hltN hrx) (Nat.le_add_right _ _))))).symm
  · have heq : x.toNat = y.toNat :=
      congrArg UInt64.toNat (Classical.byContradiction fun h => hne (bne_iff_ne.mpr h))
    rw [ite_eq_right hne, heq, Int.natCast_add, Int.natCast_add, Int.add_sub_add_left]
private theorem u64_limb_lt (x : UInt64) (r B : Nat) (hr : r < B) :
    x.toNat * B + r < 2^64 * B := cab_mul_add_lt (u64_lt_pow64 x) hr
private theorem bigInt256_cmpMag_exact (a b : BigInt256) :
    BigInt256.cmpMag a b = triSign ((a.magNat : Int) - (b.magNat : Int)) := by
  have h128 : (2^128 : Nat) = 2^64 * 2^64 := by rw [← Nat.pow_add]
  have h192 : (2^192 : Nat) = 2^64 * 2^128 := by rw [← Nat.pow_add]
  have ha12 : a.w1.toNat * 2^64 + a.w0.toNat < 2^128 := by
    rw [h128]; exact u64_limb_lt a.w1 _ _ (u64_lt_pow64 a.w0)
  have hb12 : b.w1.toNat * 2^64 + b.w0.toNat < 2^128 := by
    rw [h128]; exact u64_limb_lt b.w1 _ _ (u64_lt_pow64 b.w0)
  unfold BigInt256.cmpMag BigInt256.magNat
  have h0 : (if a.w0 != b.w0 then if a.w0 > b.w0 then (1 : Int) else -1 else 0) =
      triSign ((a.w0.toNat : Int) - (b.w0.toNat : Int)) := by
    simpa [triSign] using u64_lex_cmp a.w0 b.w0 0 0 1 (by decide) (by decide)
  rw [h0, u64_lex_cmp a.w1 b.w1 _ _ (2^64) (u64_lt_pow64 a.w0) (u64_lt_pow64 b.w0),
      u64_lex_cmp a.w2 b.w2 _ _ (2^128) ha12 hb12,
      u64_lex_cmp a.w3 b.w3 _ _ (2^192) (by rw [h192]; exact u64_limb_lt a.w2 _ _ ha12)
        (by rw [h192]; exact u64_limb_lt b.w2 _ _ hb12)]
  simp only [Nat.add_assoc]
private theorem u64_add_carry2 (x y c : UInt64) (hc : c.toNat ≤ 1) :
    let s1 := x + y; let c1 : UInt64 := if s1 < x then 1 else 0
    let s2 := s1 + c; let c2 : UInt64 := if s2 < s1 then 1 else 0
    (c1 + c2).toNat ≤ 1 ∧ s2.toNat + (c1 + c2).toNat * 2^64 = x.toNat + y.toNat + c.toNat := by
  let k1 : Nat := if x + y < x then 1 else 0; let k2 : Nat := if x + y + c < x + y then 1 else 0
  have hsum : (x + y + c).toNat + (k1 + k2) * 2^64 = x.toNat + y.toNat + c.toNat := by
    rw [Nat.add_mul, Nat.add_comm (k1 * 2^64), ← Nat.add_assoc, u64_add_carry (x + y) c,
        Nat.add_right_comm, u64_add_carry x y]
  have hle1 : k1 + k2 ≤ 1 := Nat.le_of_lt_succ (cab_lt_of_mul_add_lt (by
    rw [Nat.add_comm, hsum]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_sub_one_of_lt (u64_lt_pow64 x))
      (Nat.le_sub_one_of_lt (u64_lt_pow64 y))) hc) (by decide)))
  have hcc : ((if x + y < x then (1 : UInt64) else 0) +
      (if x + y + c < x + y then (1 : UInt64) else 0)).toNat = k1 + k2 := by
    rw [u64_add_no_carry
          (by rw [ite_u64_toNat, ite_u64_toNat]; exact Nat.lt_of_le_of_lt hle1 (by decide)),
        ite_u64_toNat, ite_u64_toNat]
  dsimp only; rw [hcc]; exact ⟨hle1, hsum⟩
private theorem limbs4_add_eq {a3 a2 a1 a0 b3 b2 b1 b0 s2 s1 s0 c2 c1 c0 B : Nat}
    (h0 : s0 + c0 * B = a0 + b0) (h1 : s1 + c1 * B = a1 + b1 + c0)
    (h2 : s2 + c2 * B = a2 + b2 + c1) :
    (a3 + b3 + c2) * (B * (B * B)) + s2 * (B * B) + s1 * B + s0 =
      (a3 * (B * (B * B)) + a2 * (B * B) + a1 * B + a0) +
      (b3 * (B * (B * B)) + b2 * (B * B) + b1 * B + b0) := by
  have sh : ∀ x c s M : Nat, (x + c) * (B * M) + s * M = x * (B * M) + (s + c * B) * M :=
    fun x c s M => by rw [Nat.add_mul x c, Nat.add_mul s, ← Nat.mul_assoc c B,
      Nat.add_assoc (x * _), Nat.add_comm (c * B * M)]
  have p3 : (a1 + b1 + c0) * B + s0 = (a1 + b1) * B + (s0 + c0 * B) := by
    rw [Nat.add_mul (a1 + b1), Nat.add_assoc ((a1 + b1) * B), Nat.add_comm (c0 * B)]
  rw [sh (a3 + b3) c2 s2 (B * B), h2, Nat.add_assoc ((a3 + b3) * _),
      sh (a2 + b2) c1 s1 B, h1, Nat.add_assoc ((a3 + b3) * _), Nat.add_assoc ((a2 + b2) * _),
      p3, h0, Nat.add_mul a3 b3, Nat.add_mul a2 b2, Nat.add_mul a1 b1,
      n_add2_swap (a1 * B) (b1 * B) a0 b0, n_add2_swap (a2 * (B * B)) (b2 * (B * B)),
      n_add2_swap (a3 * (B * (B * B))) (b3 * (B * (B * B))),
      ← Nat.add_assoc (a3 * _), ← Nat.add_assoc (a3 * _ + a2 * _),
      ← Nat.add_assoc (b3 * _), ← Nat.add_assoc (b3 * _ + b2 * _)]

/-- `BigInt256.addMag` is bit-exact whenever `a.magNat + b.magNat < 2^256`. -/
theorem bigInt256_addMag_exact (a b : BigInt256) (h : a.magNat + b.magNat < 2^256) :
    (BigInt256.addMag a b).magNat = a.magNat + b.magNat ∧ (BigInt256.addMag a b).neg = false := by
  unfold BigInt256.addMag; refine ⟨?_, rfl⟩; dsimp only [BigInt256.magNat]
  let c0 : UInt64 := if a.w0 + b.w0 < a.w0 then 1 else 0
  have ⟨hc1, h1⟩ := u64_add_carry2 a.w1 b.w1 c0 (ite_u64_le1 _)
  let c1 : UInt64 := (if a.w1 + b.w1 < a.w1 then 1 else 0) +
    (if a.w1 + b.w1 + c0 < a.w1 + b.w1 then 1 else 0)
  have ⟨_, h2⟩ := u64_add_carry2 a.w2 b.w2 c1 hc1
  let c2 : UInt64 := (if a.w2 + b.w2 < a.w2 then 1 else 0) +
    (if a.w2 + b.w2 + c1 < a.w2 + b.w2 then 1 else 0)
  have hcomb : (a.w3.toNat + b.w3.toNat + c2.toNat) * 2^192 +
      (a.w2 + b.w2 + c1).toNat * 2^128 + (a.w1 + b.w1 + c0).toNat * 2^64 + (a.w0 + b.w0).toNat =
      a.magNat + b.magNat := by
    unfold BigInt256.magNat
    rw [show (2^192 : Nat) = 2^64 * (2^64 * 2^64) by rw [← Nat.pow_add, ← Nat.pow_add],
        show (2^128 : Nat) = 2^64 * 2^64 by rw [← Nat.pow_add]]
    exact limbs4_add_eq ((ite_u64_toNat (a.w0 + b.w0 < a.w0)).symm ▸ u64_add_carry a.w0 b.w0) h1 h2
  have h3_lt : a.w3.toNat + b.w3.toNat + c2.toNat < 2^64 := by
    have hlt := hcomb.symm ▸ h
    rw [Nat.add_assoc, Nat.add_assoc,
      show (2^256 : Nat) = 2^64 * 2^192 by rw [← Nat.pow_add]] at hlt
    exact cab_lt_of_mul_add_lt hlt
  have h3_lt1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ c2.toNat) h3_lt
  change (a.w3 + b.w3 + c2).toNat * 2^192 + (a.w2 + b.w2 + c1).toNat * 2^128 +
      (a.w1 + b.w1 + c0).toNat * 2^64 + (a.w0 + b.w0).toNat = a.magNat + b.magNat
  rw [u64_add_no_carry (by rw [u64_add_no_carry h3_lt1]; exact h3_lt), u64_add_no_carry h3_lt1]
  exact hcomb
private theorem u64_sub_borrow2 (x y br : UInt64) (hbr : br.toNat ≤ 1) :
    let d1 := x - y; let b1 : UInt64 := if x < y then 1 else 0
    let d2 := d1 - br; let b2 : UInt64 := if d1 < br then 1 else 0
    (b1 + b2).toNat ≤ 1 ∧ d2.toNat + y.toNat + br.toNat = x.toNat + (b1 + b2).toNat * 2^64 := by
  have h1 := u64_sub_borrow x y; have h2 := u64_sub_borrow (x - y) br
  let k1 : Nat := if x < y then 1 else 0; let k2 : Nat := if x - y < br then 1 else 0
  have hle1 : k1 + k2 ≤ 1 := by
    dsimp only [k1, k2]; by_cases hxy : x < y
    · rw [ite_eq_left hxy] at h1 ⊢
      have hge1 : 1 ≤ (x - y).toNat := Nat.le_of_not_lt fun hlt => by
        rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt), Nat.zero_add, Nat.one_mul] at h1
        exact Nat.not_le.mpr (u64_lt_pow64 y) (h1.symm ▸ Nat.le_add_left (2^64) x.toNat)
      rw [ite_eq_right fun hc =>
        Nat.not_le.mpr (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hc) hbr) hge1]
      exact Nat.le_refl 1
    · rw [ite_eq_right hxy, Nat.zero_add]
      by_cases hc : x - y < br
      · rw [ite_eq_left hc]; exact Nat.le_refl 1
      · rw [ite_eq_right hc]; exact Nat.zero_le 1
  have hbb : ((if x < y then (1 : UInt64) else 0) +
      (if x - y < br then (1 : UInt64) else 0)).toNat = k1 + k2 := by
    rw [u64_add_no_carry
          (by rw [ite_u64_toNat, ite_u64_toNat]; exact Nat.lt_of_le_of_lt hle1 (by decide)),
        ite_u64_toNat, ite_u64_toNat]
  have hsum : (x - y - br).toNat + y.toNat + br.toNat = x.toNat + (k1 + k2) * 2^64 := by
    rw [Nat.add_right_comm, h2, Nat.add_right_comm, h1, Nat.add_mul, Nat.add_assoc]
  dsimp only; rw [hbb]; exact ⟨hle1, hsum⟩
private theorem limbs3_sub_eq {a2 a1 a0 b2 b1 b0 d2 d1 d0 r2 r1 r0 B : Nat}
    (h0 : d0 + b0 = a0 + r0 * B) (h1 : d1 + b1 + r0 = a1 + r1 * B)
    (h2 : d2 + b2 + r1 = a2 + r2 * B) :
    d2 * (B * B) + d1 * B + d0 + (b2 * (B * B) + b1 * B + b0) =
      a2 * (B * B) + a1 * B + a0 + r2 * (B * (B * B)) := by
  have p0 : d2 * (B * B) + d1 * B + d0 + (b2 * (B * B) + b1 * B + b0) =
      (d2 + b2) * (B * B) + (d1 + b1) * B + (d0 + b0) := by
    rw [n_add2_swap (d2 * (B * B) + d1 * B) d0 (b2 * (B * B) + b1 * B) b0,
        n_add2_swap (d2 * (B * B)) (d1 * B) (b2 * (B * B)) (b1 * B),
        ← Nat.add_mul d2 b2, ← Nat.add_mul d1 b1]
  have p1 : (d2 + b2) * (B * B) + (d1 + b1) * B + (a0 + r0 * B) =
      (d2 + b2) * (B * B) + (d1 + b1 + r0) * B + a0 := by
    rw [Nat.add_comm a0, ← Nat.add_assoc, Nat.add_assoc ((d2 + b2) * _), ← Nat.add_mul]
  have p2 : (d2 + b2) * (B * B) + (a1 + r1 * B) * B + a0 =
      (d2 + b2 + r1) * (B * B) + a1 * B + a0 := by
    rw [Nat.add_mul a1, Nat.mul_assoc r1 B B, Nat.add_comm (a1 * B),
        ← Nat.add_assoc ((d2 + b2) * _), ← Nat.add_mul]
  rw [p0, h0, p1, h1, p2, h2, Nat.add_mul a2, Nat.mul_assoc r2 B,
      Nat.add_right_comm (a2 * (B * B)) (r2 * (B * (B * B))),
      Nat.add_right_comm _ (r2 * (B * (B * B)))]
private theorem bigInt256_subMag_exact_aux (a b : BigInt256) (h : b.magNat ≤ a.magNat) :
    (BigInt256.subMag a b).magNat = a.magNat - b.magNat := by
  unfold BigInt256.subMag; dsimp only [BigInt256.magNat]
  let b0 : UInt64 := if a.w0 < b.w0 then 1 else 0
  have ⟨hb1, h1⟩ := u64_sub_borrow2 a.w1 b.w1 b0 (ite_u64_le1 _)
  let b1 : UInt64 := (if a.w1 < b.w1 then 1 else 0) + (if a.w1 - b.w1 < b0 then 1 else 0)
  have ⟨_, h2⟩ := u64_sub_borrow2 a.w2 b.w2 b1 hb1
  let b2 : UInt64 := (if a.w2 < b.w2 then 1 else 0) + (if a.w2 - b.w2 < b1 then 1 else 0)
  have h128 : (2^128 : Nat) = 2^64 * 2^64 := by rw [← Nat.pow_add]
  have h192 : (2^192 : Nat) = 2^64 * (2^64 * 2^64) := by rw [← Nat.pow_add, ← Nat.pow_add]
  have hlow : (a.w2 - b.w2 - b1).toNat * 2^128 + (a.w1 - b.w1 - b0).toNat * 2^64 +
      (a.w0 - b.w0).toNat + (b.w2.toNat * 2^128 + b.w1.toNat * 2^64 + b.w0.toNat) =
      a.w2.toNat * 2^128 + a.w1.toNat * 2^64 + a.w0.toNat + b2.toNat * 2^192 := by
    rw [h192, h128]
    exact limbs3_sub_eq ((ite_u64_toNat (a.w0 < b.w0)).symm ▸ u64_sub_borrow a.w0 b.w0) h1 h2
  have h3_ge : b.w3.toNat + b2.toNat ≤ a.w3.toNat := Nat.le_of_not_lt fun hlt => by
    have hrem : (a.w2 - b.w2 - b1).toNat * 2^128 + (a.w1 - b.w1 - b0).toNat * 2^64 +
        (a.w0 - b.w0).toNat < 2^192 := by
      rw [Nat.add_assoc, show (2^192 : Nat) = 2^64 * 2^128 by rw [← Nat.pow_add]]
      exact u64_limb_lt _ _ _ (by rw [h128]; exact u64_limb_lt _ _ _ (u64_lt_pow64 _))
    have hmul := Nat.mul_le_mul_right (2^192) hlt; rw [Nat.succ_mul, Nat.add_mul] at hmul
    have hfin := Nat.add_lt_add_right
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrem (a.w3.toNat * 2^192)) hmul)
      (b.w2.toNat * 2^128 + b.w1.toNat * 2^64 + b.w0.toNat)
    have hL : a.w3.toNat * 2^192 + ((a.w2 - b.w2 - b1).toNat * 2^128 +
        (a.w1 - b.w1 - b0).toNat * 2^64 + (a.w0 - b.w0).toNat) +
        (b.w2.toNat * 2^128 + b.w1.toNat * 2^64 + b.w0.toNat) = a.magNat + b2.toNat * 2^192 := by
      unfold BigInt256.magNat
      rw [Nat.add_assoc (a.w3.toNat * 2^192), hlow]; simp only [Nat.add_assoc]
    have hR : b.w3.toNat * 2^192 + b2.toNat * 2^192 +
        (b.w2.toNat * 2^128 + b.w1.toNat * 2^64 + b.w0.toNat) = b.magNat + b2.toNat * 2^192 := by
      unfold BigInt256.magNat
      rw [Nat.add_right_comm (b.w3.toNat * 2^192), ← Nat.add_assoc (b.w3.toNat * 2^192)]
      simp only [Nat.add_assoc]
    rw [hL, hR] at hfin; exact Nat.not_le.mpr (Nat.lt_of_add_lt_add_right hfin) h
  have hb3_le := Nat.le_trans (Nat.le_add_right _ b2.toNat) h3_ge
  have hd3 : (a.w3 - b.w3 - b2).toNat = a.w3.toNat - b.w3.toNat - b2.toNat := by
    rw [u64_sub_no_borrow (by rw [u64_sub_no_borrow hb3_le]; exact Nat.le_sub_of_add_le' h3_ge),
        u64_sub_no_borrow hb3_le]
  change (a.w3 - b.w3 - b2).toNat * 2^192 + (a.w2 - b.w2 - b1).toNat * 2^128 +
      (a.w1 - b.w1 - b0).toNat * 2^64 + (a.w0 - b.w0).toNat = a.magNat - b.magNat
  rw [hd3]; apply Nat.eq_sub_of_add_eq; unfold BigInt256.magNat
  have hsum3 : a.w3.toNat - b.w3.toNat - b2.toNat + b.w3.toNat + b2.toNat = a.w3.toNat := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_sub_of_add_le' h3_ge),
        Nat.sub_add_cancel hb3_le]
  rw [Nat.add_assoc ((a.w3.toNat - b.w3.toNat - b2.toNat) * 2^192),
      Nat.add_assoc ((a.w3.toNat - b.w3.toNat - b2.toNat) * 2^192),
      Nat.add_assoc (b.w3.toNat * 2^192), Nat.add_assoc (b.w3.toNat * 2^192),
      n_add2_swap, ← Nat.add_mul, hlow,
      Nat.add_comm (a.w2.toNat * 2^128 + a.w1.toNat * 2^64 + a.w0.toNat),
      ← Nat.add_assoc, ← Nat.add_mul, hsum3, ← Nat.add_assoc, ← Nat.add_assoc]

/-- `BigInt256.subMag` is bit-exact whenever `b.magNat ≤ a.magNat`. -/
theorem bigInt256_subMag_exact (a b : BigInt256) (h : b.magNat ≤ a.magNat) :
    (BigInt256.subMag a b).magNat = a.magNat - b.magNat ∧ (BigInt256.subMag a b).neg = false :=
  ⟨bigInt256_subMag_exact_aux a b h, rfl⟩
private theorem bigInt256_subMag_sign (x y : BigInt256) (hneq : x.neg ≠ y.neg)
    (hle : y.magNat ≤ x.magNat) :
    ({ BigInt256.subMag x y with neg := x.neg } : BigInt256).toInt = x.toInt + y.toInt := by
  have ⟨hmag, _⟩ := bigInt256_subMag_exact x y hle
  unfold BigInt256.toInt; dsimp only
  rw [show ({ BigInt256.subMag x y with neg := x.neg } : BigInt256).magNat =
      x.magNat - y.magNat from hmag, Int.ofNat_sub hle]
  cases hx : x.neg <;> cases hy : y.neg
  · exact absurd (hx.trans hy.symm) hneq
  · simp [Int.sub_eq_add_neg]
  · simp only [↓reduceIte, Bool.false_eq_true]; rw [Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
  · exact absurd (hx.trans hy.symm) hneq

/-- `BigInt256.add` is bit-exact whenever `a.magNat + b.magNat < 2^256`. -/
theorem bigInt256_add_exact (a b : BigInt256) (h : a.magNat + b.magNat < 2^256) :
    (BigInt256.add a b).toInt = a.toInt + b.toInt ∧
    (BigInt256.add a b).magNat = (a.toInt + b.toInt).natAbs := by
  suffices hto : (BigInt256.add a b).toInt = a.toInt + b.toInt by
    refine ⟨hto, ?_⟩; rw [← hto]; unfold BigInt256.toInt; cases (BigInt256.add a b).neg <;> simp
  unfold BigInt256.add
  by_cases hsame : (a.neg == b.neg) = true
  · have hneq : a.neg = b.neg := beq_iff_eq.mp hsame
    rw [ite_eq_left hsame]; have ⟨hmag, _⟩ := bigInt256_addMag_exact a b h
    unfold BigInt256.toInt; dsimp only
    rw [show ({ BigInt256.addMag a b with
          neg := a.neg && !(BigInt256.addMag a b).isZero } : BigInt256).magNat =
        a.magNat + b.magNat from hmag, hneq]
    by_cases hz : (BigInt256.addMag a b).isZero = true
    · have ⟨ha0, hb0⟩ := Nat.add_eq_zero_iff.mp (hmag.symm ▸ (bigInt256_isZero_iff _).mp hz)
      simp [hz, ha0, hb0]
    · simp [Bool.eq_false_iff.mpr hz]; cases b.neg <;> simp [Int.neg_add]
  · have hneq : a.neg ≠ b.neg := fun hc => hsame (beq_iff_eq.mpr hc)
    rw [ite_eq_right hsame]; have hcmp := bigInt256_cmpMag_exact a b
    by_cases hc0 : (BigInt256.cmpMag a b == 0) = true
    · rw [ite_eq_left hc0]
      have heq := Int.ofNat.inj
        (Int.sub_eq_zero.mp (triSign_eq_zero_iff.mp (hcmp ▸ beq_iff_eq.mp hc0)))
      unfold BigInt256.toInt; rw [heq]
      cases ha : a.neg <;> cases hb : b.neg
      · exact absurd (ha.trans hb.symm) hneq
      · simp [BigInt256.magNat, Int.add_right_neg]
      · simp [BigInt256.magNat, Int.add_left_neg]
      · exact absurd (ha.trans hb.symm) hneq
    · rw [ite_eq_right hc0]
      by_cases hcGt : BigInt256.cmpMag a b > 0
      · rw [ite_eq_left hcGt]
        exact bigInt256_subMag_sign a b hneq
          (Nat.le_of_lt (Int.ofNat_lt.mp (Int.sub_pos.mp (triSign_pos_iff.mp (hcmp ▸ hcGt)))))
      · rw [ite_eq_right hcGt]
        have hlt : a.magNat < b.magNat := by
          rw [hcmp] at hcGt
          have hneg := i_lt_of_le_ne (Int.not_lt.mp fun h1 => hcGt (triSign_pos_iff.mpr h1))
            (fun h1 => hc0 (beq_iff_eq.mpr (hcmp.trans (triSign_eq_zero_iff.mpr h1))))
          exact Int.ofNat_lt.mp
            (Int.sub_pos.mp (by rw [← Int.neg_sub]; exact Int.neg_pos_of_neg hneg))
        rw [bigInt256_subMag_sign b a hneq.symm (Nat.le_of_lt hlt), Int.add_comm]

/-- `BigInt256.sub` is bit-exact whenever `a.magNat + b.magNat < 2^256`. -/
theorem bigInt256_sub_exact (a b : BigInt256) (h : a.magNat + b.magNat < 2^256) :
    (BigInt256.sub a b).toInt = a.toInt - b.toInt ∧
    (BigInt256.sub a b).magNat = (a.toInt - b.toInt).natAbs := by
  unfold BigInt256.sub; let nb := if b.isZero then b else { b with neg := !b.neg }
  have hnbM : nb.magNat = b.magNat := by
    dsimp only [nb]; by_cases hz : b.isZero = true
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]; rfl
  have hnbI : nb.toInt = -b.toInt := by
    dsimp only [nb]; by_cases hz : b.isZero = true
    · rw [ite_eq_left hz]; unfold BigInt256.toInt
      rw [(bigInt256_isZero_iff b).mp hz]; cases b.neg <;> simp
    · rw [ite_eq_right hz]; unfold BigInt256.toInt BigInt256.magNat; cases b.neg <;> simp
  have ⟨h1, h2⟩ := bigInt256_add_exact a nb (by rw [hnbM]; exact h)
  rw [hnbI, ← Int.sub_eq_add_neg] at h1 h2; exact ⟨h1, h2⟩

/-- `BigInt256.sign` equals exact `triSign a.toInt`. -/
theorem bigInt256_sign_exact (a : BigInt256) : BigInt256.sign a = triSign a.toInt := by
  unfold BigInt256.sign; by_cases hz : a.isZero = true
  · have hI0 : a.toInt = 0 := by
      unfold BigInt256.toInt; rw [(bigInt256_isZero_iff a).mp hz]; cases a.neg <;> simp
    simp [hz, hI0, show triSign 0 = 0 from rfl]
  · have hmPos := Int.natCast_pos.mpr
      (Nat.pos_of_ne_zero fun h => hz ((bigInt256_isZero_iff a).mpr h))
    rw [ite_eq_right hz]; unfold BigInt256.toInt
    cases hneg : a.neg <;> simp [triSign_pos hmPos, triSign_of_neg (Int.neg_neg_of_pos hmPos)]
private theorem u64_mul_add_carry (ai bj cur carry : UInt64) :
    let p := multiplyUInt64 ai bj; let s1 := cur + p.lo
    let c1 : UInt64 := if s1 < cur then 1 else 0; let s2 := s1 + carry
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    p.hi.toNat + c1.toNat + c2.toNat < 2^64 ∧
    (p.hi + c1 + c2).toNat * 2^64 + s2.toNat = cur.toNat + ai.toNat * bj.toNat + carry.toNat := by
  have hp := multiplyUInt64_exact ai bj; generalize multiplyUInt64 ai bj = p at hp ⊢
  let k1 : Nat := if cur + p.lo < cur then 1 else 0
  let k2 : Nat := if cur + p.lo + carry < cur + p.lo then 1 else 0
  have hval : (p.hi.toNat + k1 + k2) * 2^64 + (cur + p.lo + carry).toNat =
      cur.toNat + ai.toNat * bj.toNat + carry.toNat := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (p.hi.toNat * 2^64 + k1 * 2^64),
        Nat.add_comm (k2 * 2^64), u64_add_carry (cur + p.lo) carry,
        ← Nat.add_assoc (p.hi.toNat * 2^64 + k1 * 2^64), Nat.add_assoc (p.hi.toNat * 2^64),
        Nat.add_comm (k1 * 2^64), u64_add_carry cur p.lo, Nat.add_left_comm (p.hi.toNat * 2^64), hp]
  have hlt : p.hi.toNat + k1 + k2 < 2^64 := cab_lt_of_mul_add_lt (hval.symm ▸
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_sub_one_of_lt (u64_lt_pow64 cur))
      (Nat.mul_le_mul (Nat.le_sub_one_of_lt (u64_lt_pow64 ai))
        (Nat.le_sub_one_of_lt (u64_lt_pow64 bj))))
      (Nat.le_sub_one_of_lt (u64_lt_pow64 carry))) (by decide))
  have hlt1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ k2) hlt
  have hsum : (p.hi + (if cur + p.lo < cur then 1 else 0) +
      (if cur + p.lo + carry < cur + p.lo then 1 else 0)).toNat = p.hi.toNat + k1 + k2 := by
    have ha1 : (p.hi + (if cur + p.lo < cur then (1 : UInt64) else 0)).toNat = p.hi.toNat + k1 := by
      rw [u64_add_no_carry ((ite_u64_toNat (cur + p.lo < cur)).symm ▸ hlt1), ite_u64_toNat]
    rw [u64_add_no_carry (by rw [ha1, ite_u64_toNat]; exact hlt), ha1, ite_u64_toNat]
  dsimp only; rw [ite_u64_toNat, ite_u64_toNat, hsum]; exact ⟨hlt, hval⟩
private theorem bigInt256_setLimb_magNat (acc : BigInt256) (k : Nat) (v : UInt64) (hk : k < 4) :
    (acc.setLimb k v).magNat + (acc.getLimb k).toNat * 2^(64 * k) =
      acc.magNat + v.toNat * 2^(64 * k) := by
  have sw1 : ∀ a x y : Nat, a + y + x = a + x + y := fun _ _ _ => Nat.add_right_comm _ _ _
  have sw2 : ∀ a x y c : Nat, a + y + c + x = a + x + c + y := fun a x y c => by
    rw [sw1 _ x c, sw1 a x y, sw1 _ y c]
  cases k with
  | zero =>
    simp only [BigInt256.setLimb, BigInt256.getLimb, BigInt256.magNat, Nat.mul_zero,
      Nat.pow_zero, Nat.mul_one]; exact sw1 _ _ _
  | succ k => cases k with
    | zero =>
      simp only [BigInt256.setLimb, BigInt256.getLimb, BigInt256.magNat]; exact sw2 _ _ _ _
    | succ k => cases k with
      | zero =>
        simp only [BigInt256.setLimb, BigInt256.getLimb, BigInt256.magNat]
        rw [sw1 _ _ acc.w0.toNat, sw2 _ _ _ (acc.w1.toNat * 2^64), sw1 _ _ acc.w0.toNat]
      | succ k => cases k with
        | zero =>
          simp only [BigInt256.setLimb, BigInt256.getLimb, BigInt256.magNat]
          change v.toNat * 2^192 + _ + _ + _ + acc.w3.toNat * 2^192 = _ + v.toNat * 2^192
          rw [sw1 _ _ acc.w0.toNat, sw1 _ _ (acc.w1.toNat * 2^64),
              sw1 (v.toNat * 2^192) (acc.w3.toNat * 2^192) (acc.w2.toNat * 2^128),
              Nat.add_comm (v.toNat * 2^192) (acc.w3.toNat * 2^192),
              sw1 (acc.w3.toNat * 2^192) (acc.w2.toNat * 2^128) (v.toNat * 2^192),
              sw1 _ (acc.w1.toNat * 2^64) (v.toNat * 2^192),
              sw1 _ acc.w0.toNat (v.toNat * 2^192)]
        | succ k => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 4 k))
private def mulRowTailSum (ai : UInt64) (b : BigInt256) (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, j =>
    ai.toNat * (b.getLimb j).toNat * 2^(64 * (i + j)) + mulRowTailSum ai b i rem (j + 1)
private theorem mulRowTailSum_zero_of_ai_zero (ai : UInt64) (b : BigInt256) (i : Nat)
    (h0 : ai.toNat = 0) (rem : Nat) : ∀ j, mulRowTailSum ai b i rem j = 0 := by
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro j; dsimp only [mulRowTailSum]
    rw [h0, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, ih (j + 1)]
private theorem mulRow_step_arith {mag0 mag1 cur s2 hi prod carry W : Nat}
    (hset : mag1 + cur * W = mag0 + s2 * W) (hstep : hi * 2^64 + s2 = cur + prod + carry) :
    mag1 + hi * (2^64 * W) = mag0 + carry * W + prod * W := by
  have hm : hi * (2^64 * W) + s2 * W = cur * W + prod * W + carry * W := by
    have h := congrArg (· * W) hstep
    rwa [Nat.add_mul, Nat.mul_assoc hi, Nat.add_mul, Nat.add_mul] at h
  apply Nat.add_right_cancel (m := cur * W)
  rw [Nat.add_right_comm mag1 (hi * (2^64 * W)), hset, Nat.add_assoc mag0,
      Nat.add_comm (s2 * W), hm, Nat.add_comm (cur * W), Nat.add_assoc (prod * W),
      Nat.add_comm (cur * W), ← Nat.add_assoc (prod * W), ← Nat.add_assoc mag0,
      ← Nat.add_assoc mag0, Nat.add_right_comm mag0 (prod * W)]
private theorem bigInt256_mulRow_loop_exact (b : BigInt256) (i : Nat) (ai : UInt64) (rem : Nat) :
    ∀ (j : Nat) (carry : UInt64) (acc : BigInt256), i + j + rem = 4 →
      acc.magNat + carry.toNat * 2^(64 * (i + j)) + mulRowTailSum ai b i rem j < 2^256 →
      (BigInt256.mulRowLoop b i ai rem j carry acc).magNat =
        acc.magNat + carry.toNat * 2^(64 * (i + j)) + mulRowTailSum ai b i rem j := by
  induction rem with
  | zero =>
    intro j carry acc hij hbound
    dsimp only [BigInt256.mulRowLoop, mulRowTailSum] at hbound ⊢
    rw [show i + j = 4 by rwa [Nat.add_zero] at hij, Nat.add_zero] at hbound ⊢
    have hc0 : carry.toNat = 0 := Classical.byContradiction fun hne => by
      have hmul := Nat.mul_le_mul_right (2^256) (Nat.pos_of_ne_zero hne); rw [Nat.one_mul] at hmul
      exact Nat.not_le.mpr hbound (Nat.le_trans hmul (Nat.le_add_left _ _))
    rw [hc0, Nat.zero_mul, Nat.add_zero]
  | succ rem ih =>
    intro j carry acc hij hbound
    dsimp only [BigInt256.mulRowLoop, mulRowTailSum] at hbound ⊢
    have hij_lt : i + j < 4 := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + j))
      (hij ▸ Nat.add_le_add_left (Nat.succ_pos rem) (i + j))
    have hstep := u64_mul_add_carry ai (b.getLimb j) (acc.getLimb (i + j)) carry
    dsimp only at hstep
    have hpow : 2^(64 * (i + (j + 1))) = 2^64 * 2^(64 * (i + j)) := by
      rw [← Nat.pow_add]; congr 1; rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hinv := mulRow_step_arith (bigInt256_setLimb_magNat acc (i + j) _ hij_lt) hstep.2
    rw [← hpow] at hinv
    have hij' : i + (j + 1) + rem = 4 := by
      rw [← hij, ← Nat.add_assoc i j 1, Nat.add_assoc (i + j) 1 rem, Nat.add_comm 1 rem]
    have hrec := ih (j + 1) _ _ hij'
      (by rw [hinv, Nat.add_assoc (acc.magNat + carry.toNat * _)]; exact hbound)
    rw [hrec, hinv, Nat.add_assoc (acc.magNat + carry.toNat * _)]
private theorem bigInt256_mulRow_exact (a b r : BigInt256) (i : Nat) (hi : i < 4)
    (hbound : r.magNat + mulRowTailSum (a.getLimb i) b i (4 - i) 0 < 2^256) :
    (BigInt256.mulRow a b i r).magNat = r.magNat + mulRowTailSum (a.getLimb i) b i (4 - i) 0 := by
  unfold BigInt256.mulRow; by_cases hz : (a.getLimb i == 0) = true
  · rw [ite_eq_left hz,
        mulRowTailSum_zero_of_ai_zero _ b i (congrArg UInt64.toNat (beq_iff_eq.mp hz)) (4 - i) 0,
        Nat.add_zero]
  · rw [ite_eq_right hz]
    have hij : i + 0 + (4 - i) = 4 := by
      rw [Nat.add_zero, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hi)]
    have h := bigInt256_mulRow_loop_exact b i (a.getLimb i) (4 - i) 0 0 r hij
      (by rw [show (0 : UInt64).toNat = 0 from rfl]; simpa using hbound)
    rw [show (0 : UInt64).toNat = 0 from rfl] at h; simpa using h
private theorem nat_rev3 (a b c : Nat) : a + b + c = c + b + a := by
  rw [Nat.add_comm a b, Nat.add_comm (b + a) c, ← Nat.add_assoc]
private theorem nat_rev4 (a b c d : Nat) : a + b + c + d = d + c + b + a := by
  rw [nat_rev3 a b c, Nat.add_comm _ d, ← Nat.add_assoc d, ← Nat.add_assoc d]
private theorem poly4_mul_decomp (a3 a2 a1 a0 b3 b2 b1 b0 B : Nat) :
    let B2 := B * B; let B3 := B * B2; let B4 := B * B3
    (a3 * B3 + a2 * B2 + a1 * B + a0) * (b3 * B3 + b2 * B2 + b1 * B + b0) =
      ((a0 * b0 + a0 * b1 * B + a0 * b2 * B2 + a0 * b3 * B3) +
       (a1 * b0 * B + a1 * b1 * B2 + a1 * b2 * B3) +
       (a2 * b0 * B2 + a2 * b1 * B3) + (a3 * b0 * B3)) +
      (a1 * b3 + (a2 * b2 + a2 * b3 * B) + (a3 * b1 + a3 * b2 * B + a3 * b3 * B2)) * B4 := by
  intro B2 B3 B4
  have ms : ∀ a b X Y Z, X * Y = Z → a * Y * (b * X) = a * b * Z := fun a b X Y Z h => by
    rw [Nat.mul_right_comm a Y, ← Nat.mul_assoc a b X, Nat.mul_assoc (a * b) X Y, h]
  have hB2 : B * B = B2 := rfl; have hB3 : B * B2 = B3 := rfl; have hB4 : B * B3 = B4 := rfl
  have r0 : a0 * (b3 * B3 + b2 * B2 + b1 * B + b0) =
      a0 * b0 + a0 * b1 * B + a0 * b2 * B2 + a0 * b3 * B3 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]; exact nat_rev4 _ _ _ _
  have r1 : a1 * B * (b3 * B3 + b2 * B2 + b1 * B + b0) =
      (a1 * b0 * B + a1 * b1 * B2 + a1 * b2 * B3) + a1 * b3 * B4 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ms a1 b3 B3 B B4 (Nat.mul_comm B3 B),
        ms a1 b2 B2 B B3 (Nat.mul_comm B2 B), ms a1 b1 B B B2 rfl,
        Nat.mul_right_comm a1 B b0, nat_rev4]
  have r2 : a2 * B2 * (b3 * B3 + b2 * B2 + b1 * B + b0) =
      (a2 * b0 * B2 + a2 * b1 * B3) + (a2 * b2 + a2 * b3 * B) * B4 := by
    have h23 : B3 * B2 = B * B4 := by
      rw [← hB4, ← hB2, ← Nat.mul_assoc B3 B B, Nat.mul_comm B3 B, Nat.mul_comm (B * B3) B]
    have h22 : B2 * B2 = B4 := by rw [← hB4, ← hB3, ← hB2, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ms a2 b3 B3 B2 (B * B4) h23,
        ms a2 b2 B2 B2 B4 h22, ms a2 b1 B B2 B3 rfl, Nat.mul_right_comm a2 B2 b0, nat_rev4,
        Nat.add_assoc (a2 * b0 * B2 + a2 * b1 * B3), ← Nat.mul_assoc (a2 * b3), ← Nat.add_mul]
  have r3 : a3 * B3 * (b3 * B3 + b2 * B2 + b1 * B + b0) =
      a3 * b0 * B3 + (a3 * b1 + a3 * b2 * B + a3 * b3 * B2) * B4 := by
    have h33 : B3 * B3 = B2 * B4 := by
      rw [← hB4, ← hB3, ← Nat.mul_assoc B3 B B2, Nat.mul_comm B3 B, Nat.mul_comm (B * B3) B2]
    have h32 : B2 * B3 = B * B4 := by rw [← hB4, ← hB2, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ms a3 b3 B3 B3 (B2 * B4) h33,
        ms a3 b2 B2 B3 (B * B4) h32, ms a3 b1 B B3 B4 rfl, Nat.mul_right_comm a3 B3 b0,
        nat_rev4, Nat.add_assoc (a3 * b0 * B3), Nat.add_assoc (a3 * b0 * B3),
        ← Nat.mul_assoc (a3 * b2), ← Nat.mul_assoc (a3 * b3), ← Nat.add_mul, ← Nat.add_mul]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, r0, r1, r2, r3,
      n_add2_swap (a3 * b0 * B3) _ (a2 * b0 * B2 + a2 * b1 * B3) _,
      n_add2_swap (a3 * b0 * B3 + _) _ (a1 * b0 * B + a1 * b1 * B2 + a1 * b2 * B3) _,
      Nat.add_right_comm _ _ (a0 * b0 + a0 * b1 * B + a0 * b2 * B2 + a0 * b3 * B3),
      nat_rev4 (a3 * b0 * B3),
      nat_rev3 ((a3 * b1 + a3 * b2 * B + a3 * b3 * B2) * B4), ← Nat.add_mul, ← Nat.add_mul]

/-- `BigInt256.mul` is bit-exact (including carry safety `p.hi + c1 + c2 < 2^64`) when `< 2^256`. -/
theorem bigInt256_mul_exact (a b : BigInt256) (h : a.magNat * b.magNat < 2^256) :
    (BigInt256.mul a b).toInt = a.toInt * b.toInt ∧
    (BigInt256.mul a b).magNat = a.magNat * b.magNat := by
  generalize hres : BigInt256.mul a b = res; unfold BigInt256.mul at hres
  by_cases hz : (a.isZero || b.isZero) = true
  · rw [ite_eq_left hz] at hres; subst hres
    have hmul0 : a.magNat * b.magNat = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hz with ha | hb
      · rw [(bigInt256_isZero_iff a).mp ha, Nat.zero_mul]
      · rw [(bigInt256_isZero_iff b).mp hb, Nat.mul_zero]
    have hmul0I : (a.magNat : Int) * (b.magNat : Int) = 0 := by rw [← Int.natCast_mul, hmul0]; rfl
    have hI0 : a.toInt * b.toInt = 0 := by
      unfold BigInt256.toInt
      cases a.neg <;> cases b.neg <;> simp [Int.neg_mul, Int.mul_neg, hmul0I]
    rw [hmul0, hI0]; unfold BigInt256.toInt BigInt256.magNat; simp
  · rw [ite_eq_right hz] at hres
    have h_empty : ({} : BigInt256).magNat = 0 := by unfold BigInt256.magNat; simp
    have hrow0 : mulRowTailSum (a.getLimb 0) b 0 4 0 =
        a.w0.toNat * b.w0.toNat + a.w0.toNat * b.w1.toNat * 2^64 +
        a.w0.toNat * b.w2.toNat * 2^128 + a.w0.toNat * b.w3.toNat * 2^192 := by
      dsimp only [mulRowTailSum, BigInt256.getLimb]
      simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, ← Nat.add_assoc]
    have hrow1 : mulRowTailSum (a.getLimb 1) b 1 3 0 =
        a.w1.toNat * b.w0.toNat * 2^64 + a.w1.toNat * b.w1.toNat * 2^128 +
        a.w1.toNat * b.w2.toNat * 2^192 := by
      dsimp only [mulRowTailSum, BigInt256.getLimb]; simp only [Nat.add_zero, ← Nat.add_assoc]
    have hrow2 : mulRowTailSum (a.getLimb 2) b 2 2 0 =
        a.w2.toNat * b.w0.toNat * 2^128 + a.w2.toNat * b.w1.toNat * 2^192 := by
      dsimp only [mulRowTailSum, BigInt256.getLimb]; simp only [Nat.add_zero]
    have hrow3 : mulRowTailSum (a.getLimb 3) b 3 1 0 = a.w3.toNat * b.w0.toNat * 2^192 := by
      dsimp only [mulRowTailSum, BigInt256.getLimb]; simp only [Nat.add_zero]
    let r0S := mulRowTailSum (a.getLimb 0) b 0 4 0; let r1S := mulRowTailSum (a.getLimb 1) b 1 3 0
    let r2S := mulRowTailSum (a.getLimb 2) b 2 2 0; let r3S := mulRowTailSum (a.getLimb 3) b 3 1 0
    let loSum := r0S + r1S + r2S + r3S
    let hiSum := a.w1.toNat * b.w3.toNat +
      (a.w2.toNat * b.w2.toNat + a.w2.toNat * b.w3.toNat * 2^64) +
      (a.w3.toNat * b.w1.toNat + a.w3.toNat * b.w2.toNat * 2^64 + a.w3.toNat * b.w3.toNat * 2^128)
    have hdecomp : a.magNat * b.magNat = loSum + hiSum * 2^256 := by
      dsimp only [loSum, hiSum, r0S, r1S, r2S, r3S]; rw [hrow0, hrow1, hrow2, hrow3]
      unfold BigInt256.magNat
      rw [show (2^256 : Nat) = 2^64 * (2^64 * (2^64 * 2^64)) by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add],
          show (2^192 : Nat) = 2^64 * (2^64 * 2^64) by rw [← Nat.pow_add, ← Nat.pow_add],
          show (2^128 : Nat) = 2^64 * 2^64 by rw [← Nat.pow_add]]
      exact poly4_mul_decomp a.w3.toNat a.w2.toNat a.w1.toNat a.w0.toNat
        b.w3.toNat b.w2.toNat b.w1.toNat b.w0.toNat (2^64)
    have hhi0 : hiSum = 0 := Classical.byContradiction fun hne => by
      have hmul := Nat.mul_le_mul_right (2^256) (Nat.pos_of_ne_zero hne); rw [Nat.one_mul] at hmul
      exact Nat.not_le.mpr (hdecomp ▸ h) (Nat.le_trans hmul (Nat.le_add_left _ _))
    have hlo_eq : loSum = a.magNat * b.magNat := by rw [hdecomp, hhi0, Nat.zero_mul, Nat.add_zero]
    have hlo_lt : loSum < 2^256 := hlo_eq.symm ▸ h
    have hr2_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ r3S) hlo_lt
    have hr1_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ r2S) hr2_lt
    have hr0_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ r1S) hr1_lt
    let r0 := BigInt256.mulRow a b 0 {}; let r1 := BigInt256.mulRow a b 1 r0
    let r2 := BigInt256.mulRow a b 2 r1; let r3 := BigInt256.mulRow a b 3 r2
    have hr0 : r0.magNat = r0S := by
      rw [bigInt256_mulRow_exact a b {} 0 (by decide) (by rw [h_empty, Nat.zero_add]; exact hr0_lt),
          h_empty, Nat.zero_add]
    have hr1 : r1.magNat = r0S + r1S := by
      rw [bigInt256_mulRow_exact a b r0 1 (by decide) (by rw [hr0]; exact hr1_lt), hr0]
    have hr2 : r2.magNat = r0S + r1S + r2S := by
      rw [bigInt256_mulRow_exact a b r1 2 (by decide) (by rw [hr1]; exact hr2_lt), hr1]
    have hmag_fin : r3.magNat = a.magNat * b.magNat := by
      rw [bigInt256_mulRow_exact a b r2 3 (by decide) (by rw [hr2]; exact hlo_lt), hr2]
      exact hlo_eq
    have hmag_pos : 0 < a.magNat * b.magNat :=
      Nat.mul_pos (Nat.pos_of_ne_zero fun h0 => hz (by simp [(bigInt256_isZero_iff a).mpr h0]))
                  (Nat.pos_of_ne_zero fun h0 => hz (by simp [(bigInt256_isZero_iff b).mpr h0]))
    have hnz : r3.isZero = false := Bool.eq_false_iff.mpr fun hc =>
      Nat.ne_of_gt hmag_pos (hmag_fin.symm.trans ((bigInt256_isZero_iff r3).mp hc))
    have hresEq : res = { r3 with neg := (a.neg != b.neg) && !r3.isZero } := hres.symm
    rw [hresEq]; refine ⟨?_, hmag_fin⟩; unfold BigInt256.toInt
    change (if ((a.neg != b.neg) && !r3.isZero) = true then
      -(r3.magNat : Int) else (r3.magNat : Int)) = _
    rw [hmag_fin, hnz]
    cases a.neg <;> cases b.neg <;> simp [Int.natCast_mul, Int.neg_mul, Int.mul_neg]

/-- `distSqrU128` computes the exact squared Euclidean distance across ALL `ValidI64` points. -/
theorem distSqrU128_exact (a b : PointI64) (ha : ValidI64 a) (hb : ValidI64 b) :
    (((distSqrU128 a b).hi.toNat * 2^64 + (distSqrU128 a b).lo.toNat : Nat) : Int) =
      distSqrInt a.toPoint64 b.toPoint64 := by
  unfold distSqrU128 distSqrInt PointI64.toPoint64; dsimp only
  have ⟨_, hdxE⟩ := validCoord_sub_exact hb.1 ha.1; have ⟨_, hdyE⟩ := validCoord_sub_exact hb.2 ha.2
  have hdxL := validCoord_diff_natAbs_lt hb.1 ha.1; have hdyL := validCoord_diff_natAbs_lt hb.2 ha.2
  have hpx := multiplyUInt64_exact (i64AbsU64 (b.x - a.x)) (i64AbsU64 (b.x - a.x))
  have hpy := multiplyUInt64_exact (i64AbsU64 (b.y - a.y)) (i64AbsU64 (b.y - a.y))
  rw [i64AbsU64_toNat, hdxE] at hpx; rw [i64AbsU64_toNat, hdyE] at hpy
  generalize multiplyUInt64 (i64AbsU64 (b.x - a.x)) (i64AbsU64 (b.x - a.x)) = px at hpx ⊢
  generalize multiplyUInt64 (i64AbsU64 (b.y - a.y)) (i64AbsU64 (b.y - a.y)) = py at hpy ⊢
  have hadd := u128_add_exact px.lo px.hi py.lo py.hi (by
    rw [hpx, hpy]
    exact add_lt_pow128_of_lt124 (mul_natAbs_lt_pow124 hdxL hdxL) (mul_natAbs_lt_pow124 hdyL hdyL))
  dsimp only at hadd; rw [hadd, hpx, hpy, int_sq_eq_natAbs_sq, int_sq_eq_natAbs_sq, Int.natCast_add]
private theorem u128_le_one_iff (u : UInt128Struct) :
    (u.hi == 0 && decide (u.lo ≤ 1)) = true ↔
      (((u.hi.toNat * 2^64 + u.lo.toNat : Nat) : Int)) ≤ 1 := by
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      show (1 : Int) = ((1 : Nat) : Int) from rfl, Int.ofNat_le]
  refine ⟨fun ⟨hhi, hlo⟩ => by rw [show u.hi.toNat = 0 by rw [hhi]; rfl, Nat.zero_mul, Nat.zero_add]
                               exact UInt64.le_iff_toNat_le.mp hlo, fun hle => ?_⟩
  have hhi0 : u.hi.toNat = 0 := Classical.byContradiction fun hne => by
    have hm := Nat.mul_le_mul_right (2^64) (Nat.pos_of_ne_zero hne); rw [Nat.one_mul] at hm
    exact Nat.not_le.mpr (Nat.lt_of_le_of_lt hle (by decide : 1 < 2^64))
      (Nat.le_trans hm (Nat.le_add_right _ _))
  refine ⟨UInt64.toNat_inj.mp hhi0, UInt64.le_iff_toNat_le.mpr ?_⟩
  rwa [hhi0, Nat.zero_mul, Nat.zero_add] at hle
private theorem bigInt256_bilin_exact (isAdd : Bool) (a b c d : Int64)
    (ha : a.toInt.natAbs < 2^62) (hb : b.toInt.natAbs < 2^62)
    (hc : c.toInt.natAbs < 2^62) (hd : d.toInt.natAbs < 2^62) :
    let p1 := BigInt256.mul (BigInt256.fromInt64 a) (BigInt256.fromInt64 b)
    let p2 := BigInt256.mul (BigInt256.fromInt64 c) (BigInt256.fromInt64 d)
    let r := if isAdd then BigInt256.add p1 p2 else BigInt256.sub p1 p2
    r.toInt = (if isAdd then a.toInt * b.toInt + c.toInt * d.toInt
               else a.toInt * b.toInt - c.toInt * d.toInt) ∧ r.magNat < 2^125 := by
  have h124 := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 124 < 256 by decide)
  have hmul : ∀ u v : Int64, u.toInt.natAbs < 2^62 → v.toInt.natAbs < 2^62 →
      let p := BigInt256.mul (BigInt256.fromInt64 u) (BigInt256.fromInt64 v)
      p.toInt = u.toInt * v.toInt ∧ p.magNat < 2^124 := fun u v hu hv => by
    have hlt : (BigInt256.fromInt64 u).magNat * (BigInt256.fromInt64 v).magNat < 2^124 := by
      rw [(bigInt256_fromInt64_exact u).2, (bigInt256_fromInt64_exact v).2]
      exact mul_natAbs_lt_pow124 hu hv
    have hm := bigInt256_mul_exact (BigInt256.fromInt64 u) (BigInt256.fromInt64 v)
      (Nat.lt_trans hlt h124)
    exact ⟨by rw [hm.1, (bigInt256_fromInt64_exact u).1, (bigInt256_fromInt64_exact v).1],
           hm.2.symm ▸ hlt⟩
  let p1 := BigInt256.mul (BigInt256.fromInt64 a) (BigInt256.fromInt64 b)
  let p2 := BigInt256.mul (BigInt256.fromInt64 c) (BigInt256.fromInt64 d)
  have ⟨hp1I, hp1L⟩ := hmul a b ha hb; have ⟨hp2I, hp2L⟩ := hmul c d hc hd
  have hp1N : (a.toInt * b.toInt).natAbs < 2^124 := by
    rw [Int.natAbs_mul]; exact mul_natAbs_lt_pow124 ha hb
  have hp2N : (c.toInt * d.toInt).natAbs < 2^124 := by
    rw [Int.natAbs_mul]; exact mul_natAbs_lt_pow124 hc hd
  have hbd : p1.magNat + p2.magNat < 2^256 := Nat.lt_trans
    (by rw [Nat.pow_succ 2 124, Nat.mul_two]; exact Nat.add_lt_add hp1L hp2L)
    (Nat.pow_lt_pow_right (by decide) (show 125 < 256 by decide))
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h := bigInt256_sub_exact p1 p2 hbd
    exact ⟨by change (p1.sub p2).toInt = _; rw [h.1, hp1I, hp2I],
           by change (p1.sub p2).magNat < _; rw [h.2, hp1I, hp2I, Nat.pow_succ 2 124, Nat.mul_two]
              exact Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _) (Nat.add_lt_add hp1N hp2N)⟩
  · have h := bigInt256_add_exact p1 p2 hbd
    exact ⟨by change (p1.add p2).toInt = _; rw [h.1, hp1I, hp2I],
           by change (p1.add p2).magNat < _; rw [h.2, hp1I, hp2I, Nat.pow_succ 2 124, Nat.mul_two]
              exact Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) (Nat.add_lt_add hp1N hp2N)⟩
private theorem rat_sq_sub_expand (u v : Rat) :
    (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
  have h2 : (2 : Rat) * (u * v) = u * v + u * v := by
    rw [show (2 : Rat) = ((1 + 1 : Int) : Rat) from rfl, Rat.intCast_add, Rat.intCast_one,
        Rat.add_mul, Rat.one_mul]
  rw [r_sub_mul', r_mul_sub, r_mul_sub, Rat.mul_comm v u, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg, h2, Rat.neg_add,
      Rat.add_assoc (u * u), ← Rat.add_assoc (-(u * v)) (-(u * v)), ← Rat.add_assoc (u * u)]
private theorem rat_sq_dist_quad (ax ay dx dy t : Rat) :
    (ax - t * dx) * (ax - t * dx) + (ay - t * dy) * (ay - t * dy) =
      (ax * ax + ay * ay) - 2 * t * (ax * dx + ay * dy) + t * t * (dx * dx + dy * dy) := by
  have hm : ∀ a d : Rat, 2 * (a * (t * d)) = 2 * t * (a * d) := fun a d => by
    rw [← Rat.mul_assoc a t d, Rat.mul_comm a t, Rat.mul_assoc t a d, ← Rat.mul_assoc 2 t]
  rw [rat_sq_sub_expand ax (t * dx), rat_sq_sub_expand ay (t * dy),
      r_mul2_swap t dx t dx, r_mul2_swap t dy t dy, hm ax dx, hm ay dy,
      Rat.mul_add (2 * t), Rat.mul_add (t * t), Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.neg_add, r_add2_swap (ax * ax + _) (t * t * (dx * dx)),
      r_add2_swap (ax * ax) (-(2 * t * (ax * dx))) (ay * ay) (-(2 * t * (ay * dy)))]
private theorem rat_sq_dist_ge_end0 {axI ayI dxI dyI : Int} {t : Rat} (ht0 : 0 ≤ t)
    (hqN : axI * dxI + ayI * dyI ≤ 0) (hlS : 0 < dxI * dxI + dyI * dyI) :
    ((axI * axI + ayI * ayI : Int) : Rat) ≤
      ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
      ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) := by
  rw [rat_sq_dist_quad]
  have h1 := Rat.mul_nonneg (rat_sq_nonneg t) (Rat.le_of_lt (Rat.intCast_pos.mpr hlS))
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := 2)) ht0)
    (Rat.intCast_nonneg.mpr (Int.neg_nonneg_of_nonpos hqN))
  simp only [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul] at h1 h2 ⊢
  rw [Rat.sub_eq_add_neg, ← Rat.mul_neg, Rat.add_assoc]
  simpa [Rat.add_zero] using Rat.add_le_add_left.mpr (Rat.add_nonneg h2 h1)
private theorem rat_sq_dist_ge_end1 {axI ayI dxI dyI : Int} {t : Rat} (ht1 : t ≤ 1)
    (hqN : dxI * dxI + dyI * dyI ≤ axI * dxI + ayI * dyI) (hlS : 0 < dxI * dxI + dyI * dyI) :
    (((axI - dxI) * (axI - dxI) + (ayI - dyI) * (ayI - dyI) : Int) : Rat) ≤
      ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
      ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) := by
  let s : Rat := 1 - t; have hs0 : 0 ≤ s := (Rat.le_iff_sub_nonneg t 1).mp ht1
  have hrew : ∀ (u v : Rat), u - t * v = (u - v) - s * (-v) := fun u v => by
    dsimp only [s]; rw [Rat.mul_neg, Rat.sub_eq_add_neg (u - v), Rat.neg_neg, r_sub_mul',
        Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc u (-v), ← Rat.add_assoc (-v) v, Rat.neg_add_cancel, Rat.zero_add]
  rw [hrew (axI : Rat) (dxI : Rat), hrew (ayI : Rat) (dyI : Rat)]
  have hq' : (axI - dxI) * (-dxI) + (ayI - dyI) * (-dyI) ≤ 0 := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg,
        Int.sub_neg, Int.sub_neg, i_add2_swap (-(axI * dxI)) (dxI * dxI),
        Int.add_comm (-(axI * dxI) + -(ayI * dyI))]
    have hneg := Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr hqN)
    rwa [Int.neg_sub, Int.sub_eq_add_neg, Int.neg_add] at hneg
  simpa only [Rat.intCast_sub, Rat.intCast_neg] using
    rat_sq_dist_ge_end0 hs0 hq' (by rwa [Int.neg_mul_neg, Int.neg_mul_neg])
private theorem int_lagrange_2d (ax ay dx dy : Int) :
    (dx * dx + dy * dy) * (ax * ax + ay * ay) =
      (ax * dx + ay * dy) * (ax * dx + ay * dy) + (ax * dy - dx * ay) * (ax * dy - dx * ay) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
      i_mul2_swap dx dx ax ax, Int.mul_comm dx ax, i_mul2_swap dy dy ay ay, Int.mul_comm dy ay,
      i_mul2_swap dy dy ax ax, Int.mul_comm dy ax, i_mul2_swap dx dx ay ay,
      Int.mul_comm (ay * dy) (ax * dx), i_mul2_swap ax dy dx ay, Int.mul_comm dy ay,
      Int.mul_comm (dx * ay) (ax * dy), i_mul2_swap ax dy dx ay, Int.mul_comm dy ay,
      i_add2_swap (ax * dx * (ax * dx) + ax * dx * (ay * dy))
                  (ax * dx * (ay * dy) + ay * dy * (ay * dy))
                  (ax * dy * (ax * dy) + -(ax * dx * (ay * dy)))
                  (-(ax * dx * (ay * dy)) + dx * ay * (dx * ay)),
      i_add2_swap (ax * dx * (ax * dx)) (ax * dx * (ay * dy))
                  (ax * dy * (ax * dy)) (-(ax * dx * (ay * dy))), Int.add_right_neg, Int.add_zero,
      i_add2_swap (ax * dx * (ay * dy)) (ay * dy * (ay * dy))
                  (-(ax * dx * (ay * dy))) (dx * ay * (dx * ay)), Int.add_right_neg, Int.zero_add,
      i_add2_swap (ax * dx * (ax * dx)) (ax * dy * (ax * dy))
                  (ay * dy * (ay * dy)) (dx * ay * (dx * ay)),
      Int.add_comm (ax * dy * (ax * dy)) (ay * dy * (ay * dy)),
      i_add2_swap (ax * dx * (ax * dx)) (dx * ay * (dx * ay))
                  (ay * dy * (ay * dy)) (ax * dy * (ax * dy)),
      Int.add_comm (dx * ay * (dx * ay)) (ax * dy * (ax * dy))]
private theorem rat_lagrange_quad (axI ayI dxI dyI : Int) (t : Rat) :
    let qN := axI * dxI + ayI * dyI; let lS := dxI * dxI + dyI * dyI
    let crI := axI * dyI - dxI * ayI
    (lS : Rat) * (((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
                  ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat))) =
    ((lS : Rat) * t - (qN : Rat)) * ((lS : Rat) * t - (qN : Rat)) + ((crI * crI : Int) : Rat) := by
  dsimp only; rw [rat_sq_dist_quad, rat_sq_sub_expand]
  have hL : ((dxI * dxI + dyI * dyI : Int) : Rat) *
      ((axI : Rat) * (axI : Rat) + (ayI : Rat) * (ayI : Rat)) =
      ((axI * dxI + ayI * dyI : Int) : Rat) * ((axI * dxI + ayI * dyI : Int) : Rat) +
      (((axI * dyI - dxI * ayI) * (axI * dyI - dxI * ayI) : Int) : Rat) := by
    simpa only [Rat.intCast_add, Rat.intCast_mul] using
      congrArg (fun z : Int => (z : Rat)) (int_lagrange_2d axI ayI dxI dyI)
  rw [← Rat.intCast_mul axI dxI, ← Rat.intCast_mul ayI dyI, ← Rat.intCast_add,
      ← Rat.intCast_mul dxI dxI, ← Rat.intCast_mul dyI dyI, ← Rat.intCast_add,
      Rat.mul_add, r_mul_sub, hL]
  generalize ((dxI * dxI + dyI * dyI : Int) : Rat) = L
  generalize ((axI * dxI + ayI * dyI : Int) : Rat) = Q
  have hm1 : L * (2 * t * Q) = 2 * (L * t * Q) := by
    rw [← Rat.mul_assoc L, ← Rat.mul_assoc L 2, Rat.mul_comm L 2, Rat.mul_assoc 2, Rat.mul_assoc 2]
  have hm2 : L * (t * t * L) = L * t * (L * t) := by
    rw [← Rat.mul_assoc L, ← Rat.mul_assoc L t, Rat.mul_assoc (L * t), Rat.mul_comm t L]
  rw [hm1, hm2, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc (Q * Q),
      Rat.add_comm (((axI * dyI - dxI * ayI) * (axI * dyI - dxI * ayI) : Int) : Rat),
      ← Rat.add_assoc (Q * Q), Rat.add_assoc (Q * Q + -(2 * (L * t * Q))),
      Rat.add_comm (((axI * dyI - dxI * ayI) * (axI * dyI - dxI * ayI) : Int) : Rat),
      ← Rat.add_assoc (Q * Q + -(2 * (L * t * Q)))]
  congr 1; rw [Rat.add_comm (Q * Q + _), Rat.add_assoc (L * t * (L * t)),
    Rat.add_comm (Q * Q), ← Rat.add_assoc (L * t * (L * t))]
private theorem seg_dist_le1_end0 {axI ayI dxI dyI : Int}
    (hcase : (dxI = 0 ∧ dyI = 0) ∨ (axI * dxI + ayI * dyI ≤ 0 ∧ 0 < dxI * dxI + dyI * dyI)) :
    axI * axI + ayI * ayI ≤ 1 ↔ ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
      ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) ≤ 1 := by
  refine ⟨fun hle => ⟨0, Rat.le_refl, Rat.natCast_nonneg (a := 1), ?_⟩, fun ⟨t, ht0, _, hle⟩ => ?_⟩
  · rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_zero,
        Rat.add_zero, Rat.add_zero]
    simpa only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] using
      Rat.intCast_le_intCast.mpr hle
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨hqN, hlS⟩
    · rw [Rat.intCast_zero, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_zero,
          Rat.add_zero, Rat.add_zero] at hle
      exact Rat.intCast_le_intCast.mp
        (by simpa only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] using hle)
    · exact Rat.intCast_le_intCast.mp (Rat.le_trans (rat_sq_dist_ge_end0 ht0 hqN hlS) hle)
private theorem seg_dist_le1_end1 {axI ayI dxI dyI : Int}
    (hqN : dxI * dxI + dyI * dyI ≤ axI * dxI + ayI * dyI) (hlS : 0 < dxI * dxI + dyI * dyI) :
    (axI - dxI) * (axI - dxI) + (ayI - dyI) * (ayI - dyI) ≤ 1 ↔ ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
      ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) ≤ 1 := by
  refine ⟨fun hle => ⟨1, Rat.natCast_nonneg (a := 1), Rat.le_refl, ?_⟩, fun ⟨t, _, ht1, hle⟩ =>
    Rat.intCast_le_intCast.mp (Rat.le_trans (rat_sq_dist_ge_end1 ht1 hqN hlS) hle)⟩
  rw [Rat.one_mul, Rat.one_mul]
  simpa only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_one] using
    Rat.intCast_le_intCast.mpr hle
private theorem seg_dist_le1_interior {axI ayI dxI dyI : Int}
    (hqPos : 0 < axI * dxI + ayI * dyI) (hqLt : axI * dxI + ayI * dyI < dxI * dxI + dyI * dyI) :
    (axI * dyI - dxI * ayI) * (axI * dyI - dxI * ayI) - (dxI * dxI + dyI * dyI) ≤ 0 ↔
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
        ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) ≤ 1 := by
  let qN := axI * dxI + ayI * dyI; let lS := dxI * dxI + dyI * dyI
  let crI := axI * dyI - dxI * ayI
  have hlS : 0 < lS := Int.lt_trans hqPos hqLt
  have hlSQ : (0 : Rat) < (lS : Rat) := Rat.intCast_pos.mpr hlS
  constructor
  · intro hle; let tStar : Rat := (qN : Rat) / (lS : Rat)
    have ht0 : (0 : Rat) ≤ tStar := by
      rw [show (0 : Rat) = ((0 : Int) : Rat) / ((1 : Int) : Rat) from (r_div_one 0).symm,
          rat_le_iff_int' (by decide) hlS, Int.zero_mul, Int.mul_one]; exact Int.le_of_lt hqPos
    have ht1 : tStar ≤ 1 := by
      rw [show (1 : Rat) = ((1 : Int) : Rat) / ((1 : Int) : Rat) from (r_div_one 1).symm,
          rat_le_iff_int' hlS (by decide), Int.mul_one, Int.one_mul]; exact Int.le_of_lt hqLt
    refine ⟨tStar, ht0, ht1, ?_⟩; have hne := rat_ne_zero_of_pos hlSQ
    have hlagS := rat_lagrange_quad axI ayI dxI dyI tStar; dsimp only at hlagS
    have hmulT : (lS : Rat) * tStar = (qN : Rat) := by
      dsimp only [tStar]; rw [Rat.mul_comm, Rat.div_mul_cancel hne]
    rw [hmulT, Rat.sub_self, Rat.zero_mul, Rat.zero_add] at hlagS
    have hm := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp
      (Rat.intCast_le_intCast.mpr (i_le_of_sub_nonpos hle))) (Rat.le_of_lt (Rat.inv_pos.mpr hlSQ))
    rw [r_sub_mul', Rat.mul_inv_cancel _ hne] at hm
    have h2 := congrArg (· * (lS : Rat)⁻¹) hlagS
    have hinv : ∀ u : Rat, (lS : Rat) * u * (lS : Rat)⁻¹ = u := fun u => by
      rw [Rat.mul_comm (lS : Rat) u, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
    rw [hinv] at h2; rw [h2]; exact (Rat.le_iff_sub_nonneg _ _).mpr hm
  · rintro ⟨t, _, _, hle⟩
    have hmul := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hle) (Rat.le_of_lt hlSQ)
    rw [r_sub_mul', Rat.one_mul, Rat.mul_comm _ (lS : Rat),
        rat_lagrange_quad axI ayI dxI dyI t] at hmul
    have hsq0 : ((crI * crI : Int) : Rat) ≤
        ((lS : Rat) * t - (qN : Rat)) * ((lS : Rat) * t - (qN : Rat)) +
          ((crI * crI : Int) : Rat) := by
      simpa [Rat.zero_add] using
        Rat.add_le_add_right.mpr (rat_sq_nonneg ((lS : Rat) * t - (qN : Rat)))
    exact i_sub_nonpos
      (Rat.intCast_le_intCast.mp (Rat.le_trans hsq0 ((Rat.le_iff_sub_nonneg _ _).mpr hmul)))
private theorem distSqPointSeg_core_iff (pt a b : PointI64) (dxI dyI axI ayI : Int)
    (qNumB lenSqB crossB : BigInt256) (hpt : ValidI64 pt) (ha : ValidI64 a) (hb : ValidI64 b)
    (hdx : dxI = b.x.toInt - a.x.toInt) (hdy : dyI = b.y.toInt - a.y.toInt)
    (hax : axI = pt.x.toInt - a.x.toInt) (hay : ayI = pt.y.toInt - a.y.toInt)
    (hlS : 0 < dxI * dxI + dyI * dyI)
    (hqV : qNumB.toInt = axI * dxI + ayI * dyI) (hlV : lenSqB.toInt = dxI * dxI + dyI * dyI)
    (hcV : crossB.toInt = axI * dyI - dxI * ayI)
    (hqL : qNumB.magNat < 2^125) (hlL : lenSqB.magNat < 2^125) (hcL : crossB.magNat < 2^125) :
    (if qNumB.sign ≤ 0 then let d2 := distSqrU128 pt a; d2.hi == 0 && decide (d2.lo ≤ 1)
     else if (BigInt256.sub qNumB lenSqB).sign ≥ 0 then
       let d2 := distSqrU128 pt b; d2.hi == 0 && decide (d2.lo ≤ 1)
     else decide ((BigInt256.sub (BigInt256.mul crossB crossB) lenSqB).sign ≤ 0)) = true ↔
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        ((axI : Rat) - t * (dxI : Rat)) * ((axI : Rat) - t * (dxI : Rat)) +
        ((ayI : Rat) - t * (dyI : Rat)) * ((ayI : Rat) - t * (dyI : Rat)) ≤ 1 := by
  have hle0 : ∀ x : BigInt256, x.sign ≤ 0 ↔ x.toInt ≤ 0 := fun x => by
    rw [bigInt256_sign_exact]; exact triSign_le_zero_iff
  have hge0 : ∀ x : BigInt256, x.sign ≥ 0 ↔ x.toInt ≥ 0 := fun x => by
    rw [bigInt256_sign_exact, ge_iff_le, ge_iff_le]; exact triSign_ge_zero_iff
  by_cases hq0 : qNumB.sign ≤ 0
  · rw [ite_eq_left hq0, u128_le_one_iff, distSqrU128_exact pt a hpt ha]
    have hdA : distSqrInt pt.toPoint64 a.toPoint64 = axI * axI + ayI * ayI := by
      unfold distSqrInt PointI64.toPoint64
      rw [hax, hay, ← Int.neg_sub pt.x.toInt, ← Int.neg_sub pt.y.toInt,
          Int.neg_mul_neg, Int.neg_mul_neg]
    rw [hdA]; exact seg_dist_le1_end0 (Or.inr ⟨hqV ▸ (hle0 qNumB).mp hq0, hlS⟩)
  · rw [ite_eq_right hq0]
    have hqPos := hqV ▸ Int.not_le.mp (mt (hle0 qNumB).mpr hq0)
    have hsubQL := bigInt256_sub_exact qNumB lenSqB (Nat.lt_trans (Nat.add_lt_add hqL hlL)
      (by rw [show 2^125 + 2^125 = 2^126 by rw [Nat.pow_succ, Nat.mul_two]]
          exact Nat.pow_lt_pow_right (by decide) (show 126 < 256 by decide)))
    by_cases hq1 : (BigInt256.sub qNumB lenSqB).sign ≥ 0
    · rw [ite_eq_left hq1, u128_le_one_iff, distSqrU128_exact pt b hpt hb]
      have hqGe : dxI * dxI + dyI * dyI ≤ axI * dxI + ayI * dyI := by
        have := (hge0 _).mp hq1; rwa [hsubQL.1, hqV, hlV, ge_iff_le, Int.sub_nonneg] at this
      have hs : ∀ u v w : Int, u - w = -((w - v) - (u - v)) := fun u v w => by
        rw [Int.neg_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc u (-v),
            Int.add_left_comm (-v) (-w), Int.add_left_neg, Int.add_zero]
      have hdB : distSqrInt pt.toPoint64 b.toPoint64 =
          (axI - dxI) * (axI - dxI) + (ayI - dyI) * (ayI - dyI) := by
        unfold distSqrInt PointI64.toPoint64
        rw [hax, hay, hdx, hdy, hs b.x.toInt a.x.toInt pt.x.toInt,
            hs b.y.toInt a.y.toInt pt.y.toInt, Int.neg_mul_neg, Int.neg_mul_neg]
      rw [hdB]; exact seg_dist_le1_end1 hqGe hlS
    · rw [ite_eq_right hq1]
      have hqLt : axI * dxI + ayI * dyI < dxI * dxI + dyI * dyI := by
        have := mt (hge0 _).mpr hq1; rw [hsubQL.1, hqV, hlV, ge_iff_le, Int.sub_nonneg] at this
        exact Int.not_le.mp this
      have hcrSqL : crossB.magNat * crossB.magNat < 2^250 := by
        have := Nat.mul_lt_mul'' hcL hcL; rwa [← Nat.pow_add] at this
      have hcrSq := bigInt256_mul_exact crossB crossB
        (Nat.lt_trans hcrSqL (Nat.pow_lt_pow_right (by decide) (show 250 < 256 by decide)))
      have hsubCL := bigInt256_sub_exact (BigInt256.mul crossB crossB) lenSqB (by
        rw [hcrSq.2]
        exact Nat.lt_trans (Nat.add_lt_add hcrSqL
            (Nat.lt_trans hlL (Nat.pow_lt_pow_right (by decide) (show 125 < 250 by decide))))
          (by rw [show 2^250 + 2^250 = 2^251 by rw [Nat.pow_succ, Nat.mul_two]]
              exact Nat.pow_lt_pow_right (by decide) (show 251 < 256 by decide)))
      rw [decide_eq_true_eq, hle0, hsubCL.1, hcrSq.1, hcV, hlV]
      exact seg_dist_le1_interior hqPos hqLt

/--
  `distSqPointSegLeOne256` is bit-exact across ALL `ValidI64` points with zero overflow:
  returns `true` iff the exact rational squared distance from `pt` to closed segment `[a, b]`
  is `≤ 1`.
-/
theorem distSqPointSegLeOne256_iff (pt a b : PointI64)
    (hpt : ValidI64 pt) (ha : ValidI64 a) (hb : ValidI64 b) :
    distSqPointSegLeOne256 pt a b = true ↔
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        let px := (pt.x.toInt : Rat) -
          ((a.x.toInt : Rat) + t * ((b.x.toInt - a.x.toInt : Int) : Rat))
        let py := (pt.y.toInt : Rat) -
          ((a.y.toInt : Rat) + t * ((b.y.toInt - a.y.toInt : Int) : Rat))
        px * px + py * py ≤ 1 := by
  have hsubR : ∀ u v d t : Rat, u - (v + t * d) = (u - v) - t * d := fun u v d t => by
    rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg]
  suffices hmain : distSqPointSegLeOne256 pt a b = true ↔
      ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
        (((pt.x.toInt - a.x.toInt : Int) : Rat) - t * ((b.x.toInt - a.x.toInt : Int) : Rat)) *
        (((pt.x.toInt - a.x.toInt : Int) : Rat) - t * ((b.x.toInt - a.x.toInt : Int) : Rat)) +
        (((pt.y.toInt - a.y.toInt : Int) : Rat) - t * ((b.y.toInt - a.y.toInt : Int) : Rat)) *
        (((pt.y.toInt - a.y.toInt : Int) : Rat) - t * ((b.y.toInt - a.y.toInt : Int) : Rat)) ≤ 1 by
    refine hmain.trans ⟨fun ⟨t, h0, h1, hle⟩ => ⟨t, h0, h1, ?_⟩,
      fun ⟨t, h0, h1, hle⟩ => ⟨t, h0, h1, ?_⟩⟩
    · dsimp only; rwa [hsubR, hsubR, ← Rat.intCast_sub, ← Rat.intCast_sub]
    · dsimp only at hle; rwa [hsubR, hsubR, ← Rat.intCast_sub, ← Rat.intCast_sub] at hle
  have ⟨_, hdxE⟩ := validCoord_sub_exact hb.1 ha.1
  have ⟨_, hdyE⟩ := validCoord_sub_exact hb.2 ha.2
  have ⟨_, haxE⟩ := validCoord_sub_exact hpt.1 ha.1
  have ⟨_, hayE⟩ := validCoord_sub_exact hpt.2 ha.2
  unfold distSqPointSegLeOne256
  let dx := b.x - a.x; let dy := b.y - a.y; let ax := pt.x - a.x; let ay := pt.y - a.y
  let bdx := BigInt256.fromInt64 dx; let bdy := BigInt256.fromInt64 dy
  let bax := BigInt256.fromInt64 ax; let bay := BigInt256.fromInt64 ay
  let qNumB := BigInt256.add (BigInt256.mul bax bdx) (BigInt256.mul bay bdy)
  let lenSqB := BigInt256.add (BigInt256.mul bdx bdx) (BigInt256.mul bdy bdy)
  let crossB := BigInt256.sub (BigInt256.mul bax bdy) (BigInt256.mul bdx bay)
  change (if (dx == 0 && dy == 0) = true then
      let d2 := distSqrU128 pt a; d2.hi == 0 && decide (d2.lo ≤ 1)
    else if qNumB.sign ≤ 0 then let d2 := distSqrU128 pt a; d2.hi == 0 && decide (d2.lo ≤ 1)
    else if (BigInt256.sub qNumB lenSqB).sign ≥ 0 then
      let d2 := distSqrU128 pt b; d2.hi == 0 && decide (d2.lo ≤ 1)
    else decide ((BigInt256.sub (BigInt256.mul crossB crossB) lenSqB).sign ≤ 0)) = true ↔ _
  by_cases hzero : (dx == 0 && dy == 0) = true
  · rw [ite_eq_left hzero, u128_le_one_iff, distSqrU128_exact pt a hpt ha]
    simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    have hdA : distSqrInt pt.toPoint64 a.toPoint64 =
        (pt.x.toInt - a.x.toInt) * (pt.x.toInt - a.x.toInt) +
        (pt.y.toInt - a.y.toInt) * (pt.y.toInt - a.y.toInt) := by
      unfold distSqrInt PointI64.toPoint64
      rw [← Int.neg_sub pt.x.toInt a.x.toInt, ← Int.neg_sub pt.y.toInt a.y.toInt,
          Int.neg_mul_neg, Int.neg_mul_neg]
    rw [hdA]; exact seg_dist_le1_end0 (Or.inl ⟨hdxE ▸ congrArg Int64.toInt hzero.1,
      hdyE ▸ congrArg Int64.toInt hzero.2⟩)
  · rw [ite_eq_right hzero]
    have hlen_pos : 0 < (b.x.toInt - a.x.toInt) * (b.x.toInt - a.x.toInt) +
        (b.y.toInt - a.y.toInt) * (b.y.toInt - a.y.toInt) := by
      have hne : b.x.toInt - a.x.toInt ≠ 0 ∨ b.y.toInt - a.y.toInt ≠ 0 :=
        Classical.byContradiction fun hc => by
          apply hzero; simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨Int64.toInt_inj.mp (hdxE.trans (Classical.byContradiction fun h => hc (Or.inl h))),
                 Int64.toInt_inj.mp (hdyE.trans (Classical.byContradiction fun h => hc (Or.inr h)))⟩
      rw [int_sq_eq_natAbs_sq, int_sq_eq_natAbs_sq, ← Int.natCast_add]
      apply Int.natCast_pos.mpr; rcases hne with h | h
      · exact Nat.add_pos_left (Nat.mul_pos (Int.natAbs_pos.mpr h) (Int.natAbs_pos.mpr h)) _
      · exact Nat.add_pos_right _ (Nat.mul_pos (Int.natAbs_pos.mpr h) (Int.natAbs_pos.mpr h))
    have hdxL := validCoord_sub_natAbs_lt hb.1 ha.1
    have hdyL := validCoord_sub_natAbs_lt hb.2 ha.2
    have haxL := validCoord_sub_natAbs_lt hpt.1 ha.1
    have hayL := validCoord_sub_natAbs_lt hpt.2 ha.2
    have ⟨hqV, hqL⟩ := bigInt256_bilin_exact true ax dx ay dy haxL hdxL hayL hdyL
    have ⟨hlV, hlL⟩ := bigInt256_bilin_exact true dx dx dy dy hdxL hdxL hdyL hdyL
    have ⟨hcV, hcL⟩ := bigInt256_bilin_exact false ax dy dx ay haxL hdyL hdxL hayL
    simp only [↓reduceIte] at hqV hqL hlV hlL
    simp only [Bool.false_eq_true, ↓reduceIte] at hcV hcL
    rw [show ax.toInt = pt.x.toInt - a.x.toInt from haxE,
        show ay.toInt = pt.y.toInt - a.y.toInt from hayE] at hqV hcV
    rw [show dx.toInt = b.x.toInt - a.x.toInt from hdxE,
        show dy.toInt = b.y.toInt - a.y.toInt from hdyE] at hqV hlV hcV
    exact distSqPointSeg_core_iff pt a b _ _ _ _ qNumB lenSqB crossB hpt ha hb rfl rfl rfl rfl
      hlen_pos hqV hlV hcV hqL hlL hcL

end

end LeanQbe.T.Examples.Clipper2.Proofs
