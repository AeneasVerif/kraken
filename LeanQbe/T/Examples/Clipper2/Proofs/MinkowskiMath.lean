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

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.MinkowskiMath: Machine-checked Track A (exact `Int`/`Rat`)
  and Track B Part 1 (fixed-width `Int64` 128-bit) correctness proofs for
  `LeanQbe.T.Examples.Clipper2.Ref.Minkowski` (Track B Part 2 IEEE-754 binary64 `PathD`
  scaling/unscaling error bounds live in `LeanQbe.T.Examples.Clipper2.Proofs.MinkowskiFloatMath`).
  Proves:
  1. `minkQuad_area2_exact`, `orientMinkQuad_nonneg`, `orientMinkQuad_pos`,
     `minkowskiQuads_all_valid`: exact parallelogram signed area identity and non-negative area.
  2. **Track A (`minkowskiQuads_geom_spec`)**: non-negative area AND full exact geometric set
     coverage over `PointQ`.
  3. Export C-array serialization header length and lossless round-trip bijection (`useZ = false`
     and `useZ = true`, including empty paths), `scaleArcTolerance`, `checkPrecisionRange`, and
     `NearCollinear` zero-distance soundness.
  4. **Track B Part 1 (`sumOkI64_iff`, `coordInRangeI64_iff`, `minkowskiCombinedBoundsI64_iff`,
     `minkowskiCombinedBoundsI64_regressions`, `minkowskiQuadsI64_valid_and_oriented`)**:
     unconditional 128-bit `Int64` bounds & orientation equivalence (commits `ff64004`, `97bf7a4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Int` / `Rat` / `Int64` Micro-Kit -/

private theorem mm_i_add_neg (a : Int) : a + -a = 0 := by rw [← Int.sub_eq_add_neg, Int.sub_self]
private theorem mm_i_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b, Int.add_left_comm b c d, ← Int.add_assoc a c]

private theorem mm_i_edge_yx (x1 y1 x2 y2 : Int) :
    (y1 + y2) * (x1 - x2) = (x1 * y2 - x2 * y1) + (x1 * y1 - x2 * y2) := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y1 x1, Int.mul_comm y1 x2,
    Int.mul_comm y2 x1, Int.mul_comm y2 x2, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm (x1 * y1), mm_i_add4,
    Int.add_comm (-(x2 * y1))]

private theorem mm_i_edge_xy (x1 y1 x2 y2 : Int) :
    (x1 + x2) * (y2 - y1) = (x1 * y2 - x2 * y1) - (x1 * y1 - x2 * y2) := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    mm_i_add4, Int.add_comm (-(x1 * y1)) (-(x2 * y1)), mm_i_add4, Int.add_comm (x2 * y2)]

private theorem mm_i_sum_yx (c1 c2 c3 c4 pa pb pc pd : Int) :
    (c4 + (pd - pa)) + (c1 + (pa - pb)) + (c2 + (pb - pc)) + (c3 + (pc - pd)) =
      c1 + c2 + c3 + c4 := by
  rw [mm_i_add4 c4, mm_i_add4 (c4 + c1), mm_i_add4 (c4 + c1 + c2),
    i_sub_add_sub pd pb pa, i_sub_add_sub pd pc pb, i_sub_add_sub pd pd pc, Int.sub_self,
    Int.add_zero, Int.add_assoc c4 c1, Int.add_assoc c4 (c1 + c2), Int.add_comm c4]

private theorem mm_i_sum_xy (c1 c2 c3 c4 pa pb pc pd : Int) :
    (c1 - (pa - pb)) + (c2 - (pb - pc)) + (c3 - (pc - pd)) + (c4 - (pd - pa)) =
      c1 + c2 + c3 + c4 := by
  have ht : (pa - pb) + (pb - pc) + (pc - pd) + (pd - pa) = 0 := by
    rw [i_sub_add_sub pa pc pb, i_sub_add_sub pa pd pc, i_sub_add_sub pa pa pd, Int.sub_self]
  generalize pa - pb = d1 at ht ⊢; generalize pb - pc = d2 at ht ⊢
  generalize pc - pd = d3 at ht ⊢; generalize pd - pa = d4 at ht ⊢
  simp only [Int.sub_eq_add_neg]
  rw [mm_i_add4 c1, mm_i_add4 (c1 + c2), mm_i_add4 (c1 + c2 + c3),
    ← Int.neg_add, ← Int.neg_add, ← Int.neg_add, ht, Int.neg_zero, Int.add_zero]

private theorem area2Spec_quad (a b c d : Point64) :
    area2Spec #[a, b, c, d] = quadArea2 a b c d := by
  unfold area2Spec quadArea2
  simp only [Array.size, List.length_cons, List.length_nil]
  change 0 + (d.y + a.y) * (d.x - a.x) + (a.y + b.y) * (a.x - b.x) +
         (b.y + c.y) * (b.x - c.x) + (c.y + d.y) * (c.x - d.x) = _
  rw [Int.zero_add, mm_i_edge_yx d.x d.y a.x a.y, mm_i_edge_yx a.x a.y b.x b.y,
    mm_i_edge_yx b.x b.y c.x c.y, mm_i_edge_yx c.x c.y d.x d.y,
    mm_i_edge_xy a.x a.y b.x b.y, mm_i_edge_xy b.x b.y c.x c.y,
    mm_i_edge_xy c.x c.y d.x d.y, mm_i_edge_xy d.x d.y a.x a.y,
    mm_i_sum_yx, mm_i_sum_xy]

private theorem mm_i_edge_rev (x1 y1 x2 y2 : Int) :
    (x2 + x1) * (y1 - y2) = -((x1 + x2) * (y2 - y1)) := by
  rw [Int.add_comm x2 x1, ← Int.neg_sub y2 y1, Int.mul_neg]

private theorem quadArea2_reverse (a b c d : Point64) :
    quadArea2 d c b a = -quadArea2 a b c d := by
  unfold quadArea2
  rw [mm_i_edge_rev c.x c.y d.x d.y, mm_i_edge_rev b.x b.y c.x c.y,
    mm_i_edge_rev a.x a.y b.x b.y, mm_i_edge_rev d.x d.y a.x a.y,
    Int.neg_add, Int.neg_add, Int.neg_add]
  generalize -((a.x + b.x) * (b.y - a.y)) = t1; generalize -((b.x + c.x) * (c.y - b.y)) = t2
  generalize -((c.x + d.x) * (d.y - c.y)) = t3; generalize -((d.x + a.x) * (a.y - d.y)) = t4
  rw [Int.add_assoc t3 t2 t1, Int.add_comm t3 (t2 + t1), Int.add_comm t2 t1,
    Int.add_assoc (t1 + t2) t3 t4, Int.add_comm (t1 + t2) (t3 + t4), Int.add_comm t3 t4]

private theorem mm_i_para_core (ax bx cx dx dy1 dy2 : Int) :
    (ax + bx) * dy1 + (bx + cx) * dy2 + (cx + dx) * (-dy1) + (dx + ax) * (-dy2) =
      ((bx + cx) - (dx + ax)) * dy2 + ((ax + bx) - (cx + dx)) * dy1 := by
  rw [Int.mul_neg, Int.mul_neg, Int.sub_mul, Int.sub_mul]
  generalize (ax + bx) * dy1 = u; generalize (bx + cx) * dy2 = v
  generalize (cx + dx) * dy1 = w; generalize (dx + ax) * dy2 = z
  simp only [Int.sub_eq_add_neg]
  rw [Int.add_assoc u v (-w), Int.add_comm u (v + -w), Int.add_assoc (v + -w) u (-z),
    Int.add_comm u (-z), mm_i_add4 v (-w) (-z) u, Int.add_comm (-w) u]

private theorem mm_i_add_sub_cancel_r (a b c : Int) : (a + c) - (b + c) = a - b := by
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc a c, Int.add_left_comm c (-b) (-c),
    mm_i_add_neg, Int.add_zero, ← Int.sub_eq_add_neg]

private theorem mm_i_add_sub_cancel_l (a b c : Int) : (c + a) - (c + b) = a - b := by
  rw [Int.add_comm c a, Int.add_comm c b, mm_i_add_sub_cancel_r]

private theorem quadArea2_parallelogram (px0 py0 px1 py1 qx0 qy0 qx1 qy1 s : Int) :
    quadArea2
      ⟨px0 + s * qx0, py0 + s * qy0, 0⟩ ⟨px1 + s * qx0, py1 + s * qy0, 0⟩
      ⟨px1 + s * qx1, py1 + s * qy1, 0⟩ ⟨px0 + s * qx1, py0 + s * qy1, 0⟩ =
    2 * s * ((px1 - px0) * (qy1 - qy0) - (py1 - py0) * (qx1 - qx0)) := by
  unfold quadArea2; dsimp only
  have hdy1 : (py1 + s * qy0) - (py0 + s * qy0) = py1 - py0 := mm_i_add_sub_cancel_r ..
  have hdy3 : (py0 + s * qy1) - (py1 + s * qy1) = -(py1 - py0) := by
    rw [mm_i_add_sub_cancel_r, Int.neg_sub]
  have hdy2 : (py1 + s * qy1) - (py1 + s * qy0) = s * (qy1 - qy0) := by
    rw [mm_i_add_sub_cancel_l, ← Int.mul_sub]
  have hdy4 : (py0 + s * qy0) - (py0 + s * qy1) = -(s * (qy1 - qy0)) := by
    rw [mm_i_add_sub_cancel_l, ← Int.mul_sub, ← Int.mul_neg, Int.neg_sub]
  rw [hdy1, hdy2, hdy3, hdy4, mm_i_para_core]
  have hx1 : (px1 + s * qx0 + (px1 + s * qx1)) - (px0 + s * qx1 + (px0 + s * qx0)) =
      2 * (px1 - px0) := by
    rw [mm_i_add4 px1, mm_i_add4 px0, Int.add_comm (s * qx1), mm_i_add_sub_cancel_r,
      Int.two_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, mm_i_add4]
  have hx2 : (px0 + s * qx0 + (px1 + s * qx0)) - (px1 + s * qx1 + (px0 + s * qx1)) =
      -(2 * s * (qx1 - qx0)) := by
    rw [mm_i_add4 px0, mm_i_add4 px1, Int.add_comm px1 px0, mm_i_add_sub_cancel_l,
      ← Int.two_mul, ← Int.two_mul, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_sub,
      ← Int.mul_neg, Int.neg_sub]
  rw [hx1, hx2, Int.neg_mul, ← Int.sub_eq_add_neg, Int.mul_assoc 2 (px1 - px0),
    Int.mul_left_comm (px1 - px0) s, ← Int.mul_assoc 2 s,
    Int.mul_assoc (2 * s) (qx1 - qx0), Int.mul_comm (qx1 - qx0) (py1 - py0), ← Int.mul_sub]

private theorem mm_r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem mm_r_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
private theorem mm_r_add4_rev (a b c d : Rat) : a + b + c + d = d + c + b + a := by
  rw [Rat.add_assoc a b c, Rat.add_comm a (b + c), Rat.add_comm b c, Rat.add_comm (c + b + a) d,
    ← Rat.add_assoc d (c + b) a, ← Rat.add_assoc d c b]
private theorem mm_r_sum4_ad {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1) :
    wA + wD = 1 - (wB + wC) := by
  have h1 : (wA + wD) + (wB + wC) = 1 := by
    rw [← hsum, Rat.add_assoc wA wB wC, Rat.add_comm wA (wB + wC),
      Rat.add_assoc (wB + wC) wA wD, Rat.add_comm (wB + wC)]
  have h2 := congrArg (· - (wB + wC)) h1
  rwa [Rat.sub_eq_add_neg ((wA + wD) + _), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
private theorem mm_r_sum4_ab {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1) :
    wA + wB = 1 - (wC + wD) := by
  have h1 : (wA + wB) + (wC + wD) = 1 := by rwa [← Rat.add_assoc]
  have h2 := congrArg (· - (wC + wD)) h1
  rwa [Rat.sub_eq_add_neg ((wA + wB) + _), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2

private theorem mm_r_quad_affine_add {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1)
    (p0 p1 q0 q1 : Rat) :
    wA * (p0 + q0) + wB * (p1 + q0) + wC * (p1 + q1) + wD * (p0 + q1) =
      ((1 - (wB + wC)) * p0 + (wB + wC) * p1) +
      ((1 - (wC + wD)) * q0 + (wC + wD) * q1) := by
  rw [← mm_r_sum4_ad hsum, ← mm_r_sum4_ab hsum, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add,
    Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]
  rw [mm_r_add4 (wA * p0), mm_r_add4 (wA * p0 + wB * p1), mm_r_add4 (wA * p0 + wB * p1 + wC * p1)]
  congr 1
  · rw [Rat.add_assoc (wA * p0), Rat.add_comm (wA * p0), Rat.add_assoc (wB * p1 + wC * p1),
      Rat.add_comm (wB * p1 + wC * p1)]
  · rw [Rat.add_assoc (wA * q0 + wB * q0)]

private theorem mm_r_quad_affine_sub {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1)
    (p0 p1 q0 q1 : Rat) :
    wA * (p0 - q0) + wB * (p1 - q0) + wC * (p1 - q1) + wD * (p0 - q1) =
      ((1 - (wB + wC)) * p0 + (wB + wC) * p1) -
      ((1 - (wC + wD)) * q0 + (wC + wD) * q1) := by
  have h := mm_r_quad_affine_add hsum p0 p1 (-q0) (-q1)
  simp only [Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_add] at h ⊢
  exact h

private theorem ma_natAbs_le_iff {z : Int} {m : Nat} :
    z.natAbs ≤ m ↔ -(m : Int) ≤ z ∧ z ≤ (m : Int) := by
  refine ⟨fun h => ⟨?_, Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr h)⟩, fun ⟨hlo, hhi⟩ => ?_⟩
  · have h1 := Int.neg_le_neg (Int.le_trans (Int.natAbs_neg z ▸ Int.le_natAbs) (Int.ofNat_le.mpr h))
    rwa [Int.neg_neg] at h1
  · by_cases hn : 0 ≤ z
    · exact Int.ofNat_le.mp (Int.natAbs_of_nonneg hn ▸ hhi)
    · have h1 := Int.neg_le_neg hlo; rw [Int.neg_neg] at h1
      exact Int.ofNat_le.mp (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hn)) ▸ h1)

private theorem ma_i64_natAbs_le (a : Int64) : a.toInt.natAbs ≤ 2^63 :=
  ma_natAbs_le_iff.mpr ⟨a.le_toInt, Int.le_of_lt a.toInt_lt⟩

private theorem minCoordI64_toInt : minCoordI64.toInt = MIN_COORD := by
  unfold minCoordI64 MIN_COORD MAX_COORD
  exact int64_ofInt_toInt_exact (by decide) (by decide)

private theorem maxCoordI64_toInt : maxCoordI64.toInt = MAX_COORD := by
  unfold maxCoordI64 MAX_COORD
  exact int64_ofInt_toInt_exact (by decide) (by decide)

private theorem ma_i64_min_le (a b : Int64) :
    (if a < b then a else b).toInt ≤ b.toInt ∧ (if a < b then a else b).toInt ≤ a.toInt := by
  by_cases h : a < b
  · rw [ite_eq_left h]; exact ⟨Int.le_of_lt (Int64.lt_iff_toInt_lt.mp h), Int.le_refl _⟩
  · rw [ite_eq_right h]
    exact ⟨Int.le_refl _, Int.not_lt.mp fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)⟩

private theorem ma_i64_le_max (a b : Int64) :
    b.toInt ≤ (if a > b then a else b).toInt ∧ a.toInt ≤ (if a > b then a else b).toInt := by
  by_cases h : a > b
  · rw [ite_eq_left h]; exact ⟨Int.le_of_lt (Int64.lt_iff_toInt_lt.mp h), Int.le_refl _⟩
  · rw [ite_eq_right h]
    exact ⟨Int.le_refl _, Int.not_lt.mp fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)⟩

private theorem ma_sub_le_sub {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_le_add h1 (Int.neg_le_neg h2)

private theorem ma_triSign_neg_iff (z : Int) (isSum : Bool) :
    ((if isSum then triSign z else -triSign z) < 0) ↔
      (2 * (if isSum then (1 : Int) else -1) * z < 0) := by
  unfold triSign
  rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
  · have hng : ¬(z > 0) := Int.not_lt.mpr (Int.le_of_lt hlt)
    rw [ite_eq_right hng, ite_eq_left hlt]
    cases isSum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < 2 * (-1 : Int) * z := by
        rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
        exact Int.neg_pos_of_neg (Int.mul_neg_of_pos_of_neg (by decide) hlt)
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.not_lt.mpr (Int.le_of_lt hpos))⟩
    · simp only [↓reduceIte, Int.mul_one]
      exact ⟨fun _ => Int.mul_neg_of_pos_of_neg (by decide) hlt, fun _ => by decide⟩
  · have hng : ¬((0 : Int) > 0) := Int.lt_irrefl 0
    have hnl : ¬((0 : Int) < 0) := Int.lt_irrefl 0
    rw [ite_eq_right hng, ite_eq_right hnl, Int.mul_zero]
    cases isSum <;> exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.lt_irrefl 0)⟩
  · rw [ite_eq_left hgt]
    cases isSum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hneg : 2 * (-1 : Int) * z < 0 := by
        rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
        exact Int.neg_neg_of_pos (Int.mul_pos (by decide) hgt)
      exact ⟨fun _ => hneg, fun _ => by decide⟩
    · simp only [↓reduceIte, Int.mul_one]
      have hpos : 0 < 2 * z := Int.mul_pos (by decide) hgt
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (Int.not_lt.mpr (Int.le_of_lt hpos))⟩

private theorem ma_edge_idx_lt {n k : Nat} {isClosed : Bool} (hn : 0 < n)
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
      have hle : k + 1 ≤ n - 1 := hk
      have h1 : 1 ≤ n := hn
      have hlt : k + 1 < n - 1 + 1 := Nat.lt_of_le_of_lt hle (Nat.lt_succ_self _)
      rwa [Nat.sub_add_cancel h1] at hlt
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

private theorem ma_pat_idx_lt {n j : Nat} (hj : j < n) :
    (if j == 0 then n - 1 else j - 1) < n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  by_cases hj0 : j = 0
  · subst hj0; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.sub_lt hn (by decide)
  · rw [ite_eq_right (by rw [beq_false_of_ne hj0]; decide)]
    exact Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj

private theorem ma_pos_of_or_beq_false {a b : Nat} (h : ¬((a == 0 || b == 0) = true)) :
    0 < a ∧ 0 < b := by
  have ha : a ≠ 0 := fun h0 => h (by simp [h0])
  have hb : b ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb⟩

public section

/--
  1. **Exact Parallelogram Signed Area Theorem**:
  For any path edge `(pg, pi)` and pattern edge `(qh, qj)`, the Minkowski quad
  `(pg ± qh, pi ± qh, pi ± qj, pg ± qj)` has signed `2 × Area` identically equal to
  `2 * σ * ((pi - pg) × (qj - qh))` (where `σ = +1` for Sum and `σ = -1` for Diff).
-/
theorem minkQuad_area2_exact (isSum : Bool) (pg pi qh qj : Point64) :
    let a := minkCombine isSum pg qh
    let b := minkCombine isSum pi qh
    let c := minkCombine isSum pi qj
    let d := minkCombine isSum pg qj
    let σ : Int := if isSum then 1 else -1
    quadArea2 a b c d =
      2 * σ * ((pi.x - pg.x) * (qj.y - qh.y) - (pi.y - pg.y) * (qj.x - qh.x)) := by
  unfold minkCombine
  cases isSum
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : ∀ a b : Int, a - b = a + (-1) * b := fun a b => by
      rw [Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg]
    have hp := quadArea2_parallelogram pg.x pg.y pi.x pi.y qh.x qh.y qj.x qj.y (-1)
    simpa only [← hsub] using hp
  · simp only [↓reduceIte]
    have hp := quadArea2_parallelogram pg.x pg.y pi.x pi.y qh.x qh.y qj.x qj.y 1
    simpa only [Int.one_mul] using hp

/--
  2. **Non-Negative Orientation of Minkowski Quads (`clipper.minkowski.h:65-67`)**:
  Every quad returned by `orientMinkQuad` has 4 vertices and `area2Spec q ≥ 0` (matching C++
  `IsPositive` = `Area >= 0`), and strictly `> 0` whenever the parallelogram is non-degenerate.
-/
theorem orientMinkQuad_nonneg (isSum : Bool) (pg pi qh qj : Point64) :
    let q := orientMinkQuad isSum pg pi qh qj
    q.size = 4 ∧ area2Spec q ≥ 0 := by
  unfold orientMinkQuad
  dsimp only
  generalize ha : minkCombine isSum pg qh = a
  generalize hb : minkCombine isSum pi qh = b
  generalize hc : minkCombine isSum pi qj = c
  generalize hd : minkCombine isSum pg qj = d
  by_cases hlt : quadArea2 a b c d < 0
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    rw [area2Spec_quad, quadArea2_reverse]
    exact Int.le_of_lt (Int.neg_pos_of_neg hlt)
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    rw [area2Spec_quad]
    exact Int.not_lt.mp hlt

theorem orientMinkQuad_pos (isSum : Bool) (pg pi qh qj : Point64)
    (hne : quadArea2 (minkCombine isSum pg qh) (minkCombine isSum pi qh)
      (minkCombine isSum pi qj) (minkCombine isSum pg qj) ≠ 0) :
    let q := orientMinkQuad isSum pg pi qh qj
    q.size = 4 ∧ area2Spec q > 0 := by
  unfold orientMinkQuad
  dsimp only
  generalize ha : minkCombine isSum pg qh = a at hne ⊢
  generalize hb : minkCombine isSum pi qh = b at hne ⊢
  generalize hc : minkCombine isSum pi qj = c at hne ⊢
  generalize hd : minkCombine isSum pg qj = d at hne ⊢
  by_cases hlt : quadArea2 a b c d < 0
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    rw [area2Spec_quad, quadArea2_reverse]
    exact Int.neg_pos_of_neg hlt
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    rw [area2Spec_quad]
    exact (Int.lt_or_eq_of_le (Int.not_lt.mp hlt)).elim id (fun e => absurd e.symm hne)

/--
  3. **Global Minkowski Quad-Mesh Invariant (`detail::Minkowski`)**:
  EVERY quad emitted by `minkowskiQuads pattern path isSum isClosed` has exactly 4 vertices
  and non-negative signed area (`area2Spec q ≥ 0`).
-/
theorem minkowskiQuads_all_valid (pattern path : Path64) (isSum isClosed : Bool) :
    ∀ q ∈ minkowskiQuads pattern path isSum isClosed, q.size = 4 ∧ area2Spec q ≥ 0 := by
  intro q hmem
  unfold minkowskiQuads at hmem
  dsimp only at hmem
  by_cases hempty : (pattern.size == 0 || path.size == 0) = true
  · rw [ite_eq_left hempty] at hmem; cases hmem
  · rw [ite_eq_right hempty] at hmem
    simp only [List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨⟨pg, pi⟩, _, ⟨qh, qj⟩, _, rfl⟩
    exact orientMinkQuad_nonneg isSum pg pi qh qj

/-! ### 4 & 5. Export C-Array Serialization Exact Length & Roundtrip Bijection -/

private theorem decodePoints_encodePoints (useZ : Bool) (pts : List Point64) (suffix : List Int)
    (hz : useZ = false → ∀ p ∈ pts, p.z = 0) :
    decodePoints useZ pts.length (encodePoints useZ pts ++ suffix) = some (pts, suffix) := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    have hrest : useZ = false → ∀ q ∈ rest, q.z = 0 :=
      fun hf q hq => hz hf q (List.mem_cons_of_mem p hq)
    have hih := ih hrest
    simp only [List.length_cons, encodePoints, List.flatMap_cons, List.append_assoc]
    cases useZ
    · have hpz : p.z = 0 := hz rfl p (List.mem_cons_self ..)
      change (match decodePoints false rest.length (encodePoints false rest ++ suffix) with
        | some (pts, rem) => some (⟨p.x, p.y, 0⟩ :: pts, rem)
        | none => none) = some (p :: rest, suffix)
      rw [hih]
      cases p with
      | mk px py pz =>
        dsimp only at hpz; subst hpz; rfl
    · change (match decodePoints true rest.length (encodePoints true rest ++ suffix) with
        | some (pts, rem) => some (⟨p.x, p.y, p.z⟩ :: pts, rem)
        | none => none) = some (p :: rest, suffix)
      rw [hih]

private theorem decodeCPathsBody_encode (useZ : Bool) (paths : List (List Point64))
    (suffix : List Int) (hz : useZ = false → ∀ p ∈ paths, ∀ pt ∈ p, pt.z = 0) :
    decodeCPathsBody useZ paths.length (paths.flatMap (encodeOneCPath useZ) ++ suffix) =
      some (paths, suffix) := by
  induction paths with
  | nil => rfl
  | cons p rest ih =>
    have hrest : useZ = false → ∀ q ∈ rest, ∀ pt ∈ q, pt.z = 0 :=
      fun hf q hq => hz hf q (List.mem_cons_of_mem p hq)
    have hp : useZ = false → ∀ pt ∈ p, pt.z = 0 :=
      fun hf => hz hf p (List.mem_cons_self ..)
    have hih := ih hrest
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    change (if (p.length : Int) < 0 then none
      else match decodePoints useZ (p.length : Int).toNat
          (encodePoints useZ p ++ (rest.flatMap (encodeOneCPath useZ) ++ suffix)) with
        | some (pts, rem1) =>
          match decodeCPathsBody useZ rest.length rem1 with
          | some (more, rem2) => some (pts :: more, rem2)
          | none => none
        | none => none) = some (p :: rest, suffix)
    have hnn : ¬ ((p.length : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg p.length)
    rw [ite_eq_right hnn, Int.toNat_natCast, decodePoints_encodePoints useZ p _ hp]
    dsimp only
    rw [hih]

/--
  4. **Export Buffer-Length Invariant (`GetPathCountAndCPathsArrayLen`)**:
  The first header slot `arr[0]` of `createCPaths64 useZ paths` ALWAYS equals the exact
  total array length `arr.length` (preventing heap buffer overflow or under-allocation).
-/
theorem createCPaths64_header_len_exact (useZ : Bool) (paths : List (List Point64)) :
    let arr := createCPaths64 useZ paths
    arr.head? = some (arr.length : Int) := by
  unfold createCPaths64
  simp only [List.head?_cons, List.length_cons, Option.some.injEq]
  rw [Int.natCast_add, Int.natCast_add, Int.add_assoc, Int.add_comm]
  rfl

/--
  5. **Export Serialization Lossless Round-Trip Bijection (2D and 3D `USINGZ`)**:
  For ANY list of non-empty paths `paths` (with `z = 0` when `useZ = false`, or arbitrary `z`
  when `useZ = true`), serializing with `createCPaths64` and deserializing with `convertCPaths64`
  recovers the EXACT original `paths`.
-/
theorem convertCPaths64_createCPaths64_roundtrip (useZ : Bool) (paths : List (List Point64))
    (hne : ∀ p ∈ paths, !p.isEmpty = true)
    (hz : useZ = false → ∀ p ∈ paths, ∀ pt ∈ p, pt.z = 0) :
    convertCPaths64 useZ (createCPaths64 useZ paths) = some paths := by
  unfold createCPaths64 convertCPaths64
  have hfilt : paths.filter (fun p => !p.isEmpty) = paths :=
    List.filter_eq_self.mpr hne
  rw [hfilt]
  dsimp only
  have hnn : ¬ ((paths.length : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg paths.length)
  rw [ite_eq_right hnn, Int.toNat_natCast]
  have hdec := decodeCPathsBody_encode useZ paths [] hz
  rw [List.append_nil] at hdec
  rw [hdec]

/--
  6. **`NearCollinear` Zero-Distance Soundness (Fix X3)**:
  Whenever `p1 = p2` or `p2 = p3` (ignoring `z`), `nearCollinearQ` returns `true`
  instead of dividing `0 / 0 = NaN` and returning `false`.
-/
theorem nearCollinearQ_coincident_true (p1 p2 p3 : Point64) (sinSqMin : Rat)
    (h : (p1.x = p2.x ∧ p1.y = p2.y) ∨ (p2.x = p3.x ∧ p2.y = p3.y)) :
    nearCollinearQ p1 p2 p3 sinSqMin = true := by
  rw [nearCollinearQ_iff]
  left
  unfold Point64.eq2D
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact h

/-- Unconditional round-trip characterization of `createCPaths64` / `convertCPaths64`
    (explicitly capturing empty-path filtering without an `hne` hypothesis). -/
theorem convertCPaths64_createCPaths64_roundtrip_all (useZ : Bool) (paths : List (List Point64))
    (hz : useZ = false → ∀ p ∈ paths, ∀ pt ∈ p, pt.z = 0) :
    convertCPaths64 useZ (createCPaths64 useZ paths) =
      some (paths.filter (fun p => !p.isEmpty)) := by
  let nonEmpty := paths.filter (fun p => !p.isEmpty)
  have hne : ∀ p ∈ nonEmpty, !p.isEmpty = true := fun p hp => (List.mem_filter.mp hp).2
  have hz' : useZ = false → ∀ p ∈ nonEmpty, ∀ pt ∈ p, pt.z = 0 :=
    fun hf p hp => hz hf p (List.mem_filter.mp hp).1
  have hfilt : nonEmpty.filter (fun p => !p.isEmpty) = nonEmpty := List.filter_eq_self.mpr hne
  have hrt := convertCPaths64_createCPaths64_roundtrip useZ nonEmpty hne hz'
  unfold createCPaths64 at hrt ⊢
  rwa [hfilt] at hrt

/--
  7. **Export `InflatePathsD` Arc-Tolerance Scale Invariance (Fix X1)**:
  Scaling `arc_tolerance` by `scale` (`scaleArcTolerance arcTol scale = arcTol * scale`)
  alongside `delta * scale` in `clipper.export.h`'s `InflatePathsD` / `InflatePathD` gives
  exact scale invariance `arcTol_scaled / (delta * scale) = arcTol / delta`, matching
  `clipper.h`'s `InflatePaths(PathsD, ...)`.
-/
theorem exportInflateD_arcTolerance_matches_cpp (arcTol delta scale : Rat)
    (hdelta : delta ≠ 0) (hscale : scale ≠ 0) :
    scaleArcTolerance arcTol scale / (delta * scale) = arcTol / delta := by
  unfold scaleArcTolerance
  have hds : delta * scale ≠ 0 := fun h => (Rat.mul_eq_zero.mp h).elim hdelta hscale
  have h1 : (arcTol * scale) / (delta * scale) * (delta * scale) = arcTol * scale := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hds, Rat.mul_one]
  have h2 : (arcTol / delta) * (delta * scale) = arcTol * scale := by
    rw [Rat.div_def, ← Rat.mul_assoc (arcTol * delta⁻¹) delta scale,
      Rat.mul_assoc arcTol delta⁻¹ delta, Rat.inv_mul_cancel _ hdelta, Rat.mul_one]
  have h3 := congrArg (· * (delta * scale)⁻¹) (h1.trans h2.symm)
  rwa [Rat.mul_assoc _ (delta * scale), Rat.mul_assoc _ (delta * scale),
    Rat.mul_inv_cancel _ hds, Rat.mul_one, Rat.mul_one] at h3

/-- Exact characterization of `checkPrecisionRange`. -/
theorem checkPrecisionRange_iff (prec maxPrec : Int) :
    checkPrecisionRange prec maxPrec = true ↔ -maxPrec ≤ prec ∧ prec ≤ maxPrec := by
  unfold checkPrecisionRange
  simp only [decide_eq_true_eq]

/--
  8. **`MinkowskiSum` / `MinkowskiDiff` `PathD` Precision Range Guard Soundness (Fix M1)**:
  `checkPrecisionRange prec 8 = true` guarantees `-8 ≤ prec ∧ prec ≤ 8` (matching Clipper2's
  `CLIPPER2_MAX_DEC_PRECISION = 8` guard in `CheckPrecisionRange`).
-/
theorem minkowskiD_precision_guard_sound (prec : Int)
    (h : checkPrecisionRange prec 8 = true) :
    -8 ≤ prec ∧ prec ≤ 8 :=
  (checkPrecisionRange_iff prec 8).mp h

/-! ## Track A: Exact Minkowski Geometric Set Coverage (`minkowskiQuads_geom_spec`) -/

private theorem ptInQuadConvexHullQ_mk (pt : PointQ) (a b c d : Point64) :
    ptInQuadConvexHullQ pt #[a, b, c, d] ↔
      pt.z = 0 ∧ ∃ w0 w1 w2 w3 : Rat,
        0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w0 + w1 + w2 + w3 = 1 ∧
        pt.x = w0 * (a.x : Rat) + w1 * (b.x : Rat) + w2 * (c.x : Rat) + w3 * (d.x : Rat) ∧
        pt.y = w0 * (a.y : Rat) + w1 * (b.y : Rat) + w2 * (c.y : Rat) + w3 * (d.y : Rat) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

private theorem ptInQuadConvexHullQ_rev {pt : PointQ} {a b c d : Point64}
    (h : ptInQuadConvexHullQ pt #[a, b, c, d]) :
    ptInQuadConvexHullQ pt #[d, c, b, a] := by
  rcases (ptInQuadConvexHullQ_mk pt a b c d).mp h with
    ⟨hz, w0, w1, w2, w3, hw0, hw1, hw2, hw3, hsum, hx, hy⟩
  exact (ptInQuadConvexHullQ_mk pt d c b a).mpr
    ⟨hz, w3, w2, w1, w0, hw3, hw2, hw1, hw0, (mm_r_add4_rev ..).symm.trans hsum,
      hx.trans (mm_r_add4_rev ..), hy.trans (mm_r_add4_rev ..)⟩

private theorem mm_comb_add {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1)
    (a b c d : Int) :
    wA * ((a + c : Int) : Rat) + wB * ((b + c : Int) : Rat) +
    wC * ((b + d : Int) : Rat) + wD * ((a + d : Int) : Rat) =
      ((1 - (wB + wC)) * (a : Rat) + (wB + wC) * (b : Rat)) +
      ((1 - (wC + wD)) * (c : Rat) + (wC + wD) * (d : Rat)) := by
  rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_add, Rat.intCast_add,
    mm_r_quad_affine_add hsum]

private theorem mm_comb_sub {wA wB wC wD : Rat} (hsum : wA + wB + wC + wD = 1)
    (a b c d : Int) :
    wA * ((a - c : Int) : Rat) + wB * ((b - c : Int) : Rat) +
    wC * ((b - d : Int) : Rat) + wD * ((a - d : Int) : Rat) =
      ((1 - (wB + wC)) * (a : Rat) + (wB + wC) * (b : Rat)) -
      ((1 - (wC + wD)) * (c : Rat) + (wC + wD) * (d : Rat)) := by
  rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_sub,
    mm_r_quad_affine_sub hsum]

private theorem orientMinkQuad_geom_cover (isSum : Bool) (pg pi qh qj : Point64)
    (u v : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let a := lerpPtQ (pt64ToQ pg) (pt64ToQ pi) u
    let b := lerpPtQ (pt64ToQ qh) (pt64ToQ qj) v
    let pt := if isSum then addPtQ a b else subPtQ a b
    ptInQuadConvexHullQ pt (orientMinkQuad isSum pg pi qh qj) := by
  have h1u : 0 ≤ (1 : Rat) - u := (Rat.le_iff_sub_nonneg _ _).mp hu1
  have h1v : 0 ≤ (1 : Rat) - v := (Rat.le_iff_sub_nonneg _ _).mp hv1
  let wA : Rat := ((1 : Rat) - u) * ((1 : Rat) - v)
  let wB : Rat := u * ((1 : Rat) - v)
  let wC : Rat := u * v
  let wD : Rat := ((1 : Rat) - u) * v
  have hwBC : wB + wC = u := by
    dsimp only [wB, wC]; rw [← Rat.mul_add, mm_r_sub_add_cancel, Rat.mul_one]
  have hwCD : wC + wD = v := by
    dsimp only [wC, wD]; rw [← Rat.add_mul, Rat.add_comm u, mm_r_sub_add_cancel, Rat.one_mul]
  have hsum : wA + wB + wC + wD = 1 := by
    have hwAB : wA + wB = 1 - v := by
      dsimp only [wA, wB]; rw [← Rat.add_mul, mm_r_sub_add_cancel, Rat.one_mul]
    rw [hwAB, Rat.add_assoc, hwCD, mm_r_sub_add_cancel]
  have hbase : ptInQuadConvexHullQ
      (if isSum then addPtQ (lerpPtQ (pt64ToQ pg) (pt64ToQ pi) u)
          (lerpPtQ (pt64ToQ qh) (pt64ToQ qj) v)
       else subPtQ (lerpPtQ (pt64ToQ pg) (pt64ToQ pi) u)
          (lerpPtQ (pt64ToQ qh) (pt64ToQ qj) v))
      #[minkCombine isSum pg qh, minkCombine isSum pi qh,
        minkCombine isSum pi qj, minkCombine isSum pg qj] := by
    refine (ptInQuadConvexHullQ_mk ..).mpr ⟨by cases isSum <;> rfl, wA, wB, wC, wD,
      Rat.mul_nonneg h1u h1v, Rat.mul_nonneg hu0 h1v, Rat.mul_nonneg hu0 hv0,
      Rat.mul_nonneg h1u hv0, hsum, ?_, ?_⟩
    · cases isSum
      · exact (hwBC ▸ hwCD ▸ mm_comb_sub hsum pg.x pi.x qh.x qj.x).symm
      · exact (hwBC ▸ hwCD ▸ mm_comb_add hsum pg.x pi.x qh.x qj.x).symm
    · cases isSum
      · exact (hwBC ▸ hwCD ▸ mm_comb_sub hsum pg.y pi.y qh.y qj.y).symm
      · exact (hwBC ▸ hwCD ▸ mm_comb_add hsum pg.y pi.y qh.y qj.y).symm
  unfold orientMinkQuad; dsimp only
  generalize minkCombine isSum pg qh = a at hbase ⊢
  generalize minkCombine isSum pi qh = b at hbase ⊢
  generalize minkCombine isSum pi qj = c at hbase ⊢
  generalize minkCombine isSum pg qj = d at hbase ⊢
  by_cases hneg : quadArea2 a b c d < 0
  · rw [ite_eq_left hneg]; exact ptInQuadConvexHullQ_rev hbase
  · rw [ite_eq_right hneg]; exact hbase

private theorem orientMinkQuad_geom_sound (isSum : Bool) (pg pi qh qj : Point64) (pt : PointQ)
    (h : ptInQuadConvexHullQ pt (orientMinkQuad isSum pg pi qh qj)) :
    ∃ u v : Rat, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      pt =
        let a := lerpPtQ (pt64ToQ pg) (pt64ToQ pi) u
        let b := lerpPtQ (pt64ToQ qh) (pt64ToQ qj) v
        if isSum then addPtQ a b else subPtQ a b := by
  have hbase : ptInQuadConvexHullQ pt
      #[minkCombine isSum pg qh, minkCombine isSum pi qh,
        minkCombine isSum pi qj, minkCombine isSum pg qj] := by
    unfold orientMinkQuad at h; dsimp only at h
    generalize minkCombine isSum pg qh = a at h ⊢
    generalize minkCombine isSum pi qh = b at h ⊢
    generalize minkCombine isSum pi qj = c at h ⊢
    generalize minkCombine isSum pg qj = d at h ⊢
    by_cases hneg : quadArea2 a b c d < 0
    · rw [ite_eq_left hneg] at h; exact ptInQuadConvexHullQ_rev h
    · rw [ite_eq_right hneg] at h; exact h
  rcases (ptInQuadConvexHullQ_mk ..).mp hbase with
    ⟨hptz, wA, wB, wC, wD, hwA, hwB, hwC, hwD, hsum, hptx, hpty⟩
  refine ⟨wB + wC, wC + wD, Rat.add_nonneg hwB hwC, ?_, Rat.add_nonneg hwC hwD, ?_, ?_⟩
  · rw [Rat.le_iff_sub_nonneg, ← mm_r_sum4_ad hsum]; exact Rat.add_nonneg hwA hwD
  · rw [Rat.le_iff_sub_nonneg, ← mm_r_sum4_ab hsum]; exact Rat.add_nonneg hwA hwB
  · cases pt with
    | mk px py pz =>
      dsimp only at hptz hptx hpty; subst hptz
      cases isSum
      · exact (PointQ.mk.injEq ..).mpr
          ⟨hptx.trans (mm_comb_sub hsum pg.x pi.x qh.x qj.x),
           hpty.trans (mm_comb_sub hsum pg.y pi.y qh.y qj.y), rfl⟩
      · exact (PointQ.mk.injEq ..).mpr
          ⟨hptx.trans (mm_comb_add hsum pg.x pi.x qh.x qj.x),
           hpty.trans (mm_comb_add hsum pg.y pi.y qh.y qj.y), rfl⟩

/--
  **TRACK A HEADLINE THEOREM (`minkowskiQuads_geom_spec`)**:
  Proves BOTH non-negative signed area (`area2Spec q ≥ 0`) for every emitted Minkowski quad AND
  exact geometric set coverage over `PointQ`:
  1. Every convex combination `a ± b` for any `a` on path edge `k` and `b` on pattern edge `j`
     lies in the convex hull of some emitted quad `q ∈ minkowskiQuads pattern path isSum isClosed`;
  2. Conversely, every point `pt` in the convex hull of any emitted quad `q` equals `a ± b` for
     some `a` on the boundary of `path` and `b` on the closed boundary of `pattern`.
-/
theorem minkowskiQuads_geom_spec (pattern path : Path64) (isSum isClosed : Bool) :
    (∀ q ∈ minkowskiQuads pattern path isSum isClosed, q.size = 4 ∧ area2Spec q ≥ 0) ∧
    (∀ (k : Nat), k < pathEdgeCount path isClosed →
     ∀ (j : Nat), j < pattern.size →
     ∀ (u v : Rat), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
       let a := lerpPtQ (pt64ToQ (pathEdgeStart path isClosed k))
         (pt64ToQ (pathEdgeEnd path isClosed k)) u
       let b := lerpPtQ (pt64ToQ (patEdgeStart pattern j))
         (pt64ToQ (patEdgeEnd pattern j)) v
       let pt := if isSum then addPtQ a b else subPtQ a b
       ∃ q ∈ minkowskiQuads pattern path isSum isClosed, ptInQuadConvexHullQ pt q) ∧
    (∀ q ∈ minkowskiQuads pattern path isSum isClosed, ∀ pt : PointQ,
       ptInQuadConvexHullQ pt q →
       ∃ a b : PointQ, onPathBoundaryQ a path isClosed ∧ onPathBoundaryQ b pattern true ∧
         pt = if isSum then addPtQ a b else subPtQ a b) := by
  refine ⟨minkowskiQuads_all_valid pattern path isSum isClosed, ?_, ?_⟩
  · intro k hk j hj u v hu0 hu1 hv0 hv1
    have hpat_ne : pattern.size ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hpath_ne : path.size ≠ 0 := by
      unfold pathEdgeCount at hk
      by_cases h0 : path.size = 0
      · simp [h0] at hk
      · exact h0
    have hk_range : k < path.size - (if isClosed then 0 else 1) := by
      unfold pathEdgeCount at hk
      simp only [beq_false_of_ne hpath_ne, Bool.false_eq_true, ↓reduceIte] at hk
      cases isClosed
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢; exact hk
      · simp only [↓reduceIte, Nat.sub_zero] at hk ⊢; exact hk
    refine ⟨orientMinkQuad isSum (pathEdgeStart path isClosed k) (pathEdgeEnd path isClosed k)
        (patEdgeStart pattern j) (patEdgeEnd pattern j), ?_,
      orientMinkQuad_geom_cover isSum _ _ _ _ u v hu0 hu1 hv0 hv1⟩
    unfold minkowskiQuads
    simp only [beq_false_of_ne hpat_ne, beq_false_of_ne hpath_ne,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map]
    refine ⟨(pathEdgeStart path isClosed k, pathEdgeEnd path isClosed k), ?_,
      (patEdgeStart pattern j, patEdgeEnd pattern j), ?_, rfl⟩
    · exact ⟨k, List.mem_range.mpr hk_range, rfl⟩
    · exact ⟨j, List.mem_range.mpr hj, rfl⟩
  · intro q hq pt hpt
    unfold minkowskiQuads at hq; dsimp only at hq
    by_cases hempty : (pattern.size == 0 || path.size == 0) = true
    · rw [ite_eq_left hempty] at hq; cases hq
    · rw [ite_eq_right hempty] at hq
      have hpat_ne : pattern.size ≠ 0 := fun h => hempty (by simp [h])
      have hpath_ne : path.size ≠ 0 := fun h => hempty (by simp [h])
      simp only [List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨⟨pg, pi⟩, ⟨k, hk_mem, hk_eq⟩, ⟨qh, qj⟩, ⟨j, hj_mem, hj_eq⟩, rfl⟩
      have hk := List.mem_range.mp hk_mem
      have hj := List.mem_range.mp hj_mem
      have hpg : pg = pathEdgeStart path isClosed k := by
        unfold pathEdgeStart; injection hk_eq with h1 _; exact h1.symm
      have hpi : pi = pathEdgeEnd path isClosed k := by
        unfold pathEdgeEnd; injection hk_eq with _ h2; exact h2.symm
      have hqh : qh = pathEdgeStart pattern true j := by
        unfold pathEdgeStart; injection hj_eq with h1 _; exact h1.symm
      have hqj : qj = pathEdgeEnd pattern true j := by
        unfold pathEdgeEnd; injection hj_eq with _ h2; simpa using h2.symm
      rcases orientMinkQuad_geom_sound isSum pg pi qh qj pt hpt with
        ⟨u, v, hu0, hu1, hv0, hv1, hpt_eq⟩
      refine ⟨lerpPtQ (pt64ToQ pg) (pt64ToQ pi) u, lerpPtQ (pt64ToQ qh) (pt64ToQ qj) v,
        ?_, ?_, hpt_eq⟩
      · refine ⟨k, ?_, u, hu0, hu1, by rw [hpg, hpi]⟩
        unfold pathEdgeCount
        simp only [beq_false_of_ne hpath_ne, Bool.false_eq_true, ↓reduceIte]
        cases isClosed
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢; exact hk
        · simp only [↓reduceIte, Nat.sub_zero] at hk ⊢; exact hk
      · refine ⟨j, ?_, v, hv0, hv1, by rw [hqh, hqj]⟩
        unfold pathEdgeCount
        simp only [beq_false_of_ne hpat_ne, Bool.false_eq_true, ↓reduceIte]
        exact hj

/-! ## Track B (Part 1): Fixed-Width `Int64` 128-Bit Orientation & Combined Bounds -/

/-- Exact 128-bit specification of `sumOkI64` (`clipper.minkowski.h:26-31`) for ALL `Int64`. -/
theorem sumOkI64_iff (a b : Int64) :
    sumOkI64 a b = true ↔ -MAX_COORD ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ MAX_COORD := by
  unfold sumOkI64
  rcases mulSigned64_exact a 1 with ⟨ha_i, ha_m, ha_s, ha_z⟩
  rcases mulSigned64_exact b (-1) with ⟨hb_i, hb_m, hb_s, hb_z⟩
  have h1 : (1 : Int64).toInt = 1 := rfl
  have hm1 : (-1 : Int64).toInt = -1 := rfl
  rw [h1, Int.mul_one] at ha_i ha_m
  rw [hm1, Int.mul_neg, Int.mul_one, Int.natAbs_neg] at hb_m
  rw [hm1, Int.mul_neg, Int.mul_one] at hb_i
  have hbound : (mulSigned64 a 1).magNat + (mulSigned64 b (-1)).magNat < 2^128 := by
    rw [ha_m, hb_m]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (ma_i64_natAbs_le a) (ma_i64_natAbs_le b)) (by decide)
  rcases subSigned128_exact _ _ ha_s ha_z hb_s hb_z hbound with ⟨_, hs_m, _, _⟩
  rw [ha_i, hb_i, Int.sub_neg] at hs_m
  dsimp only
  generalize hs_def : subSigned128 (mulSigned64 a 1) (mulSigned64 b (-1)) = s at hs_m ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  have hmax_nat : (UInt64.ofNat MAX_COORD.toNat).toNat = MAX_COORD.toNat := by decide
  have hmc_eq : (MAX_COORD.toNat : Int) = MAX_COORD := by decide
  rw [show (UInt64.ofNat MAX_COORD.toNat).toNat = MAX_COORD.toNat from hmax_nat,
      ← hmc_eq, ← ma_natAbs_le_iff, ← hs_m]
  unfold SignedInt128.magNat
  constructor
  · rintro ⟨hhi, hlo⟩
    rw [hhi]
    change (0 : UInt64).toNat * 2^64 + s.lo.toNat ≤ MAX_COORD.toNat
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    exact hlo
  · intro hle
    have hhi0 : s.hi.toNat = 0 := by
      by_cases h0 : s.hi.toNat = 0
      · exact h0
      · exfalso
        have hmul : 2^64 ≤ s.hi.toNat * 2^64 := by
          have := Nat.mul_le_mul_right (2^64) (Nat.pos_of_ne_zero h0)
          rwa [Nat.one_mul] at this
        have h1 : 2^64 ≤ s.hi.toNat * 2^64 + s.lo.toNat :=
          Nat.le_trans hmul (Nat.le_add_right _ _)
        exact Nat.not_lt.mpr (Nat.le_trans h1 hle) (by decide : MAX_COORD.toNat < 2^64)
    refine ⟨UInt64.toNat_inj.mp hhi0, ?_⟩
    rw [hhi0, Nat.zero_mul, Nat.zero_add] at hle
    exact hle

/-- Exact specification of `coordInRangeI64` (`clipper.minkowski.h:44`) for ALL `Int64`. -/
theorem coordInRangeI64_iff (v : Int64) :
    coordInRangeI64 v = true ↔ ValidCoord v.toInt := by
  unfold coordInRangeI64 ValidCoord
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le,
    minCoordI64_toInt, maxCoordI64_toInt]

private def maBoundsStep (acc : Option RectI64) (pt : PointI64) : Option RectI64 :=
  match acc with
  | none => none
  | some r =>
    if !coordInRangeI64 pt.x || !coordInRangeI64 pt.y then none
    else
      some
        { left   := if pt.x < r.left then pt.x else r.left
          top    := if pt.y < r.top then pt.y else r.top
          right  := if pt.x > r.right then pt.x else r.right
          bottom := if pt.y > r.bottom then pt.y else r.bottom }

private def maBoundsStepR (r : RectI64) (pt : PointI64) : RectI64 :=
  { left   := if pt.x < r.left then pt.x else r.left
    top    := if pt.y < r.top then pt.y else r.top
    right  := if pt.x > r.right then pt.x else r.right
    bottom := if pt.y > r.bottom then pt.y else r.bottom }

private theorem maBoundsStep_none (ys : List PointI64) :
    ys.foldl maBoundsStep none = none := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem checkedBoundsPathI64_none_of_invalid (path : Array PointI64)
    (p : PointI64) (hp : p ∈ path) (hinv : ¬ ValidI64 p) :
    checkedBoundsPathI64 path = none := by
  have hfold : ∀ (xs : List PointI64) (acc : Option RectI64),
      p ∈ xs → xs.foldl maBoundsStep acc = none := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x tl ih =>
      intro acc hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · cases acc with
        | none => exact maBoundsStep_none tl
        | some r =>
          have hbad : (!coordInRangeI64 p.x || !coordInRangeI64 p.y) = true := by
            by_cases h1 : coordInRangeI64 p.x = true
            · by_cases h2 : coordInRangeI64 p.y = true
              · exact absurd ⟨(coordInRangeI64_iff p.x).mp h1,
                  (coordInRangeI64_iff p.y).mp h2⟩ hinv
              · simp [Bool.eq_false_iff.mpr h2]
            · simp [Bool.eq_false_iff.mpr h1]
          have hstep : maBoundsStep (some r) p = none := by
            unfold maBoundsStep; dsimp only; rw [ite_eq_left hbad]
          rw [hstep]
          exact maBoundsStep_none tl
      · exact ih (maBoundsStep acc x) htl
  unfold checkedBoundsPathI64
  rw [← Array.foldl_toList]
  exact hfold path.toList _ (Array.mem_def.mp hp)

private theorem checkedBoundsPathI64_spec (path : Array PointI64) (hne : path.size ≠ 0)
    (hvalid : ∀ p ∈ path, ValidI64 p) :
    ∃ r : RectI64, checkedBoundsPathI64 path = some r ∧
      (∀ p ∈ path, r.left.toInt ≤ p.x.toInt ∧ p.x.toInt ≤ r.right.toInt ∧
                   r.top.toInt ≤ p.y.toInt ∧ p.y.toInt ≤ r.bottom.toInt) ∧
      (∃ p ∈ path, p.x = r.left) ∧ (∃ p ∈ path, p.x = r.right) ∧
      (∃ p ∈ path, p.y = r.top) ∧ (∃ p ∈ path, p.y = r.bottom) := by
  have hstep_valid : ∀ (r : RectI64) (pt : PointI64), ValidI64 pt →
      maBoundsStep (some r) pt = some (maBoundsStepR r pt) := by
    intro r pt hpt
    have hx : coordInRangeI64 pt.x = true := (coordInRangeI64_iff pt.x).mpr hpt.1
    have hy : coordInRangeI64 pt.y = true := (coordInRangeI64_iff pt.y).mpr hpt.2
    unfold maBoundsStep maBoundsStepR; simp only [hx, hy, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
  have hfold : ∀ (xs : List PointI64) (init : RectI64) (S : PointI64 → Prop),
      (∀ p ∈ xs, S p) → (∀ p ∈ xs, ValidI64 p) →
      (∃ p, S p ∧ p.x = init.left) → (∃ p, S p ∧ p.x = init.right) →
      (∃ p, S p ∧ p.y = init.top) → (∃ p, S p ∧ p.y = init.bottom) →
      ∃ r : RectI64, xs.foldl maBoundsStep (some init) = some r ∧
        (r.left.toInt ≤ init.left.toInt ∧ init.right.toInt ≤ r.right.toInt ∧
         r.top.toInt ≤ init.top.toInt ∧ init.bottom.toInt ≤ r.bottom.toInt) ∧
        (∀ p ∈ xs, r.left.toInt ≤ p.x.toInt ∧ p.x.toInt ≤ r.right.toInt ∧
                   r.top.toInt ≤ p.y.toInt ∧ p.y.toInt ≤ r.bottom.toInt) ∧
        (∃ p, S p ∧ p.x = r.left) ∧ (∃ p, S p ∧ p.x = r.right) ∧
        (∃ p, S p ∧ p.y = r.top) ∧ (∃ p, S p ∧ p.y = r.bottom) := by
    intro xs
    induction xs with
    | nil =>
      intro init S _ _ hL hR hT hB
      exact ⟨init, rfl, ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩,
        (fun _ h => by cases h), hL, hR, hT, hB⟩
    | cons x tl ih =>
      intro init S hS hV hL hR hT hB
      have hxS : S x := hS x (List.mem_cons_self ..)
      have hxV : ValidI64 x := hV x (List.mem_cons_self ..)
      have htlS : ∀ p ∈ tl, S p := fun p hp => hS p (List.mem_cons_of_mem x hp)
      have htlV : ∀ p ∈ tl, ValidI64 p := fun p hp => hV p (List.mem_cons_of_mem x hp)
      let init' := maBoundsStepR init x
      have hite : ∀ {P : Prop} [Decidable P] (f : PointI64 → Int64) (v : Int64),
          (∃ p, S p ∧ f p = v) → ∃ p, S p ∧ f p = if P then f x else v := by
        intro P _ f v hv; by_cases h : P
        · rw [ite_eq_left h]; exact ⟨x, hxS, rfl⟩
        · rw [ite_eq_right h]; exact hv
      rcases ih init' S htlS htlV (hite PointI64.x _ hL) (hite PointI64.x _ hR)
          (hite PointI64.y _ hT) (hite PointI64.y _ hB) with ⟨r, hr⟩
      simp only [List.foldl_cons, hstep_valid init x hxV]
      refine ⟨r, hr.1,
        ⟨Int.le_trans hr.2.1.1 (ma_i64_min_le x.x init.left).1,
         Int.le_trans (ma_i64_le_max x.x init.right).1 hr.2.1.2.1,
         Int.le_trans hr.2.1.2.2.1 (ma_i64_min_le x.y init.top).1,
         Int.le_trans (ma_i64_le_max x.y init.bottom).1 hr.2.1.2.2.2⟩,
        ?_, hr.2.2.2⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨Int.le_trans hr.2.1.1 (ma_i64_min_le p.x init.left).2,
               Int.le_trans (ma_i64_le_max p.x init.right).2 hr.2.1.2.1,
               Int.le_trans hr.2.1.2.2.1 (ma_i64_min_le p.y init.top).2,
               Int.le_trans (ma_i64_le_max p.y init.bottom).2 hr.2.1.2.2.2⟩
      · exact hr.2.2.1 p htl
  cases hlist : path.toList with
  | nil =>
    exfalso; apply hne
    have : path.toList.length = 0 := by rw [hlist]; rfl
    simpa using this
  | cons p0 tl =>
    have hp0_mem : p0 ∈ path := Array.mem_def.mpr (by rw [hlist]; exact List.mem_cons_self ..)
    have htl_mem : ∀ p ∈ tl, p ∈ path := fun p hp =>
      Array.mem_def.mpr (by rw [hlist]; exact List.mem_cons_of_mem p0 hp)
    have hp0_v : ValidI64 p0 := hvalid p0 hp0_mem
    have hinit0 :
        maBoundsStepR { left := maxCoordI64, top := maxCoordI64
                        right := minCoordI64, bottom := minCoordI64 } p0 =
        { left := p0.x, top := p0.y, right := p0.x, bottom := p0.y } := by
      unfold maBoundsStepR
      have hvx := hp0_v.1; have hvy := hp0_v.2
      unfold ValidCoord at hvx hvy
      have hlt_max : ∀ a : Int64, a.toInt ≤ MAX_COORD →
          (if a < maxCoordI64 then a else maxCoordI64) = a := by
        intro a ha
        by_cases h : a < maxCoordI64
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          apply Int64.toInt_inj.mp
          have hge : maxCoordI64.toInt ≤ a.toInt :=
            Int.not_lt.mp fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)
          rw [maxCoordI64_toInt] at hge ⊢
          exact Int.le_antisymm hge ha
      have hgt_min : ∀ a : Int64, MIN_COORD ≤ a.toInt →
          (if a > minCoordI64 then a else minCoordI64) = a := by
        intro a ha
        by_cases h : a > minCoordI64
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          apply Int64.toInt_inj.mp
          have hle : a.toInt ≤ minCoordI64.toInt :=
            Int.not_lt.mp fun hlt => h (Int64.lt_iff_toInt_lt.mpr hlt)
          rw [minCoordI64_toInt] at hle ⊢
          exact Int.le_antisymm ha hle
      rw [hlt_max p0.x hvx.2, hlt_max p0.y hvy.2, hgt_min p0.x hvx.1, hgt_min p0.y hvy.1]
    let init : RectI64 := { left := p0.x, top := p0.y, right := p0.x, bottom := p0.y }
    rcases hfold tl init (fun p => p ∈ path) htl_mem (fun p hp => hvalid p (htl_mem p hp))
        ⟨p0, hp0_mem, rfl⟩ ⟨p0, hp0_mem, rfl⟩ ⟨p0, hp0_mem, rfl⟩ ⟨p0, hp0_mem, rfl⟩ with ⟨r, hr⟩
    have hfold0 : (p0 :: tl).foldl maBoundsStep
        (some { left := maxCoordI64, top := maxCoordI64
                right := minCoordI64, bottom := minCoordI64 }) = some r := by
      rw [List.foldl_cons, hstep_valid _ p0 hp0_v, hinit0]; exact hr.1
    unfold checkedBoundsPathI64
    rw [← Array.foldl_toList, hlist]
    refine ⟨r, hfold0, ?_, hr.2.2.2⟩
    intro p hp
    have hpL : p ∈ p0 :: tl := by rw [← hlist]; exact Array.mem_def.mp hp
    rcases List.mem_cons.mp hpL with rfl | htl
    · exact hr.2.1
    · exact hr.2.2.1 p htl

private theorem ma_and4_true_iff (a b c d : Bool) :
    (((a && b) && c) && d) = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  simp only [Bool.and_eq_true, and_assoc]

private theorem ma_bounds_body_iff (pat path : Array PointI64) (isSum : Bool)
    (rp rq : RectI64) (hpat : ∀ q ∈ pat, ValidI64 q) (hpath : ∀ p ∈ path, ValidI64 p)
    (hrp_bnd : ∀ q ∈ pat, rp.left.toInt ≤ q.x.toInt ∧ q.x.toInt ≤ rp.right.toInt ∧
      rp.top.toInt ≤ q.y.toInt ∧ q.y.toInt ≤ rp.bottom.toInt)
    (hrq_bnd : ∀ p ∈ path, rq.left.toInt ≤ p.x.toInt ∧ p.x.toInt ≤ rq.right.toInt ∧
      rq.top.toInt ≤ p.y.toInt ∧ p.y.toInt ≤ rq.bottom.toInt)
    (qL qR qT qB pL pR pT pB : PointI64)
    (hqLm : qL ∈ pat) (hqL : qL.x = rp.left)
    (hqRm : qR ∈ pat) (hqR : qR.x = rp.right)
    (hqTm : qT ∈ pat) (hqT : qT.y = rp.top)
    (hqBm : qB ∈ pat) (hqB : qB.y = rp.bottom)
    (hpLm : pL ∈ path) (hpL : pL.x = rq.left)
    (hpRm : pR ∈ path) (hpR : pR.x = rq.right)
    (hpTm : pT ∈ path) (hpT : pT.y = rq.top)
    (hpBm : pB ∈ path) (hpB : pB.y = rq.bottom) :
    (if isSum then
        coordInRangeI64 (rq.left + rp.left) && coordInRangeI64 (rq.right + rp.right) &&
        coordInRangeI64 (rq.top + rp.top) && coordInRangeI64 (rq.bottom + rp.bottom)
      else
        coordInRangeI64 (rq.left - rp.right) && coordInRangeI64 (rq.right - rp.left) &&
        coordInRangeI64 (rq.top - rp.bottom) && coordInRangeI64 (rq.bottom - rp.top)) = true ↔
      ∀ p ∈ path, ∀ q ∈ pat,
        ValidCoord (if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt) ∧
        ValidCoord (if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt) := by
  have hvrpL : ValidCoord rp.left.toInt := hqL ▸ (hpat qL hqLm).1
  have hvrpR : ValidCoord rp.right.toInt := hqR ▸ (hpat qR hqRm).1
  have hvrpT : ValidCoord rp.top.toInt := hqT ▸ (hpat qT hqTm).2
  have hvrpB : ValidCoord rp.bottom.toInt := hqB ▸ (hpat qB hqBm).2
  have hvrqL : ValidCoord rq.left.toInt := hpL ▸ (hpath pL hpLm).1
  have hvrqR : ValidCoord rq.right.toInt := hpR ▸ (hpath pR hpRm).1
  have hvrqT : ValidCoord rq.top.toInt := hpT ▸ (hpath pT hpTm).2
  have hvrqB : ValidCoord rq.bottom.toInt := hpB ▸ (hpath pB hpBm).2
  cases isSum
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ma_and4_true_iff, coordInRangeI64_iff, coordInRangeI64_iff, coordInRangeI64_iff,
      coordInRangeI64_iff, (validCoord_sub_exact hvrqL hvrpR).2,
      (validCoord_sub_exact hvrqR hvrpL).2, (validCoord_sub_exact hvrqT hvrpB).2,
      (validCoord_sub_exact hvrqB hvrpT).2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ p hp q hq
      rcases hrq_bnd p hp with ⟨hq1, hq2, hq3, hq4⟩
      rcases hrp_bnd q hq with ⟨hp1, hp2, hp3, hp4⟩
      exact ⟨⟨Int.le_trans h1.1 (ma_sub_le_sub hq1 hp2),
              Int.le_trans (ma_sub_le_sub hq2 hp1) h2.2⟩,
             ⟨Int.le_trans h3.1 (ma_sub_le_sub hq3 hp4),
              Int.le_trans (ma_sub_le_sub hq4 hp3) h4.2⟩⟩
    · intro hall
      exact ⟨hpL ▸ hqR ▸ (hall pL hpLm qR hqRm).1, hpR ▸ hqL ▸ (hall pR hpRm qL hqLm).1,
             hpT ▸ hqB ▸ (hall pT hpTm qB hqBm).2, hpB ▸ hqT ▸ (hall pB hpBm qT hqTm).2⟩
  · simp only [↓reduceIte]
    rw [ma_and4_true_iff, coordInRangeI64_iff, coordInRangeI64_iff, coordInRangeI64_iff,
      coordInRangeI64_iff, (validCoord_add_exact hvrqL hvrpL).2,
      (validCoord_add_exact hvrqR hvrpR).2, (validCoord_add_exact hvrqT hvrpT).2,
      (validCoord_add_exact hvrqB hvrpB).2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ p hp q hq
      rcases hrq_bnd p hp with ⟨hq1, hq2, hq3, hq4⟩
      rcases hrp_bnd q hq with ⟨hp1, hp2, hp3, hp4⟩
      exact ⟨⟨Int.le_trans h1.1 (Int.add_le_add hq1 hp1),
              Int.le_trans (Int.add_le_add hq2 hp2) h2.2⟩,
             ⟨Int.le_trans h3.1 (Int.add_le_add hq3 hp3),
              Int.le_trans (Int.add_le_add hq4 hp4) h4.2⟩⟩
    · intro hall
      exact ⟨hpL ▸ hqL ▸ (hall pL hpLm qL hqLm).1, hpR ▸ hqR ▸ (hall pR hpRm qR hqRm).1,
             hpT ▸ hqT ▸ (hall pT hpTm qT hqTm).2, hpB ▸ hqB ▸ (hall pB hpBm qB hqBm).2⟩

/--
  UNCONDITIONAL exact equivalence of `minkowskiCombinedBoundsI64` (`clipper.minkowski.h:21-51`,
  commit `97bf7a4`) for ALL `pat path : Array PointI64` and `isSum : Bool`, with ZERO `hpat`/`hpath`
  preconditions (eliminating both `INT64_MAX` sentinel bypass and `-INT64_MIN` negation UB).
-/
theorem minkowskiCombinedBoundsI64_iff (pat path : Array PointI64) (isSum : Bool) :
    minkowskiCombinedBoundsI64 pat path isSum = true ↔
      (pat.isEmpty ∨ path.isEmpty) ∨
      ((∀ q ∈ pat, ValidI64 q) ∧ (∀ p ∈ path, ValidI64 p) ∧
        (∀ p ∈ path, ∀ q ∈ pat,
          ValidCoord (if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt) ∧
          ValidCoord (if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt))) := by
  by_cases hempty : (pat.isEmpty || path.isEmpty) = true
  · unfold minkowskiCombinedBoundsI64
    rw [ite_eq_left hempty]
    exact ⟨fun _ => Or.inl ((Bool.or_eq_true _ _).mp hempty), fun _ => rfl⟩
  · have hemptyF := Bool.eq_false_iff.mpr hempty
    have hne : ¬ (pat.isEmpty = true ∨ path.isEmpty = true) :=
      fun h => hempty ((Bool.or_eq_true _ _).mpr h)
    have hpat0 : pat.size ≠ 0 := fun h0 =>
      hne (Or.inl (by unfold Array.isEmpty; rw [h0]; rfl))
    have hpath0 : path.size ≠ 0 := fun h0 =>
      hne (Or.inr (by unfold Array.isEmpty; rw [h0]; rfl))
    by_cases hpat : ∀ q ∈ pat, ValidI64 q
    · by_cases hpath : ∀ p ∈ path, ValidI64 p
      · rcases checkedBoundsPathI64_spec pat hpat0 hpat with ⟨rp, hrp⟩
        rcases checkedBoundsPathI64_spec path hpath0 hpath with ⟨rq, hrq⟩
        rcases hrp.2.2.1 with ⟨qL, hqLm, hqL⟩; rcases hrp.2.2.2.1 with ⟨qR, hqRm, hqR⟩
        rcases hrp.2.2.2.2.1 with ⟨qT, hqTm, hqT⟩; rcases hrp.2.2.2.2.2 with ⟨qB, hqBm, hqB⟩
        rcases hrq.2.2.1 with ⟨pL, hpLm, hpL⟩; rcases hrq.2.2.2.1 with ⟨pR, hpRm, hpR⟩
        rcases hrq.2.2.2.2.1 with ⟨pT, hpTm, hpT⟩; rcases hrq.2.2.2.2.2 with ⟨pB, hpBm, hpB⟩
        have hb := ma_bounds_body_iff pat path isSum rp rq hpat hpath hrp.2.1 hrq.2.1
          qL qR qT qB pL pR pT pB hqLm hqL hqRm hqR hqTm hqT hqBm hqB
          hpLm hpL hpRm hpR hpTm hpT hpBm hpB
        have hm : minkowskiCombinedBoundsI64 pat path isSum =
            (if isSum then
              coordInRangeI64 (rq.left + rp.left) && coordInRangeI64 (rq.right + rp.right) &&
              coordInRangeI64 (rq.top + rp.top) && coordInRangeI64 (rq.bottom + rp.bottom)
            else
              coordInRangeI64 (rq.left - rp.right) && coordInRangeI64 (rq.right - rp.left) &&
              coordInRangeI64 (rq.top - rp.bottom) && coordInRangeI64 (rq.bottom - rp.top)) := by
          unfold minkowskiCombinedBoundsI64; rw [ite_eq_right hempty, hrp.1, hrq.1]
        rw [hm]
        exact ⟨fun h => Or.inr ⟨hpat, hpath, hb.mp h⟩,
          fun h => hb.mpr ((h.resolve_left hne).2.2)⟩
      · have hex : ∃ p ∈ path, ¬ ValidI64 p := Classical.byContradiction fun hno =>
          hpath fun p hp => Classical.byContradiction fun hnv => hno ⟨p, hp, hnv⟩
        rcases hex with ⟨p, hp_m, hp_nv⟩
        have hnone := checkedBoundsPathI64_none_of_invalid path p hp_m hp_nv
        have hm : minkowskiCombinedBoundsI64 pat path isSum = false := by
          unfold minkowskiCombinedBoundsI64; rw [ite_eq_right hempty, hnone]
          cases checkedBoundsPathI64 pat <;> rfl
        rw [hm]
        exact ⟨(fun hc => nomatch hc), fun h => absurd (h.resolve_left hne).2.1 hpath⟩
    · have hex : ∃ q ∈ pat, ¬ ValidI64 q := Classical.byContradiction fun hno =>
        hpat fun q hq => Classical.byContradiction fun hnv => hno ⟨q, hq, hnv⟩
      rcases hex with ⟨q, hq_m, hq_nv⟩
      have hnone := checkedBoundsPathI64_none_of_invalid pat q hq_m hq_nv
      have hm : minkowskiCombinedBoundsI64 pat path isSum = false := by
        unfold minkowskiCombinedBoundsI64; rw [ite_eq_right hempty, hnone]
      rw [hm]
      exact ⟨(fun hc => nomatch hc), fun h => absurd (h.resolve_left hne).1 hpat⟩

/--
  Concrete regression witnesses for Carbon Blocking #4.3 (commit `97bf7a4`):
  1. `pattern = #[⟨Int64.minValue, 0, 0⟩]`, `path = #[⟨Int64.maxValue - 9, 0, 0⟩]`, `isSum = false`
     (previously triggered `-INT64_MIN` UB and wrapped `|INT64_MAX - 9 + INT64_MIN| = 10`).
  2. `pattern = #[⟨Int64.maxValue, 0, 0⟩]`, `path = #[⟨1, 0, 0⟩]`, `isSum = true`
     (previously bypassed `GetBounds` via `INT64_MAX` sentinel).
  Both are unconditionally rejected (`= false`).
-/
theorem minkowskiCombinedBoundsI64_regressions :
    minkowskiCombinedBoundsI64 #[⟨Int64.minValue, 0, 0⟩] #[⟨Int64.maxValue - 9, 0, 0⟩] false =
      false ∧
    minkowskiCombinedBoundsI64 #[⟨Int64.maxValue, 0, 0⟩] #[⟨1, 0, 0⟩] true = false :=
  ⟨rfl, rfl⟩

private theorem ma_orient4_spec (u0 u1 u2 u3 : PointI64) (v0 v1 v2 v3 : Point64)
    (c1 c2 : Prop) [Decidable c1] [Decidable c2]
    (hiff : c1 ↔ c2) (h0 : u0.toPoint64 = v0) (h1 : u1.toPoint64 = v1)
    (h2 : u2.toPoint64 = v2) (h3 : u3.toPoint64 = v3)
    (hv0 : ValidI64 u0) (hv1 : ValidI64 u1) (hv2 : ValidI64 u2) (hv3 : ValidI64 u3) :
    let q := if c1 then #[u3, u2, u1, u0] else #[u0, u1, u2, u3]
    q.size = 4 ∧ (∀ v ∈ q, ValidI64 v) ∧
    q.map PointI64.toPoint64 = if c2 then #[v3, v2, v1, v0] else #[v0, v1, v2, v3] := by
  have hmap4 : ∀ (a b c d : PointI64),
      (#[a, b, c, d]).map PointI64.toPoint64 =
        #[a.toPoint64, b.toPoint64, c.toPoint64, d.toPoint64] :=
    fun _ _ _ _ => by simp [Array.map]
  have hmem4 : ∀ (a b c d x : PointI64), x ∈ #[a, b, c, d] → x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro a b c d x hx
    have hx' : x ∈ [a, b, c, d] := Array.mem_def.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'; exact hx'
  by_cases hc : c1
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    refine ⟨rfl, fun x hx => ?_, by rw [hmap4, h0, h1, h2, h3]⟩
    rcases hmem4 _ _ _ _ x hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
    refine ⟨rfl, fun x hx => ?_, by rw [hmap4, h0, h1, h2, h3]⟩
    rcases hmem4 _ _ _ _ x hx with rfl | rfl | rfl | rfl <;> assumption

private theorem orientMinkQuadI64_spec (isSum : Bool) (pg pi qh qj : PointI64)
    (hpg : ValidI64 pg) (hpi : ValidI64 pi) (hqh : ValidI64 qh) (hqj : ValidI64 qj)
    (hcA : ValidCoord (if isSum then pg.x.toInt + qh.x.toInt else pg.x.toInt - qh.x.toInt) ∧
           ValidCoord (if isSum then pg.y.toInt + qh.y.toInt else pg.y.toInt - qh.y.toInt))
    (hcB : ValidCoord (if isSum then pi.x.toInt + qh.x.toInt else pi.x.toInt - qh.x.toInt) ∧
           ValidCoord (if isSum then pi.y.toInt + qh.y.toInt else pi.y.toInt - qh.y.toInt))
    (hcC : ValidCoord (if isSum then pi.x.toInt + qj.x.toInt else pi.x.toInt - qj.x.toInt) ∧
           ValidCoord (if isSum then pi.y.toInt + qj.y.toInt else pi.y.toInt - qj.y.toInt))
    (hcD : ValidCoord (if isSum then pg.x.toInt + qj.x.toInt else pg.x.toInt - qj.x.toInt) ∧
           ValidCoord (if isSum then pg.y.toInt + qj.y.toInt else pg.y.toInt - qj.y.toInt)) :
    let q := orientMinkQuadI64 isSum pg pi qh qj
    noInt64SubOverflow pi.x pg.x ∧ noInt64SubOverflow qj.y qh.y ∧
    noInt64SubOverflow pi.y pg.y ∧ noInt64SubOverflow qj.x qh.x ∧
    q.size = 4 ∧
    (∀ v ∈ q, ValidI64 v) ∧
    q.map PointI64.toPoint64 =
      orientMinkQuad isSum pg.toPoint64 pi.toPoint64 qh.toPoint64 qj.toPoint64 ∧
    area2Spec (q.map PointI64.toPoint64) ≥ 0 := by
  rcases validCoord_sub_exact hpi.1 hpg.1 with ⟨hsub1, heq1⟩
  rcases validCoord_sub_exact hqj.2 hqh.2 with ⟨hsub2, heq2⟩
  rcases validCoord_sub_exact hpi.2 hpg.2 with ⟨hsub3, heq3⟩
  rcases validCoord_sub_exact hqj.1 hqh.1 with ⟨hsub4, heq4⟩
  have hcomb_eq : ∀ (p q : PointI64), ValidI64 p → ValidI64 q →
      ValidCoord (if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt) ∧
      ValidCoord (if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt) →
      (minkCombineI64 isSum p q).toPoint64 = minkCombine isSum p.toPoint64 q.toPoint64 ∧
      ValidI64 (minkCombineI64 isSum p q) := by
    intro p q hp hq ⟨hx, hy⟩
    unfold minkCombineI64 minkCombine PointI64.toPoint64 ValidI64
    cases isSum
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      rw [(validCoord_sub_exact hp.1 hq.1).2, (validCoord_sub_exact hp.2 hq.2).2]
      exact ⟨rfl, hx, hy⟩
    · simp only [↓reduceIte] at hx hy ⊢
      rw [(validCoord_add_exact hp.1 hq.1).2, (validCoord_add_exact hp.2 hq.2).2]
      exact ⟨rfl, hx, hy⟩
  rcases hcomb_eq pg qh hpg hqh hcA with ⟨hA_eq, hA_v⟩
  rcases hcomb_eq pi qh hpi hqh hcB with ⟨hB_eq, hB_v⟩
  rcases hcomb_eq pi qj hpi hqj hcC with ⟨hC_eq, hC_v⟩
  rcases hcomb_eq pg qj hpg hqj hcD with ⟨hD_eq, hD_v⟩
  have hsgn_eq : compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x) =
      triSign ((pi.x.toInt - pg.x.toInt) * (qj.y.toInt - qh.y.toInt) -
               (pi.y.toInt - pg.y.toInt) * (qj.x.toInt - qh.x.toInt)) := by
    rw [compareProductsI64_exact, heq1, heq2, heq3, heq4]
  have hlt_iff :
      ((if isSum then compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x)
        else -compareProductsI64 (pi.x - pg.x) (qj.y - qh.y) (pi.y - pg.y) (qj.x - qh.x)) < 0) ↔
      quadArea2 (minkCombine isSum pg.toPoint64 qh.toPoint64)
        (minkCombine isSum pi.toPoint64 qh.toPoint64)
        (minkCombine isSum pi.toPoint64 qj.toPoint64)
        (minkCombine isSum pg.toPoint64 qj.toPoint64) < 0 := by
    rw [hsgn_eq, minkQuad_area2_exact isSum pg.toPoint64 pi.toPoint64 qh.toPoint64 qj.toPoint64]
    exact ma_triSign_neg_iff _ isSum
  have hmap_all := ma_orient4_spec (minkCombineI64 isSum pg qh) (minkCombineI64 isSum pi qh)
    (minkCombineI64 isSum pi qj) (minkCombineI64 isSum pg qj)
    (minkCombine isSum pg.toPoint64 qh.toPoint64) (minkCombine isSum pi.toPoint64 qh.toPoint64)
    (minkCombine isSum pi.toPoint64 qj.toPoint64) (minkCombine isSum pg.toPoint64 qj.toPoint64)
    _ _ hlt_iff hA_eq hB_eq hC_eq hD_eq hA_v hB_v hC_v hD_v
  exact ⟨hsub1, hsub2, hsub3, hsub4, hmap_all.1, hmap_all.2.1, hmap_all.2.2,
    hmap_all.2.2 ▸ (orientMinkQuad_nonneg isSum pg.toPoint64 pi.toPoint64
      qh.toPoint64 qj.toPoint64).2⟩

private theorem ma_quad_at_spec (pat path : Array PointI64) (isSum isClosed : Bool)
    (hpat : ∀ q ∈ pat, ValidI64 q) (hpath : ∀ p ∈ path, ValidI64 p)
    (hcomb : ∀ p ∈ path, ∀ q ∈ pat,
      ValidCoord (if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt) ∧
      ValidCoord (if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt))
    (hpath_pos : 0 < path.size) (k j : Nat)
    (hk : k < path.size - (if isClosed then 0 else 1)) (hj : j < pat.size) :
    let i := k + (if isClosed then 0 else 1)
    let g := if k == 0 then (if isClosed then path.size - 1 else 0) else i - 1
    let h := if j == 0 then pat.size - 1 else j - 1
    let q := orientMinkQuadI64 isSum path[g]! path[i]! pat[h]! pat[j]!
    q.size = 4 ∧ (∀ v ∈ q, ValidI64 v) ∧
    q.map PointI64.toPoint64 =
      orientMinkQuad isSum (path.map PointI64.toPoint64)[g]! (path.map PointI64.toPoint64)[i]!
        (pat.map PointI64.toPoint64)[h]! (pat.map PointI64.toPoint64)[j]! ∧
    area2Spec (q.map PointI64.toPoint64) ≥ 0 := by
  have hmap_get : ∀ (arr : Array PointI64) (idx : Nat), idx < arr.size →
      (arr.map PointI64.toPoint64)[idx]! = (arr[idx]!).toPoint64 := fun arr idx hidx => by
    rw [getElem!_pos (arr.map PointI64.toPoint64) idx (by rw [Array.size_map]; exact hidx),
        getElem!_pos arr idx hidx, Array.getElem_map]
  have hmem_get : ∀ (arr : Array PointI64) (idx : Nat), idx < arr.size → arr[idx]! ∈ arr :=
    fun arr idx hidx => by rw [getElem!_pos arr idx hidx]; exact Array.getElem_mem hidx
  rcases ma_edge_idx_lt hpath_pos hk with ⟨hi_lt, hg_lt⟩
  let i := k + (if isClosed then 0 else 1)
  let g := if k == 0 then (if isClosed then path.size - 1 else 0) else i - 1
  let h := if j == 0 then pat.size - 1 else j - 1
  have hh_lt : h < pat.size := ma_pat_idx_lt hj
  have hpg := hmem_get path g hg_lt; have hpi := hmem_get path i hi_lt
  have hqh := hmem_get pat h hh_lt; have hqj := hmem_get pat j hj
  have hsp := orientMinkQuadI64_spec isSum path[g]! path[i]! pat[h]! pat[j]!
    (hpath _ hpg) (hpath _ hpi) (hpat _ hqh) (hpat _ hqj)
    (hcomb _ hpg _ hqh) (hcomb _ hpi _ hqh) (hcomb _ hpi _ hqj) (hcomb _ hpg _ hqj)
  dsimp only
  rw [hmap_get path g hg_lt, hmap_get path i hi_lt, hmap_get pat h hh_lt, hmap_get pat j hj]
  exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩

/--
  **TRACK B HEADLINE THEOREM (`minkowskiQuadsI64_valid_and_oriented`)**:
  For commit `ff64004` (`clipper.minkowski.h:21-101`):
  Under `ValidI64` inputs and combined sum/diff `[-MAX_COORD, MAX_COORD]` bounds (`hcomb`):
  1. `minkowskiCombinedBoundsI64 pat path isSum = true` (guard passes cleanly);
  2. Exact correspondence to exact-`Int` `minkowskiQuads` (ZERO `Int64` add/sub overflow);
  3. EVERY emitted quad has size 4, EVERY vertex satisfies `ValidI64`, and `area2Spec ≥ 0`!
-/
theorem minkowskiQuadsI64_valid_and_oriented (pat path : Array PointI64) (isSum isClosed : Bool)
    (hpat : ∀ q ∈ pat, ValidI64 q) (hpath : ∀ p ∈ path, ValidI64 p)
    (hcomb : ∀ p ∈ path, ∀ q ∈ pat,
      let x := if isSum then p.x.toInt + q.x.toInt else p.x.toInt - q.x.toInt
      let y := if isSum then p.y.toInt + q.y.toInt else p.y.toInt - q.y.toInt
      ValidCoord x ∧ ValidCoord y) :
    minkowskiCombinedBoundsI64 pat path isSum = true ∧
    (minkowskiQuadsI64 pat path isSum isClosed).map (fun q => q.map PointI64.toPoint64) =
      minkowskiQuads (pat.map PointI64.toPoint64) (path.map PointI64.toPoint64) isSum isClosed ∧
    (∀ quad ∈ minkowskiQuadsI64 pat path isSum isClosed,
      quad.size = 4 ∧ (∀ v ∈ quad, ValidI64 v) ∧ area2Spec (quad.map PointI64.toPoint64) ≥ 0) := by
  have hcb : minkowskiCombinedBoundsI64 pat path isSum = true :=
    (minkowskiCombinedBoundsI64_iff pat path isSum).mpr (Or.inr ⟨hpat, hpath, hcomb⟩)
  refine ⟨hcb, ?_, ?_⟩
  · unfold minkowskiQuadsI64 minkowskiQuads
    simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.size_map]
    by_cases h0 : (pat.size == 0 || path.size == 0) = true
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rcases ma_pos_of_or_beq_false h0 with ⟨_, hpath_pos⟩
      rw [ite_eq_right h0, ite_eq_right h0, List.map_flatMap]
      simp only [List.flatMap_map, List.map_map]
      have hfm : ∀ {α β : Type} (xs : List α) (f g : α → List β),
          (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
        intro α β xs f g hfg; induction xs with
        | nil => rfl
        | cons x tl ih =>
          rw [List.flatMap_cons, List.flatMap_cons, hfg x (List.mem_cons_self ..),
            ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]
      apply hfm; intro k hk_mem
      apply List.map_congr_left; intro j hj_mem
      exact (ma_quad_at_spec pat path isSum isClosed hpat hpath hcomb hpath_pos k j
        (List.mem_range.mp hk_mem) (List.mem_range.mp hj_mem)).2.2.1
  · intro quad hmem
    unfold minkowskiQuadsI64 at hmem
    simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases h0 : (pat.size == 0 || path.size == 0) = true
    · rw [ite_eq_left h0] at hmem; cases hmem
    · rcases ma_pos_of_or_beq_false h0 with ⟨_, hpath_pos⟩
      rw [ite_eq_right h0] at hmem
      rcases List.mem_flatMap.mp hmem with ⟨e1, he1, hq_in⟩
      rcases List.mem_map.mp he1 with ⟨k, hk_mem, rfl⟩
      rcases List.mem_map.mp hq_in with ⟨e2, he2, rfl⟩
      rcases List.mem_map.mp he2 with ⟨j, hj_mem, rfl⟩
      have hsp := ma_quad_at_spec pat path isSum isClosed hpat hpath hcomb hpath_pos k j
        (List.mem_range.mp hk_mem) (List.mem_range.mp hj_mem)
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.2⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
