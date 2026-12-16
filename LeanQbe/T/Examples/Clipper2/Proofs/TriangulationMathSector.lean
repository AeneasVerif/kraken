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
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMeshMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationMathSector: Track A pinch-vertex solid-sector
  guard soundness/completeness and Track B+A 256-bit intersection fixup proofs complementing
  `TriangulationMath`:
  1. `solidSector_prevents_exterior_ear` & `solidSector_pinch_witness`.
  2. `removeIntersection256_preserves_valid` & `fixupEdgeIntersectsLoop_terminates_and_clean`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Compact `triSign` / `Bool` / `vdet` Micro-Helpers (Building on `MicroKit`) -/

private theorem s_eq2D_iff (a b : Point64) : a.eq2D b = true ↔ a.x = b.x ∧ a.y = b.y := by
  unfold Point64.eq2D; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem s_i_pos_of_neg_neg {x : Int} (h : -x < 0) : 0 < x := by
  have h1 := Int.neg_pos_of_neg h; rwa [Int.neg_neg] at h1

private theorem s_triSign_pos_iff {z : Int} : triSign z = 1 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem s_triSign_neg_iff {z : Int} : triSign z = -1 ↔ z < 0 := by
  have h := s_triSign_pos_iff (z := -z); rw [triSign_neg] at h
  refine ⟨fun h1 => Int.neg_pos.mp (h.mp (by rw [h1]; rfl)), fun h1 => ?_⟩
  have h2 := congrArg (- ·) (h.mpr (Int.neg_pos_of_neg h1)); rwa [Int.neg_neg] at h2

private theorem s_triSign_zero_iff {z : Int} : triSign z = 0 ↔ z = 0 :=
  ⟨triSign_eq_zero, fun h => by rw [h]; rfl⟩

private theorem s_triSign_gt0_iff {z : Int} : triSign z > 0 ↔ z > 0 := by
  unfold triSign; by_cases hp : z > 0
  · rw [ite_eq_left hp]; exact ⟨fun _ => hp, fun _ => d_true rfl⟩
  · rw [ite_eq_right hp]; by_cases hn : z < 0
    · rw [ite_eq_left hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩
    · rw [ite_eq_right hn]; exact ⟨fun h => absurd h (d_false rfl), fun h => absurd h hp⟩

private theorem s_triSign_lt0_iff {z : Int} : triSign z < 0 ↔ z < 0 := by
  have h := s_triSign_gt0_iff (z := -z); rw [triSign_neg] at h
  exact ⟨fun h1 => Int.neg_pos.mp (h.mp (Int.neg_pos_of_neg h1)),
         fun h1 => Int.neg_pos.mp (h.mpr (Int.neg_pos_of_neg h1))⟩

private theorem s_if_false_eq_true (c t : Bool) :
    (if c = true then false else t) = true ↔ c = false ∧ t = true := by
  cases c
  · rw [ite_eq_right Bool.false_ne_true]; exact ⟨fun h => ⟨rfl, h⟩, (·.2)⟩
  · rw [ite_eq_left rfl]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1.symm Bool.false_ne_true⟩

private theorem s_not_or_not_false (a b : Bool) :
    (!a || !b) = false ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

private theorem s_or_false (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

/-! ## 1. Vector Determinant / Dot Identities & Pinch-Vertex Solid-Sector Proofs -/

private def vdet (p a b : Point64) : Int := (a.x - p.x) * (b.y - p.y) - (a.y - p.y) * (b.x - p.x)
private def vdot (p a b : Point64) : Int := (a.x - p.x) * (b.x - p.x) + (a.y - p.y) * (b.y - p.y)

private theorem i_vdet_cross_id (px py ax ay bx by_ : Int) :
    (ax - px) * (by_ - ay) - (ay - py) * (bx - ax) =
    (ax - px) * (by_ - py) - (ay - py) * (bx - px) := by grind

private theorem vdet_cross_p (p a b : Point64) : cross2 p a b = vdet p a b :=
  i_vdet_cross_id p.x p.y a.x a.y b.x b.y

private theorem vdet_swap (p a b : Point64) : vdet p a b = -vdet p b a := by
  unfold vdet; rw [Int.neg_sub, Int.mul_comm (b.x - p.x), Int.mul_comm (b.y - p.y)]

private theorem vdet_self (p a : Point64) : vdet p a a = 0 := by
  unfold vdet; rw [Int.mul_comm (a.y - p.y), Int.sub_self]

private theorem vdet_cross_l (a p b : Point64) : cross2 a p b = vdet p b a := by
  rw [cross2_cyc a p b, vdet_cross_p]

private theorem vdot_eq_neg_dot2 (a p b : Point64) : vdot p a b = -dot2 a p b := by
  unfold vdot dot2
  rw [← Int.neg_sub a.x p.x, Int.neg_mul, ← Int.neg_sub a.y p.y, Int.neg_mul,
    Int.neg_add, Int.neg_neg, Int.neg_neg]

private theorem vdot_self_pos {p a : Point64} (hne : a.x ≠ p.x ∨ a.y ≠ p.y) : 0 < vdot p a a := by
  unfold vdot
  have hx := int_sq_nonneg (a.x - p.x); have hy := int_sq_nonneg (a.y - p.y)
  refine i_lt_of_le_ne (Int.add_nonneg hx hy) (Ne.symm fun h0 => ?_)
  have hx0 : (a.x - p.x) * (a.x - p.x) = 0 :=
    Int.le_antisymm (Int.not_lt.mp fun hlt => by
      have h := Int.add_lt_add_of_lt_of_le hlt hy; rw [h0, Int.add_zero] at h
      exact Int.lt_irrefl 0 h) hx
  have hy0 : (a.y - p.y) * (a.y - p.y) = 0 := by rw [hx0, Int.zero_add] at h0; exact h0
  exact hne.elim (fun h => h (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hx0).elim id id)))
    (fun h => h (Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hy0).elim id id)))

private theorem i_vdet_collinear_scale (ax ay bx by_ ux uy : Int) :
    (ax * bx + ay * by_) * (ax * uy - ay * ux) =
    (ax * ax + ay * ay) * (bx * uy - by_ * ux) - (ax * ux + ay * uy) * (bx * ay - by_ * ax) := by
  grind

private theorem vdet_collinear_scale (p a b u : Point64) :
    vdot p a b * vdet p a u = vdot p a a * vdet p b u - vdot p a u * vdet p b a :=
  i_vdet_collinear_scale (a.x - p.x) (a.y - p.y) (b.x - p.x) (b.y - p.y) (u.x - p.x) (u.y - p.y)

private theorem i_vdet_plucker (ax ay bx by_ cx cy dx dy : Int) :
    (ax * by_ - ay * bx) * (cx * dy - cy * dx) =
    (cx * by_ - cy * bx) * (ax * dy - ay * dx) + (ax * cy - ay * cx) * (bx * dy - by_ * dx) := by
  grind

private theorem vdet_plucker (p a b c d : Point64) :
    vdet p a b * vdet p c d = vdet p c b * vdet p a d + vdet p a c * vdet p b d :=
  i_vdet_plucker (a.x - p.x) (a.y - p.y) (b.x - p.x) (b.y - p.y)
    (c.x - p.x) (c.y - p.y) (d.x - p.x) (d.y - p.y)

private theorem i_vdot_vdet_lagrange (ax ay bx by_ : Int) :
    (ax * ax + ay * ay) * (bx * bx + by_ * by_) =
    (ax * bx + ay * by_) * (ax * bx + ay * by_) + (ax * by_ - ay * bx) * (ax * by_ - ay * bx) := by
  grind

private theorem vdot_vdet_lagrange (p a b : Point64) :
    vdot p a a * vdot p b b = vdot p a b * vdot p a b + vdet p a b * vdet p a b :=
  i_vdot_vdet_lagrange (a.x - p.x) (a.y - p.y) (b.x - p.x) (b.y - p.y)

private theorem vdet_col_trans (p r v w : Point64) (hr : r.x ≠ p.x ∨ r.y ≠ p.y)
    (h1 : vdet p r v = 0) (h2 : vdet p r w = 0) : vdet p v w = 0 := by
  have hsc := vdet_collinear_scale p r v w
  rw [vdet_swap p v r, h1, Int.neg_zero, Int.mul_zero, h2, Int.mul_zero, Int.sub_zero] at hsc
  exact (Int.mul_eq_zero.mp hsc.symm).resolve_left (Int.ne_of_gt (vdot_self_pos hr))

private theorem vdet_opp_sign (p x y u : Point64) (hxne : x.x ≠ p.x ∨ x.y ≠ p.y)
    (h0 : vdet p x y = 0) (hd : vdot p x y < 0) : 0 < vdet p u y ↔ 0 < vdet p x u := by
  have hxx := vdot_self_pos hxne; have hsc := vdet_collinear_scale p x y u
  rw [vdet_swap p y x, h0, Int.neg_zero, Int.mul_zero, Int.sub_zero,
    vdet_swap p y u, Int.mul_neg] at hsc
  constructor <;> intro h
  · exact Int.not_le.mp fun hle => Int.not_le.mpr (Int.neg_neg_of_pos (Int.mul_pos hxx h))
      (hsc ▸ Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt hd) hle)
  · exact Int.not_le.mp fun hle => Int.not_le.mpr (hsc ▸ Int.mul_neg_of_neg_of_pos hd h)
      (Int.neg_nonneg_of_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hxx) hle))

private theorem vdet_eq_zero_of_eq2D (p x y : Point64) (h : x.eq2D y = true) :
    vdet p x y = 0 ∧ vdet p y x = 0 := by
  have he := (s_eq2D_iff x y).mp h
  unfold vdet; rw [he.1, he.2, Int.mul_comm (y.y - p.y), Int.sub_self]; exact ⟨rfl, rfl⟩

private theorem sameRay64_iff (p r u : Point64) :
    sameRay64 p r u = true ↔ vdet p r u = 0 ∧ 0 < vdot p r u := by
  unfold sameRay64
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, crossProductSign64_exact,
    s_triSign_zero_iff, vdet_cross_p, vdot_eq_neg_dot2 r p u]
  exact ⟨fun h => ⟨h.1, Int.neg_pos_of_neg h.2⟩, fun h => ⟨h.1, Int.neg_pos.mp h.2⟩⟩

private theorem rayStrictly_iff (p : Point64) (sec : SolidSector) (u : Point64) :
    rayStrictlyInSolidSector p sec u = true ↔
      if 0 < vdet p sec.nextPt sec.prevPt then
        0 < vdet p u sec.prevPt ∧ 0 < vdet p sec.nextPt u
      else if vdet p sec.nextPt sec.prevPt < 0 then
        0 < vdet p u sec.prevPt ∨ 0 < vdet p sec.nextPt u
      else 0 < vdet p u sec.prevPt := by
  unfold rayStrictlyInSolidSector; dsimp only
  rw [crossProductSign64_exact, crossProductSign64_exact, crossProductSign64_exact,
    vdet_cross_l sec.prevPt p sec.nextPt, vdet_cross_l sec.prevPt p u, vdet_cross_p p sec.nextPt u]
  by_cases h1 : 0 < vdet p sec.nextPt sec.prevPt
  · rw [ite_eq_left (s_triSign_gt0_iff.mpr h1), ite_eq_left h1, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, s_triSign_gt0_iff, s_triSign_gt0_iff]
  · rw [ite_eq_right (mt s_triSign_gt0_iff.mp h1), ite_eq_right h1]
    by_cases h2 : vdet p sec.nextPt sec.prevPt < 0
    · rw [ite_eq_left (s_triSign_lt0_iff.mpr h2), ite_eq_left h2, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, s_triSign_gt0_iff, s_triSign_gt0_iff]
    · rw [ite_eq_right (mt s_triSign_lt0_iff.mp h2), ite_eq_right h2, decide_eq_true_eq,
        s_triSign_gt0_iff]

private theorem rayStrictly_boundary_false (p : Point64) (sec : SolidSector) :
    rayStrictlyInSolidSector p sec sec.prevPt = false ∧
    rayStrictlyInSolidSector p sec sec.nextPt = false := by
  constructor <;> (rw [Bool.eq_false_iff]; intro h; rw [rayStrictly_iff] at h)
  · by_cases h1 : 0 < vdet p sec.nextPt sec.prevPt
    · rw [ite_eq_left h1, vdet_self] at h; exact Int.lt_irrefl 0 h.1
    · rw [ite_eq_right h1] at h; by_cases h2 : vdet p sec.nextPt sec.prevPt < 0
      · rw [ite_eq_left h2, vdet_self] at h
        exact h.elim (Int.lt_irrefl 0) (fun hgt => Int.lt_irrefl 0 (Int.lt_trans hgt h2))
      · rw [ite_eq_right h2, vdet_self] at h; exact Int.lt_irrefl 0 h
  · by_cases h1 : 0 < vdet p sec.nextPt sec.prevPt
    · rw [ite_eq_left h1, vdet_self] at h; exact Int.lt_irrefl 0 h.2
    · rw [ite_eq_right h1] at h; by_cases h2 : vdet p sec.nextPt sec.prevPt < 0
      · rw [ite_eq_left h2, vdet_self] at h
        exact h.elim (fun hgt => Int.lt_irrefl 0 (Int.lt_trans hgt h2)) (Int.lt_irrefl 0)
      · rw [ite_eq_right h2] at h; exact h1 h

private theorem inOpenCorner_eq_false_of_end (p x0 x1 u : Point64)
    (hx0ne : x0.x ≠ p.x ∨ x0.y ≠ p.y) (hge : 0 ≤ vdet p x0 x1)
    (hopp : vdet p x0 x1 = 0 → vdot p x0 x1 < 0) (heq : u.eq2D x0 = true ∨ u.eq2D x1 = true) :
    ¬ (if 0 < vdet p x0 x1 then 0 < vdet p x0 u ∧ 0 < vdet p u x1 else 0 < vdet p x0 u) := by
  cases heq with
  | inl ha =>
    have h0 := (vdet_eq_zero_of_eq2D p u x0 ha).2
    by_cases hp : 0 < vdet p x0 x1
    · rw [ite_eq_left hp]; intro h; rw [h0] at h; exact Int.lt_irrefl 0 h.1
    · rw [ite_eq_right hp]; intro h; rw [h0] at h; exact Int.lt_irrefl 0 h
  | inr hb =>
    have h0 := (vdet_eq_zero_of_eq2D p u x1 hb).1
    by_cases hp : 0 < vdet p x0 x1
    · rw [ite_eq_left hp]; intro h; rw [h0] at h; exact Int.lt_irrefl 0 h.2
    · rw [ite_eq_right hp]; intro h
      have h0x := Int.le_antisymm (Int.not_lt.mp hp) hge
      have h2 := (vdet_opp_sign p x0 x1 u hx0ne h0x (hopp h0x)).mpr h
      rw [h0] at h2; exact Int.lt_irrefl 0 h2

private theorem inOpenCorner_unified (p a b u : Point64) (isLeft : Bool)
    (hx0ne : (if isLeft then a else b).x ≠ p.x ∨ (if isLeft then a else b).y ≠ p.y)
    (hge : 0 ≤ vdet p (if isLeft then a else b) (if isLeft then b else a))
    (hopp : vdet p (if isLeft then a else b) (if isLeft then b else a) = 0 →
      vdot p (if isLeft then a else b) (if isLeft then b else a) < 0) :
    let x0 := if isLeft then a else b; let x1 := if isLeft then b else a
    inOpenCorner p a b isLeft u = true ↔
      if 0 < vdet p x0 x1 then 0 < vdet p x0 u ∧ 0 < vdet p u x1 else 0 < vdet p x0 u := by
  dsimp only; unfold inOpenCorner
  by_cases heq : (u.eq2D a || u.eq2D b) = true
  · rw [ite_eq_left heq]
    refine ⟨fun h => absurd h Bool.false_ne_true, fun h => False.elim ?_⟩
    have hor := Bool.or_eq_true_iff.mp heq
    cases isLeft
    · rw [ite_eq_right Bool.false_ne_true] at hx0ne hge hopp h
      rw [ite_eq_right Bool.false_ne_true] at hge hopp h
      exact inOpenCorner_eq_false_of_end p b a u hx0ne hge hopp hor.symm h
    · rw [ite_eq_left rfl] at hx0ne hge hopp h
      rw [ite_eq_left rfl] at hge hopp h
      exact inOpenCorner_eq_false_of_end p a b u hx0ne hge hopp hor h
  · rw [ite_eq_right heq, crossProductSign64_exact, crossProductSign64_exact,
      crossProductSign64_exact, vdet_cross_l a p b, vdet_cross_l a p u, vdet_cross_l u p b]
    cases isLeft
    · dsimp only at hx0ne hge hopp ⊢
      rw [ite_eq_right Bool.false_ne_true] at hx0ne hge hopp ⊢
      rw [ite_eq_right Bool.false_ne_true] at hge hopp ⊢
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      by_cases hp : 0 < vdet p b a
      · have hne0 : (triSign (vdet p b a) == 0) = false :=
          beq_false_of_ne (by rw [s_triSign_pos_iff.mpr hp]; exact d_false rfl)
        rw [ite_eq_left hp, hne0, ite_eq_right Bool.false_ne_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, s_triSign_gt0_iff, s_triSign_gt0_iff]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      · have h0 := Int.le_antisymm (Int.not_lt.mp hp) hge
        rw [ite_eq_right hp, h0, show triSign 0 = 0 from rfl, beq_self_eq_true,
          ite_eq_left rfl, decide_eq_true_eq, s_triSign_gt0_iff]
        exact vdet_opp_sign p b a u hx0ne h0 (hopp h0)
    · dsimp only at hx0ne hge hopp ⊢
      rw [ite_eq_left rfl] at hx0ne hge hopp ⊢
      rw [ite_eq_left rfl] at hge hopp ⊢
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hp : 0 < vdet p a b
      · have hneg : vdet p b a < 0 := by rw [vdet_swap p b a]; exact Int.neg_neg_of_pos hp
        have hne0 : (triSign (vdet p b a) == 0) = false :=
          beq_false_of_ne (by rw [s_triSign_neg_iff.mpr hneg]; exact d_false rfl)
        rw [ite_eq_left hp, hne0, ite_eq_right Bool.false_ne_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, s_triSign_lt0_iff, s_triSign_lt0_iff,
          vdet_swap p u a, vdet_swap p b u]
        exact ⟨fun h => ⟨s_i_pos_of_neg_neg h.1, s_i_pos_of_neg_neg h.2⟩,
          fun h => ⟨Int.neg_neg_of_pos h.1, Int.neg_neg_of_pos h.2⟩⟩
      · have h0' := Int.le_antisymm (Int.not_lt.mp hp) hge
        have h0 : vdet p b a = 0 := by rw [vdet_swap p b a, h0', Int.neg_zero]
        rw [ite_eq_right hp, h0, show triSign 0 = 0 from rfl, beq_self_eq_true,
          ite_eq_left rfl, decide_eq_true_eq, s_triSign_lt0_iff, vdet_swap p u a]
        exact ⟨s_i_pos_of_neg_neg, Int.neg_neg_of_pos⟩

private theorem cornerInSector_unpack (pivot a b : Point64) (isLeft : Bool) (sec : SolidSector) :
    cornerInSector pivot sec a b isLeft = true ↔
      rayInSolidSector pivot sec a = true ∧ rayInSolidSector pivot sec b = true ∧
      inOpenCorner pivot a b isLeft sec.prevPt = false ∧
      inOpenCorner pivot a b isLeft sec.nextPt = false ∧
      sameRay64 pivot sec.prevPt (if isLeft then a else b) = false ∧
      sameRay64 pivot sec.nextPt (if isLeft then b else a) = false := by
  unfold cornerInSector; cases isLeft
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      Bool.and_false, Bool.and_false, Bool.not_false, Bool.and_true, Bool.and_true,
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, s_if_false_eq_true,
      s_not_or_not_false, s_if_false_eq_true, s_or_false, s_if_false_eq_true, s_if_false_eq_true]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.2.1, h.2.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.2, h.2.2.2.2.1, rfl⟩⟩
  · rw [ite_eq_left rfl, ite_eq_left rfl,
      Bool.and_true, Bool.and_true, Bool.not_true, Bool.and_false, Bool.and_false,
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, s_if_false_eq_true,
      s_not_or_not_false, s_if_false_eq_true, s_or_false, s_if_false_eq_true, s_if_false_eq_true]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩⟩

private theorem sector_conv_in (pivot : Point64) (sec : SolidSector)
    (hPne : sec.prevPt.x ≠ pivot.x ∨ sec.prevPt.y ≠ pivot.y)
    (hNne : sec.nextPt.x ≠ pivot.x ∨ sec.nextPt.y ≠ pivot.y)
    (hCpos : 0 < vdet pivot sec.nextPt sec.prevPt) (w : Point64)
    (hw : rayInSolidSector pivot sec w = true) :
    0 ≤ vdet pivot w sec.prevPt ∧ 0 ≤ vdet pivot sec.nextPt w := by
  unfold rayInSolidSector at hw
  by_cases hs : (sameRay64 pivot sec.prevPt w || sameRay64 pivot sec.nextPt w) = true
  · cases Bool.or_eq_true_iff.mp hs with
    | inl hP =>
      have hp := (sameRay64_iff pivot sec.prevPt w).mp hP
      have hsc := vdet_collinear_scale pivot sec.prevPt w sec.nextPt
      rw [vdet_swap pivot w sec.prevPt, hp.1, Int.neg_zero, Int.mul_zero, Int.sub_zero,
        vdet_swap pivot sec.prevPt sec.nextPt, vdet_swap pivot w sec.nextPt,
        Int.mul_neg, Int.mul_neg] at hsc
      have hsc' : vdot pivot sec.prevPt w * vdet pivot sec.nextPt sec.prevPt =
          vdot pivot sec.prevPt sec.prevPt * vdet pivot sec.nextPt w := by
        have h := congrArg (- ·) hsc; rwa [Int.neg_neg, Int.neg_neg] at h
      have hNw : 0 < vdet pivot sec.nextPt w := Int.not_le.mp fun hle =>
        Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (vdot_self_pos hPne)) hle)
          (hsc' ▸ Int.mul_pos hp.2 hCpos)
      exact ⟨by rw [vdet_swap pivot w sec.prevPt, hp.1, Int.neg_zero]; exact Int.le_refl 0,
        Int.le_of_lt hNw⟩
    | inr hN =>
      have hn := (sameRay64_iff pivot sec.nextPt w).mp hN
      have hsc := vdet_collinear_scale pivot sec.nextPt w sec.prevPt
      rw [vdet_swap pivot w sec.nextPt, hn.1, Int.neg_zero, Int.mul_zero, Int.sub_zero] at hsc
      have hwP : 0 < vdet pivot w sec.prevPt := Int.not_le.mp fun hle =>
        Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (vdot_self_pos hNne)) hle)
          (hsc ▸ Int.mul_pos hn.2 hCpos)
      exact ⟨Int.le_of_lt hwP, by rw [hn.1]; exact Int.le_refl 0⟩
  · rw [ite_eq_right hs, rayStrictly_iff, ite_eq_left hCpos] at hw
    exact ⟨Int.le_of_lt hw.1, Int.le_of_lt hw.2⟩

private theorem sector_strict_pos (pivot x0 x1 u : Point64) (sec : SolidSector)
    (hPne : sec.prevPt.x ≠ pivot.x ∨ sec.prevPt.y ≠ pivot.y)
    (hNne : sec.nextPt.x ≠ pivot.x ∨ sec.nextPt.y ≠ pivot.y)
    (hx0ne : x0.x ≠ pivot.x ∨ x0.y ≠ pivot.y) (hx1ne : x1.x ≠ pivot.x ∨ x1.y ≠ pivot.y)
    (hge : 0 ≤ vdet pivot x0 x1) (hEarOpp : vdet pivot x0 x1 = 0 → vdot pivot x0 x1 < 0)
    (hCpos : 0 < vdet pivot sec.nextPt sec.prevPt)
    (hx0In : rayInSolidSector pivot sec x0 = true)
    (hx1In : rayInSolidSector pivot sec x1 = true)
    (hnoPx0 : ¬(vdet pivot sec.prevPt x0 = 0 ∧ 0 < vdot pivot sec.prevPt x0))
    (hnoNx1 : ¬(vdet pivot sec.nextPt x1 = 0 ∧ 0 < vdot pivot sec.nextPt x1))
    (hPu : if 0 < vdet pivot x0 x1 then 0 < vdet pivot x0 u ∧ 0 < vdet pivot u x1
           else 0 < vdet pivot x0 u) :
    0 < vdet pivot u sec.prevPt ∧ 0 < vdet pivot sec.nextPt u := by
  have hx0 := sector_conv_in pivot sec hPne hNne hCpos x0 hx0In
  have hx1 := sector_conv_in pivot sec hPne hNne hCpos x1 hx1In
  have hx0P_pos : 0 < vdet pivot x0 sec.prevPt := by
    by_cases h0 : vdet pivot x0 sec.prevPt = 0
    · exfalso
      have h0' : vdet pivot sec.prevPt x0 = 0 := by
        rw [vdet_swap pivot sec.prevPt x0, h0, Int.neg_zero]
      have hsc := vdet_collinear_scale pivot sec.prevPt x0 sec.nextPt
      rw [h0, Int.mul_zero, Int.sub_zero, vdet_swap pivot sec.prevPt sec.nextPt,
        vdet_swap pivot x0 sec.nextPt, Int.mul_neg, Int.mul_neg] at hsc
      have hsc' : vdot pivot sec.prevPt x0 * vdet pivot sec.nextPt sec.prevPt =
          vdot pivot sec.prevPt sec.prevPt * vdet pivot sec.nextPt x0 := by
        have h := congrArg (- ·) hsc; rwa [Int.neg_neg, Int.neg_neg] at h
      have hPP := vdot_self_pos hPne
      by_cases hd : 0 < vdot pivot sec.prevPt x0
      · exact hnoPx0 ⟨h0', hd⟩
      · have hNw0 := (Int.mul_eq_zero.mp (Int.le_antisymm
          (hsc' ▸ Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hd) (Int.le_of_lt hCpos))
          (Int.mul_nonneg (Int.le_of_lt hPP) hx0.2))).resolve_left (Int.ne_of_gt hPP)
        have hNP0 := vdet_col_trans pivot x0 sec.nextPt sec.prevPt hx0ne
          (by rw [vdet_swap pivot x0 sec.nextPt, hNw0, Int.neg_zero]) h0
        rw [hNP0] at hCpos; exact Int.lt_irrefl 0 hCpos
    · exact i_lt_of_le_ne hx0.1 (Ne.symm h0)
  have hx1N_pos : 0 < vdet pivot sec.nextPt x1 := by
    by_cases h0 : vdet pivot sec.nextPt x1 = 0
    · exfalso
      have hsc := vdet_collinear_scale pivot sec.nextPt x1 sec.prevPt
      rw [vdet_swap pivot x1 sec.nextPt, h0, Int.neg_zero, Int.mul_zero, Int.sub_zero] at hsc
      have hNN := vdot_self_pos hNne
      by_cases hd : 0 < vdot pivot sec.nextPt x1
      · exact hnoNx1 ⟨h0, hd⟩
      · have hx1P0 := (Int.mul_eq_zero.mp (Int.le_antisymm
          (hsc ▸ Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hd) (Int.le_of_lt hCpos))
          (Int.mul_nonneg (Int.le_of_lt hNN) hx1.1))).resolve_left (Int.ne_of_gt hNN)
        have hNP0 := vdet_col_trans pivot x1 sec.nextPt sec.prevPt hx1ne
          (by rw [vdet_swap pivot x1 sec.nextPt, h0, Int.neg_zero]) hx1P0
        rw [hNP0] at hCpos; exact Int.lt_irrefl 0 hCpos
    · exact i_lt_of_le_ne hx1.2 (Ne.symm h0)
  by_cases hEpos : 0 < vdet pivot x0 x1
  · rw [ite_eq_left hEpos] at hPu
    have hpl2 : vdet pivot x0 x1 * vdet pivot sec.nextPt u =
        vdet pivot u x1 * vdet pivot sec.nextPt x0 +
          vdet pivot x0 u * vdet pivot sec.nextPt x1 := by
      have h := vdet_plucker pivot x0 x1 u sec.nextPt
      rw [vdet_swap pivot u sec.nextPt, vdet_swap pivot x0 sec.nextPt,
        vdet_swap pivot x1 sec.nextPt, Int.mul_neg, Int.mul_neg, Int.mul_neg] at h
      have h2 := congrArg (- ·) h; rwa [Int.neg_neg, Int.neg_add, Int.neg_neg, Int.neg_neg] at h2
    have hp1 : 0 < vdet pivot x0 x1 * vdet pivot u sec.prevPt := by
      rw [vdet_plucker pivot x0 x1 u sec.prevPt]
      exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos hPu.2 hx0P_pos)
        (Int.mul_nonneg (Int.le_of_lt hPu.1) hx1.1)
    have hp2 : 0 < vdet pivot x0 x1 * vdet pivot sec.nextPt u := by
      rw [hpl2]; exact Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt hPu.2) hx0.2)
        (Int.mul_pos hPu.1 hx1N_pos)
    exact ⟨Int.not_le.mp fun h => Int.not_lt.mpr
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hEpos) h) hp1,
      Int.not_le.mp fun h => Int.not_lt.mpr
        (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hEpos) h) hp2⟩
  · exfalso; have hE0 := Int.le_antisymm (Int.not_lt.mp hEpos) hge
    have hsc := vdet_collinear_scale pivot x0 x1 sec.nextPt
    rw [vdet_swap pivot x1 x0, hE0, Int.neg_zero, Int.mul_zero, Int.sub_zero,
      vdet_swap pivot x0 sec.nextPt, vdet_swap pivot x1 sec.nextPt, Int.mul_neg, Int.mul_neg] at hsc
    have hsc' : vdot pivot x0 x1 * vdet pivot sec.nextPt x0 =
        vdot pivot x0 x0 * vdet pivot sec.nextPt x1 := by
      have h := congrArg (- ·) hsc; rwa [Int.neg_neg, Int.neg_neg] at h
    exact absurd (hsc' ▸ Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (hEarOpp hE0)) hx0.2)
      (Int.not_le.mpr (Int.mul_pos (vdot_self_pos hx0ne) hx1N_pos))

private theorem sector_strict_neg (pivot x0 x1 u : Point64) (sec : SolidSector)
    (hCneg : vdet pivot sec.nextPt sec.prevPt < 0)
    (hx0In : rayInSolidSector pivot sec x0 = true)
    (hnoPx0 : ¬(vdet pivot sec.prevPt x0 = 0 ∧ 0 < vdot pivot sec.prevPt x0))
    (hPu : if 0 < vdet pivot x0 x1 then 0 < vdet pivot x0 u ∧ 0 < vdet pivot u x1
           else 0 < vdet pivot x0 u)
    (hPnot : ¬ (if 0 < vdet pivot x0 x1 then
      0 < vdet pivot x0 sec.prevPt ∧ 0 < vdet pivot sec.prevPt x1
      else 0 < vdet pivot x0 sec.prevPt))
    (hNnot : ¬ (if 0 < vdet pivot x0 x1 then
      0 < vdet pivot x0 sec.nextPt ∧ 0 < vdet pivot sec.nextPt x1
      else 0 < vdet pivot x0 sec.nextPt)) :
    0 < vdet pivot u sec.prevPt ∨ 0 < vdet pivot sec.nextPt u := by
  have hCpos : ¬(0 < vdet pivot sec.nextPt sec.prevPt) := Int.not_lt.mpr (Int.le_of_lt hCneg)
  have hPN : 0 < vdet pivot sec.prevPt sec.nextPt := by
    rw [vdet_swap pivot sec.prevPt sec.nextPt]; exact Int.neg_pos_of_neg hCneg
  by_cases hok : 0 < vdet pivot u sec.prevPt ∨ 0 < vdet pivot sec.nextPt u
  · exact hok
  · exfalso
    have hPU : 0 ≤ vdet pivot sec.prevPt u := by
      rw [vdet_swap pivot sec.prevPt u]
      exact Int.neg_nonneg_of_nonpos (Int.not_lt.mp (fun h => hok (Or.inl h)))
    have hUN : 0 ≤ vdet pivot u sec.nextPt := by
      rw [vdet_swap pivot u sec.nextPt]
      exact Int.neg_nonneg_of_nonpos (Int.not_lt.mp (fun h => hok (Or.inr h)))
    have hI1 : vdet pivot sec.prevPt sec.nextPt * vdet pivot x0 u =
        vdet pivot u sec.nextPt * vdet pivot x0 sec.prevPt +
        vdet pivot sec.prevPt u * vdet pivot x0 sec.nextPt := by
      have h := vdet_plucker pivot sec.prevPt sec.nextPt u x0
      rw [vdet_swap pivot u x0, vdet_swap pivot sec.prevPt x0,
        vdet_swap pivot sec.nextPt x0, Int.mul_neg, Int.mul_neg, Int.mul_neg] at h
      have h2 := congrArg (- ·) h; rwa [Int.neg_neg, Int.neg_add, Int.neg_neg, Int.neg_neg] at h2
    by_cases hEpos : 0 < vdet pivot x0 x1
    · rw [ite_eq_left hEpos] at hPu hPnot hNnot
      by_cases hx0P : 0 < vdet pivot x0 sec.prevPt
      · have hPx1 := Int.not_lt.mp (fun h => hPnot ⟨hx0P, h⟩)
        have hGP : vdet pivot x0 x1 * vdet pivot sec.prevPt u +
            vdet pivot x0 sec.prevPt * vdet pivot u x1 =
            vdet pivot x0 u * vdet pivot sec.prevPt x1 := by
          have hq := vdet_plucker pivot x0 sec.prevPt u x1
          rw [vdet_swap pivot u sec.prevPt, Int.neg_mul,
            Int.add_comm (-(vdet pivot sec.prevPt u * vdet pivot x0 x1)),
            ← Int.sub_eq_add_neg] at hq
          have hq2 := congrArg (· + vdet pivot sec.prevPt u * vdet pivot x0 x1) hq
          rwa [Int.sub_add_cancel, Int.mul_comm (vdet pivot sec.prevPt u), Int.add_comm] at hq2
        exact absurd (hGP ▸ Int.add_pos_of_nonneg_of_pos
          (Int.mul_nonneg (Int.le_of_lt hEpos) hPU) (Int.mul_pos hx0P hPu.2))
          (Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hPu.1) hPx1))
      · by_cases hNx1 : 0 < vdet pivot sec.nextPt x1
        · have hx0N := Int.not_lt.mp (fun h => hNnot ⟨h, hNx1⟩)
          have hGP : vdet pivot x0 x1 * vdet pivot u sec.nextPt +
              vdet pivot x0 u * vdet pivot sec.nextPt x1 =
              vdet pivot x0 sec.nextPt * vdet pivot u x1 := by
            have hq := vdet_plucker pivot x0 x1 u sec.nextPt
            rw [vdet_swap pivot x1 sec.nextPt, Int.mul_neg, ← Int.sub_eq_add_neg] at hq
            have hq2 := congrArg (· + vdet pivot x0 u * vdet pivot sec.nextPt x1) hq
            rwa [Int.sub_add_cancel, Int.mul_comm (vdet pivot u x1)] at hq2
          exact absurd (hGP ▸ Int.add_pos_of_nonneg_of_pos
            (Int.mul_nonneg (Int.le_of_lt hEpos) hUN) (Int.mul_pos hPu.1 hNx1))
            (Int.not_lt.mpr (Int.mul_nonpos_of_nonpos_of_nonneg hx0N (Int.le_of_lt hPu.2)))
        · have hx0N_pos : 0 < vdet pivot x0 sec.nextPt := Int.not_le.mp fun hle =>
            Int.not_lt.mpr (Int.add_nonpos
              (Int.mul_nonpos_of_nonneg_of_nonpos hUN (Int.not_lt.mp hx0P))
              (Int.mul_nonpos_of_nonneg_of_nonpos hPU hle)) (hI1 ▸ Int.mul_pos hPN hPu.1)
          have hNx0_neg : vdet pivot sec.nextPt x0 < 0 := by
            rw [vdet_swap pivot sec.nextPt x0]; exact Int.neg_neg_of_pos hx0N_pos
          unfold rayInSolidSector at hx0In
          by_cases hs : (sameRay64 pivot sec.prevPt x0 || sameRay64 pivot sec.nextPt x0) = true
          · cases Bool.or_eq_true_iff.mp hs with
            | inl hP => exact hnoPx0 ((sameRay64_iff _ _ _).mp hP)
            | inr hN =>
              rw [((sameRay64_iff _ _ _).mp hN).1] at hNx0_neg; exact Int.lt_irrefl 0 hNx0_neg
          · rw [ite_eq_right hs, rayStrictly_iff, ite_eq_right hCpos, ite_eq_left hCneg] at hx0In
            exact hx0In.elim hx0P (fun hgt => Int.lt_irrefl 0 (Int.lt_trans hgt hNx0_neg))
    · rw [ite_eq_right hEpos] at hPu hPnot hNnot
      exact absurd (hI1 ▸ Int.mul_pos hPN hPu) (Int.not_lt.mpr (Int.add_nonpos
        (Int.mul_nonpos_of_nonneg_of_nonpos hUN (Int.not_lt.mp hPnot))
        (Int.mul_nonpos_of_nonneg_of_nonpos hPU (Int.not_lt.mp hNnot))))

private theorem sector_strict_zero (pivot x0 x1 u : Point64) (sec : SolidSector)
    (hPne : sec.prevPt.x ≠ pivot.x ∨ sec.prevPt.y ≠ pivot.y)
    (hNne : sec.nextPt.x ≠ pivot.x ∨ sec.nextPt.y ≠ pivot.y)
    (hx0ne : x0.x ≠ pivot.x ∨ x0.y ≠ pivot.y)
    (hge : 0 ≤ vdet pivot x0 x1) (hEarOpp : vdet pivot x0 x1 = 0 → vdot pivot x0 x1 < 0)
    (hC0 : vdet pivot sec.nextPt sec.prevPt = 0)
    (hx0In : rayInSolidSector pivot sec x0 = true)
    (hx1In : rayInSolidSector pivot sec x1 = true)
    (hnoPx0 : ¬(vdet pivot sec.prevPt x0 = 0 ∧ 0 < vdot pivot sec.prevPt x0))
    (hPu : if 0 < vdet pivot x0 x1 then 0 < vdet pivot x0 u ∧ 0 < vdet pivot u x1
           else 0 < vdet pivot x0 u) :
    0 < vdet pivot u sec.prevPt := by
  have hCpos : ¬(0 < vdet pivot sec.nextPt sec.prevPt) := by rw [hC0]; exact Int.lt_irrefl 0
  have hCneg : ¬(vdet pivot sec.nextPt sec.prevPt < 0) := by rw [hC0]; exact Int.lt_irrefl 0
  have hst_in : ∀ w, rayInSolidSector pivot sec w = true → 0 ≤ vdet pivot w sec.prevPt :=
    fun w hw => by
      unfold rayInSolidSector at hw
      by_cases hs : (sameRay64 pivot sec.prevPt w || sameRay64 pivot sec.nextPt w) = true
      · cases Bool.or_eq_true_iff.mp hs with
        | inl hP =>
          rw [vdet_swap pivot w sec.prevPt, ((sameRay64_iff _ _ _).mp hP).1, Int.neg_zero]
          exact Int.le_refl 0
        | inr hN =>
          rw [vdet_col_trans pivot sec.nextPt w sec.prevPt hNne ((sameRay64_iff _ _ _).mp hN).1 hC0]
          exact Int.le_refl 0
      · rw [ite_eq_right hs, rayStrictly_iff, ite_eq_right hCpos, ite_eq_right hCneg] at hw
        exact Int.le_of_lt hw
  have hx0P := hst_in x0 hx0In; have hx1P := hst_in x1 hx1In
  by_cases hEpos : 0 < vdet pivot x0 x1
  · rw [ite_eq_left hEpos] at hPu
    have hnot0 : 0 < vdet pivot x0 sec.prevPt ∨ 0 < vdet pivot x1 sec.prevPt := by
      by_cases h1a : vdet pivot x0 sec.prevPt = 0
      · right; refine i_lt_of_le_ne hx1P (Ne.symm fun h1b => ?_)
        have h0 := vdet_col_trans pivot sec.prevPt x0 x1 hPne
          (by rw [vdet_swap pivot sec.prevPt x0, h1a, Int.neg_zero])
          (by rw [vdet_swap pivot sec.prevPt x1, h1b, Int.neg_zero])
        rw [h0] at hEpos; exact Int.lt_irrefl 0 hEpos
      · left; exact i_lt_of_le_ne hx0P (Ne.symm h1a)
    have hprod : 0 < vdet pivot x0 x1 * vdet pivot u sec.prevPt := by
      rw [vdet_plucker pivot x0 x1 u sec.prevPt]
      exact hnot0.elim
        (fun h1 => Int.add_pos_of_pos_of_nonneg (Int.mul_pos hPu.2 h1)
          (Int.mul_nonneg (Int.le_of_lt hPu.1) hx1P))
        (fun h2 => Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt hPu.2) hx0P)
          (Int.mul_pos hPu.1 h2))
    exact Int.not_le.mp fun hle =>
      Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hEpos) hle) hprod
  · rw [ite_eq_right hEpos] at hPu
    have hE0 := Int.le_antisymm (Int.not_lt.mp hEpos) hge
    have hEdot := hEarOpp hE0; have hx00 := vdot_self_pos hx0ne
    have hsc := vdet_collinear_scale pivot x0 x1 sec.prevPt
    rw [vdet_swap pivot x1 x0, hE0, Int.neg_zero, Int.mul_zero, Int.sub_zero] at hsc
    have hx0P0 : vdet pivot x0 sec.prevPt = 0 :=
      (Int.mul_eq_zero.mp (Int.le_antisymm
        (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hEdot) hx0P)
        (hsc ▸ Int.mul_nonneg (Int.le_of_lt hx00) hx1P))).resolve_left (Int.ne_of_lt hEdot)
    have hPx0_neg : vdot pivot sec.prevPt x0 < 0 := by
      have h0' : vdet pivot sec.prevPt x0 = 0 := by
        rw [vdet_swap pivot sec.prevPt x0, hx0P0, Int.neg_zero]
      by_cases hgt : 0 < vdot pivot sec.prevPt x0
      · exact absurd ⟨h0', hgt⟩ hnoPx0
      · refine i_lt_of_le_ne (Int.not_lt.mp hgt) fun h0d => ?_
        have hsq := vdot_vdet_lagrange pivot sec.prevPt x0
        rw [h0d, h0', Int.zero_mul, Int.add_zero] at hsq
        exact Int.lt_irrefl 0 (hsq ▸ Int.mul_pos (vdot_self_pos hPne) hx00)
    have hscU := vdet_collinear_scale pivot sec.prevPt x0 u
    rw [hx0P0, Int.mul_zero, Int.sub_zero, vdet_swap pivot sec.prevPt u, Int.mul_neg] at hscU
    exact Int.not_le.mp fun hle =>
      Int.not_le.mpr (Int.mul_pos (vdot_self_pos hPne) hPu) (hscU ▸ Int.neg_nonpos_of_nonneg
        (Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt hPx0_neg) hle))

private theorem cornerInSector_iff_core (pivot a b : Point64) (isLeft : Bool) (sec : SolidSector)
    (hPne : sec.prevPt.x ≠ pivot.x ∨ sec.prevPt.y ≠ pivot.y)
    (hNne : sec.nextPt.x ≠ pivot.x ∨ sec.nextPt.y ≠ pivot.y)
    (hAne : a.x ≠ pivot.x ∨ a.y ≠ pivot.y) (hBne : b.x ≠ pivot.x ∨ b.y ≠ pivot.y)
    (hge : 0 ≤ vdet pivot (if isLeft then a else b) (if isLeft then b else a))
    (hEarOpp : vdet pivot (if isLeft then a else b) (if isLeft then b else a) = 0 →
      vdot pivot (if isLeft then a else b) (if isLeft then b else a) < 0) :
    let x0 := if isLeft then a else b; let x1 := if isLeft then b else a
    cornerInSector pivot sec a b isLeft = true ↔
      rayInSolidSector pivot sec a = true ∧ rayInSolidSector pivot sec b = true ∧
      sameRay64 pivot sec.prevPt x0 = false ∧ sameRay64 pivot sec.nextPt x1 = false ∧
      (∀ u : Point64, inOpenCorner pivot a b isLeft u = true →
        rayStrictlyInSolidSector pivot sec u = true) := by
  intro x0 x1
  have hx0ne : x0.x ≠ pivot.x ∨ x0.y ≠ pivot.y := by cases isLeft <;> assumption
  have hx1ne : x1.x ≠ pivot.x ∨ x1.y ≠ pivot.y := by cases isLeft <;> assumption
  have hopen := fun u => inOpenCorner_unified pivot a b u isLeft hx0ne hge hEarOpp
  rw [cornerInSector_unpack pivot a b isLeft sec]; constructor
  · intro h
    have haIn := h.1; have hbIn := h.2.1; have hPout := h.2.2.1
    have hNout := h.2.2.2.1; have hnoPx0 := h.2.2.2.2.1; have hnoNx1 := h.2.2.2.2.2
    refine ⟨haIn, hbIn, hnoPx0, hnoNx1, fun u hu => ?_⟩
    have hx0In : rayInSolidSector pivot sec x0 = true := by cases isLeft <;> assumption
    have hx1In : rayInSolidSector pivot sec x1 = true := by cases isLeft <;> assumption
    have hPu := (hopen u).mp hu
    have hPnot := fun hp => Bool.false_ne_true (hPout.symm.trans ((hopen sec.prevPt).mpr hp))
    have hNnot := fun hn => Bool.false_ne_true (hNout.symm.trans ((hopen sec.nextPt).mpr hn))
    have hnoPx0' := fun hp => Bool.false_ne_true (hnoPx0.symm.trans ((sameRay64_iff _ _ _).mpr hp))
    have hnoNx1' := fun hn => Bool.false_ne_true (hnoNx1.symm.trans ((sameRay64_iff _ _ _).mpr hn))
    rw [rayStrictly_iff]
    by_cases hCpos : 0 < vdet pivot sec.nextPt sec.prevPt
    · rw [ite_eq_left hCpos]
      exact sector_strict_pos pivot x0 x1 u sec hPne hNne hx0ne hx1ne hge hEarOpp hCpos
        hx0In hx1In hnoPx0' hnoNx1' hPu
    · rw [ite_eq_right hCpos]
      by_cases hCneg : vdet pivot sec.nextPt sec.prevPt < 0
      · rw [ite_eq_left hCneg]
        exact sector_strict_neg pivot x0 x1 u sec hCneg hx0In hnoPx0' hPu hPnot hNnot
      · rw [ite_eq_right hCneg]
        exact sector_strict_zero pivot x0 x1 u sec hPne hNne hx0ne hge hEarOpp
          (Int.le_antisymm (Int.not_lt.mp hCpos) (Int.not_lt.mp hCneg)) hx0In hx1In hnoPx0' hPu
  · intro h
    exact ⟨h.1, h.2.1,
      Bool.eq_false_iff.mpr (fun hp =>
        Bool.false_ne_true ((rayStrictly_boundary_false pivot sec).1.symm.trans (h.2.2.2.2 _ hp))),
      Bool.eq_false_iff.mpr (fun hn =>
        Bool.false_ne_true ((rayStrictly_boundary_false pivot sec).2.symm.trans (h.2.2.2.2 _ hn))),
      h.2.2.1, h.2.2.2.1⟩

public section

/--
  **TRACK A THEOREM 3 (`solidSector_prevents_exterior_ear`)**:
  Exact soundness AND completeness of the pinch-vertex guard `cornerInSector` /
  `cornerInSingleSolidSector`: `cornerInSector` accepts `(a, b, isLeft)` at `pivot` IFF both
  legs lie in `sec` (without exiting across `sec.prevPt` / `sec.nextPt`) and EVERY ray `u` in
  `inOpenCorner pivot a b isLeft` lies strictly inside `sec`.
-/
theorem solidSector_prevents_exterior_ear (pivot a b : Point64) (isLeft : Bool)
    (sec : SolidSector)
    (hPne : sec.prevPt.x ≠ pivot.x ∨ sec.prevPt.y ≠ pivot.y)
    (hNne : sec.nextPt.x ≠ pivot.x ∨ sec.nextPt.y ≠ pivot.y)
    (hAne : a.x ≠ pivot.x ∨ a.y ≠ pivot.y) (hBne : b.x ≠ pivot.x ∨ b.y ≠ pivot.y)
    (hge : 0 ≤ cross2 pivot (if isLeft then a else b) (if isLeft then b else a))
    (hEarOpp : cross2 pivot (if isLeft then a else b) (if isLeft then b else a) = 0 →
      dot2 (if isLeft then a else b) pivot (if isLeft then b else a) > 0) :
    let x0 := if isLeft then a else b
    let x1 := if isLeft then b else a
    cornerInSector pivot sec a b isLeft = true ↔
      rayInSolidSector pivot sec a = true ∧ rayInSolidSector pivot sec b = true ∧
      sameRay64 pivot sec.prevPt x0 = false ∧ sameRay64 pivot sec.nextPt x1 = false ∧
      (∀ u : Point64, inOpenCorner pivot a b isLeft u = true →
        rayStrictlyInSolidSector pivot sec u = true) :=
  cornerInSector_iff_core pivot a b isLeft sec hPne hNne
    hAne hBne (by rwa [← vdet_cross_p])
    (fun h => by rw [vdot_eq_neg_dot2]; exact Int.neg_neg_of_pos (hEarOpp (by rwa [vdet_cross_p])))

theorem solidSector_pinch_witness :
    let pivot : Point64 := ⟨10, 10, 0⟩
    let secL : SolidSector := { prevPt := ⟨0, 0, 0⟩, nextPt := ⟨0, 20, 0⟩ }
    let secR : SolidSector := { prevPt := ⟨20, 20, 0⟩, nextPt := ⟨20, 0, 0⟩ }
    cornerInSingleSolidSector [secL, secR] pivot ⟨0, 0, 0⟩ ⟨20, 0, 0⟩ true = false ∧
    cornerInSingleSolidSector [secL, secR] pivot ⟨0, 15, 0⟩ ⟨0, 5, 0⟩ true = true := by
  decide

end

/-! ## 2. Track B+A 256-Bit Intersection Fixup Proofs -/

private theorem eraseFirstNat_mem_of_ne {x y : Nat} {l : List Nat} (hne : y ≠ x) :
    y ∈ eraseFirstNat x l ↔ y ∈ l := by
  induction l with
  | nil => unfold eraseFirstNat; exact Iff.rfl
  | cons a _ ih =>
    unfold eraseFirstNat
    by_cases ha : a = x
    · subst ha; rw [beq_self_eq_true, ite_eq_left rfl]
      exact ⟨List.mem_cons_of_mem a, fun h => (List.mem_cons.mp h).elim (fun e => absurd e hne) id⟩
    · rw [beq_false_of_ne ha, ite_eq_right Bool.false_ne_true]
      exact ⟨fun h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
          (fun h2 => List.mem_cons_of_mem a (ih.mp h2)),
        fun h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
          (fun h2 => List.mem_cons_of_mem a (ih.mpr h2))⟩

private theorem eraseFirstNat_subset {x y : Nat} {l : List Nat} (h : y ∈ eraseFirstNat x l) :
    y ∈ l := by
  induction l with
  | nil => unfold eraseFirstNat at h; cases h
  | cons a _ ih =>
    unfold eraseFirstNat at h
    by_cases ha : a = x
    · rw [ha, beq_self_eq_true, ite_eq_left rfl] at h; exact List.mem_cons_of_mem a h
    · rw [beq_false_of_ne ha, ite_eq_right Bool.false_ne_true] at h
      exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
        (fun h2 => List.mem_cons_of_mem a (ih h2))

private theorem arr_getElem!_modify {α : Type} [Inhabited α] (a : Array α) (i j : Nat)
    (f : α → α) (hj : j < a.size) : (a.modify i f)[j]! = if i = j then f a[j]! else a[j]! := by
  rw [getElem!_pos _ j (by rw [Array.size_modify]; exact hj), Array.getElem_modify]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← getElem!_pos a i hj]
  · rw [ite_eq_right h, ite_eq_right h, ← getElem!_pos a j hj]

private theorem arr_getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [Array.set!_eq_setIfInBounds,
    getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj)]
  simp only [Array.setIfInBounds, hi, ↓reduceDIte]
  by_cases h : i = j
  · subst h; rw [Array.getElem_set_self, ite_eq_left rfl]
  · rw [Array.getElem_set_ne hi hj h, ite_eq_right h, ← getElem!_pos a j hj]

private theorem evalSplitCand256_some (st : FixupState) (cv teIdx v te : Nat) (ex : Bool)
    (h : evalSplitCand256 st cv teIdx = some (v, te, ex)) :
    v = cv ∧ te = teIdx ∧ v ≠ st.edges[te]!.vB ∧ v ≠ st.edges[te]!.vT ∧
    distSqPointSegLeOne256 st.verts[v]! st.verts[st.edges[te]!.vL]! st.verts[st.edges[te]!.vR]! =
        true := by
  unfold evalSplitCand256 at h; dsimp only at h
  let e := st.edges[teIdx]!
  let badEnd := (cv == e.vB || cv == e.vT ||
    st.verts[cv]!.toPoint64.eq2D st.verts[e.vB]!.toPoint64 ||
    st.verts[cv]!.toPoint64.eq2D st.verts[e.vT]!.toPoint64)
  let inDist := distSqPointSegLeOne256 st.verts[cv]! st.verts[e.vL]! st.verts[e.vR]!
  change (if badEnd = true then none else if (!inDist) = true then none
    else some (cv, teIdx, _)) = some (v, te, ex) at h
  by_cases h1 : badEnd = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : inDist = true
    · rw [h2, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
      have hinj := Option.some.inj h
      have hv : v = cv := (congrArg Prod.fst hinj).symm
      have hte : te = teIdx := (congrArg (fun p => p.2.1) hinj).symm
      rw [hv, hte]
      have hnb : ¬(cv == e.vB) = true ∧ ¬(cv == e.vT) = true := by
        have h' : ¬((cv == e.vB || cv == e.vT) = true) := fun hor =>
          h1 (by change (((cv == e.vB || cv == e.vT) || _) || _) = true
                 rw [hor, Bool.true_or, Bool.true_or])
        exact ⟨fun hb => h' (by rw [hb, Bool.true_or]), fun ht => h' (by rw [ht, Bool.or_true])⟩
      exact ⟨rfl, rfl, fun hb => hnb.1 (beq_iff_eq.mpr hb), fun ht => hnb.2 (beq_iff_eq.mpr ht), h2⟩
    · rw [Bool.eq_false_iff.mpr h2, Bool.not_false, ite_eq_left rfl] at h; cases h

private def fixupPickStep (st : FixupState)
    (best : Option (Nat × Nat × Bool)) (p : Nat × Nat) : Option (Nat × Nat × Bool) :=
  match evalSplitCand256 st p.1 p.2 with
  | none => best
  | some (cv, te, ex) =>
    match best with
    | none => some (cv, te, ex)
    | some (_, _, bEx) => if ex && !bEx then some (cv, te, ex) else best

private theorem foldl_pickSplit_mem (st : FixupState) (cands : List (Nat × Nat))
    (init : Option (Nat × Nat × Bool)) (v te : Nat) (ex : Bool)
    (hinit : ∀ v0 te0 ex0, init = some (v0, te0, ex0) →
      evalSplitCand256 st v0 te0 = some (v0, te0, ex0))
    (hfold : cands.foldl (fixupPickStep st) init = some (v, te, ex)) :
    ((v, te) ∈ cands ∨ ∃ ex0, init = some (v, te, ex0)) ∧
    evalSplitCand256 st v te = some (v, te, ex) := by
  induction cands generalizing init with
  | nil => rw [List.foldl_nil] at hfold; exact ⟨Or.inr ⟨ex, hfold⟩, hinit v te ex hfold⟩
  | cons p ps ih =>
    rw [List.foldl_cons] at hfold; unfold fixupPickStep at hfold
    cases hev : evalSplitCand256 st p.1 p.2 with
    | none =>
      rw [hev] at hfold; have hr := ih init hinit hfold
      exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem p h)) Or.inr, hr.2⟩
    | some cand =>
      rcases cand with ⟨cv, te', ex'⟩; rw [hev] at hfold
      have hsc := evalSplitCand256_some st p.1 p.2 cv te' ex' hev
      have hp_eq : (cv, te') = p := Prod.ext hsc.1 hsc.2.1
      have hev' : evalSplitCand256 st cv te' = some (cv, te', ex') := by
        have h1 := hsc.1; have h2 := hsc.2.1; rw [h1, h2]
        exact hev.trans (congrArg some (Prod.ext h1 (Prod.ext h2 rfl)))
      have htake : ps.foldl (fixupPickStep st) (some (cv, te', ex')) = some (v, te, ex) →
          ((v, te) ∈ p :: ps ∨ ∃ ex0, init = some (v, te, ex0)) ∧
          evalSplitCand256 st v te = some (v, te, ex) := fun hf => by
        have hr := ih (some (cv, te', ex')) (fun v0 te0 ex0 hs => by
          have hinj := Option.some.inj hs
          have h1 : cv = v0 := congrArg Prod.fst hinj
          have h2 : te' = te0 := congrArg (fun q => q.2.1) hinj
          have h3 : ex' = ex0 := congrArg (fun q => q.2.2) hinj
          rw [← h1, ← h2, ← h3]; exact hev') hf
        refine ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem p h)) (fun ⟨_, hs⟩ => ?_), hr.2⟩
        have hinj := Option.some.inj hs
        have h1 : cv = v := congrArg Prod.fst hinj
        have h2 : te' = te := congrArg (fun q => q.2.1) hinj
        have hvt : (v, te) = p := (Prod.ext h1 h2).symm.trans hp_eq
        exact Or.inl (hvt ▸ List.mem_cons_self)
      cases init with
      | none => exact htake hfold
      | some b =>
        rcases b with ⟨bv, bte, bEx⟩; dsimp only at hfold
        by_cases hsw : (ex' && !bEx) = true
        · rw [ite_eq_left hsw] at hfold; exact htake hfold
        · rw [ite_eq_right hsw] at hfold; have hr := ih (some (bv, bte, bEx)) hinit hfold
          exact ⟨hr.1.elim (fun h => Or.inl (List.mem_cons_of_mem p h)) Or.inr, hr.2⟩

private theorem fixup_ve4_size (ve : Array (List Nat)) (vT v teIdx newIdx : Nat) :
    ((((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
      v (newIdx :: ·)).modify vT (newIdx :: ·)).size = ve.size := by
  rw [Array.size_modify, Array.size_modify, Array.size_modify, Array.size_modify]

private theorem fixup_ve4_get (ve : Array (List Nat)) (vT v teIdx newIdx : Nat)
    (hvNeT : v ≠ vT) (u : Nat) (hu : u < ve.size) :
    ((((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
      v (newIdx :: ·)).modify vT (newIdx :: ·))[u]! =
      if u = vT then newIdx :: eraseFirstNat teIdx ve[vT]!
      else if u = v then newIdx :: teIdx :: ve[v]! else ve[u]! := by
  have hs3 : (((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
      v (newIdx :: ·)).size = ve.size := by
    rw [Array.size_modify, Array.size_modify, Array.size_modify]
  have hs2 : ((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).size = ve.size := by
    rw [Array.size_modify, Array.size_modify]
  have hs1 : (ve.modify vT (eraseFirstNat teIdx)).size = ve.size := Array.size_modify
  rw [arr_getElem!_modify _ vT u _ (hs3.symm ▸ hu)]
  by_cases c1 : u = vT
  · rw [ite_eq_left c1.symm, ite_eq_left c1, c1,
      arr_getElem!_modify _ v vT _ (hs2.symm ▸ c1 ▸ hu), ite_eq_right hvNeT,
      arr_getElem!_modify _ v vT _ (hs1.symm ▸ c1 ▸ hu), ite_eq_right hvNeT,
      arr_getElem!_modify _ vT vT _ (c1 ▸ hu), ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm c1), ite_eq_right c1, arr_getElem!_modify _ v u _ (hs2.symm ▸ hu)]
    by_cases c2 : u = v
    · rw [ite_eq_left c2.symm, ite_eq_left c2, c2,
        arr_getElem!_modify _ v v _ (hs1.symm ▸ c2 ▸ hu), ite_eq_left rfl,
        arr_getElem!_modify _ vT v _ (c2 ▸ hu), ite_eq_right hvNeT.symm]
    · rw [ite_eq_right (Ne.symm c2), ite_eq_right c2,
        arr_getElem!_modify _ v u _ (hs1.symm ▸ hu), ite_eq_right (Ne.symm c2),
        arr_getElem!_modify _ vT u _ hu, ite_eq_right (Ne.symm c1)]

private theorem fixup_edges_size (edges : Array FixupEdge) (teIdx : Nat) (eUp eNw : FixupEdge) :
    ((edges.set! teIdx eUp).push eNw).size = edges.size + 1 := by
  rw [Array.size_push, Array.size_set!]

private theorem fixup_edges_get (edges : Array FixupEdge) (teIdx : Nat) (eUp eNw : FixupEdge)
    (hte : teIdx < edges.size) (ei : Nat) (hei : ei < edges.size + 1) :
    ((edges.set! teIdx eUp).push eNw)[ei]! =
      if ei = edges.size then eNw else if ei = teIdx then eUp else edges[ei]! := by
  have hsz : (edges.set! teIdx eUp).size = edges.size := Array.size_set! _ _ _
  have hszp := fixup_edges_size edges teIdx eUp eNw
  by_cases h1 : ei = edges.size
  · subst h1; rw [ite_eq_left rfl, getElem!_pos _ edges.size (hszp.symm ▸ Nat.lt_succ_self _)]
    simpa only [hsz] using Array.getElem_push_eq (xs := edges.set! teIdx eUp) (x := eNw)
  · rw [ite_eq_right h1]
    have hei0 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hei) h1
    have hlt : ei < (edges.set! teIdx eUp).size := hsz.symm ▸ hei0
    rw [getElem!_pos _ ei (hszp.symm ▸ hei), Array.getElem_push_lt hlt, ← getElem!_pos _ ei hlt,
      arr_getElem!_set! _ teIdx ei eUp hte hei0]
    by_cases h2 : ei = teIdx
    · rw [ite_eq_left h2.symm, ite_eq_left h2]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]

private theorem order_pair_x (verts : Array PointI64) (a b : Nat)
    (ha : a < verts.size) (hb : b < verts.size) :
    let p := if verts[a]!.x.toInt ≤ verts[b]!.x.toInt then (a, b) else (b, a)
    p.1 < verts.size ∧ p.2 < verts.size ∧ verts[p.1]!.x.toInt ≤ verts[p.2]!.x.toInt ∧
    ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) := by
  dsimp only; by_cases hx : verts[a]!.x.toInt ≤ verts[b]!.x.toInt
  · rw [ite_eq_left hx]; exact ⟨ha, hb, hx, Or.inl ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right hx]; exact ⟨hb, ha, Int.le_of_lt (Int.not_le.mp hx), Or.inr ⟨rfl, rfl⟩⟩

private theorem fixup_ve4_mem_old (ve : Array (List Nat)) (vT v teIdx newIdx ei u : Nat)
    (hvNeT : v ≠ vT) (hne : ei ≠ teIdx) (hu : u < ve.size) (hm : ei ∈ ve[u]!) :
    ei ∈ ((((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
      v (newIdx :: ·)).modify vT (newIdx :: ·))[u]! := by
  rw [fixup_ve4_get ve vT v teIdx newIdx hvNeT u hu]
  by_cases c1 : u = vT
  · rw [ite_eq_left c1]
    exact List.mem_cons_of_mem _ ((eraseFirstNat_mem_of_ne hne).mpr (c1 ▸ hm))
  · rw [ite_eq_right c1]
    by_cases c2 : u = v
    · rw [ite_eq_left c2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (c2 ▸ hm))
    · rw [ite_eq_right c2]; exact hm

private theorem fixup_ve4_lt (ve : Array (List Nat)) (vT v teIdx n : Nat)
    (hvNeT : v ≠ vT) (hte : teIdx < n)
    (hve_lt : ∀ u, u < ve.size → ∀ ei ∈ ve[u]!, ei < n) (u : Nat) (hu : u < ve.size) (ei : Nat)
    (hmem : ei ∈ ((((ve.modify vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
      v (n :: ·)).modify vT (n :: ·))[u]!) : ei < n + 1 := by
  rw [fixup_ve4_get ve vT v teIdx n hvNeT u hu] at hmem
  by_cases c1 : u = vT
  · rw [ite_eq_left c1] at hmem
    exact (List.mem_cons.mp hmem).elim (· ▸ Nat.lt_succ_self n) (fun h2 =>
      Nat.lt_trans (hve_lt vT (c1 ▸ hu) ei (eraseFirstNat_subset h2)) (Nat.lt_succ_self n))
  · rw [ite_eq_right c1] at hmem
    by_cases c2 : u = v
    · rw [ite_eq_left c2] at hmem
      exact (List.mem_cons.mp hmem).elim (· ▸ Nat.lt_succ_self n)
        (fun h2 => (List.mem_cons.mp h2).elim (· ▸ Nat.lt_trans hte (Nat.lt_succ_self n))
          (fun h3 => Nat.lt_trans (hve_lt v (c2 ▸ hu) ei h3) (Nat.lt_succ_self n)))
    · rw [ite_eq_right c2] at hmem; exact Nat.lt_trans (hve_lt u hu ei hmem) (Nat.lt_succ_self n)

private def fixupSplitBody (st : FixupState) (v teIdx : Nat) : FixupState :=
  let tmpE := st.edges[teIdx]!
  let pv := st.verts[v]!; let pB := st.verts[tmpE.vB]!; let pT := st.verts[tmpE.vT]!
  let vB := tmpE.vB; let v2 := tmpE.vT
  let (nL1, nR1) := if pB.x.toInt ≤ pv.x.toInt then (vB, v) else (v, vB)
  let (nL2, nR2) := if pv.x.toInt ≤ pT.x.toInt then (v, v2) else (v2, v)
  let eUp : FixupEdge := { vL := nL1, vR := nR1, vB := vB, vT := v, kind := tmpE.kind }
  let eNw : FixupEdge := { vL := nL2, vR := nR2, vB := v, vT := v2, kind := tmpE.kind }
  let newIdx := st.edges.size
  let ve4 := (((st.vertEdges.modify v2 (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
    v (newIdx :: ·)).modify v2 (newIdx :: ·)
  let clearLM := pv.y.toInt < pB.y.toInt ||
    (pB.y.toInt == pv.y.toInt && pT.y.toInt == pv.y.toInt)
  let lm' := if clearLM then st.innerLM.set! v false else st.innerLM
  { verts := st.verts, innerLM := lm',
    edges := (st.edges.set! teIdx eUp).push eNw, vertEdges := ve4 }

private theorem fixupSplitBody_spec (st : FixupState) (v teIdx : Nat)
    (hvalid : st.valid) (hv_lt : v < st.verts.size) (hte_lt : teIdx < st.edges.size)
    (hvNeB : v ≠ st.edges[teIdx]!.vB) (hvNeT : v ≠ st.edges[teIdx]!.vT)
    (hy_lo : st.verts[st.edges[teIdx]!.vT]!.y.toInt ≤ st.verts[v]!.y.toInt)
    (hy_hi : st.verts[v]!.y.toInt ≤ st.verts[st.edges[teIdx]!.vB]!.y.toInt) :
    let st' := fixupSplitBody st v teIdx
    let eOld := st.edges[teIdx]!
    st'.valid ∧ st'.verts = st.verts ∧ st'.edges.size = st.edges.size + 1 ∧
    (st'.edges[teIdx]!).kind = eOld.kind ∧ (st'.edges[st.edges.size]!).kind = eOld.kind ∧
    ((st.verts[v]!.y.toInt < st.verts[eOld.vB]!.y.toInt ∨
      (st.verts[eOld.vB]!.y.toInt = st.verts[v]!.y.toInt ∧
       st.verts[eOld.vT]!.y.toInt = st.verts[v]!.y.toInt)) → st'.innerLM[v]! = false) := by
  let tmpE := st.edges[teIdx]!
  let pv := st.verts[v]!; let pB := st.verts[tmpE.vB]!; let pT := st.verts[tmpE.vT]!
  let n1 := if pB.x.toInt ≤ pv.x.toInt then (tmpE.vB, v) else (v, tmpE.vB)
  let n2 := if pv.x.toInt ≤ pT.x.toInt then (v, tmpE.vT) else (tmpE.vT, v)
  let eUp : FixupEdge := { vL := n1.1, vR := n1.2, vB := tmpE.vB, vT := v, kind := tmpE.kind }
  let eNw : FixupEdge := { vL := n2.1, vR := n2.2, vB := v, vT := tmpE.vT, kind := tmpE.kind }
  let newIdx := st.edges.size
  let ve4 := (((st.vertEdges.modify tmpE.vT (eraseFirstNat teIdx)).modify v (teIdx :: ·)).modify
    v (newIdx :: ·)).modify tmpE.vT (newIdx :: ·)
  let clearLM := pv.y.toInt < pB.y.toInt ||
    (pB.y.toInt == pv.y.toInt && pT.y.toInt == pv.y.toInt)
  have hSzLM := hvalid.1; have hSzVE := hvalid.2.1
  have hEdgesV := hvalid.2.2.1; have hVE_lt := hvalid.2.2.2
  have hTe := hEdgesV teIdx hte_lt
  have hvB_lt : tmpE.vB < st.verts.size := hTe.2.2.1
  have hvT_lt : tmpE.vT < st.verts.size := hTe.2.2.2.1
  have hszE := fixup_edges_size st.edges teIdx eUp eNw
  have he'_get := fixup_edges_get st.edges teIdx eUp eNw hte_lt
  refine ⟨?_, rfl, hszE, ?_, ?_, ?_⟩
  · have hmk : fixupSplitBody st v teIdx =
        { verts := st.verts
          innerLM := if clearLM then st.innerLM.set! v false else st.innerLM
          edges := (st.edges.set! teIdx eUp).push eNw
          vertEdges := ve4 } := rfl
    rw [hmk]
    refine ⟨?_, (fixup_ve4_size st.vertEdges tmpE.vT v teIdx newIdx).trans hSzVE,
      fun ei hei => ?_, fun u hu ei hmem => ?_⟩
    · by_cases hc : clearLM = true
      · rw [ite_eq_left hc, Array.size_set!]; exact hSzLM
      · rw [ite_eq_right hc]; exact hSzLM
    · rw [hszE] at hei; rw [he'_get ei hei]
      by_cases h1 : ei = st.edges.size
      · rw [ite_eq_left h1, h1]
        have hn2 := order_pair_x st.verts v tmpE.vT hv_lt hvT_lt
        refine ⟨hn2.1, hn2.2.1, hv_lt, hvT_lt, hvNeT, hn2.2.2.1, hy_lo, hn2.2.2.2, ?_, ?_⟩
        · rw [fixup_ve4_get st.vertEdges tmpE.vT v teIdx newIdx hvNeT v (hSzVE.symm ▸ hv_lt),
            ite_eq_right hvNeT, ite_eq_left rfl]; exact List.mem_cons_self
        · rw [fixup_ve4_get st.vertEdges tmpE.vT v teIdx newIdx hvNeT tmpE.vT (hSzVE.symm ▸ hvT_lt),
            ite_eq_left rfl]; exact List.mem_cons_self
      · rw [ite_eq_right h1]
        by_cases h2 : ei = teIdx
        · rw [ite_eq_left h2, h2]
          have hn1 := order_pair_x st.verts tmpE.vB v hvB_lt hv_lt
          refine ⟨hn1.1, hn1.2.1, hvB_lt, hv_lt, Ne.symm hvNeB, hn1.2.2.1, hy_hi, hn1.2.2.2, ?_, ?_⟩
          · rw [fixup_ve4_get st.vertEdges tmpE.vT v teIdx newIdx hvNeT tmpE.vB
                (hSzVE.symm ▸ hvB_lt),
              ite_eq_right hTe.2.2.2.2.1, ite_eq_right (Ne.symm hvNeB)]
            exact hTe.2.2.2.2.2.2.2.2.1
          · rw [fixup_ve4_get st.vertEdges tmpE.vT v teIdx newIdx hvNeT v (hSzVE.symm ▸ hv_lt),
              ite_eq_right hvNeT, ite_eq_left rfl]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [ite_eq_right h2]
          have hEo := hEdgesV ei (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hei) h1)
          exact ⟨hEo.1, hEo.2.1, hEo.2.2.1, hEo.2.2.2.1, hEo.2.2.2.2.1, hEo.2.2.2.2.2.1,
            hEo.2.2.2.2.2.2.1, hEo.2.2.2.2.2.2.2.1,
            fixup_ve4_mem_old st.vertEdges tmpE.vT v teIdx newIdx ei _ hvNeT h2
              (hSzVE.symm ▸ hEo.2.2.1) hEo.2.2.2.2.2.2.2.2.1,
            fixup_ve4_mem_old st.vertEdges tmpE.vT v teIdx newIdx ei _ hvNeT h2
              (hSzVE.symm ▸ hEo.2.2.2.1) hEo.2.2.2.2.2.2.2.2.2⟩
    · rw [hszE]; exact fixup_ve4_lt st.vertEdges tmpE.vT v teIdx st.edges.size hvNeT hte_lt
        (fun w hw => hVE_lt w (hSzVE ▸ hw)) u (hSzVE.symm ▸ hu) ei hmem
  · change ((st.edges.set! teIdx eUp).push eNw)[teIdx]!.kind = tmpE.kind
    rw [he'_get teIdx (Nat.lt_trans hte_lt (Nat.lt_succ_self _)),
      ite_eq_right (Nat.ne_of_lt hte_lt), ite_eq_left rfl]
  · change ((st.edges.set! teIdx eUp).push eNw)[st.edges.size]!.kind = tmpE.kind
    rw [he'_get st.edges.size (Nat.lt_succ_self _), ite_eq_left rfl]
  · intro hclr
    have hclrB : clearLM = true := by
      change (decide (pv.y.toInt < pB.y.toInt) ||
        (pB.y.toInt == pv.y.toInt && pT.y.toInt == pv.y.toInt)) = true
      rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq]; exact hclr
    change (if clearLM = true then st.innerLM.set! v false else st.innerLM)[v]! = false
    rw [ite_eq_left hclrB, arr_getElem!_set! _ v v false (hSzLM.symm ▸ hv_lt) (hSzLM.symm ▸ hv_lt),
      ite_eq_left rfl]

private theorem findFirstCrossingPair_none_spec (st : FixupState)
    (h : findFirstCrossingPair st = none) :
    ∀ i1 i2, i1 < i2 → i2 < st.edges.size →
      let e1 := st.edges[i1]!; let e2 := st.edges[i2]!
      fixupPairTriggers st.verts[e2.vL]!.toPoint64 st.verts[e2.vR]!.toPoint64
        st.verts[e1.vL]!.toPoint64 st.verts[e1.vR]!.toPoint64 = false := by
  intro i1 i2 hlt hi2; unfold findFirstCrossingPair at h
  rw [List.findSome?_eq_none_iff] at h
  have h1 := h i1 (List.mem_range.mpr (Nat.lt_trans hlt hi2))
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 (i2 - (i1 + 1)) (List.mem_range.mpr (Nat.sub_lt_sub_right hlt hi2))
  rw [Nat.add_sub_of_le hlt] at h2
  by_cases ht : fixupPairTriggers st.verts[st.edges[i2]!.vL]!.toPoint64
      st.verts[st.edges[i2]!.vR]!.toPoint64 st.verts[st.edges[i1]!.vL]!.toPoint64
      st.verts[st.edges[i1]!.vR]!.toPoint64 = true
  · dsimp only at h2; rw [ite_eq_left ht] at h2; cases h2
  · exact Bool.eq_false_iff.mpr ht

private theorem fixup_rawCand_bounds (st : FixupState) (ei1 ei2 v teIdx : Nat)
    (hvalid : st.valid) (hei1 : ei1 < st.edges.size) (hei2 : ei2 < st.edges.size)
    (hmem : (v, teIdx) ∈ [(st.edges[ei1]!.vL, ei2), (st.edges[ei1]!.vR, ei2),
      (st.edges[ei2]!.vL, ei1), (st.edges[ei2]!.vR, ei1)]) :
    v < st.verts.size ∧ teIdx < st.edges.size := by
  have he1 := hvalid.2.2.1 ei1 hei1; have he2 := hvalid.2.2.1 ei2 hei2
  rcases List.mem_cons.mp hmem with h | h
  · cases h; exact ⟨he1.1, hei2⟩
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨he1.2.1, hei2⟩
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨he2.1, hei1⟩
      · have h' := List.mem_singleton.mp h; cases h'; exact ⟨he2.2.1, hei1⟩

public section

/--
  **TRACK B+A THEOREM (`removeIntersection256_preserves_valid`)**:
  Every successful 256-bit edge split in `removeIntersection256`:
  1. Preserves `FixupState.valid` (`vL.x ≤ vR.x`, `vT.y ≤ vB.y`, `vB ≠ vT`, full incidence),
  2. Preserves `st.verts` and increases `st.edges.size` by exactly `1`,
  3. Splits an edge `teIdx` at a vertex `v` satisfying BOTH `v.y ∈ [vT.y, vB.y]` AND exact 256-bit
     `distSqPointSegLeOne256` (`distSqPointSegQ ≤ 1` when vertices are `ValidI64`),
  4. Preserves `EdgeKind` on both halves, and clears `innerLM[v]` on downward or horizontal splits.
-/
theorem removeIntersection256_preserves_valid (st st' : FixupState) (ei1 ei2 : Nat)
    (hvalid : st.valid) (hrem : removeIntersection256 st ei1 ei2 = some st') :
    st'.valid ∧ st'.verts = st.verts ∧ st'.edges.size = st.edges.size + 1 ∧
    ∃ v teIdx, v < st.verts.size ∧ teIdx < st.edges.size ∧
      let eOld := st.edges[teIdx]!
      st.verts[eOld.vT]!.y.toInt ≤ st.verts[v]!.y.toInt ∧
      st.verts[v]!.y.toInt ≤ st.verts[eOld.vB]!.y.toInt ∧
      distSqPointSegLeOne256 st.verts[v]! st.verts[eOld.vL]! st.verts[eOld.vR]! = true ∧
      (st'.edges[teIdx]!).kind = eOld.kind ∧ (st'.edges[st.edges.size]!).kind = eOld.kind ∧
      ((st.verts[v]!.y.toInt < st.verts[eOld.vB]!.y.toInt ∨
        (st.verts[eOld.vB]!.y.toInt = st.verts[v]!.y.toInt ∧
         st.verts[eOld.vT]!.y.toInt = st.verts[v]!.y.toInt)) → st'.innerLM[v]! = false) := by
  let rawCands : List (Nat × Nat) :=
    [(st.edges[ei1]!.vL, ei2), (st.edges[ei1]!.vR, ei2),
     (st.edges[ei2]!.vL, ei1), (st.edges[ei2]!.vR, ei1)]
  let picked := rawCands.foldl (fixupPickStep st) none
  have hmk : removeIntersection256 st ei1 ei2 =
      if (decide (ei1 ≥ st.edges.size) || decide (ei2 ≥ st.edges.size)) = true then none
      else match picked with
        | none => none
        | some (v, teIdx, _) =>
          let tmpE := st.edges[teIdx]!
          if (decide (st.verts[v]!.y.toInt > st.verts[tmpE.vB]!.y.toInt) ||
              decide (st.verts[v]!.y.toInt < st.verts[tmpE.vT]!.y.toInt)) = true then none
          else some (fixupSplitBody st v teIdx) := rfl
  rw [hmk] at hrem
  by_cases hoob : (decide (ei1 ≥ st.edges.size) || decide (ei2 ≥ st.edges.size)) = true
  · rw [ite_eq_left hoob] at hrem; cases hrem
  · rw [ite_eq_right hoob] at hrem
    have hei1 : ei1 < st.edges.size := Nat.not_le.mp fun h =>
      hoob (by rw [decide_eq_true h, Bool.true_or])
    have hei2 : ei2 < st.edges.size := Nat.not_le.mp fun h =>
      hoob (by rw [decide_eq_true h, Bool.or_true])
    cases hpick : picked with
    | none => rw [hpick] at hrem; cases hrem
    | some pk =>
      rcases pk with ⟨v, teIdx, ex⟩; rw [hpick] at hrem; dsimp only at hrem
      have hfm := foldl_pickSplit_mem st rawCands none v teIdx ex (fun _ _ _ h => by cases h) hpick
      have hmem := hfm.1.elim id (fun ⟨_, h⟩ => by cases h)
      have hsc := evalSplitCand256_some st v teIdx v teIdx ex hfm.2
      have hbd := fixup_rawCand_bounds st ei1 ei2 v teIdx hvalid hei1 hei2 hmem
      let tmpE := st.edges[teIdx]!
      by_cases hybad : (decide (st.verts[v]!.y.toInt > st.verts[tmpE.vB]!.y.toInt) ||
          decide (st.verts[v]!.y.toInt < st.verts[tmpE.vT]!.y.toInt)) = true
      · rw [ite_eq_left hybad] at hrem; cases hrem
      · rw [ite_eq_right hybad] at hrem
        have hst' := Option.some.inj hrem
        have hy_hi : st.verts[v]!.y.toInt ≤ st.verts[tmpE.vB]!.y.toInt := Int.not_lt.mp fun h =>
          hybad (by rw [decide_eq_true h, Bool.true_or])
        have hy_lo : st.verts[tmpE.vT]!.y.toInt ≤ st.verts[v]!.y.toInt := Int.not_lt.mp fun h =>
          hybad (by rw [decide_eq_true h, Bool.or_true])
        have hsp := fixupSplitBody_spec st v teIdx hvalid hbd.1 hbd.2 hsc.2.2.1 hsc.2.2.2.1
          hy_lo hy_hi
        subst hst'
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, v, teIdx, hbd.1, hbd.2, hy_lo, hy_hi, hsc.2.2.2.2,
          hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

/--
  **TRACK B+A THEOREM (`fixupEdgeIntersectsLoop_terminates_and_clean`)**:
  The bounded `fixupEdgeIntersectsLoop` (`fuel = max (4 * edges.size) 64`) always preserves
  `FixupState.valid` and `st.verts`, executes at most `max (4 * st.edges.size) 64` splits, and
  whenever it returns `(true, st')`, EVERY edge pair `(i1, i2)` in `st'` satisfies
  `fixupPairTriggers = false` (zero crossings and zero collinear T-junctions)!
-/
theorem fixupEdgeIntersectsLoop_terminates_and_clean (st : FixupState) (hvalid : st.valid) :
    let (ok, st') := fixupEdgeIntersectsLoop st
    st'.valid ∧ st'.verts = st.verts ∧
    st'.edges.size ≤ st.edges.size + max (st.edges.size * 4) 64 ∧
    (ok = true → ∀ i1 i2, i1 < i2 → i2 < st'.edges.size →
      let e1 := st'.edges[i1]!; let e2 := st'.edges[i2]!
      fixupPairTriggers st'.verts[e2.vL]!.toPoint64 st'.verts[e2.vR]!.toPoint64
        st'.verts[e1.vL]!.toPoint64 st'.verts[e1.vR]!.toPoint64 = false) := by
  suffices ∀ (fuel : Nat) (s : FixupState), s.valid →
      let res := fixupEdgeIntersectsLoopFuel fuel s
      res.2.valid ∧ res.2.verts = s.verts ∧ res.2.edges.size ≤ s.edges.size + fuel ∧
      (res.1 = true → ∀ i1 i2, i1 < i2 → i2 < res.2.edges.size →
        let e1 := res.2.edges[i1]!; let e2 := res.2.edges[i2]!
        fixupPairTriggers res.2.verts[e2.vL]!.toPoint64 res.2.verts[e2.vR]!.toPoint64
          res.2.verts[e1.vL]!.toPoint64 res.2.verts[e1.vR]!.toPoint64 = false) from
    this (max (st.edges.size * 4) 64) st hvalid
  intro fuel; induction fuel with
  | zero =>
    intro s hs; unfold fixupEdgeIntersectsLoopFuel
    exact ⟨hs, rfl, Nat.le_refl _, fun h => absurd h Bool.false_ne_true⟩
  | succ f ih =>
    intro s hs; unfold fixupEdgeIntersectsLoopFuel
    cases hfp : findFirstCrossingPair s with
    | none =>
      exact ⟨hs, rfl, Nat.le_add_right _ _, fun _ => findFirstCrossingPair_none_spec s hfp⟩
    | some pair =>
      rcases pair with ⟨i1, i2⟩; dsimp only
      cases hrm : removeIntersection256 s i1 i2 with
      | none => exact ⟨hs, rfl, Nat.le_add_right _ _, fun h => absurd h Bool.false_ne_true⟩
      | some s1 =>
        have hs1 := removeIntersection256_preserves_valid s s1 i1 i2 hs hrm
        have hrec := ih s1 hs1.1
        have hsz : (fixupEdgeIntersectsLoopFuel f s1).2.edges.size ≤ s.edges.size + (f + 1) := by
          have h1 : s1.edges.size + f = s.edges.size + (f + 1) := by
            rw [hs1.2.2.1, Nat.add_assoc, Nat.add_comm 1 f]
          exact h1 ▸ hrec.2.2.1
        exact ⟨hrec.1, hrec.2.1.trans hs1.2.1, hsz, hrec.2.2.2⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
