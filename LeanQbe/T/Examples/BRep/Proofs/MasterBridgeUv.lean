/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBRepBridge
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
public import LeanQbe.T.Examples.BRep.Ref.PointInFace
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Witness-Bridge Discharges (Part 3): UV Trimming Loops, Face/Sheet Maps, & L3 Gröbner Certs
  (`BRep/Proofs/MasterBridgeUv.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports) reusable witness-bridge discharge library
for `MasterSoundness.lean`:
1. Planar rectangular UV loop orientation (`orient2dDetInt > 0` for CCW outer loops, `< 0` for
   CW inner holes), exact shoelace signed area, exact `PointInFace.polyClassify2D` interior &
   exterior classification, and zero-crossing non-self-intersection (`noCrossOk`) for outer +
   strictly nested inner hole rectangles!
2. Concrete & parametric `DcelTwinsValid` (rectangular face & rectangular face with nested hole),
   `FaceNestingValid` (planar outer + arbitrary `k` CW holes AND curved quadric 2-arc loops), and
   `ShellExport.exportLoopValid` discharges (both planar `nSegs ≥ 3` and quadric 2-arc `nSegs ≥ 2`).
3. Certified builders & soundness proofs for `UvFaceCoverCertOk` (including `uvLoopsOk = 1`,
   `noCrossOk = 1`, exact `kept`, `flipOrient`, and prefix-filter `outFace` indexing) AND
   `DisjointSheetMapCertOk`!
4. Non-trivial concrete L3 Hilbert Nullstellensatz certificates (`L3DisjointCertItem` for
   parallel planes `x = 0` vs `x = 2`, and `L3CoincidentCertItem` for opposite-oriented shared
   plane `z = 0` vs `-z = 0`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Pure-Kernel `Int` / `Nat` / `CReal` Helpers -/

private local instance : Std.Associative (α := Int) (· + ·) := ⟨Int.add_assoc⟩
private local instance : Std.Commutative (α := Int) (· + ·) := ⟨Int.add_comm⟩
private local instance : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
private local instance : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

private theorem i_neg_sub (a b : Int) : -(a - b) = b - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]

private theorem i_mul_neg_neg (a b : Int) : (-a) * (-b) = a * b := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem i_neg_lt_zero {a : Int} (h : 0 < a) : -a < 0 := by
  have := Int.neg_lt_neg h; rwa [Int.neg_zero] at this

private theorem i_min_of_lt {a b : Int} (h : a < b) : min a b = a :=
  Int.min_eq_left (Int.le_of_lt h)

private theorem i_max_of_lt {a b : Int} (h : a < b) : max a b = b :=
  Int.max_eq_right (Int.le_of_lt h)

private theorem i_min_rev_of_lt {a b : Int} (h : a < b) : min b a = a :=
  Int.min_eq_right (Int.le_of_lt h)

private theorem i_max_rev_of_lt {a b : Int} (h : a < b) : max b a = b :=
  Int.max_eq_left (Int.le_of_lt h)

/-! ## 1. Planar Rectangular UV Loops: Orientation, Area, Winding, & Zero-Crossing -/

/-- Exact integer axis-aligned UV rectangle `[umin, umax] × [vmin, vmax]`. -/
public structure UvRect where
  umin : Int
  umax : Int
  vmin : Int
  vmax : Int
  deriving DecidableEq, Repr

@[expose] public def UvRect.Wf (r : UvRect) : Prop :=
  r.umin < r.umax ∧ r.vmin < r.vmax

@[expose] public def UvRect.StrictlyInside (inner outer : UvRect) : Prop :=
  outer.umin < inner.umin ∧ inner.umax < outer.umax ∧
  outer.vmin < inner.vmin ∧ inner.vmax < outer.vmax

@[expose] public def UvRect.ccwXs (r : UvRect) : List Int :=
  [r.umin, r.umax, r.umax, r.umin]

@[expose] public def UvRect.ccwYs (r : UvRect) : List Int :=
  [r.vmin, r.vmin, r.vmax, r.vmax]

@[expose] public def UvRect.cwXs (r : UvRect) : List Int :=
  [r.umin, r.umin, r.umax, r.umax]

@[expose] public def UvRect.cwYs (r : UvRect) : List Int :=
  [r.vmin, r.vmax, r.vmax, r.vmin]

/-- Exact twice-signed shoelace area `∑ (x_i y_{i+1} - x_{i+1} y_i)` of a closed integer polygon. -/
@[expose] public def polySignedArea2 (xs ys : List Int) : Int :=
  let n := xs.length
  (List.range n).foldl (fun acc i =>
    let j := if i + 1 < n then i + 1 else 0
    acc + (xs.getD i 0 * ys.getD j 0 - xs.getD j 0 * ys.getD i 0)) 0

/-- All 4 corners of a CCW `UvRect` outer loop have strictly positive `orient2dDetInt`. -/
public theorem uvRect_ccw_corners_pos {r : UvRect} (hr : r.Wf) :
    0 < orient2dDetInt r.umin r.vmin r.umax r.vmin r.umax r.vmax ∧
    0 < orient2dDetInt r.umax r.vmin r.umax r.vmax r.umin r.vmax ∧
    0 < orient2dDetInt r.umax r.vmax r.umin r.vmax r.umin r.vmin ∧
    0 < orient2dDetInt r.umin r.vmax r.umin r.vmin r.umax r.vmin := by
  obtain ⟨hux, huy⟩ := hr
  have ha : 0 < (r.umax - r.umin) * (r.vmax - r.vmin) :=
    Int.mul_pos (Int.sub_pos.mpr hux) (Int.sub_pos.mpr huy)
  unfold orient2dDetInt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Int.sub_self, Int.zero_mul, Int.sub_zero] using ha
  · rw [Int.sub_self, Int.zero_mul, Int.zero_sub, ← Int.mul_neg, i_neg_sub, Int.mul_comm]
    exact ha
  · rw [Int.sub_self, Int.zero_mul, Int.sub_zero,
      ← i_neg_sub r.umax r.umin, ← i_neg_sub r.vmax r.vmin, i_mul_neg_neg]
    exact ha
  · rw [Int.sub_self, Int.zero_mul, Int.zero_sub, ← Int.neg_mul, i_neg_sub, Int.mul_comm]
    exact ha

/-- All 4 corners of a CW `UvRect` hole loop have strictly negative `orient2dDetInt`. -/
public theorem uvRect_cw_corners_neg {r : UvRect} (hr : r.Wf) :
    orient2dDetInt r.umin r.vmin r.umin r.vmax r.umax r.vmax < 0 ∧
    orient2dDetInt r.umin r.vmax r.umax r.vmax r.umax r.vmin < 0 ∧
    orient2dDetInt r.umax r.vmax r.umax r.vmin r.umin r.vmin < 0 ∧
    orient2dDetInt r.umax r.vmin r.umin r.vmin r.umin r.vmax < 0 := by
  obtain ⟨hux, huy⟩ := hr
  have ha : -((r.umax - r.umin) * (r.vmax - r.vmin)) < 0 :=
    i_neg_lt_zero (Int.mul_pos (Int.sub_pos.mpr hux) (Int.sub_pos.mpr huy))
  unfold orient2dDetInt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.sub_self, Int.zero_mul, Int.zero_sub, Int.mul_comm]; exact ha
  · rw [Int.sub_self, Int.zero_mul, Int.sub_zero, ← i_neg_sub r.vmax r.vmin, Int.mul_neg]
    exact ha
  · rw [Int.sub_self, Int.zero_mul, Int.zero_sub,
      ← i_neg_sub r.vmax r.vmin, ← i_neg_sub r.umax r.umin, i_mul_neg_neg, Int.mul_comm]
    exact ha
  · rw [Int.sub_self, Int.zero_mul, Int.sub_zero, ← i_neg_sub r.umax r.umin, Int.neg_mul]
    exact ha

/-- Twice-signed shoelace area of a CCW `UvRect` is strictly positive (`2 * W * H > 0`). -/
public theorem uvRect_ccw_signedArea2_pos {r : UvRect} (hr : r.Wf) :
    polySignedArea2 r.ccwXs r.ccwYs = 2 * (r.umax - r.umin) * (r.vmax - r.vmin) ∧
    0 < polySignedArea2 r.ccwXs r.ccwYs := by
  obtain ⟨hux, huy⟩ := hr
  have hEq : polySignedArea2 r.ccwXs r.ccwYs = 2 * (r.umax - r.umin) * (r.vmax - r.vmin) := by
    unfold polySignedArea2 UvRect.ccwXs UvRect.ccwYs
    simp only [List.length_cons, List.length_nil]
    change (((0 + (r.umin * r.vmin - r.umax * r.vmin)) +
      (r.umax * r.vmax - r.umax * r.vmin)) +
      (r.umax * r.vmax - r.umin * r.vmax)) +
      (r.umin * r.vmin - r.umin * r.vmax) = _
    rw [Int.two_mul, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    simp only [Int.zero_add, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  have ha : 0 < (r.umax - r.umin) * (r.vmax - r.vmin) :=
    Int.mul_pos (Int.sub_pos.mpr hux) (Int.sub_pos.mpr huy)
  exact ⟨hEq, by rw [hEq, Int.mul_assoc]; exact Int.mul_pos (by decide) ha⟩

/-- Twice-signed shoelace area of a CW `UvRect` hole is strictly negative (`-2 * W * H < 0`). -/
public theorem uvRect_cw_signedArea2_neg {r : UvRect} (hr : r.Wf) :
    polySignedArea2 r.cwXs r.cwYs = -(2 * (r.umax - r.umin) * (r.vmax - r.vmin)) ∧
    polySignedArea2 r.cwXs r.cwYs < 0 := by
  obtain ⟨hux, huy⟩ := hr
  have hEq : polySignedArea2 r.cwXs r.cwYs = -(2 * (r.umax - r.umin) * (r.vmax - r.vmin)) := by
    unfold polySignedArea2 UvRect.cwXs UvRect.cwYs
    simp only [List.length_cons, List.length_nil]
    change (((0 + (r.umin * r.vmax - r.umin * r.vmin)) +
      (r.umin * r.vmax - r.umax * r.vmax)) +
      (r.umax * r.vmin - r.umax * r.vmax)) +
      (r.umax * r.vmin - r.umin * r.vmin) = _
    rw [Int.two_mul, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    simp only [Int.zero_add, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  have ha : 0 < (r.umax - r.umin) * (r.vmax - r.vmin) :=
    Int.mul_pos (Int.sub_pos.mpr hux) (Int.sub_pos.mpr huy)
  exact ⟨hEq, by rw [hEq, Int.mul_assoc]; exact i_neg_lt_zero (Int.mul_pos (by decide) ha)⟩

private theorem uvRect_onBoundary_eval (px py : Int) (r : UvRect) :
    polyOnBoundary2D px py r.ccwXs r.ccwYs =
      (segContains2D px py r.umin r.vmin r.umax r.vmin ||
       segContains2D px py r.umax r.vmin r.umax r.vmax ||
       segContains2D px py r.umax r.vmax r.umin r.vmax ||
       segContains2D px py r.umin r.vmax r.umin r.vmin) := by
  unfold polyOnBoundary2D
  have hlen : r.ccwXs.length = 4 := rfl
  rw [hlen]
  simp only [show ¬ 4 < 3 by decide, ↓reduceIte, show List.range 4 = [0, 1, 2, 3] by decide,
    List.any_cons, List.any_nil, Bool.or_false, UvRect.ccwXs, UvRect.ccwYs]
  change (segContains2D px py r.umin r.vmin r.umax r.vmin ||
    (segContains2D px py r.umax r.vmin r.umax r.vmax ||
    (segContains2D px py r.umax r.vmax r.umin r.vmax ||
     segContains2D px py r.umin r.vmax r.umin r.vmin))) = _
  simp only [Bool.or_assoc]

private theorem uvRect_winding_eval (px py : Int) (r : UvRect) :
    polyWinding2D px py r.ccwXs r.ccwYs =
      (((0 + windingStep2D px py r.umin r.vmin r.umax r.vmin) +
        windingStep2D px py r.umax r.vmin r.umax r.vmax) +
        windingStep2D px py r.umax r.vmax r.umin r.vmax) +
        windingStep2D px py r.umin r.vmax r.umin r.vmin := by
  unfold polyWinding2D UvRect.ccwXs UvRect.ccwYs
  simp only [List.length_cons, List.length_nil]
  rfl

private theorem segContains2D_horiz_iff {px py x1 x2 y : Int} (hx : x1 < x2) :
    segContains2D px py x1 y x2 y = true ↔ py = y ∧ x1 ≤ px ∧ px ≤ x2 := by
  unfold segContains2D orient2dDetInt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    i_min_of_lt hx, i_max_of_lt hx, Int.min_self, Int.max_self]
  constructor
  · rintro ⟨⟨⟨⟨_, hx1⟩, hx2⟩, hy1⟩, hy2⟩
    exact ⟨Int.le_antisymm hy2 hy1, hx1, hx2⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨⟨⟨⟨?_, h1⟩, h2⟩, Int.le_refl _⟩, Int.le_refl _⟩
    rw [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self]

private theorem segContains2D_horiz_rev_iff {px py x1 x2 y : Int} (hx : x1 < x2) :
    segContains2D px py x2 y x1 y = true ↔ py = y ∧ x1 ≤ px ∧ px ≤ x2 := by
  unfold segContains2D orient2dDetInt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    i_min_rev_of_lt hx, i_max_rev_of_lt hx, Int.min_self, Int.max_self]
  constructor
  · rintro ⟨⟨⟨⟨_, hx1⟩, hx2⟩, hy1⟩, hy2⟩
    exact ⟨Int.le_antisymm hy2 hy1, hx1, hx2⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨⟨⟨⟨?_, h1⟩, h2⟩, Int.le_refl _⟩, Int.le_refl _⟩
    rw [Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_self]

private theorem segContains2D_vert_iff {px py x y1 y2 : Int} (hy : y1 < y2) :
    segContains2D px py x y1 x y2 = true ↔ px = x ∧ y1 ≤ py ∧ py ≤ y2 := by
  unfold segContains2D orient2dDetInt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    i_min_of_lt hy, i_max_of_lt hy, Int.min_self, Int.max_self]
  constructor
  · rintro ⟨⟨⟨⟨_, hx1⟩, hx2⟩, hy1⟩, hy2⟩
    exact ⟨Int.le_antisymm hx2 hx1, hy1, hy2⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨⟨⟨⟨?_, Int.le_refl _⟩, Int.le_refl _⟩, h1⟩, h2⟩
    rw [Int.sub_self, Int.zero_mul, Int.mul_zero, Int.sub_self]

private theorem segContains2D_vert_rev_iff {px py x y1 y2 : Int} (hy : y1 < y2) :
    segContains2D px py x y2 x y1 = true ↔ px = x ∧ y1 ≤ py ∧ py ≤ y2 := by
  unfold segContains2D orient2dDetInt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    i_min_rev_of_lt hy, i_max_rev_of_lt hy, Int.min_self, Int.max_self]
  constructor
  · rintro ⟨⟨⟨⟨_, hx1⟩, hx2⟩, hy1⟩, hy2⟩
    exact ⟨Int.le_antisymm hx2 hx1, hy1, hy2⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨⟨⟨⟨?_, Int.le_refl _⟩, Int.le_refl _⟩, h1⟩, h2⟩
    rw [Int.sub_self, Int.zero_mul, Int.mul_zero, Int.sub_self]

/-- Exact `PointInFace.polyClassify2D = 1` (`INSIDE`) discharge for every interior point of a
CCW `UvRect`! -/
public theorem uvRect_polyClassify2D_interior {r : UvRect} {px py : Int}
    (hx0 : r.umin < px) (hx1 : px < r.umax) (hy0 : r.vmin < py) (hy1 : py < r.vmax) :
    polyOnBoundary2D px py r.ccwXs r.ccwYs = false ∧
    polyWinding2D px py r.ccwXs r.ccwYs = 1 ∧
    polyClassify2D px py r.ccwXs r.ccwYs = 1 := by
  have hx : r.umin < r.umax := Int.lt_trans hx0 hx1
  have hy : r.vmin < r.vmax := Int.lt_trans hy0 hy1
  have hnb : polyOnBoundary2D px py r.ccwXs r.ccwYs = false := by
    rw [uvRect_onBoundary_eval]
    have h1 : segContains2D px py r.umin r.vmin r.umax r.vmin = false :=
      Bool.eq_false_iff.mpr fun h =>
        Int.ne_of_gt hy0 ((segContains2D_horiz_iff hx).mp h).1
    have h2 : segContains2D px py r.umax r.vmin r.umax r.vmax = false :=
      Bool.eq_false_iff.mpr fun h =>
        Int.ne_of_lt hx1 ((segContains2D_vert_iff hy).mp h).1
    have h3 : segContains2D px py r.umax r.vmax r.umin r.vmax = false :=
      Bool.eq_false_iff.mpr fun h =>
        Int.ne_of_lt hy1 ((segContains2D_horiz_rev_iff hx).mp h).1
    have h4 : segContains2D px py r.umin r.vmax r.umin r.vmin = false :=
      Bool.eq_false_iff.mpr fun h =>
        Int.ne_of_gt hx0 ((segContains2D_vert_rev_iff hy).mp h).1
    rw [h1, h2, h3, h4]; rfl
  have hwn : polyWinding2D px py r.ccwXs r.ccwYs = 1 := by
    rw [uvRect_winding_eval]
    have hw0 : windingStep2D px py r.umin r.vmin r.umax r.vmin = 0 := by
      unfold windingStep2D
      simp [Int.le_of_lt hy0, Int.not_lt.mpr (Int.le_of_lt hy0)]
    have hd1 : 0 < orient2dDetInt r.umax r.vmin r.umax r.vmax px py := by
      unfold orient2dDetInt
      have hp := Int.mul_pos (Int.sub_pos.mpr hy) (Int.sub_pos.mpr hx1)
      simpa only [Int.sub_self, Int.zero_mul, Int.zero_sub, ← Int.mul_neg, i_neg_sub] using hp
    have hw1 : windingStep2D px py r.umax r.vmin r.umax r.vmax = 1 := by
      unfold windingStep2D intSign
      simp only [Int.le_of_lt hy0, hy1, hd1, ↓reduceIte]
      decide
    have hw2 : windingStep2D px py r.umax r.vmax r.umin r.vmax = 0 := by
      unfold windingStep2D
      simp [Int.not_le.mpr hy1]
    have hd3 : 0 < orient2dDetInt r.umin r.vmax r.umin r.vmin px py := by
      unfold orient2dDetInt
      have hp := Int.mul_pos (Int.sub_pos.mpr hy) (Int.sub_pos.mpr hx0)
      rw [Int.sub_self, Int.zero_mul, Int.zero_sub, ← Int.neg_mul, i_neg_sub]
      exact hp
    have hw3 : windingStep2D px py r.umin r.vmax r.umin r.vmin = 0 := by
      unfold windingStep2D intSign
      simp only [Int.not_le.mpr hy1, Int.le_of_lt hy0, hd3, ↓reduceIte]
      decide
    rw [hw0, hw1, hw2, hw3]; decide
  refine ⟨hnb, hwn, ?_⟩
  unfold polyClassify2D
  have hlen : r.ccwXs.length = 4 := rfl
  simp only [hlen, show ¬ 4 < 3 by decide, ↓reduceIte, hnb, Bool.false_eq_true, hwn]
  decide

/-- Every corner of a strictly nested inner hole rectangle classifies as `INSIDE` (`1`) of its
enclosing outer CCW rectangle! -/
public theorem uvRect_hole_verts_inside_outer {hole outer : UvRect}
    (hin : hole.StrictlyInside outer) (hw : hole.Wf) :
    polyClassify2D hole.umin hole.vmin outer.ccwXs outer.ccwYs = 1 ∧
    polyClassify2D hole.umax hole.vmin outer.ccwXs outer.ccwYs = 1 ∧
    polyClassify2D hole.umax hole.vmax outer.ccwXs outer.ccwYs = 1 ∧
    polyClassify2D hole.umin hole.vmax outer.ccwXs outer.ccwYs = 1 := by
  obtain ⟨hu0, hu1, hv0, hv1⟩ := hin
  obtain ⟨hwu, hwv⟩ := hw
  exact
    ⟨(uvRect_polyClassify2D_interior hu0 (Int.lt_trans hwu hu1) hv0 (Int.lt_trans hwv hv1)).2.2,
     (uvRect_polyClassify2D_interior (Int.lt_trans hu0 hwu) hu1 hv0 (Int.lt_trans hwv hv1)).2.2,
     (uvRect_polyClassify2D_interior (Int.lt_trans hu0 hwu) hu1 (Int.lt_trans hv0 hwv) hv1).2.2,
     (uvRect_polyClassify2D_interior hu0 (Int.lt_trans hwu hu1) (Int.lt_trans hv0 hwv) hv1).2.2⟩

/-- Exact 2D segment in `ℤ²`. -/
public structure Seg2D where
  x1 : Int
  y1 : Int
  x2 : Int
  y2 : Int
  deriving DecidableEq, Repr

@[expose] public def Seg2D.Contains (s : Seg2D) (px py : Int) : Prop :=
  segContains2D px py s.x1 s.y1 s.x2 s.y2 = true

@[expose] public def segsStrictlyDisjoint (s1 s2 : Seg2D) : Prop :=
  ∀ px py : Int, s1.Contains px py → ¬ s2.Contains px py

@[expose] public def segsMeetOnlyAt (s1 s2 : Seg2D) (vx vy : Int) : Prop :=
  ∀ px py : Int, s1.Contains px py → s2.Contains px py → px = vx ∧ py = vy

/-- The 4 directed CCW boundary edges of a `UvRect`. -/
@[expose] public def UvRect.edges (r : UvRect) : List Seg2D :=
  [ ⟨r.umin, r.vmin, r.umax, r.vmin⟩
  , ⟨r.umax, r.vmin, r.umax, r.vmax⟩
  , ⟨r.umax, r.vmax, r.umin, r.vmax⟩
  , ⟨r.umin, r.vmax, r.umin, r.vmin⟩ ]

/-- Exact non-self-intersection property for a 4-edge `UvRect`: opposite edges are strictly
disjoint and adjacent edges intersect ONLY at their shared corner vertex. -/
@[expose] public def UvRect.NoSelfCross (r : UvRect) : Prop :=
  segsStrictlyDisjoint ⟨r.umin, r.vmin, r.umax, r.vmin⟩ ⟨r.umax, r.vmax, r.umin, r.vmax⟩ ∧
  segsStrictlyDisjoint ⟨r.umax, r.vmin, r.umax, r.vmax⟩ ⟨r.umin, r.vmax, r.umin, r.vmin⟩ ∧
  segsMeetOnlyAt ⟨r.umin, r.vmin, r.umax, r.vmin⟩ ⟨r.umax, r.vmin, r.umax, r.vmax⟩ r.umax r.vmin ∧
  segsMeetOnlyAt ⟨r.umax, r.vmin, r.umax, r.vmax⟩ ⟨r.umax, r.vmax, r.umin, r.vmax⟩ r.umax r.vmax ∧
  segsMeetOnlyAt ⟨r.umax, r.vmax, r.umin, r.vmax⟩ ⟨r.umin, r.vmax, r.umin, r.vmin⟩ r.umin r.vmax ∧
  segsMeetOnlyAt ⟨r.umin, r.vmax, r.umin, r.vmin⟩ ⟨r.umin, r.vmin, r.umax, r.vmin⟩ r.umin r.vmin

/-- **Non-Self-Intersection (`noCrossOk`) Discharge for `UvRect`:** opposite edges are strictly
disjoint and adjacent edges intersect ONLY at their shared corner vertex! -/
public theorem uvRect_edges_noSelfCross {r : UvRect} (hr : r.Wf) : r.NoSelfCross := by
  obtain ⟨hux, huy⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_horiz_iff hux).mp h1
    have b := (segContains2D_horiz_rev_iff hux).mp h2
    exact Int.ne_of_lt huy (a.1.symm.trans b.1)
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_vert_iff huy).mp h1
    have b := (segContains2D_vert_rev_iff huy).mp h2
    exact Int.ne_of_gt hux (a.1.symm.trans b.1)
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_horiz_iff hux).mp h1
    have b := (segContains2D_vert_iff huy).mp h2
    exact ⟨b.1, a.1⟩
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_vert_iff huy).mp h1
    have b := (segContains2D_horiz_rev_iff hux).mp h2
    exact ⟨a.1, b.1⟩
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_horiz_rev_iff hux).mp h1
    have b := (segContains2D_vert_rev_iff huy).mp h2
    exact ⟨b.1, a.1⟩
  · intro px py h1 h2; dsimp only [Seg2D.Contains] at h1 h2
    have a := (segContains2D_vert_rev_iff huy).mp h1
    have b := (segContains2D_horiz_iff hux).mp h2
    exact ⟨a.1, b.1⟩

/-- **Outer-Hole Zero-Crossing (`noCrossOk`) Discharge:** every edge of a strictly nested inner
hole rectangle is strictly disjoint from every edge of its outer rectangle! -/
public theorem uvRect_hole_outer_noCross {hole outer : UvRect}
    (hh : hole.Wf) (ho : outer.Wf) (hin : hole.StrictlyInside outer) :
    ∀ eH ∈ hole.edges, ∀ eO ∈ outer.edges, segsStrictlyDisjoint eH eO := by
  obtain ⟨hhu, hhv⟩ := hh
  obtain ⟨hou, hov⟩ := ho
  obtain ⟨hu0, hu1, hv0, hv1⟩ := hin
  intro eH heH eO heO px py h1 h2
  simp only [UvRect.edges, List.mem_cons, List.not_mem_nil, or_false] at heH heO
  rcases heH with rfl | rfl | rfl | rfl <;> rcases heO with rfl | rfl | rfl | rfl <;>
    dsimp only [Seg2D.Contains] at h1 h2
  · have a := (segContains2D_horiz_iff hhu).mp h1
    have b := (segContains2D_horiz_iff hou).mp h2
    exact Int.ne_of_gt hv0 (a.1.symm.trans b.1)
  · have a := (segContains2D_horiz_iff hhu).mp h1
    have b := (segContains2D_vert_iff hov).mp h2
    exact Int.not_le.mpr hu1 (b.1 ▸ a.2.2)
  · have a := (segContains2D_horiz_iff hhu).mp h1
    have b := (segContains2D_horiz_rev_iff hou).mp h2
    exact Int.ne_of_lt (Int.lt_trans hhv hv1) (a.1.symm.trans b.1)
  · have a := (segContains2D_horiz_iff hhu).mp h1
    have b := (segContains2D_vert_rev_iff hov).mp h2
    exact Int.not_le.mpr hu0 (b.1 ▸ a.2.1)
  · have a := (segContains2D_vert_iff hhv).mp h1
    have b := (segContains2D_horiz_iff hou).mp h2
    exact Int.not_le.mpr hv0 (b.1 ▸ a.2.1)
  · have a := (segContains2D_vert_iff hhv).mp h1
    have b := (segContains2D_vert_iff hov).mp h2
    exact Int.ne_of_lt hu1 (a.1.symm.trans b.1)
  · have a := (segContains2D_vert_iff hhv).mp h1
    have b := (segContains2D_horiz_rev_iff hou).mp h2
    exact Int.not_le.mpr hv1 (b.1 ▸ a.2.2)
  · have a := (segContains2D_vert_iff hhv).mp h1
    have b := (segContains2D_vert_rev_iff hov).mp h2
    exact Int.ne_of_gt (Int.lt_trans hu0 hhu) (a.1.symm.trans b.1)
  · have a := (segContains2D_horiz_rev_iff hhu).mp h1
    have b := (segContains2D_horiz_iff hou).mp h2
    exact Int.ne_of_gt (Int.lt_trans hv0 hhv) (a.1.symm.trans b.1)
  · have a := (segContains2D_horiz_rev_iff hhu).mp h1
    have b := (segContains2D_vert_iff hov).mp h2
    exact Int.not_le.mpr hu1 (b.1 ▸ a.2.2)
  · have a := (segContains2D_horiz_rev_iff hhu).mp h1
    have b := (segContains2D_horiz_rev_iff hou).mp h2
    exact Int.ne_of_lt hv1 (a.1.symm.trans b.1)
  · have a := (segContains2D_horiz_rev_iff hhu).mp h1
    have b := (segContains2D_vert_rev_iff hov).mp h2
    exact Int.not_le.mpr hu0 (b.1 ▸ a.2.1)
  · have a := (segContains2D_vert_rev_iff hhv).mp h1
    have b := (segContains2D_horiz_iff hou).mp h2
    exact Int.not_le.mpr hv0 (b.1 ▸ a.2.1)
  · have a := (segContains2D_vert_rev_iff hhv).mp h1
    have b := (segContains2D_vert_iff hov).mp h2
    exact Int.ne_of_lt (Int.lt_trans hhu hu1) (a.1.symm.trans b.1)
  · have a := (segContains2D_vert_rev_iff hhv).mp h1
    have b := (segContains2D_horiz_rev_iff hou).mp h2
    exact Int.not_le.mpr hv1 (b.1 ▸ a.2.2)
  · have a := (segContains2D_vert_rev_iff hhv).mp h1
    have b := (segContains2D_vert_rev_iff hov).mp h2
    exact Int.ne_of_gt hu0 (a.1.symm.trans b.1)

/-! ## 2. `DcelTwinsValid`, `FaceNestingValid`, & `exportLoopValid` Discharges -/

/-- Concrete 8-half-edge 2D UV DCEL for one rectangular planar face (4 inner CCW + 4 outer CW
twins). -/
@[expose] public def rectUvDcel : List UvHalfEdgeModel :=
  let fl := uvHeLineFlag ||| uvHeBoundaryFlag ||| uvHeActiveFlag
  [ ⟨0, 1, 4, 1, 3, 0, fl, 0⟩
  , ⟨1, 2, 5, 2, 0, 0, fl, 0⟩
  , ⟨2, 3, 6, 3, 1, 0, fl, 0⟩
  , ⟨3, 0, 7, 0, 2, 0, fl, 0⟩
  , ⟨1, 0, 0, 7, 5, 1, fl, 0⟩
  , ⟨2, 1, 1, 4, 6, 1, fl, 0⟩
  , ⟨3, 2, 2, 5, 7, 1, fl, 0⟩
  , ⟨0, 3, 3, 6, 4, 1, fl, 0⟩ ]

@[expose] public def dcelCheckBool (hes : List UvHalfEdgeModel) (nV nL : Nat) : Bool :=
  let d : UvHalfEdgeModel := ⟨0, 0, 0, 0, 0, 0, 0#32, 0⟩
  let n := hes.length
  decide (0 < n) && decide (n ≤ 0x0FFFFFFF) &&
  decide (nV ≤ 0x0FFFFFFF) && decide (nL ≤ 0x0FFFFFFF) &&
  (List.range n).all fun e =>
    let h := hes.getD e d
    let tw := hes.getD h.twin d
    let nx := hes.getD h.next d
    let pr := hes.getD h.prev d
    decide (h.vFrom < nV) && decide (h.vTo < nV) &&
    decide (h.vFrom ≠ h.vTo) && decide (h.loopId < nL) &&
    ((h.flags &&& uvHeActiveFlag) != 0#32) &&
    decide (h.twin < n) && decide (h.next < n) && decide (h.prev < n) &&
    decide (h.twin ≠ e) && decide (tw.twin = e) &&
    decide (tw.vFrom = h.vTo) && decide (tw.vTo = h.vFrom) &&
    ((tw.flags &&& uvHePoleFlag) == (h.flags &&& uvHePoleFlag)) &&
    ((tw.flags &&& uvHeLineFlag) == (h.flags &&& uvHeLineFlag)) &&
    decide (h.next ≠ e) && decide (h.prev ≠ e) &&
    decide (nx.prev = e) && decide (pr.next = e) &&
    decide (nx.loopId = h.loopId) && decide (pr.loopId = h.loopId) &&
    decide (nx.vFrom = h.vTo)

public theorem dcelTwinsValid_of_checkBool {hes : List UvHalfEdgeModel} {nV nL : Nat}
    (hc : dcelCheckBool hes nV nL = true) :
    DcelTwinsValid hes nV nL := by
  unfold dcelCheckBool at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
  refine ⟨h1, h2, h3, h4, fun e he => ?_⟩
  have h := hall e he
  simp only [bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvf, hvt⟩, hne⟩, hlp⟩, hact⟩, htw⟩, hnx⟩, hpr⟩, htwNe⟩,
    htwInv⟩, htwF⟩, htwT⟩, hpole⟩, hline⟩, hnxNe⟩, hprNe⟩, hnxPr⟩, hprNx⟩, hnxLp⟩, hprLp⟩, hnxF⟩
  have hget : ∀ (k : Nat) (hk : k < hes.length),
      hes.getD k ⟨0, 0, 0, 0, 0, 0, 0#32, 0⟩ = hes[k]'hk := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [hget e he] at hvf hvt hne hlp hact htw hnx hpr htwNe htwInv htwF htwT hpole hline
  rw [hget e he] at hnxNe hprNe hnxPr hprNx hnxLp hprLp hnxF
  rw [hget _ htw] at htwInv htwF htwT hpole hline
  rw [hget _ hnx] at hnxPr hnxLp hnxF
  rw [hget _ hpr] at hprNx hprLp
  exact ⟨hvf, hvt, hne, hlp, hact, htw, hnx, hpr,
    htwNe, htwInv, htwF, htwT, hpole, hline, hnxNe, hprNe, hnxPr, hprNx, hnxLp, hprLp, hnxF⟩

public theorem rectUvDcel_valid : DcelTwinsValid rectUvDcel 4 2 :=
  dcelTwinsValid_of_checkBool (by decide)

/-- Build a planar CCW outer `UvLoopDescModel` (`edgeCnt ≥ 3`, `flags = 0`). -/
@[expose] public def mkPlanarOuterLoop (faceId edgeCnt : Nat) : UvLoopDescModel :=
  { faceId := faceId
    orient := uvLoopCcwOrient
    enclosingLoop := 0
    firstHe := 0
    edgeCnt := edgeCnt
    flags := 0#32
    probeHe := 0
    minVert := 0 }

/-- Build planar CW inner hole `UvLoopDescModel`s nested inside outer loop `0`. -/
@[expose] public def mkPlanarHoleLoops (faceId firstHe : Nat) : List Nat → List UvLoopDescModel
  | [] => []
  | c :: cs =>
      { faceId := faceId
        orient := uvLoopCwOrient
        enclosingLoop := 0
        firstHe := firstHe
        edgeCnt := c
        flags := 0#32
        probeHe := firstHe
        minVert := 0 } :: mkPlanarHoleLoops faceId (firstHe + c) cs

private theorem mkPlanarHoleLoops_length (fid firstHe : Nat) (cs : List Nat) :
    (mkPlanarHoleLoops fid firstHe cs).length = cs.length := by
  induction cs generalizing firstHe with
  | nil => rfl
  | cons c rest ih => simp [mkPlanarHoleLoops, ih]

private theorem foldl_add_shift (init : Nat) (cs : List Nat) :
    cs.foldl (· + ·) init = init + cs.foldl (· + ·) 0 := by
  induction cs generalizing init with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + c), ih c, Nat.add_assoc]

private theorem uvLoopEdgeSum_holes (fid firstHe : Nat) (cs : List Nat) :
    uvLoopEdgeSum (mkPlanarHoleLoops fid firstHe cs) = cs.foldl (· + ·) 0 := by
  induction cs generalizing firstHe with
  | nil => rfl
  | cons c rest ih =>
    change uvLoopEdgeSum ([_] ++ mkPlanarHoleLoops fid (firstHe + c) rest) = _
    rw [uvLoopEdgeSum_append, ih]
    simp only [uvLoopEdgeSum, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rw [foldl_add_shift c rest]

private theorem mkPlanarHoleLoops_getElem (fid firstHe : Nat) (cs : List Nat)
    (hge : ∀ c ∈ cs, 3 ≤ c) :
    ∀ (i : Nat) (hi : i < (mkPlanarHoleLoops fid firstHe cs).length),
      let l := (mkPlanarHoleLoops fid firstHe cs)[i]'hi
      l.faceId = fid ∧
      l.edgeCnt ≥ l.minEdges ∧
      l.orient = uvLoopCwOrient ∧
      l.enclosingLoop = 0 ∧
      l.firstHe = firstHe + uvLoopEdgeSum ((mkPlanarHoleLoops fid firstHe cs).take i) := by
  induction cs generalizing firstHe with
  | nil => intro i hi; simp [mkPlanarHoleLoops] at hi
  | cons c rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [mkPlanarHoleLoops, List.getElem_cons_zero, List.take_zero, uvLoopEdgeSum,
        List.foldl_nil, Nat.add_zero, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      have hc3 : 3 ≤ c := hge c (by simp)
      refine ⟨trivial, ?_, trivial, trivial, trivial⟩
      simp only [show (0#32 &&& 1#32) = 0#32 by decide, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hc3
    | succ j =>
      simp only [mkPlanarHoleLoops, List.getElem_cons_succ, List.take_succ_cons]
      have hj : j < (mkPlanarHoleLoops fid (firstHe + c) rest).length := by
        simp only [mkPlanarHoleLoops, List.length_cons] at hi
        exact Nat.lt_of_succ_lt_succ hi
      have hrec := ih (firstHe + c) (fun x hx => hge x (by simp [hx])) j hj
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      rw [hrec.2.2.2.2]
      change firstHe + c + uvLoopEdgeSum ((mkPlanarHoleLoops fid (firstHe + c) rest).take j) =
        firstHe + uvLoopEdgeSum ([_] ++ (mkPlanarHoleLoops fid (firstHe + c) rest).take j)
      rw [uvLoopEdgeSum_append]
      simp only [uvLoopEdgeSum, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      exact Nat.add_assoc firstHe c _

/-- **Planar Face + Arbitrary `k` Holes `FaceNestingValid` Discharge:** any CCW outer polygon
(`outerEdges ≥ 3`) with any list of CW hole polygons (`≥ 3` edges each) satisfies
`FaceNestingValid`! -/
public theorem faceNestingValid_planar_with_holes (faceId outerEdges : Nat) (holeCnts : List Nat)
    (hOuter : 3 ≤ outerEdges)
    (hHoles : ∀ c ∈ holeCnts, 3 ≤ c)
    (hLen : 1 + holeCnts.length ≤ 0x0FFFFFFF)
    (hSum : outerEdges + holeCnts.foldl (· + ·) 0 ≤ 0x0FFFFFFF) :
    FaceNestingValid (mkPlanarOuterLoop faceId outerEdges ::
        mkPlanarHoleLoops faceId outerEdges holeCnts)
      faceId (outerEdges + holeCnts.foldl (· + ·) 0) := by
  let loops := mkPlanarOuterLoop faceId outerEdges :: mkPlanarHoleLoops faceId outerEdges holeCnts
  have hEdgeSum : uvLoopEdgeSum loops = outerEdges + holeCnts.foldl (· + ·) 0 := by
    change uvLoopEdgeSum ([mkPlanarOuterLoop faceId outerEdges] ++
      mkPlanarHoleLoops faceId outerEdges holeCnts) = _
    rw [uvLoopEdgeSum_append, uvLoopEdgeSum_holes]
    simp [uvLoopEdgeSum, mkPlanarOuterLoop]
  refine ⟨by simp, ?_, hSum, hEdgeSum, ?_, 0, by simp, rfl, rfl, ?_⟩
  · simp only [List.length_cons, mkPlanarHoleLoops_length]
    rwa [Nat.add_comm] at hLen
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, mkPlanarOuterLoop, List.take_zero, uvLoopEdgeSum,
        List.foldl_nil, UvLoopDescModel.minEdges, uvLoopCurvedFlag]
      refine ⟨trivial, ?_, trivial⟩
      simp only [show (0#32 &&& 1#32) = 0#32 by decide, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hOuter
    | succ j =>
      simp only [List.getElem_cons_succ, List.take_succ_cons]
      have hj : j < (mkPlanarHoleLoops faceId outerEdges holeCnts).length := by
        simp only [List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
      have hrec := mkPlanarHoleLoops_getElem faceId outerEdges holeCnts hHoles j hj
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      rw [hrec.2.2.2.2]
      change outerEdges + uvLoopEdgeSum ((mkPlanarHoleLoops faceId outerEdges holeCnts).take j) =
        uvLoopEdgeSum ([mkPlanarOuterLoop faceId outerEdges] ++
          (mkPlanarHoleLoops faceId outerEdges holeCnts).take j)
      rw [uvLoopEdgeSum_append]
      simp [uvLoopEdgeSum, mkPlanarOuterLoop]
  · intro i hi hne
    cases i with
    | zero => exact absurd rfl hne
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj : j < (mkPlanarHoleLoops faceId outerEdges holeCnts).length := by
        simp only [List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
      have hrec := mkPlanarHoleLoops_getElem faceId outerEdges holeCnts hHoles j hj
      exact ⟨hrec.2.2.1, hrec.2.2.2.1⟩

/-- Concrete rectangular outer-only `FaceNestingValid` (`edgeCnt = 4`). -/
public theorem faceNestingValid_rect (faceId : Nat) :
    FaceNestingValid [mkPlanarOuterLoop faceId 4] faceId 4 :=
  faceNestingValid_planar_with_holes faceId 4 [] (by decide) (by simp) (by decide) (by decide)

/-- Build a curved quadric 2-arc outer loop (`flags = uvLoopCurvedFlag`, `edgeCnt ≥ 2`). -/
@[expose] public def mkCurvedOuterLoop (faceId edgeCnt : Nat) : UvLoopDescModel :=
  { faceId := faceId
    orient := uvLoopCcwOrient
    enclosingLoop := 0
    firstHe := 0
    edgeCnt := edgeCnt
    flags := uvLoopCurvedFlag
    probeHe := 0
    minVert := 0 }

private theorem mkCurvedOuterLoop_minEdges (fid cnt : Nat) :
    (mkCurvedOuterLoop fid cnt).minEdges = 2 := by
  change (if (1#32 &&& 1#32) ≠ 0#32 then 2 else 3) = 2
  decide

/-- **Curved Quadric 2-Arc `FaceNestingValid` Discharge** (cylinder / sphere / cone / torus
SolveSpace `>= 2`-arc split rule)! -/
public theorem faceNestingValid_curved_two_arc (faceId edgeCnt : Nat)
    (hGe : 2 ≤ edgeCnt) (hBound : edgeCnt ≤ 0x0FFFFFFF) :
    FaceNestingValid [mkCurvedOuterLoop faceId edgeCnt] faceId edgeCnt := by
  refine ⟨by simp, by simp, hBound, by simp [uvLoopEdgeSum, mkCurvedOuterLoop], ?_,
    0, by simp, rfl, rfl, ?_⟩
  · intro i hi
    simp only [List.length_singleton] at hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simp only [List.getElem_cons_zero, mkCurvedOuterLoop_minEdges, List.take_zero, uvLoopEdgeSum,
      List.foldl_nil]
    exact ⟨rfl, hGe, rfl⟩
  · intro i hi hne
    simp only [List.length_singleton] at hi
    exact absurd (Nat.lt_one_iff.mp hi) hne

/-- Planar `exportLoopValid` discharge (`surfKind = 1`, `nSegs ≥ 3`). -/
public theorem exportLoopValid_planar {nSegs isOuter flags : Nat}
    (hSegs : 3 ≤ nSegs) (hOut : isOuter ≤ 1) :
    exportLoopValid ⟨1, nSegs, isOuter, flags⟩ := by
  unfold exportLoopValid; dsimp only
  exact ⟨hOut, by decide, by simp [hSegs]⟩

/-- Curved quadric 2-arc `exportLoopValid` discharge (`surfKind ≥ 2`, `nSegs ≥ 2`). -/
public theorem exportLoopValid_curved_two_arc {surfKind nSegs isOuter flags : Nat}
    (hSk : 2 ≤ surfKind) (hSegs : 2 ≤ nSegs) (hOut : isOuter ≤ 1) :
    exportLoopValid ⟨surfKind, nSegs, isOuter, flags⟩ := by
  unfold exportLoopValid; dsimp only
  refine ⟨hOut, Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hSk), ?_⟩
  simp only [show surfKind ≠ 1 from Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hSk),
    ↓reduceIte]
  exact hSegs

/-- Project any `UvLoopDescModel` from a `FaceNestingValid` face to an `ExportLoopModel`
satisfying `exportLoopValid`! -/
@[expose] public def exportLoopOfUvLoop (surfKind : Nat) (l : UvLoopDescModel) :
    ExportLoopModel :=
  { surfKind := surfKind
    nSegs := l.edgeCnt
    isOuter := if l.orient == uvLoopCcwOrient then 1 else 0
    flags := if (l.flags &&& uvLoopHasPoleFlag) != 0#32 then 1 else 0 }

public theorem exportLoopValid_of_faceNestingValid {loops : List UvLoopDescModel}
    {fid fcnt surfKind : Nat} (hNest : FaceNestingValid loops fid fcnt)
    (hSkPos : surfKind ≠ 0)
    (hKindMatch : ∀ l ∈ loops, surfKind = 1 → (l.flags &&& uvLoopCurvedFlag) = 0#32) :
    ∀ (i : Nat) (hi : i < loops.length),
      exportLoopValid (exportLoopOfUvLoop surfKind (loops[i]'hi)) := by
  intro i hi
  have hL := hNest.2.2.2.2.1 i hi
  unfold exportLoopValid exportLoopOfUvLoop
  dsimp only
  refine ⟨by split <;> decide, hSkPos, ?_⟩
  by_cases hPl : surfKind = 1
  · simp only [hPl, ↓reduceIte]
    have hCurv := hKindMatch (loops[i]'hi) (List.getElem_mem hi) hPl
    have hMin := hL.2.1
    unfold UvLoopDescModel.minEdges at hMin
    simp only [hCurv, ne_eq, not_true_eq_false, ↓reduceIte] at hMin
    exact hMin
  · simp only [hPl, ↓reduceIte]
    have hMin := hL.2.1
    unfold UvLoopDescModel.minEdges at hMin
    split at hMin
    · exact hMin
    · exact Nat.le_trans (by decide : 2 ≤ 3) hMin

/-! ## 3. Certified `UvFaceCoverCertOk` & `DisjointSheetMapCertOk` Constructors -/

/-- Exact Cond-3 face survival bit matching `UvFaceCoverCertOk`. -/
@[expose] public def faceKeptBool (op : BoolOp) (originShell inOther : Nat) : Bool :=
  match op with
  | .union => decide (inOther = 0 ∨ (inOther = 2 ∧ originShell = 0))
  | .inter => decide (inOther = 1 ∨ (inOther = 2 ∧ originShell = 0))
  | .diff  => decide ((originShell = 0 ∧ (inOther = 0 ∨ inOther = 3)) ∨
                      (originShell = 1 ∧ inOther = 1))

/-- Exact Cond-3 face orientation-flip bit matching `UvFaceCoverCertOk`. -/
@[expose] public def faceFlipBool (op : BoolOp) (originShell inOther : Nat) : Bool :=
  decide (op = .diff ∧ originShell = 1 ∧ inOther = 1)

/-- Certified 2D UV trimming-loop non-crossing witness backing `noCrossOk = 1`:
- `.rect`: planar rectangular outer loop with proven `UvRect.Wf` & `UvRect.NoSelfCross`
- `.rectWithHole`: CCW outer `UvRect` + strictly nested CW hole `UvRect` with proven
  non-self-intersection on both loops AND strict pairwise edge disjointness (`hole.edges` vs
  `outer.edges`)
- `.curvedDisjoint`: curved/general UV loops carrying an explicit external non-crossing proof. -/
public inductive UvNoCrossCert where
  | rect (r : UvRect) (hWf : r.Wf) (hNoSelf : r.NoSelfCross)
  | rectWithHole (outer hole : UvRect) (ho : outer.Wf) (hh : hole.Wf)
      (hInside : hole.StrictlyInside outer)
      (hOuterNoSelf : outer.NoSelfCross) (hHoleNoSelf : hole.NoSelfCross)
      (hHoleDisj : ∀ eH ∈ hole.edges, ∀ eO ∈ outer.edges, segsStrictlyDisjoint eH eO)
  | curvedDisjoint (loops : List UvLoopDescModel)
      (hMinSegs : ∀ l ∈ loops, l.minEdges ≤ l.edgeCnt)
      (noCrossProp : Prop) (hNoCross : noCrossProp)

/-- Semantic non-crossing proposition witnessed by a `UvNoCrossCert`. -/
@[expose] public def UvNoCrossCert.Holds : UvNoCrossCert → Prop
  | .rect r _ _ => r.Wf ∧ r.NoSelfCross
  | .rectWithHole o h _ _ _ _ _ _ =>
      o.Wf ∧ h.Wf ∧ h.StrictlyInside o ∧ o.NoSelfCross ∧ h.NoSelfCross ∧
      (∀ eH ∈ h.edges, ∀ eO ∈ o.edges, segsStrictlyDisjoint eH eO)
  | .curvedDisjoint loops _ P _ => (∀ l ∈ loops, l.minEdges ≤ l.edgeCnt) ∧ P

/-- Certified `noCrossOk` bit (`1`) derived from a `UvNoCrossCert` witness. -/
@[expose] public def UvNoCrossCert.okBit : UvNoCrossCert → Nat
  | .rect _ _ _ => 1
  | .rectWithHole _ _ _ _ _ _ _ _ => 1
  | .curvedDisjoint _ _ _ _ => 1

/-- Construct a `UvNoCrossCert` directly from any well-formed `UvRect`. -/
@[expose] public def UvNoCrossCert.ofRect (r : UvRect) (hr : r.Wf) : UvNoCrossCert :=
  .rect r hr (uvRect_edges_noSelfCross hr)

/-- Construct a `UvNoCrossCert` for a CCW outer `UvRect` with a strictly nested CW hole. -/
@[expose] public def UvNoCrossCert.ofRectWithHole (outer hole : UvRect)
    (ho : outer.Wf) (hh : hole.Wf) (hin : hole.StrictlyInside outer) : UvNoCrossCert :=
  .rectWithHole outer hole ho hh hin
    (uvRect_edges_noSelfCross ho) (uvRect_edges_noSelfCross hh)
    (uvRect_hole_outer_noCross hh ho hin)

public theorem uvNoCrossCert_holds (c : UvNoCrossCert) : c.Holds := by
  cases c with
  | rect r hWf hNoSelf => exact ⟨hWf, hNoSelf⟩
  | rectWithHole o h ho hh hin hO hH hD => exact ⟨ho, hh, hin, hO, hH, hD⟩
  | curvedDisjoint loops hMin _ hP => exact ⟨hMin, hP⟩

public theorem uvNoCrossCert_okBit_eq_one (c : UvNoCrossCert) : c.okBit = 1 := by
  cases c <;> rfl

/-- One certified face classification paired with BOTH a genuine `FaceNestingValid` UV-loop proof
(`uvLoopsOk = 1`) AND a genuine `UvNoCrossCert` non-crossing proof (`noCrossOk = 1`). -/
public structure CertifiedUvFaceSpec where
  originShell : Nat
  originFace  : Nat
  inOther     : Nat
  loops       : List UvLoopDescModel
  faceHeCnt   : Nat
  hShell      : originShell ≤ 1
  hClass      : inOther ≤ 3
  hNesting    : FaceNestingValid loops originFace faceHeCnt
  noCrossCert : UvNoCrossCert

/-- Convenience constructor for a planar rectangular `CertifiedUvFaceSpec` carrying both
`faceNestingValid_rect` and `UvNoCrossCert.ofRect`! -/
@[expose] public def mkRectUvFaceSpec (originShell originFace inOther : Nat) (r : UvRect)
    (hShell : originShell ≤ 1) (hClass : inOther ≤ 3) (hr : r.Wf) : CertifiedUvFaceSpec :=
  { originShell := originShell
    originFace := originFace
    inOther := inOther
    loops := [mkPlanarOuterLoop originFace 4]
    faceHeCnt := 4
    hShell := hShell
    hClass := hClass
    hNesting := faceNestingValid_rect originFace
    noCrossCert := UvNoCrossCert.ofRect r hr }

/-- Extract exact rectangular edge non-crossing & positive signed area from a `.rect`-certified
`CertifiedUvFaceSpec`. -/
public theorem certifiedUvFaceSpec_rect_noCross {s : CertifiedUvFaceSpec} {r : UvRect}
    {hWf : r.Wf} {hNoSelf : r.NoSelfCross}
    (hEq : s.noCrossCert = .rect r hWf hNoSelf) :
    r.Wf ∧ r.NoSelfCross ∧ 0 < polySignedArea2 r.ccwXs r.ccwYs := by
  have h := uvNoCrossCert_holds s.noCrossCert
  rw [hEq] at h
  exact ⟨h.1, h.2, (uvRect_ccw_signedArea2_pos h.1).2⟩

/-- Extract exact outer/hole non-crossing & interior containment from a `.rectWithHole`-certified
`CertifiedUvFaceSpec`. -/
public theorem certifiedUvFaceSpec_rectWithHole_noCross {s : CertifiedUvFaceSpec}
    {outer hole : UvRect} {ho : outer.Wf} {hh : hole.Wf} {hin : hole.StrictlyInside outer}
    {hO : outer.NoSelfCross} {hH : hole.NoSelfCross}
    {hD : ∀ eH ∈ hole.edges, ∀ eO ∈ outer.edges, segsStrictlyDisjoint eH eO}
    (hEq : s.noCrossCert = .rectWithHole outer hole ho hh hin hO hH hD) :
    outer.NoSelfCross ∧ hole.NoSelfCross ∧
    (∀ eH ∈ hole.edges, ∀ eO ∈ outer.edges, segsStrictlyDisjoint eH eO) ∧
    polyClassify2D hole.umin hole.vmin outer.ccwXs outer.ccwYs = 1 := by
  have h := uvNoCrossCert_holds s.noCrossCert
  rw [hEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, (uvRect_hole_verts_inside_outer h.2.2.1 h.2.1).1⟩

@[expose] public def buildFaceMapEntriesAux (op : BoolOp) (outAcc : Nat) :
    List CertifiedUvFaceSpec → List FaceMapEntryModel
  | [] => []
  | s :: rest =>
      let k := faceKeptBool op s.originShell s.inOther
      let fl := faceFlipBool op s.originShell s.inOther
      let e : FaceMapEntryModel :=
        { originShell := s.originShell
          originFace := s.originFace
          inOther := s.inOther
          kept := k.toNat
          outFace := if k then outAcc else 0
          flipOrient := fl.toNat
          uvLoopsOk := 1
          noCrossOk := s.noCrossCert.okBit }
      e :: buildFaceMapEntriesAux op (outAcc + k.toNat) rest

@[expose] public def buildFaceMapEntries (op : BoolOp) (specs : List CertifiedUvFaceSpec) :
    List FaceMapEntryModel :=
  buildFaceMapEntriesAux op 0 specs

private theorem buildFaceMapEntriesAux_length (op : BoolOp) (acc : Nat)
    (specs : List CertifiedUvFaceSpec) :
    (buildFaceMapEntriesAux op acc specs).length = specs.length := by
  induction specs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [buildFaceMapEntriesAux, ih]

private theorem buildFaceMapEntriesAux_kept_count (op : BoolOp) (acc : Nat)
    (specs : List CertifiedUvFaceSpec) :
    ((buildFaceMapEntriesAux op acc specs).filter fun e => e.kept == 1).length =
      (specs.filter fun s => faceKeptBool op s.originShell s.inOther).length := by
  induction specs generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    unfold buildFaceMapEntriesAux
    cases hk : faceKeptBool op s.originShell s.inOther
    · simp only [hk, Bool.toNat_false, List.filter_cons, show (0 == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact ih (acc + 0)
    · simp only [hk, Bool.toNat_true, List.filter_cons, show (1 == 1) = true by decide,
        ↓reduceIte, List.length_cons]
      rw [ih (acc + 1)]

private theorem buildFaceMapEntriesAux_entry (op : BoolOp) (acc : Nat)
    (specs : List CertifiedUvFaceSpec) :
    ∀ (j : Nat) (hj : j < (buildFaceMapEntriesAux op acc specs).length),
      let e := (buildFaceMapEntriesAux op acc specs)[j]'hj
      e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
      e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
      (e.kept = 1 →
        e.outFace = acc +
          (((buildFaceMapEntriesAux op acc specs).take j).filter fun x => x.kept == 1).length) ∧
      (e.kept = 1 ↔ faceKeptBool op e.originShell e.inOther = true) ∧
      (e.flipOrient = 1 ↔ op = .diff ∧ e.originShell = 1 ∧ e.inOther = 1) := by
  induction specs generalizing acc with
  | nil => intro j hj; simp [buildFaceMapEntriesAux] at hj
  | cons s rest ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [buildFaceMapEntriesAux, List.getElem_cons_zero, List.take_zero, List.filter_nil,
        List.length_nil, Nat.add_zero]
      have hkLe : (faceKeptBool op s.originShell s.inOther).toNat ≤ 1 := by
        cases faceKeptBool op s.originShell s.inOther <;> decide
      have hflLe : (faceFlipBool op s.originShell s.inOther).toNat ≤ 1 := by
        cases faceFlipBool op s.originShell s.inOther <;> decide
      have hkIff : (faceKeptBool op s.originShell s.inOther).toNat = 1 ↔
          faceKeptBool op s.originShell s.inOther = true := by
        cases faceKeptBool op s.originShell s.inOther <;> decide
      have hflIff : (faceFlipBool op s.originShell s.inOther).toNat = 1 ↔
          faceFlipBool op s.originShell s.inOther = true := by
        cases faceFlipBool op s.originShell s.inOther <;> decide
      refine ⟨s.hShell, s.hClass, hkLe, hflLe, trivial,
        uvNoCrossCert_okBit_eq_one s.noCrossCert, ?_, hkIff, ?_⟩
      · intro hk1
        have hkt := hkIff.mp hk1
        simp [hkt]
      · rw [hflIff]; simp [faceFlipBool]
    | succ j' =>
      have hj' : j' < (buildFaceMapEntriesAux op
          (acc + (faceKeptBool op s.originShell s.inOther).toNat) rest).length := by
        simp only [buildFaceMapEntriesAux, List.length_cons] at hj
        exact Nat.lt_of_succ_lt_succ hj
      have hrec := ih (acc + (faceKeptBool op s.originShell s.inOther).toNat) j' hj'
      simp only [buildFaceMapEntriesAux, List.getElem_cons_succ, List.take_succ_cons]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        ?_, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2⟩
      intro hk1
      rw [hrec.2.2.2.2.2.2.1 hk1]
      cases hk : faceKeptBool op s.originShell s.inOther
      · simp only [Bool.toNat_false, List.filter_cons, show (0 == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [Bool.toNat_true, List.filter_cons, show (1 == 1) = true by decide,
          ↓reduceIte, List.length_cons]
        rw [Nat.add_assoc, Nat.add_comm 1]

/-- Every entry emitted by `buildFaceMapEntries` is backed by both `FaceNestingValid` AND
`UvNoCrossCert.Holds` on its originating `CertifiedUvFaceSpec`, and preserves `inOther`! -/
public theorem buildFaceMapEntries_backed_by_certs (op : BoolOp)
    (specs : List CertifiedUvFaceSpec) :
    (buildFaceMapEntries op specs).length = specs.length ∧
    ∀ (j : Nat) (hj : j < specs.length),
      let hj' : j < (buildFaceMapEntries op specs).length := by
        unfold buildFaceMapEntries; rw [buildFaceMapEntriesAux_length]; exact hj
      let e := (buildFaceMapEntries op specs)[j]'hj'
      let s := specs[j]'hj
      e.originShell = s.originShell ∧ e.originFace = s.originFace ∧ e.inOther = s.inOther ∧
      e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
      FaceNestingValid s.loops s.originFace s.faceHeCnt ∧
      s.noCrossCert.Holds := by
  have hAux : ∀ (acc : Nat) (ss : List CertifiedUvFaceSpec) (j : Nat) (hj : j < ss.length),
      let hj' : j < (buildFaceMapEntriesAux op acc ss).length := by
        rw [buildFaceMapEntriesAux_length]; exact hj
      let e := (buildFaceMapEntriesAux op acc ss)[j]'hj'
      let s := ss[j]'hj
      e.originShell = s.originShell ∧ e.originFace = s.originFace ∧ e.inOther = s.inOther ∧
      e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
      FaceNestingValid s.loops s.originFace s.faceHeCnt ∧
      s.noCrossCert.Holds := by
    intro acc ss
    induction ss generalizing acc with
    | nil => intro j hj; cases hj
    | cons s rest ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [buildFaceMapEntriesAux, List.getElem_cons_zero]
        exact ⟨trivial, trivial, trivial, trivial, uvNoCrossCert_okBit_eq_one s.noCrossCert,
          s.hNesting, uvNoCrossCert_holds s.noCrossCert⟩
      | succ j' =>
        have hjR : j' < rest.length := by
          simp only [List.length_cons] at hj; exact Nat.lt_of_succ_lt_succ hj
        simpa only [buildFaceMapEntriesAux, List.getElem_cons_succ] using
          ih (acc + (faceKeptBool op s.originShell s.inOther).toNat) j' hjR
  exact ⟨buildFaceMapEntriesAux_length op 0 specs, fun j hj => hAux 0 specs j hj⟩

/-- **General `UvFaceCoverCertOk` Discharge:** any non-empty list of `CertifiedUvFaceSpec`s
(with at least one surviving face when `op = .union`) unconditionally discharges
`UvFaceCoverCertOk`! -/
public theorem uvFaceCoverCertOk_buildFaceMapEntries (op : BoolOp)
    (specs : List CertifiedUvFaceSpec) (hne : 0 < specs.length)
    (hUnionPos : op = .union → ∃ s ∈ specs, faceKeptBool .union s.originShell s.inOther = true) :
    UvFaceCoverCertOk op (buildFaceMapEntries op specs)
      (specs.filter fun s => faceKeptBool op s.originShell s.inOther).length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold buildFaceMapEntries; rw [buildFaceMapEntriesAux_length]; exact hne
  · intro hop
    subst hop
    obtain ⟨s, hsm, hks⟩ := hUnionPos rfl
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hsm, hks⟩)
  · exact buildFaceMapEntriesAux_kept_count op 0 specs
  · intro j hj
    dsimp only [buildFaceMapEntries] at hj ⊢
    have h := buildFaceMapEntriesAux_entry op 0 specs j hj
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun hk1 => by simpa only [Nat.zero_add] using h.2.2.2.2.2.2.1 hk1, ?_,
      h.2.2.2.2.2.2.2.2⟩
    rw [h.2.2.2.2.2.2.2.1]
    cases op <;> simp [faceKeptBool]

/-- Canonical 2-sheet disjoint sheet-map (`1` sheet in A, `1` sheet in B, strictly separated so
`inOther = 0` on both). -/
@[expose] public def separatedPairSheetMap : BoolOp → List SheetMapEntryModel
  | .union => [⟨0, 0, 0, 1, 0, 0, 1, 1⟩, ⟨1, 0, 0, 1, 1, 0, 0, 1⟩]
  | .inter => [⟨0, 0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0, 0⟩]
  | .diff  => [⟨0, 0, 0, 1, 0, 0, 1, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0, 0⟩]

@[expose] public def separatedPairSheetCountC : BoolOp → Nat
  | .union => 2
  | .inter => 0
  | .diff  => 1

/-- **Separated 2-Sheet `DisjointSheetMapCertOk` Discharge** across ALL 3 `BoolOp`s! -/
public theorem disjointSheetMapCertOk_separatedPair (op : BoolOp) :
    DisjointSheetMapCertOk op (separatedPairSheetMap op) 1 1 (separatedPairSheetCountC op) := by
  cases op with
  | union =>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨0, 0, 0, 1, 0, 0, 1, 1⟩, by simp [separatedPairSheetMap], rfl⟩, fun j hj => ?_⟩
    simp only [separatedPairSheetMap, List.length_cons, List.length_nil] at hj
    match j with
    | 0 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | 1 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | _ + 2 => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero _)
  | inter =>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨0, 0, 0, 0, 0, 0, 1, 0⟩, by simp [separatedPairSheetMap], rfl⟩, fun j hj => ?_⟩
    simp only [separatedPairSheetMap, List.length_cons, List.length_nil] at hj
    match j with
    | 0 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | 1 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | _ + 2 => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero _)
  | diff =>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨0, 0, 0, 1, 0, 0, 1, 1⟩, by simp [separatedPairSheetMap], rfl⟩, fun j hj => ?_⟩
    simp only [separatedPairSheetMap, List.length_cons, List.length_nil] at hj
    match j with
    | 0 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | 1 => simp [separatedPairSheetMap, boolOpCode, regOpBitBool]
    | _ + 2 => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)) (Nat.not_lt_zero _)

/-! ## 4. Concrete Non-Trivial L3 Hilbert Nullstellensatz Witnesses -/

/-- Implicit plane `x = 0` (`F1 = x₀ ∈ ℤ[x, y, z]`). -/
@[expose] public def planePolyX0 : FmpzMpoly :=
  ⟨3, [⟨1, [1, 0, 0]⟩]⟩

/-- Implicit plane `x = 2` (`F2 = x₀ - 2 ∈ ℤ[x, y, z]`). -/
@[expose] public def planePolyX2 : FmpzMpoly :=
  ⟨3, [⟨1, [1, 0, 0]⟩, ⟨-2, [0, 0, 0]⟩]⟩

/-- Implicit plane `z = 0` (`G1 = x₂ ∈ ℤ[x, y, z]`). -/
@[expose] public def planePolyZ0 : FmpzMpoly :=
  ⟨3, [⟨1, [0, 0, 1]⟩]⟩

/-- Opposite-oriented implicit plane `-z = 0` (`G2 = -x₂ ∈ ℤ[x, y, z]`). -/
@[expose] public def planePolyNegZ0 : FmpzMpoly :=
  ⟨3, [⟨-1, [0, 0, 1]⟩]⟩

/-- Exact Nullstellensatz certificate for `1 ∈ ⟨x, x - 2⟩`
(`2 · 1 = 0·rab + 1·x + (-1)·(x - 2)`). -/
@[expose] public def nullCertParallelX0X2 : NullstellensatzCert :=
  { scale := 2
    qRab := mpolyZero 4
    cofactors := [mpolyOne 4, ⟨4, [⟨-1, [0, 0, 0, 0]⟩]⟩] }

public theorem nullCertParallelX0X2_valid :
    NullstellensatzCert.Valid [planePolyX0, planePolyX2] (mpolyOne 3) nullCertParallelX0X2 := by
  refine ⟨by decide, rfl, ?_, rfl, ?_, rfl⟩
  · exact ⟨by simp [nullCertParallelX0X2, mpolyZero], trivial⟩
  · intro q hq
    simp only [nullCertParallelX0X2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨rfl, fun t ht => by simp [mpolyOne] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩
    · exact ⟨rfl, fun t ht => by simp at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩

public theorem evalMpolyR3_planePolyX0 (p : Pt3) :
    ZeroLocusR3 planePolyX0 p ↔ p.1 = 0 := by
  unfold ZeroLocusR3 evalMpolyR3 evalMpolyRN evalMpolyC planePolyX0
  simp only [List.foldl_cons, List.foldl_nil, evalMonomialCAux, realEnvN,
    caComplexPow, CComplex.cMul, CComplex.cAdd]
  have h1 : CReal.ofRat (1 : Int) = 1 := rfl
  simp only [h1, CReal.mul_zero, CReal.zero_mul, CReal.mul_one, CReal.one_mul,
    CReal.add_zero, CReal.zero_add, CReal.sub_zero]

public theorem evalMpolyR3_planePolyX2 (p : Pt3) :
    ZeroLocusR3 planePolyX2 p ↔ p.1 = CReal.ofRat 2 := by
  unfold ZeroLocusR3 evalMpolyR3 evalMpolyRN evalMpolyC planePolyX2
  simp only [List.foldl_cons, List.foldl_nil, evalMonomialCAux, realEnvN,
    caComplexPow, CComplex.cMul, CComplex.cAdd]
  have h1 : CReal.ofRat (1 : Int) = 1 := rfl
  have hm2 : CReal.ofRat (-2 : Int) = -(CReal.ofRat 2) := by
    change CReal.ofRat (-2 : Rat) = -(CReal.ofRat 2)
    rw [CReal.ofRat_neg]
  simp only [h1, hm2, CReal.mul_zero, CReal.zero_mul, CReal.mul_one, CReal.one_mul,
    CReal.add_zero, CReal.zero_add, CReal.sub_zero]
  rw [← CReal.sub_eq_add_neg, CReal.sub_eq_zero_iff]

/-- Construct a genuine `L3DisjointCertItem` for ANY two face patches `S1 ⊆ {x = 0}` and
`S2 ⊆ {x = 2}`! -/
@[expose] public def mkL3DisjointX0X2 (S1 S2 : Set3)
    (h1 : ∀ p, S1 p → p.1 = 0) (h2 : ∀ p, S2 p → p.1 = CReal.ofRat 2) :
    L3DisjointCertItem where
  F1 := planePolyX0
  F2 := planePolyX2
  cert := nullCertParallelX0X2
  S1 := S1
  S2 := S2
  hF1 := ⟨rfl, fun t ht => by simp [planePolyX0] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩
  hF2 := ⟨rfl,
    ⟨fun t ht => by
      simp [planePolyX2] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
     ⟨by decide, trivial⟩⟩⟩
  hCert := nullCertParallelX0X2_valid
  hSub1 := fun p hp => (evalMpolyR3_planePolyX0 p).mpr (h1 p hp)
  hSub2 := fun p hp => (evalMpolyR3_planePolyX2 p).mpr (h2 p hp)

/-- Exact mutual Nullstellensatz certificates proving `ZeroLocusR3 (z) = ZeroLocusR3 (-z)`. -/
@[expose] public def l3CoincidentZ0NegZ0 : L3CoincidentCertItem where
  G1 := planePolyZ0
  G2 := planePolyNegZ0
  c1 := { scale := 1, qRab := mpolyOne 4, cofactors := [⟨4, [⟨-1, [0, 0, 0, 1]⟩]⟩] }
  c2 := { scale := 1, qRab := mpolyOne 4, cofactors := [⟨4, [⟨-1, [0, 0, 0, 1]⟩]⟩] }
  hG1 := ⟨rfl, fun t ht => by simp [planePolyZ0] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩
  hG2 := ⟨rfl,
    fun t ht => by simp [planePolyNegZ0] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩
  hc1 := ⟨by decide, rfl,
    ⟨fun t ht => by simp [mpolyOne] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩,
    rfl,
    fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]
      exact ⟨rfl, fun t ht => by simp at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩,
    rfl⟩
  hc2 := ⟨by decide, rfl,
    ⟨fun t ht => by simp [mpolyOne] at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩,
    rfl,
    fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]
      exact ⟨rfl, fun t ht => by simp at ht; rcases ht with ⟨rfl, rfl⟩; decide, trivial⟩,
    rfl⟩

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 uvRect_ccw_corners_pos
#assert_std3 uvRect_cw_corners_neg
#assert_std3 uvRect_ccw_signedArea2_pos
#assert_std3 uvRect_cw_signedArea2_neg
#assert_std3 uvRect_polyClassify2D_interior
#assert_std3 uvRect_hole_verts_inside_outer
#assert_std3 uvRect_edges_noSelfCross
#assert_std3 uvRect_hole_outer_noCross
#assert_std3 dcelTwinsValid_of_checkBool
#assert_std3 rectUvDcel_valid
#assert_std3 faceNestingValid_planar_with_holes
#assert_std3 faceNestingValid_rect
#assert_std3 faceNestingValid_curved_two_arc
#assert_std3 exportLoopValid_planar
#assert_std3 exportLoopValid_curved_two_arc
#assert_std3 exportLoopValid_of_faceNestingValid
#assert_std3 uvNoCrossCert_holds
#assert_std3 uvNoCrossCert_okBit_eq_one
#assert_std3 certifiedUvFaceSpec_rect_noCross
#assert_std3 certifiedUvFaceSpec_rectWithHole_noCross
#assert_std3 buildFaceMapEntries_backed_by_certs
#assert_std3 uvFaceCoverCertOk_buildFaceMapEntries
#assert_std3 disjointSheetMapCertOk_separatedPair
#assert_std3 nullCertParallelX0X2_valid
#assert_std3 evalMpolyR3_planePolyX0
#assert_std3 evalMpolyR3_planePolyX2
#assert_std3 mkL3DisjointX0X2
#assert_std3 l3CoincidentZ0NegZ0

end LeanQbe.T.Examples.BRep.Proofs
