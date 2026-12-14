/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic

/-!
# Pure Mathematical Reference Model for Phase-2 Rational Bézier, Pinch & Helix-Guard Certificates
  (`BRep/Ref/BezierCert.lean`)

Models exact integer/rational homogeneous geometric certificates for Phase-2 curved B-Rep
operations (`R03` `helix.zip`, `R05a` `SS-550` `gear90`, `R05b` degree-`(3,3)` rational helical
gear twist, `R06` `SS-315` cubic-Bézier lathe, and `R08` hourglass `r = 0` pinch):
* `RatCtrlPtModel`: homogeneous weighted integer control point `(wx, wy, wz, w)` representing
  rational 3D point `(wx / w, wy / w, wz / w)` with `w > 0`.
* `BezierBox3Model`: exact rational AABB `[xmin / scaleDen, xmax / scaleDen] × ...` with
  `scaleDen > 0`.
* `CtrlNetBoxGeom` / `CtrlNetBoxCertOk`: rational control-net enclosure inside `BezierBox3Model`
  (covering both cubic curves `n = 4` and degree-`(3,3)` tensor-product patches `n = 16`).
* `DeCasteljauMidGeom` / `DeCasteljauMidCertOk`: exact homogeneous midpoint evaluation at `t = 1/2`
  matching recursive 3-level de Casteljau subdivision and cubic Bernstein weights `[1, 3, 3, 1]/8`.
* `BezierC1JoinGeom` / `BezierC1JoinCertOk`: exact rational `C^0` endpoint closure and `G^1`
  positively collinear endpoint tangents `(w_2 W_3 - w_3 W_2)` and `(w_0 W_1 - w_1 W_0)`.
* `LatheProfileRegular` / `LatheProfilePinch`: exact 3-way `R08` hourglass radial classifier
  distinguishing valid endpoint poles (`i = 0`, `i = n - 1`) from interior `r = 0` pinches,
  while rejecting collapsed `n = 2` on-axis segments (`r_0 = r_1 = 0`) fail-closed.
  Multi-segment `R08` caller obligation: when two cubic segments meet at a shared waist vertex,
  callers MUST pass the concatenated control polygon or independently check `r > 0` at the join.
* `HelixGuardModel` / `IsTranscendentalHelix` / `IsAlgebraicAdmissible`: fail-closed `R03`
  constant-pitch circular helix gate separating transcendental helices from algebraic sweeps.

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Homogeneous Control Points, Rational Boxes & Helix Descriptors -/

/-- One 32-byte homogeneous weighted integer control point `(wx, wy, wz, w)` representing
rational 3D point `(wx / w, wy / w, wz / w)` when `w > 0`. -/
structure RatCtrlPtModel where
  wx : Int
  wy : Int
  wz : Int
  w  : Int
  deriving DecidableEq, Repr, Inhabited

/-- One 64-byte rational 3D AABB `[xmin/scaleDen, xmax/scaleDen] × ...`. -/
structure BezierBox3Model where
  xmin     : Int
  xmax     : Int
  ymin     : Int
  ymax     : Int
  zmin     : Int
  zmax     : Int
  scaleDen : Int
  pad      : Int
  deriving DecidableEq, Repr, Inhabited

/-- Discrete fail-closed `R03` helix descriptor for `brep_helix_check_rational_guard`. -/
structure HelixGuardModel where
  sweepNz    : Int
  pitchNz    : Int
  radiusPos  : Int
  constPitch : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact rational homogeneous point in `ℚ⁴` for de Casteljau subdivision. -/
structure HomogPtQ where
  wx : Rat
  wy : Rat
  wz : Rat
  w  : Rat
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Overflow-Safe Integer Bounds -/

/-- Positive homogeneous weight / scale-denominator bound `2^20 = 1048576`. -/
def bezierWeightBound : Int := 1048576

/-- Control-net & AABB coordinate bound `2^30 = 1073741824` (`2^30 * 2^20 = 2^50 << 2^63`). -/
def bezierCoordBound : Int := 1073741824

/-- Midpoint de Casteljau coordinate bound `2^20 = 1048576` (`8 * 2^20 * 2^20 = 2^43 << 2^63`). -/
def bezierMidCoordBound : Int := 1048576

/-- Rational `C^0`/`G^1` join coordinate/weight bound `2^14 = 16384`
(`3 * (2 * 2^28)^2 = 3 * 2^58 < 2^60 << 2^63`). -/
def bezierJoinBound : Int := 16384

/-- Positive weight guard `1 ≤ w ≤ 2^20`. -/
def inBezierWeight (w : Int) : Prop :=
  1 ≤ w ∧ w ≤ bezierWeightBound

/-- Control-net / AABB coordinate guard `|v| ≤ 2^30`. -/
def inBezierCoord (v : Int) : Prop :=
  -bezierCoordBound ≤ v ∧ v ≤ bezierCoordBound

/-- Midpoint de Casteljau coordinate guard `|v| ≤ 2^20`. -/
def inBezierMidCoord (v : Int) : Prop :=
  -bezierMidCoordBound ≤ v ∧ v ≤ bezierMidCoordBound

/-- Rational join weight guard `1 ≤ w ≤ 2^14`. -/
def inBezierJoinWeight (w : Int) : Prop :=
  1 ≤ w ∧ w ≤ bezierJoinBound

/-- Rational join coordinate guard `|v| ≤ 2^14`. -/
def inBezierJoinCoord (v : Int) : Prop :=
  -bezierJoinBound ≤ v ∧ v ≤ bezierJoinBound

/-- Non-negative lathe radial coordinate guard `0 ≤ r ≤ 2^30`. -/
def inLatheRadius (r : Int) : Prop :=
  0 ≤ r ∧ r ≤ bezierCoordBound

/-- Control point bounds for `brep_bezier_check_ctrl_net_box`. -/
def ratCtrlPtInBoxBound (p : RatCtrlPtModel) : Prop :=
  inBezierWeight p.w ∧
  inBezierCoord p.wx ∧ inBezierCoord p.wy ∧ inBezierCoord p.wz

/-- Box bounds for `brep_bezier_check_ctrl_net_box`. -/
def bezierBoxInBound (b : BezierBox3Model) : Prop :=
  inBezierWeight b.scaleDen ∧
  inBezierCoord b.xmin ∧ inBezierCoord b.xmax ∧
  inBezierCoord b.ymin ∧ inBezierCoord b.ymax ∧
  inBezierCoord b.zmin ∧ inBezierCoord b.zmax

/-- Control point bounds for `brep_bezier_check_de_casteljau_mid`. -/
def ratCtrlPtInMidBound (p : RatCtrlPtModel) : Prop :=
  inBezierWeight p.w ∧
  inBezierMidCoord p.wx ∧ inBezierMidCoord p.wy ∧ inBezierMidCoord p.wz

/-- Control point bounds for `brep_bezier_check_c1_join`. -/
def ratCtrlPtInJoinBound (p : RatCtrlPtModel) : Prop :=
  inBezierJoinWeight p.w ∧
  inBezierJoinCoord p.wx ∧ inBezierJoinCoord p.wy ∧ inBezierJoinCoord p.wz

/-! ## 3. Exact Rational Bézier Evaluation & Bernstein Bases -/

/-- Exact rational affine projection `(wx / w, wy / w, wz / w)` in `ℚ³`. -/
def ratCtrlPtAffine (p : RatCtrlPtModel) : Rat × Rat × Rat :=
  ((p.wx : Rat) / (p.w : Rat), (p.wy : Rat) / (p.w : Rat), (p.wz : Rat) / (p.w : Rat))

/-- Exact weighted rational sum `∑ B_i * v_i` over matching lists. -/
def bezierWeightedSum : List Int → List Rat → Rat
  | v :: vs, b :: bs => b * (v : Rat) + bezierWeightedSum vs bs
  | _, _             => 0

/-- Rational Bézier denominator `∑ B_i * w_i`. -/
def bezierDenom (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierWeightedSum (pts.map RatCtrlPtModel.w) bs

/-- Rational Bézier X-numerator `∑ B_i * wx_i`. -/
def bezierNumX (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierWeightedSum (pts.map RatCtrlPtModel.wx) bs

/-- Rational Bézier Y-numerator `∑ B_i * wy_i`. -/
def bezierNumY (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierWeightedSum (pts.map RatCtrlPtModel.wy) bs

/-- Rational Bézier Z-numerator `∑ B_i * wz_i`. -/
def bezierNumZ (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierWeightedSum (pts.map RatCtrlPtModel.wz) bs

/-- Rational Bézier curve/patch X-coordinate evaluation `(∑ B_i wx_i) / (∑ B_i w_i)`. -/
def bezierEvalX (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierNumX pts bs / bezierDenom pts bs

/-- Rational Bézier curve/patch Y-coordinate evaluation `(∑ B_i wy_i) / (∑ B_i w_i)`. -/
def bezierEvalY (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierNumY pts bs / bezierDenom pts bs

/-- Rational Bézier curve/patch Z-coordinate evaluation `(∑ B_i wz_i) / (∑ B_i w_i)`. -/
def bezierEvalZ (pts : List RatCtrlPtModel) (bs : List Rat) : Rat :=
  bezierNumZ pts bs / bezierDenom pts bs

/-- Rational Bézier curve/patch 3D evaluation in `ℚ³`. -/
def bezierEval3D (pts : List RatCtrlPtModel) (bs : List Rat) : Rat × Rat × Rat :=
  (bezierEvalX pts bs, bezierEvalY pts bs, bezierEvalZ pts bs)

/-- Linear Bernstein basis `[1 - t, t]` in `ℚ` (for 2-point linear meridian segments). -/
def linearBernstein (t : Rat) : List Rat :=
  [1 - t, t]

/-- Cubic Bernstein basis `[B_{3,0}(t), B_{3,1}(t), B_{3,2}(t), B_{3,3}(t)]` in `ℚ`. -/
def cubicBernstein (t : Rat) : List Rat :=
  let s : Rat := 1 - t
  [s * s * s, 3 * s * s * t, 3 * s * t * t, t * t * t]

/-- Tensor-product degree-`(3,3)` bicubic Bernstein basis (`16` weights) in `ℚ`. -/
def bicubicBernstein (u v : Rat) : List Rat :=
  (cubicBernstein u).flatMap fun bu => (cubicBernstein v).map fun bv => bu * bv

/-- Lift integer homogeneous control point into `ℚ⁴`. -/
def homogOfCtrl (p : RatCtrlPtModel) : HomogPtQ :=
  ⟨(p.wx : Rat), (p.wy : Rat), (p.wz : Rat), (p.w : Rat)⟩

/-- One homogeneous midpoint subdivision step `(a + b) / 2` in `ℚ⁴`. -/
def homogLerpHalf (a b : HomogPtQ) : HomogPtQ :=
  ⟨(a.wx + b.wx) / 2, (a.wy + b.wy) / 2, (a.wz + b.wz) / 2, (a.w + b.w) / 2⟩

/-- 3-level recursive homogeneous de Casteljau midpoint subdivision at `t = 1/2`. -/
def deCasteljauMidHomog (c0 c1 c2 c3 : RatCtrlPtModel) : HomogPtQ :=
  let p0 := homogOfCtrl c0
  let p1 := homogOfCtrl c1
  let p2 := homogOfCtrl c2
  let p3 := homogOfCtrl c3
  let q0 := homogLerpHalf p0 p1
  let q1 := homogLerpHalf p1 p2
  let q2 := homogLerpHalf p2 p3
  let r0 := homogLerpHalf q0 q1
  let r1 := homogLerpHalf q1 q2
  homogLerpHalf r0 r1

/-- Affine projection of `deCasteljauMidHomog` into `ℚ³`. -/
def deCasteljauMidAffine (c0 c1 c2 c3 : RatCtrlPtModel) : Rat × Rat × Rat :=
  let m := deCasteljauMidHomog c0 c1 c2 c3
  (m.wx / m.w, m.wy / m.w, m.wz / m.w)

/-- Exact integer homogeneous tangent direction `p.w * q - q.w * p` in `ℤ³`.
For a rational cubic Bézier curve, `C'(0) = (3 / c0.w^2) * homogTangentVec c0 c1` and
`C'(1) = (3 / c3.w^2) * homogTangentVec c2 c3`. -/
def homogTangentVec (p q : RatCtrlPtModel) : Int × Int × Int :=
  (p.w * q.wx - q.w * p.wx, p.w * q.wy - q.w * p.wy, p.w * q.wz - q.w * p.wz)

/-- Exact rational cubic endpoint derivative `C'(0) = 3 * (c1.w / c0.w) * (P1 - P0)` in `ℚ³`. -/
def cubicDerivStartQ (c0 c1 : RatCtrlPtModel) : Rat × Rat × Rat :=
  let (x0, y0, z0) := ratCtrlPtAffine c0
  let (x1, y1, z1) := ratCtrlPtAffine c1
  let k : Rat := 3 * ((c1.w : Rat) / (c0.w : Rat))
  (k * (x1 - x0), k * (y1 - y0), k * (z1 - z0))

/-- Exact rational cubic endpoint derivative `C'(1) = 3 * (c2.w / c3.w) * (P3 - P2)` in `ℚ³`. -/
def cubicDerivEndQ (c2 c3 : RatCtrlPtModel) : Rat × Rat × Rat :=
  let (x2, y2, z2) := ratCtrlPtAffine c2
  let (x3, y3, z3) := ratCtrlPtAffine c3
  let k : Rat := 3 * ((c2.w : Rat) / (c3.w : Rat))
  (k * (x3 - x2), k * (y3 - y2), k * (z3 - z2))

/-! ## 4. Exact Geometric & Certificate Predicates for All 5 Kernels -/

/-- Pure rational box containment for one homogeneous control point `p`. -/
def CtrlPtInBoxGeom (p : RatCtrlPtModel) (b : BezierBox3Model) : Prop :=
  0 < p.w ∧ 0 < b.scaleDen ∧
  b.xmin * p.w ≤ p.wx * b.scaleDen ∧ p.wx * b.scaleDen ≤ b.xmax * p.w ∧
  b.ymin * p.w ≤ p.wy * b.scaleDen ∧ p.wy * b.scaleDen ≤ b.ymax * p.w ∧
  b.zmin * p.w ≤ p.wz * b.scaleDen ∧ p.wz * b.scaleDen ≤ b.zmax * p.w

/-- Pure geometric control-net box enclosure predicate (any `n_pts > 0`). -/
def CtrlNetBoxGeom (pts : List RatCtrlPtModel) (b : BezierBox3Model) : Prop :=
  0 < pts.length ∧ 0 < b.scaleDen ∧
  b.xmin ≤ b.xmax ∧ b.ymin ≤ b.ymax ∧ b.zmin ≤ b.zmax ∧
  ∀ (i : Nat) (hi : i < pts.length), CtrlPtInBoxGeom (pts[i]'hi) b

/-- Bounded certificate predicate matching `brep_bezier_check_ctrl_net_box`. -/
def CtrlNetBoxCertOk (pts : List RatCtrlPtModel) (b : BezierBox3Model) : Prop :=
  0 < pts.length ∧
  bezierBoxInBound b ∧
  b.xmin ≤ b.xmax ∧ b.ymin ≤ b.ymax ∧ b.zmin ≤ b.zmax ∧
  ∀ (i : Nat) (hi : i < pts.length),
    ratCtrlPtInBoxBound (pts[i]'hi) ∧ CtrlPtInBoxGeom (pts[i]'hi) b

/-- Pure geometric rational cubic midpoint predicate matching `t = 1/2`. -/
def DeCasteljauMidGeom (c0 c1 c2 c3 midPt : RatCtrlPtModel) : Prop :=
  0 < c0.w ∧ 0 < c1.w ∧ 0 < c2.w ∧ 0 < c3.w ∧ 0 < midPt.w ∧
  let wSum := c0.w + 3 * c1.w + 3 * c2.w + c3.w
  midPt.wx * wSum = (c0.wx + 3 * c1.wx + 3 * c2.wx + c3.wx) * midPt.w ∧
  midPt.wy * wSum = (c0.wy + 3 * c1.wy + 3 * c2.wy + c3.wy) * midPt.w ∧
  midPt.wz * wSum = (c0.wz + 3 * c1.wz + 3 * c2.wz + c3.wz) * midPt.w

/-- Bounded certificate predicate matching `brep_bezier_check_de_casteljau_mid`. -/
def DeCasteljauMidCertOk (c0 c1 c2 c3 midPt : RatCtrlPtModel) : Prop :=
  ratCtrlPtInMidBound c0 ∧ ratCtrlPtInMidBound c1 ∧
  ratCtrlPtInMidBound c2 ∧ ratCtrlPtInMidBound c3 ∧
  ratCtrlPtInMidBound midPt ∧
  DeCasteljauMidGeom c0 c1 c2 c3 midPt

/-- Pure geometric rational `C^0` closure + `G^1` positive tangent collinearity at join. -/
def BezierC1JoinGeom (a2 a3 b0 b1 : RatCtrlPtModel) : Prop :=
  0 < a2.w ∧ 0 < a3.w ∧ 0 < b0.w ∧ 0 < b1.w ∧
  a3.wx * b0.w = b0.wx * a3.w ∧
  a3.wy * b0.w = b0.wy * a3.w ∧
  a3.wz * b0.w = b0.wz * a3.w ∧
  let (tax, tay, taz) := homogTangentVec a2 a3
  let (tbx, tby, tbz) := homogTangentVec b0 b1
  tay * tbz - taz * tby = 0 ∧
  taz * tbx - tax * tbz = 0 ∧
  tax * tby - tay * tbx = 0 ∧
  0 < tax * tbx + tay * tby + taz * tbz

/-- Bounded certificate predicate matching `brep_bezier_check_c1_join`. -/
def BezierC1JoinCertOk (a2 a3 b0 b1 : RatCtrlPtModel) : Prop :=
  ratCtrlPtInJoinBound a2 ∧ ratCtrlPtInJoinBound a3 ∧
  ratCtrlPtInJoinBound b0 ∧ ratCtrlPtInJoinBound b1 ∧
  BezierC1JoinGeom a2 a3 b0 b1

/-- Valid non-negative bounded lathe radial profile
(`n ≥ 2`, `1 ≤ w_i ≤ 2^20`, `0 ≤ wx_i ≤ 2^30`, and non-collapsed when `n = 2`: `r_0 > 0 ∨ r_1 > 0`).
Multi-segment `R08` caller obligation: two segments meeting at an `r = 0` hourglass waist MUST be
passed concatenated or have their shared join vertex checked `r > 0`. -/
def LatheProfileValid (pts : List RatCtrlPtModel) : Prop :=
  2 ≤ pts.length ∧
  (∀ (i : Nat) (hi : i < pts.length),
    inBezierWeight (pts[i]'hi).w ∧ inLatheRadius (pts[i]'hi).wx) ∧
  (pts.length = 2 → ∃ (i : Nat) (hi : i < pts.length), 0 < (pts[i]'hi).wx)

/-- Existence of an interior radial pinch (`0 < i < n - 1` with `wx_i = 0`). -/
def LatheProfileHasInteriorPinch (pts : List RatCtrlPtModel) : Prop :=
  ∃ (i : Nat) (hi : i < pts.length), 0 < i ∧ i + 1 < pts.length ∧ (pts[i]'hi).wx = 0

/-- Regular lathe profile predicate (return code `1`): valid weights/radii, zero interior pinch. -/
def LatheProfileRegular (pts : List RatCtrlPtModel) : Prop :=
  LatheProfileValid pts ∧
  ∀ (i : Nat) (hi : i < pts.length), 0 < i → i + 1 < pts.length → 0 < (pts[i]'hi).wx

/-- Pinch-detected lathe profile predicate (return code `2`):
valid weights/radii with an interior `r = 0` pinch. -/
def LatheProfilePinch (pts : List RatCtrlPtModel) : Prop :=
  LatheProfileValid pts ∧ LatheProfileHasInteriorPinch pts

/-- `R03` transcendental constant-pitch circular helix predicate (MUST fail closed with `0`). -/
def IsTranscendentalHelix (h : HelixGuardModel) : Prop :=
  h.sweepNz ≠ 0 ∧ h.pitchNz ≠ 0 ∧ h.radiusPos ≠ 0 ∧ h.constPitch ≠ 0

/-- `R03` algebraic admissible sweep/revolve/extrude/rational-twist predicate (returns `1`). -/
def IsAlgebraicAdmissible (h : HelixGuardModel) : Prop :=
  h.sweepNz = 0 ∨ h.pitchNz = 0 ∨ h.radiusPos = 0 ∨ h.constPitch = 0

end

end LeanQbe.T.Examples.BRep.Ref
