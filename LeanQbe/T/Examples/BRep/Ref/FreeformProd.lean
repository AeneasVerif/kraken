/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Reference Model for Track D `NativeBRepFreeformProd`
  (`BRep/Ref/FreeformProd.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`) for
the verified pure-GPR Freeform NURBS Producer:
1. Exact overflow-safe integer bounds, floor/ceil division, and scaled Bernstein polynomials.
2. Exact LP64 struct models (`FfpRatPt3`, `FfpRatPt2`, `FfpBox3`, `FfpFrame`, `FfpBezier2DSeg`,
   `FfpPatch`, `FfpExtrudeInModel`, `FfpLoftInModel`, `FfpPipeInModel`, `FfpEvalInModel`,
   `FfpEvalOutModel`).
3. Exact reference producers for `brep_ffp_extrude_bezier2d`, `brep_ffp_loft_ruled_and_cubic`,
   `brep_ffp_pipe_sweep_frames`, and `brep_ffp_eval_bezier_surf_box`.
4. `CReal³` rational Bézier surface evaluation, convex-hull AABB enclosure, corner/boundary
   interpolation, and `C⁰` / `C¹` watertight seam predicates.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Status Codes, Mode Tags, & Exact Overflow-Safe Bounds -/

def ffpStatusOk : Nat := 1
def ffpStatusErrCapacity : Nat := 5
def ffpStatusErrCertFail : Nat := 6
def ffpStatusErrFoldback : Nat := 7

def ffpOriginBound : Int := 1024
def ffpAxisBound : Int := 256
def ffpHeightBound : Int := 1024
def ffpProfCoordBound : Int := 16384
def ffpProfWeightMax : Int := 64
def ffpLoftCoordBound : Int := 1048576
def ffpLoftWeightMax : Int := 256
def ffpPatchCoordBound : Int := 1073741824
def ffpPatchWeightMax : Int := 1048576
def ffpCurvMax : Nat := 1048576
def ffpEvalDenMax : Nat := 32
def ffpMaxSegs : Nat := 256
def ffpMaxStations : Nat := 64
def ffpMaxLoopPts : Nat := 192

def ffpSegCubic : Nat := 0
def ffpSegLine : Nat := 1
def ffpModeRuled : Nat := 0
def ffpModeCubic : Nat := 1

def ffpSeamClosedU : Nat := 1
def ffpSeamC1VPrev : Nat := 2
def ffpSeamC1VNext : Nat := 4

def ffpInBound (v B : Int) : Prop := -B ≤ v ∧ v ≤ B
def ffpInPosBound (v B : Int) : Prop := 1 ≤ v ∧ v ≤ B

/-! ## 2. Exact Integer Arithmetic Helpers -/

/-- Exact integer floor division `⌊v / d⌋` for `d > 0`. -/
def ffpFloorDiv (v : Int) (d : Nat) : Int :=
  if 0 ≤ v then
    ((v.toNat / d : Nat) : Int)
  else
    -(((((-v).toNat + d - 1) / d : Nat) : Int))

/-- Exact integer ceiling division `⌈v / d⌉` for `d > 0`. -/
def ffpCeilDiv (v : Int) (d : Nat) : Int :=
  if 0 ≤ v then
    (((v.toNat + d - 1) / d : Nat) : Int)
  else
    -(((((-v).toNat) / d : Nat) : Int))

/-- Exact scaled Bernstein basis `C(deg, idx) * p^idx * (q - p)^(deg - idx)` (`1 ≤ deg ≤ 3`). -/
def ffpBernsteinScaled (deg idx p q : Nat) : Nat :=
  let r := q - p
  if deg = 1 then
    if idx = 0 then r else p
  else if deg = 2 then
    if idx = 0 then r * r
    else if idx = 1 then 2 * p * r
    else p * p
  else
    if idx = 0 then r * r * r
    else if idx = 1 then 3 * p * r * r
    else if idx = 2 then 3 * p * p * r
    else p * p * p

/-- Exact clamped uniform knot entry at slot `k ∈ [0, 7]` for degree `d ∈ {1, 2, 3}`. -/
def ffpClampedKnotAt (d k : Nat) : Nat :=
  let n := d + 1
  if n ≤ k ∧ k < 2 * n then 1 else 0

/-- Exact 8-element clamped uniform knot array `[0^{d+1}, 1^{d+1}, 0...]`. -/
def ffpClampedKnots (d : Nat) : List Nat :=
  (List.range 8).map (ffpClampedKnotAt d)

/-! ## 3. LP64 Struct Models -/

/-- 32-byte homogeneous 3D rational control point `BrepFfpRatPt3`. -/
structure FfpRatPt3 where
  wx : Int
  wy : Int
  wz : Int
  w  : Int
  deriving DecidableEq, Repr, Inhabited

/-- 32-byte homogeneous 2D rational profile point `BrepFfpRatPt2`. -/
structure FfpRatPt2 where
  wu  : Int
  wv  : Int
  w   : Int
  pad : Int
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte rational 3D AABB `BrepFfpBox3`. -/
structure FfpBox3 where
  xmin     : Int
  xmax     : Int
  ymin     : Int
  ymax     : Int
  zmin     : Int
  zmax     : Int
  scaleDen : Int
  pad      : Int
  deriving DecidableEq, Repr, Inhabited

/-- 112-byte right-handed scaled orthonormal 3D frame `BrepFfpFrame`. -/
structure FfpFrame where
  ox      : Int
  oy      : Int
  oz      : Int
  ux      : Int
  uy      : Int
  uz      : Int
  vx      : Int
  vy      : Int
  vz      : Int
  wx      : Int
  wy      : Int
  wz      : Int
  s       : Int
  curvNum : Int
  deriving DecidableEq, Repr, Inhabited

/-- 112-byte 2D rational cubic Bézier / line profile segment `BrepFfpBezier2DSeg`. -/
structure FfpBezier2DSeg where
  wu0     : Int
  wv0     : Int
  w0      : Int
  wu1     : Int
  wv1     : Int
  w1      : Int
  wu2     : Int
  wv2     : Int
  w2      : Int
  wu3     : Int
  wv3     : Int
  w3      : Int
  segKind : Nat
  pad     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 768-byte certified rational Bézier / clamped uniform B-spline patch `BrepFfpPatch`. -/
structure FfpPatch where
  degU      : Nat
  degV      : Nat
  patchId   : Nat
  nKnotsU   : Nat
  nKnotsV   : Nat
  seamFlags : Nat
  pad0      : Nat
  pad1      : Nat
  aabb      : FfpBox3
  knotsU    : List Nat
  knotsV    : List Nat
  ctrl      : List FfpRatPt3
  deriving DecidableEq, Repr, Inhabited

/-- 48-byte evaluation input `BrepFfpEvalIn`. -/
structure FfpEvalInModel where
  pu        : Nat
  qu        : Nat
  pv        : Nat
  qv        : Nat
  checkAabb : Nat
  pad       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 96-byte evaluation output `BrepFfpEvalOut`. -/
structure FfpEvalOutModel where
  pt           : FfpRatPt3
  computedAabb : FfpBox3
  deriving DecidableEq, Repr, Inhabited

/-! ## 4. Validity Predicates & Exact Reference Producers -/

/-- Right-handed scaled orthonormal 3D frame validity (`M^T M = s^2 I, det = +s^3`). -/
def FfpFrameOk (f : FfpFrame) : Prop :=
  ffpInPosBound f.s ffpAxisBound ∧
  ffpInBound f.ox ffpOriginBound ∧ ffpInBound f.oy ffpOriginBound ∧
  ffpInBound f.oz ffpOriginBound ∧
  ffpInBound f.ux ffpAxisBound ∧ ffpInBound f.uy ffpAxisBound ∧ ffpInBound f.uz ffpAxisBound ∧
  ffpInBound f.vx ffpAxisBound ∧ ffpInBound f.vy ffpAxisBound ∧ ffpInBound f.vz ffpAxisBound ∧
  ffpInBound f.wx ffpAxisBound ∧ ffpInBound f.wy ffpAxisBound ∧ ffpInBound f.wz ffpAxisBound ∧
  let s2 := f.s * f.s
  f.ux * f.ux + f.uy * f.uy + f.uz * f.uz = s2 ∧
  f.vx * f.vx + f.vy * f.vy + f.vz * f.vz = s2 ∧
  f.wx * f.wx + f.wy * f.wy + f.wz * f.wz = s2 ∧
  f.ux * f.vx + f.uy * f.vy + f.uz * f.vz = 0 ∧
  f.ux * f.wx + f.uy * f.wy + f.uz * f.wz = 0 ∧
  f.vx * f.wx + f.vy * f.wy + f.vz * f.wz = 0 ∧
  f.ux * (f.vy * f.wz - f.vz * f.wy) - f.uy * (f.vx * f.wz - f.vz * f.wx) +
    f.uz * (f.vx * f.wy - f.vy * f.wx) = s2 * f.s

/-- Active patch control-point validity (`1 ≤ w ≤ 2^20`, `|wx, wy, wz| ≤ 2^30`). -/
def FfpPatchPtValid (q : FfpRatPt3) : Prop :=
  ffpInPosBound q.w ffpPatchWeightMax ∧
  ffpInBound q.wx ffpPatchCoordBound ∧
  ffpInBound q.wy ffpPatchCoordBound ∧
  ffpInBound q.wz ffpPatchCoordBound

/-- Lookup `ctrl[i * 4 + j]` in a 16-entry `FfpPatch.ctrl` list. -/
def ffpCtrlAt (ctrl : List FfpRatPt3) (i j : Nat) : FfpRatPt3 :=
  ctrl.getD (i * 4 + j) default

/-- Active `(i, j)` grid pairs `0 ≤ i ≤ du, 0 ≤ j ≤ dv` in row-major order. -/
def ffpActivePairs (du dv : Nat) : List (Nat × Nat) :=
  (List.range (du + 1)).flatMap fun i => (List.range (dv + 1)).map fun j => (i, j)

/-- Active control points of a patch in row-major order. -/
def ffpActiveCtrls (p : FfpPatch) : List FfpRatPt3 :=
  (ffpActivePairs p.degU p.degV).map fun ij => ffpCtrlAt p.ctrl ij.1 ij.2

/-- Patch degree and active control-net validity. -/
def FfpPatchValid (p : FfpPatch) : Prop :=
  1 ≤ p.degU ∧ p.degU ≤ 3 ∧ 1 ≤ p.degV ∧ p.degV ≤ 3 ∧
  p.knotsU.length = 8 ∧ p.knotsV.length = 8 ∧ p.ctrl.length = 16 ∧
  ∀ i j, i ≤ p.degU → j ≤ p.degV → FfpPatchPtValid (ffpCtrlAt p.ctrl i j)

/-- Exact tight integer convex-hull AABB computed from a non-empty list of control points. -/
def ffpBoxOfCtrlsAux (pts : List FfpRatPt3) (acc : FfpBox3) : FfpBox3 :=
  match pts with
  | [] => acc
  | q :: rest =>
    let d := q.w.toNat
    let xlo := ffpFloorDiv q.wx d
    let xhi := ffpCeilDiv q.wx d
    let ylo := ffpFloorDiv q.wy d
    let yhi := ffpCeilDiv q.wy d
    let zlo := ffpFloorDiv q.wz d
    let zhi := ffpCeilDiv q.wz d
    ffpBoxOfCtrlsAux rest
      { xmin := min acc.xmin xlo, xmax := max acc.xmax xhi
        ymin := min acc.ymin ylo, ymax := max acc.ymax yhi
        zmin := min acc.zmin zlo, zmax := max acc.zmax zhi
        scaleDen := 1, pad := 0 }

/-- Exact tight integer convex-hull AABB (`scaleDen = 1`) for a patch's active control net. -/
def ffpComputePatchAabb (p : FfpPatch) : FfpBox3 :=
  match ffpActiveCtrls p with
  | [] =>
    { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1, pad := 0 }
  | q0 :: rest =>
    let d0 := q0.w.toNat
    let init : FfpBox3 :=
      { xmin := ffpFloorDiv q0.wx d0, xmax := ffpCeilDiv q0.wx d0
        ymin := ffpFloorDiv q0.wy d0, ymax := ffpCeilDiv q0.wy d0
        zmin := ffpFloorDiv q0.wz d0, zmax := ffpCeilDiv q0.wz d0
        scaleDen := 1, pad := 0 }
    ffpBoxOfCtrlsAux rest init

/-- Rational box bounds validity (`1 ≤ scaleDen ≤ 2^20`, `|xmin..zmax| ≤ 2^30`, `min ≤ max`). -/
def FfpBoxValid (b : FfpBox3) : Prop :=
  ffpInPosBound b.scaleDen ffpPatchWeightMax ∧
  ffpInBound b.xmin ffpPatchCoordBound ∧ ffpInBound b.xmax ffpPatchCoordBound ∧
  ffpInBound b.ymin ffpPatchCoordBound ∧ ffpInBound b.ymax ffpPatchCoordBound ∧
  ffpInBound b.zmin ffpPatchCoordBound ∧ ffpInBound b.zmax ffpPatchCoordBound ∧
  b.xmin ≤ b.xmax ∧ b.ymin ≤ b.ymax ∧ b.zmin ≤ b.zmax

/-- Exact integer cross-multiplied box containment of homogeneous point `q` in box `b`. -/
def FfpPtInBox (b : FfpBox3) (q : FfpRatPt3) : Prop :=
  b.xmin * q.w ≤ q.wx * b.scaleDen ∧ q.wx * b.scaleDen ≤ b.xmax * q.w ∧
  b.ymin * q.w ≤ q.wy * b.scaleDen ∧ q.wy * b.scaleDen ≤ b.ymax * q.w ∧
  b.zmin * q.w ≤ q.wz * b.scaleDen ∧ q.wz * b.scaleDen ≤ b.zmax * q.w

/-- Exact rational homogeneous Bernstein surface evaluation at `(pu/qu, pv/qv)`. -/
noncomputable def ffpEvalPatchPt (p : FfpPatch) (pu qu pv qv : Nat) : FfpRatPt3 :=
  (ffpActivePairs p.degU p.degV).foldl (fun acc ij =>
    let q := ffpCtrlAt p.ctrl ij.1 ij.2
    let bb : Int := ((ffpBernsteinScaled p.degU ij.1 pu qu *
      ffpBernsteinScaled p.degV ij.2 pv qv : Nat) : Int)
    { wx := acc.wx + bb * q.wx
      wy := acc.wy + bb * q.wy
      wz := acc.wz + bb * q.wz
      w  := acc.w  + bb * q.w })
    { wx := 0, wy := 0, wz := 0, w := 0 }

/-- Validity of `brep_ffp_eval_bezier_surf_box` inputs. -/
def FfpEvalOk (p : FfpPatch) (inp : FfpEvalInModel) : Prop :=
  FfpPatchValid p ∧
  1 ≤ inp.qu ∧ inp.qu ≤ ffpEvalDenMax ∧ inp.pu ≤ inp.qu ∧
  1 ≤ inp.qv ∧ inp.qv ≤ ffpEvalDenMax ∧ inp.pv ≤ inp.qv ∧
  inp.checkAabb ≤ 1 ∧
  (inp.checkAabb ≠ 0 →
    FfpBoxValid p.aabb ∧
    ∀ i j, i ≤ p.degU → j ≤ p.degV → FfpPtInBox p.aabb (ffpCtrlAt p.ctrl i j))

/-! ### 4a. Extrude Reference Model (`brep_ffp_extrude_bezier2d`) -/

/-- Valid 2D cubic/line segment bounds. -/
def FfpBezier2DSegValid (seg : FfpBezier2DSeg) : Prop :=
  seg.segKind ≤ ffpSegLine ∧
  ffpInPosBound seg.w0 ffpProfWeightMax ∧ ffpInPosBound seg.w1 ffpProfWeightMax ∧
  ffpInPosBound seg.w2 ffpProfWeightMax ∧ ffpInPosBound seg.w3 ffpProfWeightMax ∧
  ffpInBound seg.wu0 ffpProfCoordBound ∧ ffpInBound seg.wv0 ffpProfCoordBound ∧
  ffpInBound seg.wu1 ffpProfCoordBound ∧ ffpInBound seg.wv1 ffpProfCoordBound ∧
  ffpInBound seg.wu2 ffpProfCoordBound ∧ ffpInBound seg.wv2 ffpProfCoordBound ∧
  ffpInBound seg.wu3 ffpProfCoordBound ∧ ffpInBound seg.wv3 ffpProfCoordBound

/-- Closed-loop matching `P3_i = P0_{(i+1) mod n}` across all segments. -/
def FfpBezier2DLoopClosed (segs : List FfpBezier2DSeg) : Prop :=
  ∀ (i : Nat) (hi : i < segs.length),
    let nxt := if i + 1 < segs.length then i + 1 else 0
    have hn : nxt < segs.length := by
      dsimp only [nxt]; split
      · assumption
      · exact Nat.zero_lt_of_lt hi
    (segs[i]'hi).wu3 = (segs[nxt]'hn).wu0 ∧
    (segs[i]'hi).wv3 = (segs[nxt]'hn).wv0 ∧
    (segs[i]'hi).w3  = (segs[nxt]'hn).w0

/-- Extrude input validity (without buffer capacity). -/
def FfpExtrudeValid (wp : FfpFrame) (segs : List FfpBezier2DSeg) (h : Int) : Prop :=
  FfpFrameOk wp ∧
  1 ≤ segs.length ∧ segs.length ≤ ffpMaxSegs ∧
  h ≠ 0 ∧ ffpInBound h ffpHeightBound ∧
  (∀ seg ∈ segs, FfpBezier2DSegValid seg) ∧
  FfpBezier2DLoopClosed segs

/-- Map one 3x-scaled 2D homogeneous point `(bu, bv, bw)` onto `wp` at bottom (`top = false`) or
top (`top = true`, shifted by `h * (W / s)`). -/
def ffpExtrudeMapPt (wp : FfpFrame) (h bu bv bw : Int) (top : Bool) : FfpRatPt3 :=
  let qw := wp.s * bw
  let qx := qw * wp.ox + bu * wp.ux + bv * wp.vx
  let qy := qw * wp.oy + bu * wp.uy + bv * wp.vy
  let qz := qw * wp.oz + bu * wp.uz + bv * wp.vz
  if top then
    { wx := qx + bw * h * wp.wx
      wy := qy + bw * h * wp.wy
      wz := qz + bw * h * wp.wz
      w  := qw }
  else
    { wx := qx, wy := qy, wz := qz, w := qw }

/-- 3x-scaled cubic 2D control point `i ∈ {0,1,2,3}` (with automatic degree-3 line elevation). -/
def ffpExtrudeSeg2DAt (seg : FfpBezier2DSeg) (i : Nat) : Int × Int × Int :=
  if i = 0 then (3 * seg.wu0, 3 * seg.wv0, 3 * seg.w0)
  else if i = 3 then (3 * seg.wu3, 3 * seg.wv3, 3 * seg.w3)
  else if seg.segKind = ffpSegLine then
    if i = 1 then (2 * seg.wu0 + seg.wu3, 2 * seg.wv0 + seg.wv3, 2 * seg.w0 + seg.w3)
    else (seg.wu0 + 2 * seg.wu3, seg.wv0 + 2 * seg.wv3, seg.w0 + 2 * seg.w3)
  else
    if i = 1 then (3 * seg.wu1, 3 * seg.wv1, 3 * seg.w1)
    else (3 * seg.wu2, 3 * seg.wv2, 3 * seg.w2)

/-- Exact degree-`(3, 1)` extruded rational Bézier patch for segment `seg` at index `pid`. -/
def ffpExtrudeSegPatch (wp : FfpFrame) (h : Int) (seg : FfpBezier2DSeg) (pid : Nat) : FfpPatch :=
  let ctrl : List FfpRatPt3 := (List.range 16).map fun c =>
    let i := c / 4
    let j := c % 4
    if j ≤ 1 then
      let (bu, bv, bw) := ffpExtrudeSeg2DAt seg i
      ffpExtrudeMapPt wp h bu bv bw (j = 1)
    else
      { wx := 0, wy := 0, wz := 0, w := 0 }
  let raw : FfpPatch :=
    { degU := 3, degV := 1, patchId := pid, nKnotsU := 8, nKnotsV := 4
      seamFlags := ffpSeamClosedU, pad0 := 0, pad1 := 0
      aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
                scaleDen := 1, pad := 0 }
      knotsU := ffpClampedKnots 3, knotsV := ffpClampedKnots 1, ctrl := ctrl }
  { raw with aabb := ffpComputePatchAabb raw }

/-- Full list of extruded patches for a closed 2D profile. -/
def ffpExtrudePatches (wp : FfpFrame) (h : Int) (segs : List FfpBezier2DSeg) : List FfpPatch :=
  (List.range segs.length).map fun i => ffpExtrudeSegPatch wp h (segs.getD i default) i

/-! ### 4b. Loft Reference Model (`brep_ffp_loft_ruled_and_cubic`) -/

/-- Valid loft station input point (`1 ≤ w ≤ 256`, `|wx, wy, wz| ≤ 2^20`). -/
def FfpLoftPtValid (q : FfpRatPt3) : Prop :=
  ffpInPosBound q.w ffpLoftWeightMax ∧
  ffpInBound q.wx ffpLoftCoordBound ∧
  ffpInBound q.wy ffpLoftCoordBound ∧
  ffpInBound q.wz ffpLoftCoordBound

/-- Exact Catmull-Rom 6x-scaled cubic column (`j ∈ {0,1,2,3}`) from `(qm, q0, q1, q2)`. -/
def ffpCatmullPt (qm q0 q1 q2 : FfpRatPt3) (j : Nat) : FfpRatPt3 :=
  if j = 0 then { wx := 6 * q0.wx, wy := 6 * q0.wy, wz := 6 * q0.wz, w := 6 * q0.w }
  else if j = 1 then
    { wx := 6 * q0.wx + q1.wx - qm.wx, wy := 6 * q0.wy + q1.wy - qm.wy
      wz := 6 * q0.wz + q1.wz - qm.wz, w := 6 * q0.w + q1.w - qm.w }
  else if j = 2 then
    { wx := 6 * q1.wx + q0.wx - q2.wx, wy := 6 * q1.wy + q0.wy - q2.wy
      wz := 6 * q1.wz + q0.wz - q2.wz, w := 6 * q1.w + q0.w - q2.w }
  else { wx := 6 * q1.wx, wy := 6 * q1.wy, wz := 6 * q1.wz, w := 6 * q1.w }

/-- Exact column entry `(mode = 0` ruled or `mode = 1` Catmull-Rom`)` at span `k`, point `ptIdx`. -/
def ffpLoftColEntry (stations : List FfpRatPt3) (m nPts mode k ptIdx j : Nat) : FfpRatPt3 :=
  let q0 := stations.getD (k * nPts + ptIdx) default
  let q1 := stations.getD ((k + 1) * nPts + ptIdx) default
  if mode = ffpModeRuled then
    if j = 0 then q0
    else if j = 1 then q1
    else { wx := 0, wy := 0, wz := 0, w := 0 }
  else
    let km := if 0 < k then k - 1 else 0
    let kp2 := if k + 2 < m then k + 2 else m - 1
    let qm := stations.getD (km * nPts + ptIdx) default
    let q2 := stations.getD (kp2 * nPts + ptIdx) default
    ffpCatmullPt qm q0 q1 q2 j

/-- Number of `u`-segments per station loop (`nPts` if `du = 1`, `nPts / 3` if `du = 3`). -/
def ffpLoopSegCount (nPts du : Nat) : Nat :=
  if du = 3 then nPts / 3 else nPts

/-- Exact seam flags for span `k` of `m` stations in mode `mode`. -/
def ffpSpanSeamFlags (m mode k : Nat) : Nat :=
  if mode = ffpModeCubic then
    let f0 := ffpSeamClosedU
    let f1 := if 0 < k then f0 ||| ffpSeamC1VPrev else f0
    if k + 2 < m then f1 ||| ffpSeamC1VNext else f1
  else ffpSeamClosedU

/-- Exact loft patch for span `k` (`0 ≤ k < m - 1`) and loop segment `sIdx`. -/
def ffpLoftPatch (stations : List FfpRatPt3) (m nPts du mode k sIdx : Nat) : FfpPatch :=
  let nSegs := ffpLoopSegCount nPts du
  let pid := k * nSegs + sIdx
  let dv := if mode = ffpModeCubic then 3 else 1
  let ctrl : List FfpRatPt3 := (List.range 16).map fun c =>
    let a := c / 4
    let j := c % 4
    if a ≤ du ∧ j ≤ dv then
      let rawIdx := sIdx * du + a
      let ptIdx := if rawIdx < nPts then rawIdx else rawIdx - nPts
      ffpLoftColEntry stations m nPts mode k ptIdx j
    else { wx := 0, wy := 0, wz := 0, w := 0 }
  let raw : FfpPatch :=
    { degU := du, degV := dv, patchId := pid
      nKnotsU := 2 * (du + 1), nKnotsV := 2 * (dv + 1)
      seamFlags := ffpSpanSeamFlags m mode k, pad0 := 0, pad1 := 0
      aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
                scaleDen := 1, pad := 0 }
      knotsU := ffpClampedKnots du, knotsV := ffpClampedKnots dv, ctrl := ctrl }
  { raw with aabb := ffpComputePatchAabb raw }

/-- Full list of produced loft patches. -/
def ffpLoftPatches (stations : List FfpRatPt3) (m nPts du mode : Nat) : List FfpPatch :=
  let nSegs := ffpLoopSegCount nPts du
  (List.range (m - 1)).flatMap fun k =>
    (List.range nSegs).map fun sIdx => ffpLoftPatch stations m nPts du mode k sIdx

/-- Loft input validity (all points valid + Catmull-Rom interior weights strictly positive). -/
def FfpLoftValid (stations : List FfpRatPt3) (m nPts du mode : Nat) : Prop :=
  2 ≤ m ∧ m ≤ ffpMaxStations ∧ (du = 1 ∨ du = 3) ∧ mode ≤ ffpModeCubic ∧
  3 ≤ nPts ∧ nPts ≤ ffpMaxLoopPts ∧ (du = 3 → nPts % 3 = 0) ∧
  stations.length = m * nPts ∧
  (∀ q ∈ stations, FfpLoftPtValid q) ∧
  (mode = ffpModeCubic →
    ∀ k ptIdx, k + 1 < m → ptIdx < nPts →
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < m then k + 2 else m - 1
      let w0 := (stations.getD (k * nPts + ptIdx) default).w
      let w1 := (stations.getD ((k + 1) * nPts + ptIdx) default).w
      let wm := (stations.getD (km * nPts + ptIdx) default).w
      let w2 := (stations.getD (kp2 * nPts + ptIdx) default).w
      1 ≤ 6 * w0 + w1 - wm ∧ 1 ≤ 6 * w1 + w0 - w2)

/-! ### 4c. Pipe Sweep Reference Model (`brep_ffp_pipe_sweep_frames`) -/

/-- Valid 2D pipe profile control point (`1 ≤ w ≤ 64`, `|wu, wv| ≤ 16384`). -/
def FfpPipeProfPtValid (p : FfpRatPt2) : Prop :=
  ffpInPosBound p.w ffpProfWeightMax ∧
  ffpInBound p.wu ffpProfCoordBound ∧ ffpInBound p.wv ffpProfCoordBound

/-- Map 2D profile point `pr` into orthonormal Bishop section frame `fr`. -/
def ffpPipeRingPt (fr : FfpFrame) (pr : FfpRatPt2) : FfpRatPt3 :=
  let w0 := fr.s * pr.w
  { wx := w0 * fr.ox + pr.wu * fr.ux + pr.wv * fr.vx
    wy := w0 * fr.oy + pr.wu * fr.uy + pr.wv * fr.vy
    wz := w0 * fr.oz + pr.wu * fr.uz + pr.wv * fr.vz
    w  := w0 }

/-- Flattened `m * nPts` swept ring station points derived from `frames` and `profile`. -/
def ffpPipeStations (frames : List FfpFrame) (profile : List FfpRatPt2) : List FfpRatPt3 :=
  frames.flatMap fun fr => profile.map fun pr => ffpPipeRingPt fr pr

/-- Exact non-foldback elbow clearance: `(wu^2 + wv^2) * curvNum^2 < w^2 * curvDen^2`. -/
def FfpPipeNoFoldback (frames : List FfpFrame) (profile : List FfpRatPt2) (curvDen : Nat) : Prop :=
  ∀ fr ∈ frames, ∀ pr ∈ profile,
    (pr.wu * pr.wu + pr.wv * pr.wv) * (fr.curvNum * fr.curvNum) <
      (pr.w * pr.w) * ((curvDen : Int) * (curvDen : Int))

/-- Exact pipe patch at span `k` and segment `sIdx` (identical to lofting `ffpPipeStations`!). -/
def ffpPipePatch (frames : List FfpFrame) (profile : List FfpRatPt2) (du mode k sIdx : Nat) :
    FfpPatch :=
  ffpLoftPatch (ffpPipeStations frames profile) frames.length profile.length du mode k sIdx

/-- Full list of swept pipe patches. -/
def ffpPipePatches (frames : List FfpFrame) (profile : List FfpRatPt2) (du mode : Nat) :
    List FfpPatch :=
  ffpLoftPatches (ffpPipeStations frames profile) frames.length profile.length du mode

/-- Pipe sweep input validity (frames orthonormal + profile valid + non-foldback + cubic weights).
-/
def FfpPipeValid (frames : List FfpFrame) (profile : List FfpRatPt2)
    (du curvDen mode : Nat) : Prop :=
  2 ≤ frames.length ∧ frames.length ≤ ffpMaxStations ∧
  (du = 1 ∨ du = 3) ∧ mode ≤ ffpModeCubic ∧
  1 ≤ curvDen ∧ curvDen ≤ ffpCurvMax ∧
  3 ≤ profile.length ∧ profile.length ≤ ffpMaxLoopPts ∧ (du = 3 → profile.length % 3 = 0) ∧
  (∀ fr ∈ frames, FfpFrameOk fr ∧ 0 ≤ fr.curvNum ∧ fr.curvNum ≤ (ffpCurvMax : Int)) ∧
  (∀ pr ∈ profile, FfpPipeProfPtValid pr) ∧
  FfpPipeNoFoldback frames profile curvDen ∧
  (mode = ffpModeCubic →
    ∀ k, k + 1 < frames.length →
      let km := if 0 < k then k - 1 else 0
      let kp2 := if k + 2 < frames.length then k + 2 else frames.length - 1
      let s0 := (frames.getD k default).s
      let s1 := (frames.getD (k + 1) default).s
      let sm := (frames.getD km default).s
      let s2 := (frames.getD kp2 default).s
      1 ≤ 6 * s0 + s1 - sm ∧ 1 ≤ 6 * s1 + s0 - s2)

/-! ## 5. `CReal³` Rational Bézier Evaluation, Convex Hull, & Watertight Seams -/

/-- Exact `CReal` Bernstein basis polynomial `B_{idx, deg}(t)` for `1 ≤ deg ≤ 3`. -/
noncomputable def ffpBernsteinReal (deg idx : Nat) (t : CReal) : CReal :=
  let r := (1 : CReal) - t
  if deg = 1 then
    if idx = 0 then r else t
  else if deg = 2 then
    if idx = 0 then r * r
    else if idx = 1 then CReal.ofRat 2 * t * r
    else t * t
  else
    if idx = 0 then r * r * r
    else if idx = 1 then CReal.ofRat 3 * t * r * r
    else if idx = 2 then CReal.ofRat 3 * t * t * r
    else t * t * t

/-- Homogeneous 3D rational point `(wx/w, wy/w, wz/w)` in `CReal³`. -/
noncomputable def ffpRatPt3ToReal (q : FfpRatPt3) : Pt3 :=
  let wR := CReal.ofRat (q.w : Rat)
  (CReal.ofRat (q.wx : Rat) / wR, CReal.ofRat (q.wy : Rat) / wR, CReal.ofRat (q.wz : Rat) / wR)

/-- Exact homogeneous tensor-product Bézier evaluation `(Hx, Hy, Hz, Hw)` in `CReal⁴`. -/
noncomputable def ffpEvalSurfHomReal (p : FfpPatch) (u v : CReal) :
    CReal × CReal × CReal × CReal :=
  (ffpActivePairs p.degU p.degV).foldl (fun acc ij =>
    let q := ffpCtrlAt p.ctrl ij.1 ij.2
    let b := ffpBernsteinReal p.degU ij.1 u * ffpBernsteinReal p.degV ij.2 v
    ( acc.1 + b * CReal.ofRat (q.wx : Rat)
    , acc.2.1 + b * CReal.ofRat (q.wy : Rat)
    , acc.2.2.1 + b * CReal.ofRat (q.wz : Rat)
    , acc.2.2.2 + b * CReal.ofRat (q.w : Rat) ))
    (0, 0, 0, 0)

/-- Exact rational Bézier surface point `S(u, v) = (Hx/Hw, Hy/Hw, Hz/Hw)` in `CReal³`. -/
noncomputable def ffpEvalSurfReal (p : FfpPatch) (u v : CReal) : Pt3 :=
  let h := ffpEvalSurfHomReal p u v
  (h.1 / h.2.2.2, h.2.1 / h.2.2.2, h.2.2.1 / h.2.2.2)

/-- Exact `CReal³` containment of `pt` inside rational AABB `b`. -/
noncomputable def FfpPtInBoxReal (b : FfpBox3) (pt : Pt3) : Prop :=
  let s := CReal.ofRat (b.scaleDen : Rat)
  CReal.ofRat (b.xmin : Rat) / s ≤ pt.1 ∧ pt.1 ≤ CReal.ofRat (b.xmax : Rat) / s ∧
  CReal.ofRat (b.ymin : Rat) / s ≤ pt.2.1 ∧ pt.2.1 ≤ CReal.ofRat (b.ymax : Rat) / s ∧
  CReal.ofRat (b.zmin : Rat) / s ≤ pt.2.2 ∧ pt.2.2 ≤ CReal.ofRat (b.zmax : Rat) / s

/-- Exact `u = 0` boundary control polygon `[ctrl(0, 0), ..., ctrl(0, dv)]`. -/
def ffpBoundaryU0 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degV + 1)).map fun j => ffpCtrlAt p.ctrl 0 j

/-- Exact `u = 1` boundary control polygon `[ctrl(du, 0), ..., ctrl(du, dv)]`. -/
def ffpBoundaryU1 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degV + 1)).map fun j => ffpCtrlAt p.ctrl p.degU j

/-- Exact `v = 0` boundary control polygon `[ctrl(0, 0), ..., ctrl(du, 0)]`. -/
def ffpBoundaryV0 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degU + 1)).map fun i => ffpCtrlAt p.ctrl i 0

/-- Exact `v = 1` boundary control polygon `[ctrl(0, dv), ..., ctrl(du, dv)]`. -/
def ffpBoundaryV1 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degU + 1)).map fun i => ffpCtrlAt p.ctrl i p.degV

/-- Exact `v`-tangent difference polygon at `v = 1` (`ctrl(i, 3) - ctrl(i, 2)`) for cubic seams. -/
def ffpTangentV1 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degU + 1)).map fun i =>
    let a := ffpCtrlAt p.ctrl i 3
    let b := ffpCtrlAt p.ctrl i 2
    { wx := a.wx - b.wx, wy := a.wy - b.wy, wz := a.wz - b.wz, w := a.w - b.w }

/-- Exact `v`-tangent difference polygon at `v = 0` (`ctrl(i, 1) - ctrl(i, 0)`) for cubic seams. -/
def ffpTangentV0 (p : FfpPatch) : List FfpRatPt3 :=
  (List.range (p.degU + 1)).map fun i =>
    let a := ffpCtrlAt p.ctrl i 1
    let b := ffpCtrlAt p.ctrl i 0
    { wx := a.wx - b.wx, wy := a.wy - b.wy, wz := a.wz - b.wz, w := a.w - b.w }

end

end LeanQbe.T.Examples.BRep.Ref
