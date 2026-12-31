/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Reference Models & `CReal³` Evaluators for `NativeBRepHelixSweep`
  (`BRep/Ref/HelixSweep.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems, `0` C0/Spec/Proof imports)
for the Verified Helical & Twist Sweeps Engine:
* Exact integer models mirroring every LP64 C0 struct in `brep_hxs_types.h`
* Exact deterministic reference constructors (`hxsGenQuarterArc`, `hxsSweepThreadPatch`,
  `hxsTwistExtrudePatch`, `hxsEvalAssemblyCert`)
* Exact `CReal³` evaluators for rational cubic Bézier helical rails (`hxsEvalCubicReal`),
  degree-`(3, 2)` rational helical thread/coil-spring patches (`hxsEvalThreadPatchReal`),
  and degree-`(2, 1)` rational `SO(2)` twist-extruded patches (`hxsEvalTwistPatchReal`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Integer Data Models (1-for-1 LP64 Struct Mirrors) -/

def hxsInI64 (x : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int)

def hxsInCoordBound (x : Int) : Prop :=
  (-16384 : Int) ≤ x ∧ x ≤ 16384

def hxsInAxisBound (x : Int) : Prop :=
  (-1024 : Int) ≤ x ∧ x ≤ 1024

def hxsInPtBound (x : Int) : Prop :=
  (-137438953472 : Int) ≤ x ∧ x ≤ 137438953472

def hxsInAabbBound (x : Int) : Prop :=
  (-17592186044416 : Int) ≤ x ∧ x ≤ 17592186044416

structure HxsFrameModel where
  ox : Int
  oy : Int
  oz : Int
  ux : Int
  uy : Int
  uz : Int
  vx : Int
  vy : Int
  vz : Int
  wx : Int
  wy : Int
  wz : Int
  frameScale : Int
  deriving DecidableEq, Repr

structure HxsSpecModel where
  frame : HxsFrameModel
  radius : Int
  pitch : Int
  nQuarters : Int
  handedness : Int
  profileRMin : Int
  profileRMax : Int
  profileZHeight : Int
  deriving DecidableEq, Repr

structure HxsCertModel where
  rInner : Int
  rOuter : Int
  pitchClearance : Int
  totalAxial4 : Int
  deriving DecidableEq, Repr

structure HxsCtrlPtModel where
  wx : Int
  wy : Int
  wz : Int
  w : Int
  deriving DecidableEq, Repr

structure HxsBox3Model where
  xmin : Int
  xmax : Int
  ymin : Int
  ymax : Int
  zmin : Int
  zmax : Int
  scaleDen : Int
  deriving DecidableEq, Repr

structure HxsQuarterArcModel where
  pts : List HxsCtrlPtModel
  aabb : HxsBox3Model
  quarterIdx : Int
  zStart4 : Int
  zEnd4 : Int
  deriving DecidableEq, Repr

structure HxsProfileModel where
  profileKind : Nat
  wr0 : Int
  wz0 : Int
  wp0 : Int
  wr1 : Int
  wz1 : Int
  wp1 : Int
  wr2 : Int
  wz2 : Int
  wp2 : Int
  deriving DecidableEq, Repr

structure HxsThreadPatchModel where
  pts : List HxsCtrlPtModel
  aabb : HxsBox3Model
  quarterIdx : Int
  zStart48 : Int
  zMin48 : Int
  zMax48 : Int
  pitchClearance48 : Int
  deriving DecidableEq, Repr

structure HxsTwistSpecModel where
  frame : HxsFrameModel
  zBase : Int
  height : Int
  twistNum : Int
  twistDen : Int
  deriving DecidableEq, Repr

structure HxsSeg2Model where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int
  deriving DecidableEq, Repr

structure HxsTwistPatchModel where
  pts : List HxsCtrlPtModel
  aabb : HxsBox3Model
  r0Sq : Int
  r1Sq : Int
  zTop : Int
  deriving DecidableEq, Repr

structure HxsAssemblyCertModel where
  globalAabb : HxsBox3Model
  nPatches : Nat
  nSeamsOk : Nat
  nTurnGapsOk : Nat
  deriving DecidableEq, Repr

/-! ## 2. Exact Validation Predicates -/

def HxsFrameValid (f : HxsFrameModel) : Prop :=
  (1 : Int) ≤ f.frameScale ∧ f.frameScale ≤ 1024 ∧
  hxsInCoordBound f.ox ∧ hxsInCoordBound f.oy ∧ hxsInCoordBound f.oz ∧
  hxsInAxisBound f.ux ∧ hxsInAxisBound f.uy ∧ hxsInAxisBound f.uz ∧
  hxsInAxisBound f.vx ∧ hxsInAxisBound f.vy ∧ hxsInAxisBound f.vz ∧
  hxsInAxisBound f.wx ∧ hxsInAxisBound f.wy ∧ hxsInAxisBound f.wz ∧
  f.ux * f.ux + f.uy * f.uy + f.uz * f.uz = f.frameScale * f.frameScale ∧
  f.vx * f.vx + f.vy * f.vy + f.vz * f.vz = f.frameScale * f.frameScale ∧
  f.wx * f.wx + f.wy * f.wy + f.wz * f.wz = f.frameScale * f.frameScale ∧
  f.ux * f.vx + f.uy * f.vy + f.uz * f.vz = 0 ∧
  f.vx * f.wx + f.vy * f.wy + f.vz * f.wz = 0 ∧
  f.wx * f.ux + f.wy * f.uy + f.wz * f.uz = 0 ∧
  (f.uy * f.vz - f.uz * f.vy) * f.wx + (f.uz * f.vx - f.ux * f.vz) * f.wy +
    (f.ux * f.vy - f.uy * f.vx) * f.wz = f.frameScale * f.frameScale * f.frameScale

def HxsSpecValid (s : HxsSpecModel) : Prop :=
  HxsFrameValid s.frame ∧
  (1 : Int) ≤ s.radius ∧ s.radius ≤ 16384 ∧
  (1 : Int) ≤ s.pitch ∧ s.pitch ≤ 16384 ∧
  (1 : Int) ≤ s.nQuarters ∧ s.nQuarters ≤ 128 ∧
  (s.handedness = 1 ∨ s.handedness = -1) ∧
  (0 : Int) ≤ s.profileRMin ∧ s.profileRMin ≤ 16384 ∧
  (0 : Int) ≤ s.profileRMax ∧ s.profileRMax ≤ 16384 ∧
  s.profileRMin < s.radius ∧
  (0 : Int) ≤ s.profileZHeight ∧ s.profileZHeight ≤ 16384 ∧
  s.profileZHeight < s.pitch

def HxsWpValid (wp : Int) : Prop :=
  wp = 1 ∨ wp = 2 ∨ wp = 3 ∨ wp = 4 ∨ wp = 6

def HxsProfPtValid (s : HxsSpecModel) (wr wz wp : Int) : Prop :=
  HxsWpValid wp ∧
  (s.radius - s.profileRMin) * wp ≤ wr ∧ wr ≤ (s.radius + s.profileRMax) * wp ∧
  0 ≤ wz ∧ wz ≤ s.profileZHeight * wp

def HxsProfileValid (s : HxsSpecModel) (p : HxsProfileModel) : Prop :=
  (p.profileKind = 0 ∧ p.wp0 = 1 ∧ p.wp2 = 1 ∧
    HxsProfPtValid s p.wr0 p.wz0 1 ∧ HxsProfPtValid s p.wr2 p.wz2 1) ∨
  (p.profileKind = 1 ∧
    HxsProfPtValid s p.wr0 p.wz0 p.wp0 ∧
    HxsProfPtValid s p.wr1 p.wz1 p.wp1 ∧
    HxsProfPtValid s p.wr2 p.wz2 p.wp2)

def HxsTwistSpecValid (t : HxsTwistSpecModel) : Prop :=
  HxsFrameValid t.frame ∧
  hxsInCoordBound t.zBase ∧
  (1 : Int) ≤ t.height ∧ t.height ≤ 16384 ∧
  (1 : Int) ≤ t.twistDen ∧ t.twistDen ≤ 16 ∧
  -t.twistDen ≤ t.twistNum ∧ t.twistNum ≤ t.twistDen

def HxsSeg2Valid (g : HxsSeg2Model) : Prop :=
  hxsInCoordBound g.x0 ∧ hxsInCoordBound g.y0 ∧
  hxsInCoordBound g.x1 ∧ hxsInCoordBound g.y1

def HxsCtrlPtInBox (pt : HxsCtrlPtModel) (b : HxsBox3Model) : Prop :=
  (1 : Int) ≤ pt.w ∧ pt.w ≤ 147456 ∧
  hxsInPtBound pt.wx ∧ hxsInPtBound pt.wy ∧ hxsInPtBound pt.wz ∧
  b.xmin * pt.w ≤ pt.wx * b.scaleDen ∧ pt.wx * b.scaleDen ≤ b.xmax * pt.w ∧
  b.ymin * pt.w ≤ pt.wy * b.scaleDen ∧ pt.wy * b.scaleDen ≤ b.ymax * pt.w ∧
  b.zmin * pt.w ≤ pt.wz * b.scaleDen ∧ pt.wz * b.scaleDen ≤ b.zmax * pt.w

def HxsPatchAabbValid (p : HxsThreadPatchModel) (scale0 : Int) : Prop :=
  p.pts.length = 12 ∧
  p.aabb.scaleDen = scale0 ∧
  hxsInAabbBound p.aabb.xmin ∧ hxsInAabbBound p.aabb.xmax ∧
  hxsInAabbBound p.aabb.ymin ∧ hxsInAabbBound p.aabb.ymax ∧
  hxsInAabbBound p.aabb.zmin ∧ hxsInAabbBound p.aabb.zmax ∧
  p.aabb.xmin ≤ p.aabb.xmax ∧ p.aabb.ymin ≤ p.aabb.ymax ∧ p.aabb.zmin ≤ p.aabb.zmax ∧
  ∀ (k : Nat) (hk : k < p.pts.length), HxsCtrlPtInBox (p.pts[k]'hk) p.aabb

def HxsSeamEq (a b : HxsThreadPatchModel) : Prop :=
  a.pts.length = 12 ∧ b.pts.length = 12 ∧
  ∀ j : Nat, j < 3 → a.pts[9 + j]? = b.pts[j]?

def HxsAssemblyValid (ps : List HxsThreadPatchModel) : Prop :=
  1 ≤ ps.length ∧ ps.length ≤ 128 ∧
  ∃ scale0 : Int,
    (1 : Int) ≤ scale0 ∧ scale0 ≤ 589824 ∧
    (∀ (q : Nat) (hq : q < ps.length), HxsPatchAabbValid (ps[q]'hq) scale0) ∧
    (∀ (q : Nat) (hq : q + 1 < ps.length),
      (ps[q]'(by omega)).zStart48 < (ps[q + 1]'hq).zStart48 ∧
      HxsSeamEq (ps[q]'(by omega)) (ps[q + 1]'hq)) ∧
    (∀ (q : Nat) (hq : q + 4 < ps.length),
      (ps[q]'(by omega)).zMax48 < (ps[q + 4]'hq).zMin48)

/-! ## 3. Exact Deterministic Reference Builders -/

def hxsCertOfSpec (s : HxsSpecModel) : HxsCertModel :=
  { rInner := s.radius - s.profileRMin
    rOuter := s.radius + s.profileRMax
    pitchClearance := s.pitch - s.profileZHeight
    totalAxial4 := s.nQuarters * s.pitch }

/-- Quarter-`q` orthogonal local axes `(A_q, B_q)` in `span(U, V)` with handedness `h ∈ {±1}`. -/
def hxsQuarterAxes (s : HxsSpecModel) (q : Nat) :
    (Int × Int × Int) × (Int × Int × Int) :=
  let ux := s.frame.ux; let uy := s.frame.uy; let uz := s.frame.uz
  let vhx := s.handedness * s.frame.vx
  let vhy := s.handedness * s.frame.vy
  let vhz := s.handedness * s.frame.vz
  match q % 4 with
  | 0 => ((ux, uy, uz), (vhx, vhy, vhz))
  | 1 => ((vhx, vhy, vhz), (-ux, -uy, -uz))
  | 2 => ((-ux, -uy, -uz), (-vhx, -vhy, -vhz))
  | _ => ((-vhx, -vhy, -vhz), (ux, uy, uz))

/-- Exact alternating cubic helical basis `(wk, xk, yk, tk)` for quarter `q` and `k ∈ {0..3}`. -/
def hxsCubicBasis (q k : Nat) : Int × Int × Int × Int :=
  if q % 2 == 0 then
    match k with
    | 0 => (3, 3, 0, 0)
    | 1 => (3, 3, 2, 1)
    | 2 => (4, 2, 4, 2)
    | _ => (6, 0, 6, 6)
  else
    match k with
    | 0 => (6, 6, 0, 0)
    | 1 => (4, 4, 2, 2)
    | 2 => (3, 2, 3, 2)
    | _ => (3, 0, 3, 3)

/-- Exact multiplier `12 / wk` for cubic helical basis weight `wk ∈ {3, 4, 6}`. -/
def hxsBasisMul12 (q k : Nat) : Int :=
  if q % 2 == 0 then
    match k with
    | 0 => 4
    | 1 => 4
    | 2 => 3
    | _ => 2
  else
    match k with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | _ => 4

/-- Exact multiplier `12 / wp` for profile weight `wp ∈ {1, 2, 3, 4, 6}`. -/
def hxsWpMul12 (wp : Int) : Int :=
  if wp == 1 then 12
  else if wp == 2 then 6
  else if wp == 3 then 4
  else if wp == 4 then 3
  else if wp == 6 then 2
  else 0

/-- Exact homogeneous control point for quarter `q`, cubic index `k`, and profile `(wr, wz, wp)`. -/
def hxsHelixPt (s : HxsSpecModel) (q k : Nat) (wr wz wp : Int) : HxsCtrlPtModel :=
  let ab := hxsQuarterAxes s q
  let ax := ab.1.1; let ay := ab.1.2.1; let az := ab.1.2.2
  let bx := ab.2.1; let by_ := ab.2.2.1; let bz := ab.2.2.2
  let cb := hxsCubicBasis q k
  let wk := cb.1; let xk := cb.2.1; let yk := cb.2.2.1; let tk := cb.2.2.2
  let wOut := wk * wp * 4 * s.frame.frameScale
  let zc := wk * (4 * wz + wp * (q : Int) * s.pitch) + tk * wp * s.pitch
  { wx := wOut * s.frame.ox + 4 * (xk * ax + yk * bx) * wr + zc * s.frame.wx
    wy := wOut * s.frame.oy + 4 * (xk * ay + yk * by_) * wr + zc * s.frame.wy
    wz := wOut * s.frame.oz + 4 * (xk * az + yk * bz) * wr + zc * s.frame.wz
    w := wOut }

def hxsBoxInit (pt : HxsCtrlPtModel) (mul scaleDen : Int) : HxsBox3Model :=
  let sx := pt.wx * mul; let sy := pt.wy * mul; let sz := pt.wz * mul
  { xmin := sx, xmax := sx, ymin := sy, ymax := sy, zmin := sz, zmax := sz, scaleDen := scaleDen }

def hxsBoxStep (b : HxsBox3Model) (pt : HxsCtrlPtModel) (mul : Int) : HxsBox3Model :=
  let sx := pt.wx * mul; let sy := pt.wy * mul; let sz := pt.wz * mul
  { xmin := if sx < b.xmin then sx else b.xmin
    xmax := if sx > b.xmax then sx else b.xmax
    ymin := if sy < b.ymin then sy else b.ymin
    ymax := if sy > b.ymax then sy else b.ymax
    zmin := if sz < b.zmin then sz else b.zmin
    zmax := if sz > b.zmax then sz else b.zmax
    scaleDen := b.scaleDen }

def hxsBoxOfScaledPts : List (HxsCtrlPtModel × Int) → Int → HxsBox3Model
  | [], sd => { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := sd }
  | (pt, mul) :: rest, sd =>
      rest.foldl (fun b pm => hxsBoxStep b pm.1 pm.2) (hxsBoxInit pt mul sd)

def hxsGenQuarterArc (s : HxsSpecModel) (q : Nat) : HxsQuarterArcModel :=
  let p0 := hxsHelixPt s q 0 s.radius 0 1
  let p1 := hxsHelixPt s q 1 s.radius 0 1
  let p2 := hxsHelixPt s q 2 s.radius 0 1
  let p3 := hxsHelixPt s q 3 s.radius 0 1
  let m0 := hxsBasisMul12 q 0
  let m1 := hxsBasisMul12 q 1
  let m2 := hxsBasisMul12 q 2
  let m3 := hxsBasisMul12 q 3
  let box := hxsBoxOfScaledPts [(p0, m0), (p1, m1), (p2, m2), (p3, m3)] (48 * s.frame.frameScale)
  { pts := [p0, p1, p2, p3]
    aabb := box
    quarterIdx := (q : Int)
    zStart4 := (q : Int) * s.pitch
    zEnd4 := ((q : Int) + 1) * s.pitch }

/-- Normalized 3 rational quadratic profile points `(wr, wz, wp)` for linear or quad-arc profile. -/
def hxsNormProfile (p : HxsProfileModel) :
    (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) :=
  if p.profileKind == 0 then
    ((2 * p.wr0, 2 * p.wz0, 2), (p.wr0 + p.wr2, p.wz0 + p.wz2, 2), (2 * p.wr2, 2 * p.wz2, 2))
  else
    ((p.wr0, p.wz0, p.wp0), (p.wr1, p.wz1, p.wp1), (p.wr2, p.wz2, p.wp2))

def hxsSweepThreadPatch (s : HxsSpecModel) (q : Nat) (prof : HxsProfileModel) :
    HxsThreadPatchModel :=
  let np := hxsNormProfile prof
  let wr0 := np.1.1; let wz0 := np.1.2.1; let wp0 := np.1.2.2
  let wr1 := np.2.1.1; let wz1 := np.2.1.2.1; let wp1 := np.2.1.2.2
  let wr2 := np.2.2.1; let wz2 := np.2.2.2.1; let wp2 := np.2.2.2.2
  let mj0 := hxsWpMul12 wp0; let mj1 := hxsWpMul12 wp1; let mj2 := hxsWpMul12 wp2
  let p00 := hxsHelixPt s q 0 wr0 wz0 wp0
  let p01 := hxsHelixPt s q 0 wr1 wz1 wp1
  let p02 := hxsHelixPt s q 0 wr2 wz2 wp2
  let p10 := hxsHelixPt s q 1 wr0 wz0 wp0
  let p11 := hxsHelixPt s q 1 wr1 wz1 wp1
  let p12 := hxsHelixPt s q 1 wr2 wz2 wp2
  let p20 := hxsHelixPt s q 2 wr0 wz0 wp0
  let p21 := hxsHelixPt s q 2 wr1 wz1 wp1
  let p22 := hxsHelixPt s q 2 wr2 wz2 wp2
  let p30 := hxsHelixPt s q 3 wr0 wz0 wp0
  let p31 := hxsHelixPt s q 3 wr1 wz1 wp1
  let p32 := hxsHelixPt s q 3 wr2 wz2 wp2
  let mi0 := hxsBasisMul12 q 0; let mi1 := hxsBasisMul12 q 1
  let mi2 := hxsBasisMul12 q 2; let mi3 := hxsBasisMul12 q 3
  -- Exact column-major AABB accumulation order matching `brep_hxs_sweep_col` (j=0,1,2; i=0..3).
  let box := hxsBoxOfScaledPts
    [ (p00, mi0 * mj0), (p10, mi1 * mj0), (p20, mi2 * mj0), (p30, mi3 * mj0),
      (p01, mi0 * mj1), (p11, mi1 * mj1), (p21, mi2 * mj1), (p31, mi3 * mj1),
      (p02, mi0 * mj2), (p12, mi1 * mj2), (p22, mi2 * mj2), (p32, mi3 * mj2) ]
    (576 * s.frame.frameScale)
  let z0 := wz0 * mj0; let z1 := wz1 * mj1; let z2 := wz2 * mj2
  let zmin12 := min (min z0 z1) z2
  let zmax12 := max (max z0 z1) z2
  let qi : Int := (q : Int)
  { pts := [p00, p01, p02, p10, p11, p12, p20, p21, p22, p30, p31, p32]
    aabb := box
    quarterIdx := qi
    zStart48 := 4 * zmin12 + 12 * qi * s.pitch
    zMin48 := 4 * zmin12 + 12 * qi * s.pitch
    zMax48 := 4 * zmax12 + 12 * (qi + 1) * s.pitch
    pitchClearance48 := 48 * s.pitch - 4 * (zmax12 - zmin12) }

def hxsTwistPt (t : HxsTwistSpecModel) (k : Nat) (px py : Int) : HxsCtrlPtModel :=
  let d2 := t.twistDen * t.twistDen
  let a2 := t.twistNum * t.twistNum
  let da := t.twistDen * t.twistNum
  let tb : Int × Int × Int × Int := match k with
    | 0 => (2 * d2, 2 * d2, 0, 0)
    | 1 => (2 * d2, 2 * d2, 2 * da, d2)
    | _ => (2 * (d2 + a2), 2 * (d2 - a2), 4 * da, 2 * (d2 + a2))
  let wk := tb.1; let ck := tb.2.1; let sk := tb.2.2.1; let zfk := tb.2.2.2
  let rx := ck * px - sk * py
  let ry := sk * px + ck * py
  let zc := wk * t.zBase + zfk * t.height
  let wOut := wk * t.frame.frameScale
  { wx := wOut * t.frame.ox + rx * t.frame.ux + ry * t.frame.vx + zc * t.frame.wx
    wy := wOut * t.frame.oy + rx * t.frame.uy + ry * t.frame.vy + zc * t.frame.wy
    wz := wOut * t.frame.oz + rx * t.frame.uz + ry * t.frame.vz + zc * t.frame.wz
    w := wOut }

def hxsTwistExtrudePatch (t : HxsTwistSpecModel) (g : HxsSeg2Model) : HxsTwistPatchModel :=
  let d2 := t.twistDen * t.twistDen
  let d2a2 := d2 + t.twistNum * t.twistNum
  let p00 := hxsTwistPt t 0 g.x0 g.y0
  let p01 := hxsTwistPt t 0 g.x1 g.y1
  let p10 := hxsTwistPt t 1 g.x0 g.y0
  let p11 := hxsTwistPt t 1 g.x1 g.y1
  let p20 := hxsTwistPt t 2 g.x0 g.y0
  let p21 := hxsTwistPt t 2 g.x1 g.y1
  let box := hxsBoxOfScaledPts
    [ (p00, d2a2), (p01, d2a2), (p10, d2a2), (p11, d2a2), (p20, d2), (p21, d2) ]
    (2 * d2 * d2a2 * t.frame.frameScale)
  { pts := [p00, p01, p10, p11, p20, p21]
    aabb := box
    r0Sq := g.x0 * g.x0 + g.y0 * g.y0
    r1Sq := g.x1 * g.x1 + g.y1 * g.y1
    zTop := t.zBase + t.height }

def hxsMergeBox (a b : HxsBox3Model) : HxsBox3Model :=
  { xmin := if b.xmin < a.xmin then b.xmin else a.xmin
    xmax := if b.xmax > a.xmax then b.xmax else a.xmax
    ymin := if b.ymin < a.ymin then b.ymin else a.ymin
    ymax := if b.ymax > a.ymax then b.ymax else a.ymax
    zmin := if b.zmin < a.zmin then b.zmin else a.zmin
    zmax := if b.zmax > a.zmax then b.zmax else a.zmax
    scaleDen := a.scaleDen }

def hxsGlobalAabb : List HxsThreadPatchModel → HxsBox3Model
  | [] => { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1 }
  | p :: ps => ps.foldl (fun acc cur => hxsMergeBox acc cur.aabb) p.aabb

def hxsEvalAssemblyCert (ps : List HxsThreadPatchModel) : HxsAssemblyCertModel :=
  { globalAabb := hxsGlobalAabb ps
    nPatches := ps.length
    nSeamsOk := ps.length - 1
    nTurnGapsOk := if ps.length > 4 then ps.length - 4 else 0 }

/-! ## 4. Exact `CReal³` Evaluators & Geometric Predicates (`noncomputable`) -/

noncomputable def hxsOfInt (z : Int) : CReal :=
  CReal.ofRat (z : Rat)

noncomputable def hxsUnit01 (t : CReal) : Prop :=
  (0 : CReal) ≤ t ∧ t ≤ 1

/-- Local `(u, v, w)` coordinates of `p ∈ CReal³` relative to orthonormal frame `f`. -/
noncomputable def hxsLocalU (f : HxsFrameModel) (p : Pt3) : CReal :=
  ((p.1 - hxsOfInt f.ox) * hxsOfInt f.ux +
   (p.2.1 - hxsOfInt f.oy) * hxsOfInt f.uy +
   (p.2.2 - hxsOfInt f.oz) * hxsOfInt f.uz) / hxsOfInt f.frameScale

noncomputable def hxsLocalV (f : HxsFrameModel) (p : Pt3) : CReal :=
  ((p.1 - hxsOfInt f.ox) * hxsOfInt f.vx +
   (p.2.1 - hxsOfInt f.oy) * hxsOfInt f.vy +
   (p.2.2 - hxsOfInt f.oz) * hxsOfInt f.vz) / hxsOfInt f.frameScale

noncomputable def hxsAxialCoord (f : HxsFrameModel) (p : Pt3) : CReal :=
  ((p.1 - hxsOfInt f.ox) * hxsOfInt f.wx +
   (p.2.1 - hxsOfInt f.oy) * hxsOfInt f.wy +
   (p.2.2 - hxsOfInt f.oz) * hxsOfInt f.wz) / hxsOfInt f.frameScale

/-- Exact squared perpendicular distance from `p ∈ CReal³` to the frame axis `(O, W)`. -/
noncomputable def hxsDistAxisSq (f : HxsFrameModel) (p : Pt3) : CReal :=
  let u := hxsLocalU f p
  let v := hxsLocalV f p
  u * u + v * v

/-- Reconstruct a `CReal³` point from local `(u, v, w)` coordinates in frame `f`. -/
noncomputable def hxsWorldPt (f : HxsFrameModel) (u v w : CReal) : Pt3 :=
  let s := hxsOfInt f.frameScale
  ( hxsOfInt f.ox + (u * hxsOfInt f.ux + v * hxsOfInt f.vx + w * hxsOfInt f.wx) / s,
    hxsOfInt f.oy + (u * hxsOfInt f.uy + v * hxsOfInt f.vy + w * hxsOfInt f.wy) / s,
    hxsOfInt f.oz + (u * hxsOfInt f.uz + v * hxsOfInt f.vz + w * hxsOfInt f.wz) / s )

/-- Exact Bernstein basis polynomials of degrees 1, 2, 3 over `CReal`. -/
noncomputable def hxsBern1 (i : Nat) (t : CReal) : CReal :=
  match i with
  | 0 => 1 - t
  | _ => t

noncomputable def hxsBern2 (i : Nat) (t : CReal) : CReal :=
  match i with
  | 0 => (1 - t) * (1 - t)
  | 1 => 2 * t * (1 - t)
  | _ => t * t

noncomputable def hxsBern3 (i : Nat) (t : CReal) : CReal :=
  match i with
  | 0 => (1 - t) * (1 - t) * (1 - t)
  | 1 => 3 * t * (1 - t) * (1 - t)
  | 2 => 3 * t * t * (1 - t)
  | _ => t * t * t

noncomputable def hxsCtrlPtGet (pts : List HxsCtrlPtModel) (k : Nat) : HxsCtrlPtModel :=
  match pts[k]? with
  | some p => p
  | none => { wx := 0, wy := 0, wz := 0, w := 1 }

/-- Exact rational cubic Bézier curve evaluation in `CReal³`. -/
noncomputable def hxsEvalCubicDenom (pts : List HxsCtrlPtModel) (t : CReal) : CReal :=
  hxsBern3 0 t * hxsOfInt (hxsCtrlPtGet pts 0).w +
  hxsBern3 1 t * hxsOfInt (hxsCtrlPtGet pts 1).w +
  hxsBern3 2 t * hxsOfInt (hxsCtrlPtGet pts 2).w +
  hxsBern3 3 t * hxsOfInt (hxsCtrlPtGet pts 3).w

noncomputable def hxsEvalCubicReal (pts : List HxsCtrlPtModel) (t : CReal) : Pt3 :=
  let den := hxsEvalCubicDenom pts t
  let nx := hxsBern3 0 t * hxsOfInt (hxsCtrlPtGet pts 0).wx +
            hxsBern3 1 t * hxsOfInt (hxsCtrlPtGet pts 1).wx +
            hxsBern3 2 t * hxsOfInt (hxsCtrlPtGet pts 2).wx +
            hxsBern3 3 t * hxsOfInt (hxsCtrlPtGet pts 3).wx
  let ny := hxsBern3 0 t * hxsOfInt (hxsCtrlPtGet pts 0).wy +
            hxsBern3 1 t * hxsOfInt (hxsCtrlPtGet pts 1).wy +
            hxsBern3 2 t * hxsOfInt (hxsCtrlPtGet pts 2).wy +
            hxsBern3 3 t * hxsOfInt (hxsCtrlPtGet pts 3).wy
  let nz := hxsBern3 0 t * hxsOfInt (hxsCtrlPtGet pts 0).wz +
            hxsBern3 1 t * hxsOfInt (hxsCtrlPtGet pts 1).wz +
            hxsBern3 2 t * hxsOfInt (hxsCtrlPtGet pts 2).wz +
            hxsBern3 3 t * hxsOfInt (hxsCtrlPtGet pts 3).wz
  (nx / den, ny / den, nz / den)

/-- Exact `t = 0` rational cubic Bézier tangent vector `C'(0) = 3 (w1/w0) (P1 - P0)` in `CReal³`. -/
noncomputable def hxsCubicDeriv0Real (pts : List HxsCtrlPtModel) : Pt3 :=
  let p0 := hxsCtrlPtGet pts 0
  let p1 := hxsCtrlPtGet pts 1
  let scale := (3 : CReal) / (hxsOfInt p0.w * hxsOfInt p0.w)
  ( scale * (hxsOfInt p1.wx * hxsOfInt p0.w - hxsOfInt p0.wx * hxsOfInt p1.w),
    scale * (hxsOfInt p1.wy * hxsOfInt p0.w - hxsOfInt p0.wy * hxsOfInt p1.w),
    scale * (hxsOfInt p1.wz * hxsOfInt p0.w - hxsOfInt p0.wz * hxsOfInt p1.w) )

/-- Exact `t = 1` rational cubic Bézier tangent vector `C'(1) = 3 (w2/w3) (P3 - P2)` in `CReal³`. -/
noncomputable def hxsCubicDeriv1Real (pts : List HxsCtrlPtModel) : Pt3 :=
  let p2 := hxsCtrlPtGet pts 2
  let p3 := hxsCtrlPtGet pts 3
  let scale := (3 : CReal) / (hxsOfInt p3.w * hxsOfInt p3.w)
  ( scale * (hxsOfInt p3.wx * hxsOfInt p2.w - hxsOfInt p2.wx * hxsOfInt p3.w),
    scale * (hxsOfInt p3.wy * hxsOfInt p2.w - hxsOfInt p2.wy * hxsOfInt p3.w),
    scale * (hxsOfInt p3.wz * hxsOfInt p2.w - hxsOfInt p2.wz * hxsOfInt p3.w) )

/-- Weighted sum over a 4×3 tensor-product rational Bézier grid (degree `(3, 2)`). -/
noncomputable def hxsGrid32Sum (f : HxsCtrlPtModel → Int) (pts : List HxsCtrlPtModel)
    (u v : CReal) : CReal :=
  hxsBern3 0 u * (hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts 0)) +
                  hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts 1)) +
                  hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts 2))) +
  hxsBern3 1 u * (hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts 3)) +
                  hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts 4)) +
                  hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts 5))) +
  hxsBern3 2 u * (hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts 6)) +
                  hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts 7)) +
                  hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts 8))) +
  hxsBern3 3 u * (hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts 9)) +
                  hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts 10)) +
                  hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts 11)))

noncomputable def hxsEvalThreadPatchDenom (pts : List HxsCtrlPtModel) (u v : CReal) : CReal :=
  hxsGrid32Sum HxsCtrlPtModel.w pts u v

/-- Exact degree-`(3, 2)` rational tensor-product Bézier thread patch evaluation in `CReal³`. -/
noncomputable def hxsEvalThreadPatchReal (pts : List HxsCtrlPtModel) (u v : CReal) : Pt3 :=
  let den := hxsEvalThreadPatchDenom pts u v
  ( hxsGrid32Sum HxsCtrlPtModel.wx pts u v / den,
    hxsGrid32Sum HxsCtrlPtModel.wy pts u v / den,
    hxsGrid32Sum HxsCtrlPtModel.wz pts u v / den )

/-- Exact rational profile `(r(v), z(v))` evaluated over `CReal` for `v ∈ [0, 1]`. -/
noncomputable def hxsEvalProfileRReal (prof : HxsProfileModel) (v : CReal) : CReal :=
  let np := hxsNormProfile prof
  let num := hxsBern2 0 v * hxsOfInt np.1.1 + hxsBern2 1 v * hxsOfInt np.2.1.1 +
    hxsBern2 2 v * hxsOfInt np.2.2.1
  let den := hxsBern2 0 v * hxsOfInt np.1.2.2 + hxsBern2 1 v * hxsOfInt np.2.1.2.2 +
    hxsBern2 2 v * hxsOfInt np.2.2.2.2
  num / den

noncomputable def hxsEvalProfileZReal (prof : HxsProfileModel) (v : CReal) : CReal :=
  let np := hxsNormProfile prof
  let num := hxsBern2 0 v * hxsOfInt np.1.2.1 + hxsBern2 1 v * hxsOfInt np.2.1.2.1 +
    hxsBern2 2 v * hxsOfInt np.2.2.2.1
  let den := hxsBern2 0 v * hxsOfInt np.1.2.2 + hxsBern2 1 v * hxsOfInt np.2.1.2.2 +
    hxsBern2 2 v * hxsOfInt np.2.2.2.2
  num / den

/-- Weighted sum over a 3×2 tensor-product rational Bézier grid (degree `(2, 1)`). -/
noncomputable def hxsGrid21Sum (f : HxsCtrlPtModel → Int) (pts : List HxsCtrlPtModel)
    (u v : CReal) : CReal :=
  hxsBern2 0 u * (hxsBern1 0 v * hxsOfInt (f (hxsCtrlPtGet pts 0)) +
                  hxsBern1 1 v * hxsOfInt (f (hxsCtrlPtGet pts 1))) +
  hxsBern2 1 u * (hxsBern1 0 v * hxsOfInt (f (hxsCtrlPtGet pts 2)) +
                  hxsBern1 1 v * hxsOfInt (f (hxsCtrlPtGet pts 3))) +
  hxsBern2 2 u * (hxsBern1 0 v * hxsOfInt (f (hxsCtrlPtGet pts 4)) +
                  hxsBern1 1 v * hxsOfInt (f (hxsCtrlPtGet pts 5)))

noncomputable def hxsEvalTwistPatchDenom (pts : List HxsCtrlPtModel) (u v : CReal) : CReal :=
  hxsGrid21Sum HxsCtrlPtModel.w pts u v

/-- Exact degree-`(2, 1)` rational tensor-product Bézier twist patch evaluation in `CReal³`. -/
noncomputable def hxsEvalTwistPatchReal (pts : List HxsCtrlPtModel) (u v : CReal) : Pt3 :=
  let den := hxsEvalTwistPatchDenom pts u v
  ( hxsGrid21Sum HxsCtrlPtModel.wx pts u v / den,
    hxsGrid21Sum HxsCtrlPtModel.wy pts u v / den,
    hxsGrid21Sum HxsCtrlPtModel.wz pts u v / den )

/-- Exact 2D profile segment evaluation `(x(v), y(v))` over `CReal`. -/
noncomputable def hxsSeg2XReal (g : HxsSeg2Model) (v : CReal) : CReal :=
  (1 - v) * hxsOfInt g.x0 + v * hxsOfInt g.x1

noncomputable def hxsSeg2YReal (g : HxsSeg2Model) (v : CReal) : CReal :=
  (1 - v) * hxsOfInt g.y0 + v * hxsOfInt g.y1

/-- Exact scaled rational 3D AABB enclosure predicate in `CReal³`. -/
noncomputable def HxsInBox3Real (p : Pt3) (b : HxsBox3Model) : Prop :=
  let sd := hxsOfInt b.scaleDen
  hxsOfInt b.xmin / sd ≤ p.1 ∧ p.1 ≤ hxsOfInt b.xmax / sd ∧
  hxsOfInt b.ymin / sd ≤ p.2.1 ∧ p.2.1 ≤ hxsOfInt b.ymax / sd ∧
  hxsOfInt b.zmin / sd ≤ p.2.2 ∧ p.2.2 ≤ hxsOfInt b.zmax / sd

end

end LeanQbe.T.Examples.BRep.Ref
