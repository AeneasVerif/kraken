/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Pure Mathematical Reference Model for Stage P3a `NativeBRepVKernelCurvedBool`
  (`BRep/Ref/VKernelCurvedBool.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
declarations prefixed `vkcb*` / `Vkcb*` for `[M7]`) backing `NativeBRepVKernelCurvedBool`:
1. Layer 1: Exact zero-`sqrt` Plane-Quadric (`Cylinder`, `Cone`, `Sphere`) conic 6-coefficient
   reduction & Apollonius conic classification (`VkcbConic2DModel`, `vkcbPlaneQuadricConic`).
2. Layer 2: Exact rational 5-surface implicit value evaluator (`1 ≤ q ≤ 4096`, `q * s ≤ 8192`)
   and 25-pair 3D intersection curve residual + distinctness certifier (`VkcbCurveOnPairCertOk`).
3. Layer 3: Exact rational 5-surface Weierstrass UV-chart lifting + bottom-up CSG DAG cell
   classification, Requicha Boolean face selection with coincident normal-parity tie-breaking,
   and closed oriented curved B-Rep stitch verification + BFS connected-component shell partition.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Constants, Conic/Class Tags, & Return Codes -/

abbrev vkcbCoordBound : Int := 16384
abbrev vkcbMaxQ : Nat := 4096
abbrev vkcbMaxQS : Nat := 8192
abbrev vkcbCurveMaxQ : Nat := 256
abbrev vkcbMaxTol : Nat := 1048576
abbrev vkcbMaxSamples : Nat := 4096
abbrev vkcbMaxCells : Nat := 4096
abbrev vkcbMaxUvQ : Nat := 8
abbrev vkcbUvPlaneBound : Int := 4096
abbrev vkcbUvAngleBound : Int := 64
abbrev vkcbUvAxialBound : Int := 4096
abbrev vkcbSlabBound : Int := 268435456
abbrev vkcbMaxStitch : Nat := 16384

abbrev vkcbOk : Nat := 1
abbrev vkcbErrDegenerate : Nat := 3
abbrev vkcbErrCapacity : Nat := 5
abbrev vkcbErrCertFail : Nat := 6
abbrev vkcbEvalErr : Int := 2
abbrev vkcbCapErr : Int := 5

abbrev vkcbConicEmpty : Nat := 0
abbrev vkcbConicPoint : Nat := 1
abbrev vkcbConicLine : Nat := 2
abbrev vkcbConicPairOfLines : Nat := 3
abbrev vkcbConicCircle : Nat := 4
abbrev vkcbConicEllipse : Nat := 5
abbrev vkcbConicParabola : Nat := 6
abbrev vkcbConicHyperbola : Nat := 7

abbrev vkcbClsInside : Nat := 0
abbrev vkcbClsOutside : Nat := 1
abbrev vkcbClsCoincSame : Nat := 2
abbrev vkcbClsCoincOpp : Nat := 3

abbrev vkcbFlagKeep : Nat := 1
abbrev vkcbFlagFlip : Nat := 2
abbrev vkcbFlagKeepFlip : Nat := 3

def vkcbInI64 (v : Int) : Prop := -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63
def vkcbInCoord (v : Int) : Prop := -vkcbCoordBound ≤ v ∧ v ≤ vkcbCoordBound
def vkcbInSlab (v : Int) : Prop := -vkcbSlabBound ≤ v ∧ v ≤ vkcbSlabBound
def vkcbInScaledQ (q : Nat) (v : Int) : Prop :=
  -(vkcbCoordBound * (q : Int)) ≤ v ∧ v ≤ vkcbCoordBound * (q : Int)

def vkcbIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

def vkcbUmul64Hi (ua ub : Nat) : Nat := (ua * ub) / (2 ^ 64)
def vkcbMul128Hi (a b : Int) : Int := Int.ediv (a * b) (2 ^ 64 : Int)
def vkcbCmpMul128 (a b c d : Int) : Int := vkcbIntSign (a * b - c * d)

def vkcbSurfDeg (kind : Nat) : Nat :=
  if kind = vkabSurfPlane then 1
  else if kind = vkabSurfTorus then 4
  else 2

def vkcbQScale (kind q : Nat) : Nat :=
  if kind = vkabSurfPlane then q
  else if kind = vkabSurfTorus then (q * q) * (q * q)
  else q * q

/-! ## 2. Layer 1: Exact Plane-Quadric Conic Classification Model -/

/-- Exact 128-byte Plane-Quadric 2D conic `A u^2 + B u v + C v^2 + D u + E v + F = 0`. -/
structure VkcbConic2DModel where
  a        : VkabI128Model
  b        : VkabI128Model
  c        : VkabI128Model
  d        : VkabI128Model
  e        : VkabI128Model
  f        : VkabI128Model
  kind     : Nat
  discSgn  : Int
  apexDist : Int
  flags    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact input validity predicate for `brep_vkcb_plane_quadric_conic`. -/
def VkcbPlaneQuadricValid (pl q : VkabSurfModel) : Prop :=
  VkabSurfValid pl ∧ pl.kind = vkabSurfPlane ∧
  VkabSurfValid q ∧
  (q.kind = vkabSurfCylinder ∨ q.kind = vkabSurfCone ∨ q.kind = vkabSurfSphere)

/-- Pure mathematical computation of the 6 conic coefficients (as exact `Int`s) and Apollonius
classification for plane `pl` and quadric `q`. -/
def vkcbPlaneQuadricConicInts (pl q : VkabSurfModel) :
    Int × Int × Int × Int × Int × Int × Nat × Int × Int :=
  let dx := pl.cx - q.cx
  let dy := pl.cy - q.cy
  let dz := pl.cz - q.cz
  let ax := pl.ux * q.ux + pl.uy * q.uy + pl.uz * q.uz
  let ay := pl.ux * q.vx + pl.uy * q.vy + pl.uz * q.vz
  let az := pl.ux * q.wx + pl.uy * q.wy + pl.uz * q.wz
  let bx := pl.vx * q.ux + pl.vy * q.uy + pl.vz * q.uz
  let by_ := pl.vx * q.vx + pl.vy * q.vy + pl.vz * q.vz
  let bz := pl.vx * q.wx + pl.vy * q.wy + pl.vz * q.wz
  let cx := dx * q.ux + dy * q.uy + dz * q.uz
  let cy := dx * q.vx + dy * q.vy + dz * q.vz
  let cz := dx * q.wx + dy * q.wy + dz * q.wz
  let nx := pl.wx * q.ux + pl.wy * q.uy + pl.wz * q.uz
  let ny := pl.wx * q.vx + pl.wy * q.vy + pl.wz * q.vz
  let nz := pl.wx * q.wx + pl.wy * q.wy + pl.wz * q.wz
  let hs := dx * pl.wx + dy * pl.wy + dz * pl.wz
  if q.kind = vkabSurfCylinder then
    let r1s := (q.frameScale : Int) * q.r1
    let cA := ax * ax + ay * ay
    let cB := 2 * (ax * bx + ay * by_)
    let cC := bx * bx + by_ * by_
    let cD := 2 * (ax * cx + ay * cy)
    let cE := 2 * (bx * cx + by_ * cy)
    let cF := (cx * cx + cy * cy) - r1s * r1s
    if nz ≠ 0 then
      let k := if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse
      (cA, cB, cC, cD, cE, cF, k, -1, hs)
    else
      let pr1 := (pl.frameScale : Int) * q.r1
      let h2 := hs * hs
      let r2 := pr1 * pr1
      let k := if h2 < r2 then vkcbConicPairOfLines
               else if h2 = r2 then vkcbConicLine
               else vkcbConicEmpty
      (cA, cB, cC, cD, cE, cF, k, 0, hs)
  else if q.kind = vkabSurfCone then
    let r1_2 := q.r1 * q.r1
    let r2_2 := q.r2 * q.r2
    let cA := r2_2 * (ax * ax + ay * ay) - r1_2 * (az * az)
    let cB := r2_2 * (2 * (ax * bx + ay * by_)) - r1_2 * (2 * (az * bz))
    let cC := r2_2 * (bx * bx + by_ * by_) - r1_2 * (bz * bz)
    let cD := r2_2 * (2 * (ax * cx + ay * cy)) - r1_2 * (2 * (az * cz))
    let cE := r2_2 * (2 * (bx * cx + by_ * cy)) - r1_2 * (2 * (bz * cz))
    let cF := r2_2 * (cx * cx + cy * cy) - r1_2 * (cz * cz)
    let sig := vkcbCmpMul128 r2_2 (nz * nz) r1_2 (nx * nx + ny * ny)
    let ds := -sig
    let k :=
      if hs ≠ 0 then
        if 0 < sig then
          if nx = 0 ∧ ny = 0 then vkcbConicCircle else vkcbConicEllipse
        else if sig = 0 then vkcbConicParabola
        else vkcbConicHyperbola
      else
        if 0 < sig then vkcbConicPoint
        else if sig = 0 then vkcbConicLine
        else vkcbConicPairOfLines
    (cA, cB, cC, cD, cE, cF, k, ds, hs)
  else
    let r1s := (q.frameScale : Int) * q.r1
    let cA := ax * ax + ay * ay + az * az
    let cB := 2 * (ax * bx + ay * by_ + az * bz)
    let cC := bx * bx + by_ * by_ + bz * bz
    let cD := 2 * (ax * cx + ay * cy + az * cz)
    let cE := 2 * (bx * cx + by_ * cy + bz * cz)
    let cF := (cx * cx + cy * cy + cz * cz) - r1s * r1s
    let pr1 := (pl.frameScale : Int) * q.r1
    let h2 := hs * hs
    let r2 := pr1 * pr1
    let k := if h2 < r2 then vkcbConicCircle
             else if h2 = r2 then vkcbConicPoint
             else vkcbConicEmpty
    (cA, cB, cC, cD, cE, cF, k, -1, hs)

/-- Exact `BrepVkcbConic2D` output model computed by `brep_vkcb_plane_quadric_conic`. -/
def vkcbPlaneQuadricConic (pl q : VkabSurfModel) : VkcbConic2DModel :=
  let (cA, cB, cC, cD, cE, cF, k, ds, hs) := vkcbPlaneQuadricConicInts pl q
  { a := vkabI128OfInt cA
    b := vkabI128OfInt cB
    c := vkabI128OfInt cC
    d := vkabI128OfInt cD
    e := vkabI128OfInt cE
    f := vkabI128OfInt cF
    kind := k
    discSgn := ds
    apexDist := hs
    flags := if vkcbConicCircle ≤ k then 1 else 0 }

/-- Exact 3D point `o_P + u * U_P + v * V_P` in `CReal³` on plane `pl`. -/
noncomputable def vkcbPlanePointReal (pl : VkabSurfModel) (u v : CReal) : Pt3 :=
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  ( ofI pl.cx + u * ofI pl.ux + v * ofI pl.vx
  , ofI pl.cy + u * ofI pl.uy + v * ofI pl.vy
  , ofI pl.cz + u * ofI pl.uz + v * ofI pl.vz )

/-- Exact `CReal` evaluation of conic `c` at `(u, v)`. -/
noncomputable def vkcbEvalConicReal (c : VkcbConic2DModel) (u v : CReal) : CReal :=
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  ofI (vkabI128Val c.a) * (u * u) +
  ofI (vkabI128Val c.b) * (u * v) +
  ofI (vkabI128Val c.c) * (v * v) +
  ofI (vkabI128Val c.d) * u +
  ofI (vkabI128Val c.e) * v +
  ofI (vkabI128Val c.f)

/-! ## 3. Layer 2: Exact Rational 5-Surface Value & 25-Pair Curve Residual Certifier -/

/-- Exact 32-byte `BrepVkcbEvalOut` output model. -/
structure VkcbEvalOutModel where
  val    : VkabI128Model
  sign   : Int
  qScale : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte `BrepVkcbCurveSample` rational 3D point model `(xQ/q, yQ/q, zQ/q)`. -/
structure VkcbCurveSampleModel where
  xQ : Int
  yQ : Int
  zQ : Int
  q  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Domain predicate for `brep_vkcb_eval_surf_val_q`. -/
def VkcbSurfEvalQValid (s : VkabSurfModel) (px py pz : Int) (q : Nat) : Prop :=
  VkabSurfValid s ∧ 1 ≤ q ∧ q ≤ vkcbMaxQ ∧ q * s.frameScale ≤ vkcbMaxQS ∧
  vkcbInScaledQ q px ∧ vkcbInScaledQ q py ∧ vkcbInScaledQ q pz

/-- Scaled local coordinates `(lx, ly, lz)` of rational point `(px/q, py/q, pz/q)` on `s`. -/
def vkcbSurfLocalQ (s : VkabSurfModel) (px py pz : Int) (q : Nat) : Int × Int × Int :=
  let qi : Int := (q : Int)
  let dx := px - qi * s.cx
  let dy := py - qi * s.cy
  let dz := pz - qi * s.cz
  ( dx * s.ux + dy * s.uy + dz * s.uz
  , dx * s.vx + dy * s.vy + dz * s.vz
  , dx * s.wx + dy * s.wy + dz * s.wz )

/-- Exact integer implicit value `q^deg * vkabSurfEvalReal s (px/q, py/q, pz/q)`
across all 5 surfaces. -/
def vkcbSurfEvalRawQ (s : VkabSurfModel) (px py pz : Int) (q : Nat) : Int :=
  let (lx, ly, lz) := vkcbSurfLocalQ s px py pz q
  let qsc : Int := (q : Int) * (s.frameScale : Int)
  if s.kind = vkabSurfPlane then
    lz
  else if s.kind = vkabSurfCylinder then
    let qsr1 := qsc * s.r1
    (lx * lx + ly * ly) - qsr1 * qsr1
  else if s.kind = vkabSurfCone then
    (s.r2 * s.r2) * (lx * lx + ly * ly) - (s.r1 * s.r1) * (lz * lz)
  else if s.kind = vkabSurfSphere then
    let qsr1 := qsc * s.r1
    (lx * lx + ly * ly + lz * lz) - qsr1 * qsr1
  else
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let qsr1 := qsc * s.r1
    let qsr2 := qsc * s.r2
    let qsr1_2 := qsr1 * qsr1
    let qsr2_2 := qsr2 * qsr2
    let qv := rho2 + lz2 + qsr1_2 - qsr2_2
    qv * qv - (4 * qsr1_2) * rho2

/-- Exact `BrepVkcbEvalOut` model produced by `brep_vkcb_eval_surf_val_q`. -/
def vkcbSurfEvalOutQ (s : VkabSurfModel) (px py pz : Int) (q : Nat) : VkcbEvalOutModel :=
  let raw := vkcbSurfEvalRawQ s px py pz q
  { val := vkabI128OfInt raw
    sign := vkcbIntSign raw
    qScale := vkcbQScale s.kind q }

/-- Exact sign `{-1, 0, +1}` with optional inward flip (`0/1`). -/
def vkcbSurfEvalSignQ (s : VkabSurfModel) (px py pz : Int) (q inward : Nat) : Int :=
  let sgn := vkcbIntSign (vkcbSurfEvalRawQ s px py pz q)
  if inward = 0 then sgn else -sgn

/-- Exact rational 3D point embedding `(xQ/q, yQ/q, zQ/q) : Pt3` in `CReal³`. -/
noncomputable def vkcbRatPt3Real (px py pz : Int) (q : Nat) : Pt3 :=
  let qR : CReal := CReal.ofRat ((q : Int) : Rat)
  ( CReal.ofRat (px : Rat) / qR
  , CReal.ofRat (py : Rat) / qR
  , CReal.ofRat (pz : Rat) / qR )

/-- Exact cross-multiplied tolerance check `|F_raw(pt)| * tolDen ≤ tolNum * q^deg(s)`. -/
def VkcbSurfTolOkQ (s : VkabSurfModel) (pt : VkcbCurveSampleModel) (tolNum tolDen : Nat) : Prop :=
  1 ≤ pt.q ∧ pt.q ≤ vkcbCurveMaxQ ∧ pt.q * s.frameScale ≤ vkcbMaxQS ∧
  vkcbInScaledQ pt.q pt.xQ ∧ vkcbInScaledQ pt.q pt.yQ ∧ vkcbInScaledQ pt.q pt.zQ ∧
  (vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q).natAbs * tolDen ≤
    tolNum * vkcbQScale s.kind pt.q

/-- Exact consecutive distinctness of rational 3D curve samples. -/
def VkcbSampleDistinct (p0 p1 : VkcbCurveSampleModel) : Prop :=
  p0.xQ * (p1.q : Int) ≠ p1.xQ * (p0.q : Int) ∨
  p0.yQ * (p1.q : Int) ≠ p1.yQ * (p0.q : Int) ∨
  p0.zQ * (p1.q : Int) ≠ p1.zQ * (p0.q : Int)

/-- Exact biconditional specification predicate for `brep_vkcb_certify_curve_on_pair`. -/
def VkcbCurveOnPairCertOk (sa sb : VkabSurfModel) (pts : List VkcbCurveSampleModel)
    (tolNum tolDen : Nat) : Prop :=
  2 ≤ pts.length ∧ pts.length ≤ vkcbMaxSamples ∧
  tolNum ≤ vkcbMaxTol ∧ 1 ≤ tolDen ∧ tolDen ≤ vkcbMaxTol ∧
  VkabSurfValid sa ∧ VkabSurfValid sb ∧
  (∀ (k : Nat) (hk : k < pts.length),
    VkcbSurfTolOkQ sa (pts[k]'hk) tolNum tolDen ∧
    VkcbSurfTolOkQ sb (pts[k]'hk) tolNum tolDen) ∧
  (∀ (k : Nat) (hk : k + 1 < pts.length),
    VkcbSampleDistinct (pts[k]'(Nat.lt_of_succ_lt hk)) (pts[k + 1]'hk))

/-! ## 4. Layer 3: UV Cell Lifting/CSG, Boolean Face Selection, & Curved Stitch -/

/-- Exact 32-byte `BrepVkcbUvCell` rational UV cell witness model. -/
structure VkcbUvCellModel where
  uNum   : Int
  vNum   : Int
  qUv    : Nat
  cellId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact integer rational Weierstrass chart lifting `(uNum/qUv, vNum/qUv) ↦ (px, py, pz, q3)`
for ALL 5 analytic surface kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`). -/
def vkcbLiftUvHom (s : VkabSurfModel) (c : VkcbUvCellModel) : Int × Int × Int × Nat :=
  let qi : Int := (c.qUv : Int)
  let un := c.uNum
  let vn := c.vNum
  let (a1, a2, a3, w0) : Int × Int × Int × Nat :=
    if s.kind = vkabSurfPlane then
      (un, vn, 0, c.qUv)
    else if s.kind = vkabSurfCylinder then
      let q2 := qi * qi
      let u2 := un * un
      let pu := q2 + u2
      let mu := q2 - u2
      (s.r1 * qi * mu, 2 * s.r1 * q2 * un, vn * pu, c.qUv * pu.toNat)
    else if s.kind = vkabSurfCone then
      let q2 := qi * qi
      let u2 := un * un
      let pu := q2 + u2
      let mu := q2 - u2
      (s.r1 * vn * mu, 2 * s.r1 * vn * qi * un, s.r2 * vn * pu, c.qUv * pu.toNat)
    else if s.kind = vkabSurfSphere then
      let q2 := qi * qi
      let u2 := un * un
      let v2 := vn * vn
      (2 * s.r1 * qi * un, 2 * s.r1 * qi * vn, s.r1 * (q2 - u2 - v2), (q2 + u2 + v2).toNat)
    else
      let q2 := qi * qi
      let pu := q2 + un * un
      let mu := q2 - un * un
      let pv := q2 + vn * vn
      let mv := q2 - vn * vn
      let reff := s.r1 * pv + s.r2 * mv
      (reff * mu, reff * (2 * qi * un), s.r2 * (2 * qi * vn) * pu, pu.toNat * pv.toNat)
  let q3 := w0 * s.frameScale
  let q3i : Int := (q3 : Int)
  let px := q3i * s.cx + a1 * s.ux + a2 * s.vx + a3 * s.wx
  let py := q3i * s.cy + a1 * s.uy + a2 * s.vy + a3 * s.wy
  let pz := q3i * s.cz + a1 * s.uz + a2 * s.vz + a3 * s.wz
  (px, py, pz, q3)

/-- Exact `CReal³` Weierstrass rational chart `chart_s(u, v)` for ALL 5 analytic surfaces. -/
noncomputable def vkcbChartReal (s : VkabSurfModel) (u v : CReal) : Pt3 :=
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  let r1 := ofI s.r1
  let r2 := ofI s.r2
  let one : CReal := (1 : CReal)
  let two : CReal := (2 : CReal)
  let (a1, a2, a3, w0) : CReal × CReal × CReal × CReal :=
    if s.kind = vkabSurfPlane then
      (u, v, (0 : CReal), one)
    else if s.kind = vkabSurfCylinder then
      let pu := one + u * u
      (r1 * (one - u * u), two * r1 * u, v * pu, pu)
    else if s.kind = vkabSurfCone then
      let pu := one + u * u
      (r1 * v * (one - u * u), two * r1 * v * u, r2 * v * pu, pu)
    else if s.kind = vkabSurfSphere then
      (two * r1 * u, two * r1 * v, r1 * (one - u * u - v * v), one + u * u + v * v)
    else
      let pu := one + u * u
      let mu := one - u * u
      let pv := one + v * v
      let mv := one - v * v
      let reff := r1 * pv + r2 * mv
      (reff * mu, reff * (two * u), r2 * (two * v) * pu, pu * pv)
  let sc := ofI (s.frameScale : Int)
  let denom := w0 * sc
  ( ofI s.cx + (a1 * ofI s.ux + a2 * ofI s.vx + a3 * ofI s.wx) / denom
  , ofI s.cy + (a1 * ofI s.uy + a2 * ofI s.vy + a3 * ofI s.wy) / denom
  , ofI s.cz + (a1 * ofI s.uz + a2 * ofI s.vz + a3 * ofI s.wz) / denom )

/-- CSG node validity with overflow-safe slab bound `vkcbSlabBound = 2^28`. -/
def VkcbCsgNodeValid (nSurfs i : Nat) (nd : VkabCsgNodeModel) : Prop :=
  if nd.op = vkabCsgLeaf then
    nd.leftIdx < nSurfs ∧ nd.rightIdx ≤ 1 ∧ nd.hasSlab ≤ 1 ∧
    (nd.hasSlab = 1 → vkcbInSlab nd.zLo ∧ vkcbInSlab nd.zHi ∧ nd.zLo < nd.zHi)
  else if nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff then
    nd.leftIdx < i ∧ nd.rightIdx < i
  else if nd.op = vkabCsgComp then
    nd.leftIdx < i
  else False

/-- Solid descriptor validity for rational evaluation at denominator `q`. -/
def VkcbSolidDescValidForQ (sol : VkabSolidDescModel) (q : Nat) : Prop :=
  0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
  0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧
  ∀ (i : Nat) (hi : i < sol.nodes.length),
    let nd := sol.nodes[i]'hi
    VkcbCsgNodeValid sol.surfs.length i nd ∧
    (nd.op = vkabCsgLeaf →
      let s := sol.surfs.getD nd.leftIdx default
      VkabSurfValid s ∧ q * s.frameScale ≤ vkcbMaxQS)

/-- Exact bottom-up CSG node step at rational point `(px/q, py/q, pz/q)`. -/
def vkcbEvalCsgNodeStepQ (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (acc : List Int) (nd : VkabCsgNodeModel) : Int :=
  if nd.op = vkabCsgLeaf then
    let s := surfs.getD nd.leftIdx default
    let base := vkcbSurfEvalSignQ s px py pz q nd.rightIdx
    if nd.hasSlab = 0 then base
    else
      let (_, _, lz) := vkcbSurfLocalQ s px py pz q
      let qi : Int := (q : Int)
      let qzlo := qi * nd.zLo
      let qzhi := qi * nd.zHi
      let slabS : Int :=
        if lz < qzlo ∨ qzhi < lz then 1
        else if lz = qzlo ∨ lz = qzhi then 0
        else -1
      if base < slabS then slabS else base
  else if nd.op = vkabCsgUnion then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sb < sa then sb else sa
  else if nd.op = vkabCsgInter then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sa < sb then sb else sa
  else if nd.op = vkabCsgDiff then
    let sa := acc.getD nd.leftIdx 1
    let nsb := -(acc.getD nd.rightIdx 1)
    if sa < nsb then nsb else sa
  else
    -(acc.getD nd.leftIdx 1)

def vkcbEvalCsgAuxQ (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (nodes : List VkabCsgNodeModel) (acc : List Int) : List Int :=
  match nodes with
  | [] => acc
  | nd :: rest =>
    vkcbEvalCsgAuxQ surfs px py pz q rest (acc ++ [vkcbEvalCsgNodeStepQ surfs px py pz q acc nd])

def vkcbClassifyCsgQ (sol : VkabSolidDescModel) (px py pz : Int) (q : Nat) : Int :=
  let vals := vkcbEvalCsgAuxQ sol.surfs px py pz q sol.nodes []
  vals.getD (sol.nodes.length - 1) 1

/-- Exact UV witness domain check for one cell on `faceSurf` against `otherSol`. -/
def VkcbUvCellValid (faceSurf : VkabSurfModel) (otherSol : VkabSolidDescModel)
    (c : VkcbUvCellModel) : Prop :=
  1 ≤ c.qUv ∧ c.qUv ≤ vkcbMaxUvQ ∧
  (if faceSurf.kind = vkabSurfPlane then
      (let b : Int := vkcbUvPlaneBound * (c.qUv : Int);
       -b ≤ c.uNum ∧ c.uNum ≤ b ∧ -b ≤ c.vNum ∧ c.vNum ≤ b)
    else if faceSurf.kind = vkabSurfCylinder ∨ faceSurf.kind = vkabSurfCone then
      -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
      -vkcbUvAxialBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAxialBound
    else
      -vkcbUvAngleBound ≤ c.uNum ∧ c.uNum ≤ vkcbUvAngleBound ∧
      -vkcbUvAngleBound ≤ c.vNum ∧ c.vNum ≤ vkcbUvAngleBound) ∧
  let (px, py, pz, q3) := vkcbLiftUvHom faceSurf c
  1 ≤ q3 ∧ q3 ≤ vkcbMaxQ ∧
  vkcbInScaledQ q3 px ∧ vkcbInScaledQ q3 py ∧ vkcbInScaledQ q3 pz ∧
  VkcbSolidDescValidForQ otherSol q3

/-- Full input validity predicate for `brep_vkcb_lift_uv_and_classify_cells`. -/
def VkcbLiftClassifyValid (faceSurf : VkabSurfModel) (otherSol : VkabSolidDescModel)
    (cells : List VkcbUvCellModel) : Prop :=
  VkabSurfValid faceSurf ∧
  0 < otherSol.surfs.length ∧ otherSol.surfs.length ≤ vkabMaxCount ∧
  0 < otherSol.nodes.length ∧ otherSol.nodes.length ≤ vkabMaxNodes ∧
  0 < cells.length ∧ cells.length ≤ vkcbMaxCells ∧
  ∀ (k : Nat) (hk : k < cells.length), VkcbUvCellValid faceSurf otherSol (cells[k]'hk)

/-- Exact classification output for one UV cell. -/
def vkcbClassifyUvCell (faceSurf : VkabSurfModel) (otherSol : VkabSolidDescModel)
    (c : VkcbUvCellModel) : Int :=
  let (px, py, pz, q3) := vkcbLiftUvHom faceSurf c
  vkcbClassifyCsgQ otherSol px py pz q3

/-- Exact classification output list for `brep_vkcb_lift_uv_and_classify_cells`. -/
def vkcbLiftAndClassifyAll (faceSurf : VkabSurfModel) (otherSol : VkabSolidDescModel)
    (cells : List VkcbUvCellModel) : List Int :=
  cells.map (vkcbClassifyUvCell faceSurf otherSol)

/-! ## 5. Boolean Face Selection Model (`brep_vkcb_select_bool_faces`) -/

/-- Exact 16-byte `BrepVkcbCellClass` record. -/
structure VkcbCellClassModel where
  cellId : Nat
  cls    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact Requicha Boolean face survival & orientation-flip rule (`side = 0` for A, `1` for B). -/
def vkcbSelectOneFlag (op side cls : Nat) : Nat :=
  if side = 0 then
    if op = 0 then
      if cls = vkcbClsOutside ∨ cls = vkcbClsCoincSame then vkcbFlagKeep else 0
    else if op = 1 then
      if cls = vkcbClsInside ∨ cls = vkcbClsCoincSame then vkcbFlagKeep else 0
    else
      if cls = vkcbClsOutside ∨ cls = vkcbClsCoincOpp then vkcbFlagKeep else 0
  else
    if op = 0 then
      if cls = vkcbClsOutside then vkcbFlagKeep else 0
    else if op = 1 then
      if cls = vkcbClsInside then vkcbFlagKeep else 0
    else
      if cls = vkcbClsInside then vkcbFlagKeepFlip else 0

/-- Exact per-side validity predicate for `brep_vkcb_select_bool_faces`. -/
def VkcbSelectSideValid (cells : List VkcbCellClassModel) : Prop :=
  cells.length ≤ vkabMaxCount ∧ ∀ c ∈ cells, c.cls ≤ vkcbClsCoincOpp

/-- Exact per-side output bitmask list. -/
def vkcbSelectSideFlags (op side : Nat) (cells : List VkcbCellClassModel) : List Nat :=
  cells.map fun c => vkcbSelectOneFlag op side c.cls

/-! ## 6. Watertight Curved B-Rep Stitch & BFS Shell Decomposition Model -/

/-- Exact 48-byte `BrepVkcbStitchHdr` model. -/
structure VkcbStitchHdrModel where
  nVerts   : Nat
  nEdges   : Nat
  nHes     : Nat
  nFaces   : Nat
  queueCap : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte `BrepVkcbStitchHe` model. -/
structure VkcbStitchHeModel where
  v0     : Nat
  v1     : Nat
  edgeId : Nat
  faceId : Nat
  twin   : Nat
  next   : Nat
  prev   : Nat
  sense  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact structural watertight stitch validity predicate (excluding queue capacity). -/
def VkcbStitchValid (hdr : VkcbStitchHdrModel) (hes : List VkcbStitchHeModel) : Prop :=
  0 < hdr.nVerts ∧ hdr.nVerts ≤ vkcbMaxStitch ∧
  0 < hdr.nEdges ∧ hdr.nEdges ≤ vkcbMaxStitch ∧
  2 ≤ hdr.nHes ∧ hdr.nHes ≤ vkcbMaxStitch ∧ hdr.nHes = hdr.nEdges * 2 ∧
  hes.length = hdr.nHes ∧
  0 < hdr.nFaces ∧ hdr.nFaces ≤ vkcbMaxStitch ∧
  ∀ (h : Nat) (hh : h < hes.length),
    let he := hes[h]'hh
    he.v0 < hdr.nVerts ∧ he.v1 < hdr.nVerts ∧
    he.edgeId < hdr.nEdges ∧ he.faceId < hdr.nFaces ∧
    he.twin < hdr.nHes ∧ he.twin ≠ h ∧
    he.next < hdr.nHes ∧ he.prev < hdr.nHes ∧ he.sense ≤ 1 ∧
    let tw := hes.getD he.twin default
    let nx := hes.getD he.next default
    let pr := hes.getD he.prev default
    tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
    tw.edgeId = he.edgeId ∧ tw.sense = 1 - he.sense ∧
    nx.prev = h ∧ pr.next = h ∧
    nx.faceId = he.faceId ∧ pr.faceId = he.faceId ∧
    nx.v0 = he.v1

/-- Single inner half-edge scan step of BFS shell expansion from face `curF`. -/
def vkcbBfsScanHeStep (curF nFaces shellId : Nat)
    (hes : List VkcbStitchHeModel) (st : List Nat × List Nat) (he : VkcbStitchHeModel) :
    List Nat × List Nat :=
  let (shells, queue) := st
  if he.faceId = curF then
    let nbF := (hes.getD he.twin default).faceId
    if shells.getD nbF 0 = nFaces then
      (shells.set nbF shellId, queue ++ [nbF])
    else (shells, queue)
  else (shells, queue)

/-- Scan all half-edges `hes` to enqueue unvisited twin-neighbors of `curF`. -/
def vkcbBfsScanHes (hes : List VkcbStitchHeModel) (curF nFaces shellId : Nat)
    (shells queue : List Nat) : List Nat × List Nat :=
  hes.foldl (vkcbBfsScanHeStep curF nFaces shellId hes) (shells, queue)

/-- Fuel-bounded BFS loop expanding shell `shellId` starting from `(qHead, shells, queue)`. -/
def vkcbBfsExpandFuel (hes : List VkcbStitchHeModel) (nFaces shellId : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat × List Nat
  | 0, _, shells, queue => (shells, queue)
  | fuel + 1, qHead, shells, queue =>
    if qHead < queue.length then
      let curF := queue.getD qHead 0
      let (shells', queue') := vkcbBfsScanHes hes curF nFaces shellId shells queue
      vkcbBfsExpandFuel hes nFaces shellId fuel (qHead + 1) shells' queue'
    else (shells, queue)

/-- Outer seed loop decomposing all `nFaces` faces into connected shell components. -/
def vkcbBfsSeedsAux (hes : List VkcbStitchHeModel) (nFaces : Nat) :
    Nat → Nat → List Nat → List Nat × Nat
  | 0, nShells, shells => (shells, nShells)
  | rem + 1, nShells, shells =>
    let seed := nFaces - (rem + 1)
    if shells.getD seed 0 = nFaces then
      let shells0 := shells.set seed nShells
      let (shells1, _) := vkcbBfsExpandFuel hes nFaces nShells nFaces 0 shells0 [seed]
      vkcbBfsSeedsAux hes nFaces rem (nShells + 1) shells1
    else
      vkcbBfsSeedsAux hes nFaces rem nShells shells

/-- Exact connected-component shell assignment `(faceShell, nShells)` computed by
`brep_vkcb_verify_curved_stitch`. -/
def vkcbBfsDecomposeShells (hes : List VkcbStitchHeModel) (nFaces : Nat) : List Nat × Nat :=
  vkcbBfsSeedsAux hes nFaces nFaces 0 (List.replicate nFaces nFaces)

/-- Signed 1-chain boundary contribution of all half-edges to geometric edge `e`
(`+1` for `sense = 1`, `-1` for `sense = 0`). -/
def vkcbEdgeBoundaryFlux (hes : List VkcbStitchHeModel) (e : Nat) : Int :=
  hes.foldl (fun acc he =>
    if he.edgeId = e then acc + (if he.sense = 1 then 1 else -1) else acc) 0

/-- Signed 0-chain vertex boundary contribution of all half-edges on vertex `v`
(`+1` for incoming `v1 = v`, `-1` for outgoing `v0 = v`). -/
def vkcbVertBoundaryFlux (hes : List VkcbStitchHeModel) (v : Nat) : Int :=
  hes.foldl (fun acc he =>
    acc + (if he.v1 = v then 1 else 0) - (if he.v0 = v then 1 else 0)) 0

/-- Exact single-hop face-adjacency across twin half-edges. -/
def vkcbFaceAdj (hes : List VkcbStitchHeModel) (f1 f2 : Nat) : Prop :=
  ∃ (h : Nat) (hh : h < hes.length),
    (hes[h]'hh).faceId = f1 ∧ (hes.getD (hes[h]'hh).twin default).faceId = f2

/-- Exact reflexive-transitive face reachability across twin half-edges. -/
inductive vkcbFaceReachable (hes : List VkcbStitchHeModel) : Nat → Nat → Prop
  | refl (f : Nat) : vkcbFaceReachable hes f f
  | step {f1 f2 f3 : Nat} :
      vkcbFaceAdj hes f1 f2 → vkcbFaceReachable hes f2 f3 → vkcbFaceReachable hes f1 f3

/-- Exact `CReal³` UV-cell path-connectedness predicate (continuous path in `CReal²` avoiding
zeroes of all leaf surfaces of `otherSol`). -/
noncomputable def vkcbUvPointOffSolidBnd (faceSurf : VkabSurfModel)
    (otherSol : VkabSolidDescModel) (u v : CReal) : Prop :=
  let p := vkcbChartReal faceSurf u v
  ∀ (i : Nat) (hi : i < otherSol.nodes.length),
    let nd := otherSol.nodes[i]'hi
    nd.op = vkabCsgLeaf →
      let s := otherSol.surfs.getD nd.leftIdx default
      vkabSurfEvalReal s p ≠ (0 : CReal) ∧
      (nd.hasSlab = 1 →
        let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
        let dx := p.1 - ofI s.cx
        let dy := p.2.1 - ofI s.cy
        let dz := p.2.2 - ofI s.cz
        let lz := dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz
        lz ≠ ofI nd.zLo ∧ lz ≠ ofI nd.zHi)

/-- Exact `CReal³` interior/exterior/boundary classification of `otherSol` at point `p : Pt3`
matching bottom-up `vkcbClassifyCsgQ` (with slabs). -/
noncomputable def vkcbEvalCsgNodeRealStep (surfs : List VkabSurfModel) (p : Pt3)
    (acc : List Int) (nd : VkabCsgNodeModel) : Int :=
  open Classical in
  let ofI (z : Int) : CReal := CReal.ofRat (z : Rat)
  if nd.op = vkabCsgLeaf then
    let s := surfs.getD nd.leftIdx default
    let v := vkabSurfEvalReal s p
    let sgn0 : Int := if v < (0 : CReal) then -1 else if (0 : CReal) < v then 1 else 0
    let base : Int := if nd.rightIdx = 0 then sgn0 else -sgn0
    if nd.hasSlab = 0 then base
    else
      let dx := p.1 - ofI s.cx
      let dy := p.2.1 - ofI s.cy
      let dz := p.2.2 - ofI s.cz
      let lz := dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz
      let slabS : Int :=
        if lz < ofI nd.zLo ∨ ofI nd.zHi < lz then 1
        else if lz = ofI nd.zLo ∨ lz = ofI nd.zHi then 0
        else -1
      if base < slabS then slabS else base
  else if nd.op = vkabCsgUnion then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sb < sa then sb else sa
  else if nd.op = vkabCsgInter then
    let sa := acc.getD nd.leftIdx 1
    let sb := acc.getD nd.rightIdx 1
    if sa < sb then sb else sa
  else if nd.op = vkabCsgDiff then
    let sa := acc.getD nd.leftIdx 1
    let nsb := -(acc.getD nd.rightIdx 1)
    if sa < nsb then nsb else sa
  else
    -(acc.getD nd.leftIdx 1)

noncomputable def vkcbEvalCsgRealAux (surfs : List VkabSurfModel) (p : Pt3)
    (nodes : List VkabCsgNodeModel) (acc : List Int) : List Int :=
  match nodes with
  | [] => acc
  | nd :: rest =>
    vkcbEvalCsgRealAux surfs p rest (acc ++ [vkcbEvalCsgNodeRealStep surfs p acc nd])

noncomputable def vkcbClassifyCsgReal (sol : VkabSolidDescModel) (p : Pt3) : Int :=
  let vals := vkcbEvalCsgRealAux sol.surfs p sol.nodes []
  vals.getD (sol.nodes.length - 1) 1

/-- Exact `CReal³` closed solid set defined by `sol` (`vkcbClassifyCsgReal sol p ≤ 0`). -/
noncomputable def vkcbSolidSet3 (sol : VkabSolidDescModel) : Set3 :=
  fun p => vkcbClassifyCsgReal sol p ≤ 0

end

end LeanQbe.T.Examples.BRep.Ref
