/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi

/-!
# Pure Mathematical Reference Model for Exact Plane/Quadric/Torus SSI Curve-Graph & 3-Cell
  Analytic CSG Producer (`BRep/Ref/QuadricCsgProd.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable def`) for Track `T2a`
(`P6-5`) verified exact analytic CSG production:
1. Exact implicit analytic surface evaluation, outward gradient, axial slab containment, and
   `CReal³` solid semantics across all 5 canonical surface kinds (`PLANE`, `CYLINDER`, `CONE`,
   `SPHERE`, `TORUS`).
2. Exact plane–quadric & quadric–quadric/torus SSI pair classifier (`qcsgClassifySsiPair`)
   with exact conic coefficients & discriminants.
3. Exact 3-way curvature-jet cyclic sector comparator (`qcsgSectorJetCmp`) & sorted-permutation
   branch sector rings linking directly to `QuadricSsi.qssiSectorJetLt`.
4. Exact 3-cell Boolean partition producer (`qcsgProduceCells`), 2-face boundary extractor
   (`qcsgExtractOutFaces`), cellular twin-pair shell decomposer (`qcsgPairBoundarySectors`),
   and produced-graph self-verification bridging directly to `QuadricSsi.QssiAllOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Fixed Pure-GPR Bounds, Surface Tags, & SSI Curve Classification Tags -/

abbrev qcsgMaxSurfs : Nat := 4096
abbrev qcsgMaxBranches : Nat := 4096
abbrev qcsgMaxSectors : Nat := 16384
abbrev qcsgMaxCells : Nat := 4096
abbrev qcsgMaxFaces : Nat := 16384

abbrev qcsgEvalBound : Int := 8192
abbrev qcsgPlaneAxisBound : Int := 64
abbrev qcsgQuadAxisBound : Int := 32
abbrev qcsgPlaneDBound : Int := 268435456
abbrev qcsgSectorBound : Int := 1048576
abbrev qcsgMaxDenom : Nat := 1048576

abbrev qcsgEvalErr : Int := 2

abbrev qcsgSsiEmpty : Nat := 0
abbrev qcsgSsiCoincident : Nat := 1
abbrev qcsgSsiTangentPt : Nat := 2
abbrev qcsgSsiTangentLine : Nat := 3
abbrev qcsgSsiLine : Nat := 4
abbrev qcsgSsiConicCircle : Nat := 5
abbrev qcsgSsiConicEllipse : Nat := 6
abbrev qcsgSsiConicParabola : Nat := 7
abbrev qcsgSsiConicHyperbola : Nat := 8
abbrev qcsgSsiQuarticSpace : Nat := 9

abbrev qcsgSurfActiveFlag : Nat := 1
abbrev qcsgSurfFiniteSlabFlag : Nat := 3

def qcsgInEvalBound (v : Int) : Prop :=
  -qcsgEvalBound ≤ v ∧ v ≤ qcsgEvalBound

def qcsgInPlaneAxisBound (v : Int) : Prop :=
  -qcsgPlaneAxisBound ≤ v ∧ v ≤ qcsgPlaneAxisBound

def qcsgInQuadAxisBound (v : Int) : Prop :=
  -qcsgQuadAxisBound ≤ v ∧ v ≤ qcsgQuadAxisBound

def qcsgInPlaneDBound (v : Int) : Prop :=
  -qcsgPlaneDBound ≤ v ∧ v ≤ qcsgPlaneDBound

def qcsgInSectorBound (v : Int) : Prop :=
  -qcsgSectorBound ≤ v ∧ v ≤ qcsgSectorBound

/-- Exact `BoolOp` corresponding to `op ∈ {0, 1, 2}`. -/
def qcsgBoolOpOfNat (op : Nat) : BoolOp :=
  if op = 0 then .union else if op = 1 then .inter else .diff

/-- Exact integer sign `{-1, 0, +1}`. -/
def qcsgIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

/-- Exact intersection sign combiner on `{-1 (IN), 0 (ON), +1 (OUT)}`. -/
def qcsgCombineInterSign (a b : Int) : Int :=
  if a = 1 ∨ b = 1 then 1
  else if a = 0 ∨ b = 0 then 0
  else -1

/-! ## 2. LP64 Producer Record Models -/

/-- Pure mathematical model of 128-byte `BrepQcsgSurf`. -/
structure QcsgSurfModel where
  surfId : Nat
  kind : Nat
  solidId : Nat
  inward : Nat
  cx : Int
  cy : Int
  cz : Int
  ax : Int
  ay : Int
  az : Int
  param1 : Int
  param2 : Int
  zLo : Int
  zHi : Int
  denom : Nat
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepQcsgGradOut`. -/
structure QcsgGradOutModel where
  gx : Int
  gy : Int
  gz : Int
  sign : Int
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 128-byte `BrepQcsgSsiResult`. -/
structure QcsgSsiResultModel where
  ssiKind : Nat
  sameSense : Int
  algDeg : Int
  disc : Int
  cA : Int
  cB : Int
  cC : Int
  cD : Int
  cE : Int
  cF : Int
  surfA : Nat
  surfB : Nat
  aux0 : Int
  aux1 : Int
  isTangent : Nat
  pad : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepQcsgSector`. -/
structure QcsgSectorModel where
  branchId : Nat
  faceId : Nat
  cellCw : Nat
  cellCcw : Nat
  orientBit : Nat
  tx : Int
  ty : Int
  kappa : Int
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepQcsgCell`. -/
structure QcsgCellModel where
  cellId : Nat
  inA : Nat
  inB : Nat
  kept : Nat
  isUnbounded : Nat
  compId : Nat
  flags : Nat
  pad : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepQcsgFacePatch`. -/
structure QcsgFacePatchModel where
  faceId : Nat
  surfId : Nat
  cellPos : Nat
  cellNeg : Nat
  origShell : Nat
  uvLoopId : Nat
  onBoundary : Nat
  outOrient : Int
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepQcsgOutFace`. -/
structure QcsgOutFaceModel where
  outIdx : Nat
  srcFaceId : Nat
  surfId : Nat
  origShell : Nat
  cellIn : Nat
  cellOut : Nat
  orient : Int
  uvLoopId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 32-byte `BrepQcsgTwinPair`. -/
structure QcsgTwinPairModel where
  branchId : Nat
  secA : Nat
  secB : Nat
  sharedCell : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 64-byte `BrepQcsgBranch`. -/
structure QcsgBranchModel where
  branchId : Nat
  surfA : Nat
  surfB : Nat
  sectorFirst : Nat
  sectorDeg : Nat
  isTangent : Nat
  pad0 : Nat
  pad1 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical model of 128-byte `BrepQcsgGraph` metadata. -/
structure QcsgGraphMetaModel where
  nSurfs : Nat
  nBranches : Nat
  nSectors : Nat
  nCells : Nat
  nFaces : Nat
  op : Nat
  flags : Nat
  pad0 : Nat
  pad1 : Nat
  pad2 : Nat
  pad3 : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Exact Analytic Surface Validity, Implicit Evaluation, Gradient, & `CReal³` Lift -/

/-- Exact validity predicate for `BrepQcsgSurf` across all 5 canonical analytic surface kinds. -/
def QcsgSurfOk (s : QcsgSurfModel) : Prop :=
  s.kind ≤ qssiSurfTorus ∧ s.solidId ≤ 1 ∧ s.inward ≤ 1 ∧
  1 ≤ s.denom ∧ s.denom ≤ qcsgMaxDenom ∧
  (s.flags = qcsgSurfActiveFlag ∨ s.flags = qcsgSurfFiniteSlabFlag) ∧
  qcsgInEvalBound s.cx ∧ qcsgInEvalBound s.cy ∧ qcsgInEvalBound s.cz ∧
  qcsgInEvalBound s.zLo ∧ qcsgInEvalBound s.zHi ∧
  (s.flags = qcsgSurfFiniteSlabFlag →
    (s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfCone) ∧ s.zLo < s.zHi) ∧
  (s.kind = qssiSurfPlane →
    qcsgInPlaneAxisBound s.ax ∧ qcsgInPlaneAxisBound s.ay ∧ qcsgInPlaneAxisBound s.az ∧
    (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) ∧
    qcsgInPlaneDBound s.param1 ∧ s.param2 = 0) ∧
  (s.kind = qssiSurfCylinder →
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) ∧
    1 ≤ s.param1 ∧ s.param1 ≤ qcsgEvalBound ∧ s.param2 = 0) ∧
  (s.kind = qssiSurfCone →
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) ∧
    1 ≤ s.param1 ∧ s.param1 ≤ qcsgQuadAxisBound ∧
    1 ≤ s.param2 ∧ s.param2 ≤ qcsgQuadAxisBound) ∧
  (s.kind = qssiSurfSphere →
    s.ax = 0 ∧ s.ay = 0 ∧ s.az = 0 ∧
    1 ≤ s.param1 ∧ s.param1 ≤ qcsgEvalBound ∧ s.param2 = 0) ∧
  (s.kind = qssiSurfTorus →
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    s.ax * s.ax + s.ay * s.ay + s.az * s.az = 1 ∧
    1 ≤ s.param2 ∧ s.param2 < s.param1 ∧ s.param1 ≤ qcsgEvalBound)

/-- Exact zero-`sqrt` polynomial implicit evaluation `F_S(x, y, z)` before `inward` flip. -/
def qcsgSurfEvalRaw (s : QcsgSurfModel) (x y z : Int) : Int :=
  let dx := x - s.cx
  let dy := y - s.cy
  let dz := z - s.cz
  if s.kind = qssiSurfPlane then
    s.ax * x + s.ay * y + s.az * z + s.param1
  else if s.kind = qssiSurfCylinder then
    let d2 := dx * dx + dy * dy + dz * dz
    let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
    let dot := dx * s.ax + dy * s.ay + dz * s.az
    d2 * sa - dot * dot - s.param1 * s.param1 * sa
  else if s.kind = qssiSurfCone then
    let d2 := dx * dx + dy * dy + dz * dz
    let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
    let dot := dx * s.ax + dy * s.ay + dz * s.az
    let kn2 := s.param1 * s.param1
    let kd2 := s.param2 * s.param2
    kd2 * (d2 * sa) - (kd2 + kn2) * (dot * dot)
  else if s.kind = qssiSurfSphere then
    dx * dx + dy * dy + dz * dz - s.param1 * s.param1
  else
    let d2 := dx * dx + dy * dy + dz * dz
    let dot := dx * s.ax + dy * s.ay + dz * s.az
    let rPerp2 := d2 - dot * dot
    let r2 := s.param1 * s.param1
    let m2 := s.param2 * s.param2
    let sv := d2 + r2 - m2
    sv * sv - 4 * r2 * rPerp2

/-- Exact oriented surface sign `{-1 (IN), 0 (ON), +1 (OUT)}`. -/
def qcsgEvalSurfSign (s : QcsgSurfModel) (x y z : Int) : Int :=
  let raw := qcsgIntSign (qcsgSurfEvalRaw s x y z)
  if s.inward = 1 then -raw else raw

/-- Exact polynomial outward gradient & sign matching `brep_qcsg_eval_surf_grad`. -/
def qcsgEvalSurfGrad (s : QcsgSurfModel) (x y z : Int) : QcsgGradOutModel :=
  let dx := x - s.cx
  let dy := y - s.cy
  let dz := z - s.cz
  let sgn := qcsgEvalSurfSign s x y z
  let (gx0, gy0, gz0) :=
    if s.kind = qssiSurfPlane then
      (s.ax, s.ay, s.az)
    else if s.kind = qssiSurfCylinder then
      let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
      let dot := dx * s.ax + dy * s.ay + dz * s.az
      (sa * dx - dot * s.ax, sa * dy - dot * s.ay, sa * dz - dot * s.az)
    else if s.kind = qssiSurfCone then
      let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
      let dot := dx * s.ax + dy * s.ay + dz * s.az
      let kn2 := s.param1 * s.param1
      let kd2 := s.param2 * s.param2
      let kSum := kd2 + kn2
      let ksa := kd2 * sa
      (ksa * dx - kSum * dot * s.ax,
       ksa * dy - kSum * dot * s.ay,
       ksa * dz - kSum * dot * s.az)
    else if s.kind = qssiSurfSphere then
      (dx, dy, dz)
    else
      let d2 := dx * dx + dy * dy + dz * dz
      let dot := dx * s.ax + dy * s.ay + dz * s.az
      let r2 := s.param1 * s.param1
      let m2 := s.param2 * s.param2
      let sv := d2 + r2 - m2
      let c0 := sv - 2 * r2
      let c1 := 2 * r2 * dot
      (c0 * dx + c1 * s.ax, c0 * dy + c1 * s.ay, c0 * dz + c1 * s.az)
  if s.inward = 1 then
    { gx := -gx0, gy := -gy0, gz := -gz0, sign := sgn }
  else
    { gx := gx0, gy := gy0, gz := gz0, sign := sgn }

/-- Axial slab sign `{-1, 0, +1}` for finite cylinder/cone (`flags = 3`). -/
def qcsgSurfSlabSign (s : QcsgSurfModel) (x y z : Int) : Int :=
  let dx := x - s.cx
  let dy := y - s.cy
  let dz := z - s.cz
  let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
  let dot := dx * s.ax + dy * s.ay + dz * s.az
  let lo := s.zLo * sa
  let hi := s.zHi * sa
  if dot < lo ∨ hi < dot then 1
  else if dot = lo ∨ dot = hi then 0
  else -1

/-- Single-primitive solid membership sign (surface sign intersected with axial slab if active). -/
def qcsgEvalPrimSolidSign (s : QcsgSurfModel) (x y z : Int) : Int :=
  let sg := qcsgEvalSurfSign s x y z
  if s.flags = qcsgSurfFiniteSlabFlag then
    qcsgCombineInterSign sg (qcsgSurfSlabSign s x y z)
  else
    sg

/-- Point-in-analytic-solid classification across a finite intersection of primitive surfaces. -/
def qcsgPointInAnalyticSolid (surfs : List QcsgSurfModel) (x y z : Int) : Int :=
  surfs.foldl (fun acc s => qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z)) (-1)

/-- Exact integer-point lift into `Pt3 = CReal × CReal × CReal`. -/
noncomputable def qcsgPtReal (x y z : Int) : Pt3 :=
  (CReal.ofRat (x : Rat), CReal.ofRat (y : Rat), CReal.ofRat (z : Rat))

/-- Exact `CReal`-valued implicit surface polynomial `F_S(p)` (unoriented raw form). -/
noncomputable def qcsgSurfEvalRealRaw (s : QcsgSurfModel) (p : Pt3) : CReal :=
  let cx := CReal.ofRat (s.cx : Rat)
  let cy := CReal.ofRat (s.cy : Rat)
  let cz := CReal.ofRat (s.cz : Rat)
  let ax := CReal.ofRat (s.ax : Rat)
  let ay := CReal.ofRat (s.ay : Rat)
  let az := CReal.ofRat (s.az : Rat)
  let p1 := CReal.ofRat (s.param1 : Rat)
  let p2 := CReal.ofRat (s.param2 : Rat)
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  if s.kind = qssiSurfPlane then
    ax * p.1 + ay * p.2.1 + az * p.2.2 + p1
  else if s.kind = qssiSurfCylinder then
    let d2 := dx * dx + dy * dy + dz * dz
    let sa := ax * ax + ay * ay + az * az
    let dot := dx * ax + dy * ay + dz * az
    d2 * sa - dot * dot - p1 * p1 * sa
  else if s.kind = qssiSurfCone then
    let d2 := dx * dx + dy * dy + dz * dz
    let sa := ax * ax + ay * ay + az * az
    let dot := dx * ax + dy * ay + dz * az
    let kn2 := p1 * p1
    let kd2 := p2 * p2
    kd2 * (d2 * sa) - (kd2 + kn2) * (dot * dot)
  else if s.kind = qssiSurfSphere then
    dx * dx + dy * dy + dz * dz - p1 * p1
  else
    let d2 := dx * dx + dy * dy + dz * dz
    let dot := dx * ax + dy * ay + dz * az
    let rPerp2 := d2 - dot * dot
    let r2 := p1 * p1
    let m2 := p2 * p2
    let sv := d2 + r2 - m2
    sv * sv - CReal.ofRat 4 * r2 * rPerp2

/-- Exact oriented `CReal`-valued implicit surface polynomial `±F_S(p)`. -/
noncomputable def qcsgSurfEvalReal (s : QcsgSurfModel) (p : Pt3) : CReal :=
  let v := qcsgSurfEvalRealRaw s p
  if s.inward = 1 then -v else v

/-- Exact `CReal³` outward polynomial gradient matching `qcsgEvalSurfGrad`. -/
noncomputable def qcsgSurfGradReal (s : QcsgSurfModel) (p : Pt3) : CReal × CReal × CReal :=
  let cx := CReal.ofRat (s.cx : Rat)
  let cy := CReal.ofRat (s.cy : Rat)
  let cz := CReal.ofRat (s.cz : Rat)
  let ax := CReal.ofRat (s.ax : Rat)
  let ay := CReal.ofRat (s.ay : Rat)
  let az := CReal.ofRat (s.az : Rat)
  let p1 := CReal.ofRat (s.param1 : Rat)
  let p2 := CReal.ofRat (s.param2 : Rat)
  let dx := p.1 - cx
  let dy := p.2.1 - cy
  let dz := p.2.2 - cz
  let (gx0, gy0, gz0) :=
    if s.kind = qssiSurfPlane then
      (ax, ay, az)
    else if s.kind = qssiSurfCylinder then
      let sa := ax * ax + ay * ay + az * az
      let dot := dx * ax + dy * ay + dz * az
      (sa * dx - dot * ax, sa * dy - dot * ay, sa * dz - dot * az)
    else if s.kind = qssiSurfCone then
      let sa := ax * ax + ay * ay + az * az
      let dot := dx * ax + dy * ay + dz * az
      let kn2 := p1 * p1
      let kd2 := p2 * p2
      let kSum := kd2 + kn2
      let ksa := kd2 * sa
      (ksa * dx - kSum * dot * ax,
       ksa * dy - kSum * dot * ay,
       ksa * dz - kSum * dot * az)
    else if s.kind = qssiSurfSphere then
      (dx, dy, dz)
    else
      let d2 := dx * dx + dy * dy + dz * dz
      let dot := dx * ax + dy * ay + dz * az
      let r2 := p1 * p1
      let m2 := p2 * p2
      let sv := d2 + r2 - m2
      let c0 := sv - CReal.ofRat 2 * r2
      let c1 := CReal.ofRat 2 * r2 * dot
      (c0 * dx + c1 * ax, c0 * dy + c1 * ay, c0 * dz + c1 * az)
  if s.inward = 1 then (-gx0, -gy0, -gz0) else (gx0, gy0, gz0)

/-- Exact zero-locus of analytic surface `s` in `CReal³`. -/
def qcsgSurfZeroSet3 (s : QcsgSurfModel) : Set3 :=
  fun p => qcsgSurfEvalRealRaw s p = 0

/-- Exact closed implicit solid of a single analytic primitive (including axial slab if active). -/
def qcsgPrimClosedSet3 (s : QcsgSurfModel) : Set3 :=
  fun p =>
    qcsgSurfEvalReal s p ≤ 0 ∧
    (s.flags = qcsgSurfFiniteSlabFlag →
      let dx := p.1 - CReal.ofRat (s.cx : Rat)
      let dy := p.2.1 - CReal.ofRat (s.cy : Rat)
      let dz := p.2.2 - CReal.ofRat (s.cz : Rat)
      let ax := CReal.ofRat (s.ax : Rat)
      let ay := CReal.ofRat (s.ay : Rat)
      let az := CReal.ofRat (s.az : Rat)
      let sa := ax * ax + ay * ay + az * az
      let dot := dx * ax + dy * ay + dz * az
      CReal.ofRat (s.zLo : Rat) * sa ≤ dot ∧ dot ≤ CReal.ofRat (s.zHi : Rat) * sa)

/-- Exact strict interior of a single analytic primitive (including strict axial slab if active). -/
def qcsgPrimStrictInSet3 (s : QcsgSurfModel) : Set3 :=
  fun p =>
    qcsgSurfEvalReal s p < 0 ∧
    (s.flags = qcsgSurfFiniteSlabFlag →
      let dx := p.1 - CReal.ofRat (s.cx : Rat)
      let dy := p.2.1 - CReal.ofRat (s.cy : Rat)
      let dz := p.2.2 - CReal.ofRat (s.cz : Rat)
      let ax := CReal.ofRat (s.ax : Rat)
      let ay := CReal.ofRat (s.ay : Rat)
      let az := CReal.ofRat (s.az : Rat)
      let sa := ax * ax + ay * ay + az * az
      let dot := dx * ax + dy * ay + dz * az
      CReal.ofRat (s.zLo : Rat) * sa < dot ∧ dot < CReal.ofRat (s.zHi : Rat) * sa)

/-! ## 4. Exact Analytic Surface-Surface Intersection (SSI) Pair Classifier -/

/-- Exact plane–quadric/torus SSI pair classification (`pl.kind = 0`). -/
def qcsgClassifyPlaneQuadric (pl q : QcsgSurfModel) : QcsgSsiResultModel :=
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  if q.kind = qssiSurfPlane then
    let nx := pl.ay * q.az - pl.az * q.ay
    let ny := pl.az * q.ax - pl.ax * q.az
    let nz := pl.ax * q.ay - pl.ay * q.ax
    let cr2 := nx * nx + ny * ny + nz * nz
    if cr2 ≠ 0 then
      { ssiKind := qcsgSsiLine, sameSense := 0, algDeg := 1, disc := cr2,
        cA := nx, cB := ny, cC := nz, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := 0, aux1 := na2,
        isTangent := 0, pad := 0 }
    else
      let dot := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
      let gap := q.param1 * na2 - pl.param1 * dot
      if gap = 0 then
        let rawS := if 0 < dot then 1 else -1
        let sense := if pl.inward = q.inward then rawS else -rawS
        { ssiKind := qcsgSsiCoincident, sameSense := sense, algDeg := 0, disc := 0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := dot, aux1 := na2,
          isTangent := 0, pad := 0 }
      else
        { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := gap,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := gap, aux1 := na2,
          isTangent := 0, pad := 0 }
  else if q.kind = qssiSurfCylinder then
    let u2 := q.ax * q.ax + q.ay * q.ay + q.az * q.az
    let nu := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
    let h := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
    if nu = 0 then
      let gap := q.param1 * q.param1 * na2 - h * h
      if gap < 0 then
        { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := gap,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
          isTangent := 0, pad := 0 }
      else if gap = 0 then
        { ssiKind := qcsgSsiTangentLine, sameSense := 0, algDeg := 1, disc := 0,
          cA := q.ax, cB := q.ay, cC := q.az, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
          isTangent := 1, pad := 0 }
      else
        { ssiKind := qcsgSsiLine, sameSense := 0, algDeg := 1, disc := gap,
          cA := q.ax, cB := q.ay, cC := q.az, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
          isTangent := 0, pad := 0 }
    else
      let cA := na2 * u2
      let cC := nu * nu
      let cF := -(q.param1 * q.param1 * cA)
      let disc := -(4 * cA * cC)
      let kind := if cA = cC then qcsgSsiConicCircle else qcsgSsiConicEllipse
      { ssiKind := kind, sameSense := 0, algDeg := 2, disc := disc,
        cA := cA, cB := 0, cC := cC, cD := 0, cE := 0, cF := cF,
        surfA := pl.surfId, surfB := q.surfId, aux0 := nu, aux1 := cA - cC,
        isTangent := 0, pad := 0 }
  else if q.kind = qssiSurfCone then
    let u2 := q.ax * q.ax + q.ay * q.ay + q.az * q.az
    let nu := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
    let m := na2 * u2 - nu * nu
    let h := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
    let kn2 := q.param1 * q.param1
    let kd2 := q.param2 * q.param2
    let cC0 := (kd2 + kn2) * (nu * nu) - kn2 * (na2 * u2)
    if h = 0 then
      if 0 < cC0 then
        { ssiKind := qcsgSsiTangentPt, sameSense := 0, algDeg := 2, disc := -cC0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := 0, aux1 := m,
          isTangent := 1, pad := 0 }
      else if cC0 = 0 then
        { ssiKind := qcsgSsiTangentLine, sameSense := 0, algDeg := 1, disc := 0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := 0, aux1 := m,
          isTangent := 1, pad := 0 }
      else
        { ssiKind := qcsgSsiLine, sameSense := 0, algDeg := 1, disc := -cC0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := pl.surfId, surfB := q.surfId, aux0 := 0, aux1 := m,
          isTangent := 0, pad := 0 }
    else if m = 0 then
      { ssiKind := qcsgSsiConicCircle, sameSense := 0, algDeg := 2,
        disc := -(4 * kd2 * kd2),
        cA := kd2, cB := 0, cC := kd2, cD := 0, cE := 0, cF := -kn2,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := 0,
        isTangent := 0, pad := 0 }
    else
      let cA := kd2 * u2 * m
      let cC := m * cC0
      let cE := -(2 * (kd2 + kn2) * nu * m)
      let cF := kd2 * (u2 * na2) - (kd2 + kn2) * (nu * nu)
      let kind :=
        if 0 < cC0 then qcsgSsiConicEllipse
        else if cC0 = 0 then qcsgSsiConicParabola
        else qcsgSsiConicHyperbola
      { ssiKind := kind, sameSense := 0, algDeg := 2, disc := -cC0,
        cA := cA, cB := 0, cC := cC, cD := 0, cE := cE, cF := cF,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := m,
        isTangent := 0, pad := 0 }
  else if q.kind = qssiSurfSphere then
    let h := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
    let gap := q.param1 * q.param1 * na2 - h * h
    if gap < 0 then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := gap,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 0, pad := 0 }
    else if gap = 0 then
      { ssiKind := qcsgSsiTangentPt, sameSense := 0, algDeg := 2, disc := 0,
        cA := na2, cB := 0, cC := na2, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 1, pad := 0 }
    else
      { ssiKind := qcsgSsiConicCircle, sameSense := 0, algDeg := 2,
        disc := -(4 * na2 * na2),
        cA := na2, cB := 0, cC := na2, cD := 0, cE := 0, cF := -gap,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 0, pad := 0 }
  else
    let h := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
    let sumR := q.param1 + q.param2
    let gap := sumR * sumR * na2 - h * h
    let na := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
    let slabGap := q.param2 * q.param2 * na2 - h * h
    if gap < 0 ∨ (na2 = na * na ∧ slabGap < 0) then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0,
        disc := if gap < 0 then gap else slabGap,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 0, pad := 0 }
    else if gap = 0 ∨ (na2 = na * na ∧ slabGap = 0) then
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 1, pad := 0 }
    else
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4, disc := gap,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := pl.surfId, surfB := q.surfId, aux0 := h, aux1 := na2,
        isTangent := 0, pad := 0 }

/-- Exact curved–curved SSI pair classification (`1 ≤ p1.kind ≤ p2.kind ≤ 4`). -/
def qcsgClassifyCurvedPair (p1 p2 : QcsgSurfModel) (origA origB : Nat) : QcsgSsiResultModel :=
  let dx := p2.cx - p1.cx
  let dy := p2.cy - p1.cy
  let dz := p2.cz - p1.cz
  let d2 := dx * dx + dy * dy + dz * dz
  if p1.kind = qssiSurfCylinder ∧ p2.kind = qssiSurfCylinder then
    let crx := p1.ay * p2.az - p1.az * p2.ay
    let cry := p1.az * p2.ax - p1.ax * p2.az
    let crz := p1.ax * p2.ay - p1.ay * p2.ax
    let cr2 := crx * crx + cry * cry + crz * crz
    let sumR := p1.param1 + p2.param1
    let difR := p1.param1 - p2.param1
    if cr2 = 0 then
      let u1Sq := p1.ax * p1.ax + p1.ay * p1.ay + p1.az * p1.az
      let dot := dx * p1.ax + dy * p1.ay + dz * p1.az
      let r2Num := d2 * u1Sq - dot * dot
      let sum2 := sumR * sumR * u1Sq
      let dif2 := difR * difR * u1Sq
      if r2Num = 0 ∧ p1.param1 = p2.param1 then
        let sense := if p1.inward = p2.inward then 1 else -1
        { ssiKind := qcsgSsiCoincident, sameSense := sense, algDeg := 0, disc := 0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := 0, aux1 := u1Sq,
          isTangent := 0, pad := 0 }
      else if sum2 < r2Num ∨ r2Num < dif2 then
        { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0,
          disc := if sum2 < r2Num then sum2 - r2Num else r2Num - dif2,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u1Sq,
          isTangent := 0, pad := 0 }
      else if r2Num = sum2 ∨ r2Num = dif2 then
        { ssiKind := qcsgSsiTangentLine, sameSense := 0, algDeg := 1, disc := 0,
          cA := p1.ax, cB := p1.ay, cC := p1.az, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u1Sq,
          isTangent := 1, pad := 0 }
      else
        { ssiKind := qcsgSsiLine, sameSense := 0, algDeg := 1, disc := sum2 - r2Num,
          cA := p1.ax, cB := p1.ay, cC := p1.az, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u1Sq,
          isTangent := 0, pad := 0 }
    else
      let sk := dx * crx + dy * cry + dz * crz
      let sk2 := sk * sk
      let sum2 := sumR * sumR * cr2
      let dif2 := difR * difR * cr2
      if sum2 < sk2 then
        { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := sum2 - sk2,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := sk2, aux1 := cr2,
          isTangent := 0, pad := 0 }
      else if sk2 = sum2 then
        { ssiKind := qcsgSsiTangentPt, sameSense := 0, algDeg := 4, disc := 0,
          cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
          surfA := origA, surfB := origB, aux0 := sk2, aux1 := cr2,
          isTangent := 1, pad := 0 }
      else
        let isTan := if sk2 = dif2 then 1 else 0
        let u1Sq := p1.ax * p1.ax + p1.ay * p1.ay + p1.az * p1.az
        let u2Sq := p2.ax * p2.ax + p2.ay * p2.ay + p2.az * p2.az
        let uDot := p1.ax * p2.ax + p1.ay * p2.ay + p1.az * p2.az
        { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4,
          disc := sum2 - sk2,
          cA := u1Sq, cB := 2 * uDot, cC := u2Sq,
          cD := 0, cE := 0, cF := -(p1.param1 * p1.param1),
          surfA := origA, surfB := origB, aux0 := sk2, aux1 := cr2,
          isTangent := isTan, pad := 0 }
  else if p1.kind = qssiSurfCylinder ∧ p2.kind = qssiSurfSphere then
    let u2 := p1.ax * p1.ax + p1.ay * p1.ay + p1.az * p1.az
    let dot := dx * p1.ax + dy * p1.ay + dz * p1.az
    let r2Num := d2 * u2 - dot * dot
    let sumR := p1.param1 + p2.param1
    let difR := p1.param1 - p2.param1
    let sum2 := sumR * sumR * u2
    let dif2 := difR * difR * u2
    if sum2 < r2Num ∨ (p2.param1 < p1.param1 ∧ r2Num < dif2) then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0,
        disc := if sum2 < r2Num then sum2 - r2Num else r2Num - dif2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u2,
        isTangent := 0, pad := 0 }
    else if r2Num = sum2 ∨ (p2.param1 < p1.param1 ∧ r2Num = dif2) then
      { ssiKind := qcsgSsiTangentPt, sameSense := 0, algDeg := 4, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u2,
        isTangent := 1, pad := 0 }
    else if r2Num = 0 ∧ p1.param1 < p2.param1 then
      { ssiKind := qcsgSsiConicCircle, sameSense := 0, algDeg := 2,
        disc := -(4 * u2 * u2),
        cA := u2, cB := 0, cC := u2, cD := 0, cE := 0,
        cF := -(p1.param1 * p1.param1 * u2),
        surfA := origA, surfB := origB, aux0 := 0, aux1 := u2,
        isTangent := 0, pad := 0 }
    else
      let isTan := if r2Num = dif2 then 1 else 0
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4,
        disc := sum2 - r2Num,
        cA := u2, cB := 0, cC := u2, cD := 0, cE := 0,
        cF := -(p2.param1 * p2.param1 * u2),
        surfA := origA, surfB := origB, aux0 := r2Num, aux1 := u2,
        isTangent := isTan, pad := 0 }
  else if p1.kind = qssiSurfSphere ∧ p2.kind = qssiSurfSphere then
    let sumR := p1.param1 + p2.param1
    let difR := p1.param1 - p2.param1
    let sum2 := sumR * sumR
    let dif2 := difR * difR
    if d2 = 0 ∧ p1.param1 = p2.param1 then
      let sense := if p1.inward = p2.inward then 1 else -1
      { ssiKind := qcsgSsiCoincident, sameSense := sense, algDeg := 0, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := 0, aux1 := 0,
        isTangent := 0, pad := 0 }
    else if sum2 < d2 ∨ d2 < dif2 then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0,
        disc := if sum2 < d2 then sum2 - d2 else d2 - dif2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sum2,
        isTangent := 0, pad := 0 }
    else if d2 = sum2 ∨ d2 = dif2 then
      { ssiKind := qcsgSsiTangentPt, sameSense := 0, algDeg := 2, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sum2,
        isTangent := 1, pad := 0 }
    else
      let radN := d2 + p1.param1 * p1.param1 - p2.param1 * p2.param1
      let gap := 4 * d2 * (p1.param1 * p1.param1) - radN * radN
      { ssiKind := qcsgSsiConicCircle, sameSense := 0, algDeg := 2, disc := -gap,
        cA := 4 * d2, cB := 0, cC := 4 * d2, cD := 0, cE := 0, cF := -gap,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := radN,
        isTangent := 0, pad := 0 }
  else if p1.kind = qssiSurfSphere ∧ p2.kind = qssiSurfTorus then
    let outerT := p2.param1 + p2.param2
    let innerT := p2.param1 - p2.param2
    let sumO := outerT + p1.param1
    let difO := p1.param1 - outerT
    let difI := innerT - p1.param1
    if sumO * sumO < d2 ∨ (outerT < p1.param1 ∧ d2 < difO * difO) ∨
       (p1.param1 < innerT ∧ d2 < difI * difI) then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := sumO * sumO - d2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sumO * sumO,
        isTangent := 0, pad := 0 }
    else
      let isTan :=
        if d2 = sumO * sumO ∨ (outerT < p1.param1 ∧ d2 = difO * difO) ∨
           (p1.param1 < innerT ∧ d2 = difI * difI) then 1 else 0
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4,
        disc := sumO * sumO - d2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sumO * sumO,
        isTangent := isTan, pad := 0 }
  else if p1.kind = qssiSurfTorus ∧ p2.kind = qssiSurfTorus then
    let crx := p1.ay * p2.az - p1.az * p2.ay
    let cry := p1.az * p2.ax - p1.ax * p2.az
    let crz := p1.ax * p2.ay - p1.ay * p2.ax
    let sumO := p1.param1 + p1.param2 + p2.param1 + p2.param2
    if d2 = 0 ∧ crx = 0 ∧ cry = 0 ∧ crz = 0 ∧
       p1.param1 = p2.param1 ∧ p1.param2 = p2.param2 then
      let sense := if p1.inward = p2.inward then 1 else -1
      { ssiKind := qcsgSsiCoincident, sameSense := sense, algDeg := 0, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := 0, aux1 := 0,
        isTangent := 0, pad := 0 }
    else if sumO * sumO < d2 then
      { ssiKind := qcsgSsiEmpty, sameSense := 0, algDeg := 0, disc := sumO * sumO - d2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sumO * sumO,
        isTangent := 0, pad := 0 }
    else
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 8,
        disc := sumO * sumO - d2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := sumO * sumO,
        isTangent := if d2 = sumO * sumO then 1 else 0, pad := 0 }
  else if p1.kind = qssiSurfCone ∧ p2.kind = qssiSurfCone then
    let crx := p1.ay * p2.az - p1.az * p2.ay
    let cry := p1.az * p2.ax - p1.ax * p2.az
    let crz := p1.ax * p2.ay - p1.ay * p2.ax
    if d2 = 0 ∧ crx = 0 ∧ cry = 0 ∧ crz = 0 ∧
       p1.param1 * p2.param2 = p2.param1 * p1.param2 then
      let sense := if p1.inward = p2.inward then 1 else -1
      { ssiKind := qcsgSsiCoincident, sameSense := sense, algDeg := 0, disc := 0,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := 0, aux1 := 0,
        isTangent := 0, pad := 0 }
    else
      { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4, disc := d2,
        cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
        surfA := origA, surfB := origB, aux0 := d2, aux1 := 0,
        isTangent := 0, pad := 0 }
  else
    { ssiKind := qcsgSsiQuarticSpace, sameSense := 0, algDeg := 4, disc := d2,
      cA := 0, cB := 0, cC := 0, cD := 0, cE := 0, cF := 0,
      surfA := origA, surfB := origB, aux0 := d2, aux1 := 0,
      isTangent := 0, pad := 0 }

/-- Top-level exact SSI pair classifier across ALL 15 unordered analytic surface pairs. -/
def qcsgClassifySsiPair (sa sb : QcsgSurfModel) : QcsgSsiResultModel :=
  if sa.kind = qssiSurfPlane then
    qcsgClassifyPlaneQuadric sa sb
  else if sb.kind = qssiSurfPlane then
    let res := qcsgClassifyPlaneQuadric sb sa
    { res with surfA := sa.surfId, surfB := sb.surfId }
  else if sa.kind ≤ sb.kind then
    qcsgClassifyCurvedPair sa sb sa.surfId sb.surfId
  else
    qcsgClassifyCurvedPair sb sa sa.surfId sb.surfId

/-! ## 5. Exact Curvature-Jet Cyclic Sector Comparator & In-Place Sorter Models -/

/-- Exact sector jet bounds (`|tx|, |ty|, |kappa| ≤ 2^20`, `(tx, ty) ≠ (0, 0)`). -/
def qcsgSectorJetValid (s : QcsgSectorModel) : Prop :=
  qcsgInSectorBound s.tx ∧ qcsgInSectorBound s.ty ∧ qcsgInSectorBound s.kappa ∧
  (s.tx ≠ 0 ∨ s.ty ≠ 0)

/-- Projection onto `QuadricSsi.QssiSectorModel` (exact 1-to-1 correspondence). -/
def QcsgSectorModel.toQssiSector (s : QcsgSectorModel) (surfId : Nat)
    (flags : BitVec 32) : QssiSectorModel :=
  { branchId := s.branchId
    faceId := s.faceId
    cellCw := s.cellCw
    cellCcw := s.cellCcw
    orientBit := s.orientBit
    flags := flags
    tx := s.tx
    ty := s.ty
    kappa := s.kappa
    surfId := surfId
    pad := 0 }

/-- Exact cyclic knife-edge radial + curvature-jet strict order (identical to `qssiSectorJetLt`). -/
def qcsgSectorJetLt (a b : QcsgSectorModel) : Prop :=
  let ha := qssiHalfPlane a.tx a.ty
  let hb := qssiHalfPlane b.tx b.ty
  if ha ≠ hb then
    ha < hb
  else
    let cross := a.tx * b.ty - a.ty * b.tx
    if cross ≠ 0 then
      0 < cross
    else
      a.kappa < b.kappa

/-- Exact 3-way sector comparator (`-1`, `0`, `+1`) matching `brep_qcsg_sector_jet_cmp`. -/
def qcsgSectorJetCmp (a b : QcsgSectorModel) : Int :=
  let ha := qssiHalfPlane a.tx a.ty
  let hb := qssiHalfPlane b.tx b.ty
  if ha ≠ hb then
    if ha < hb then -1 else 1
  else
    let cross := a.tx * b.ty - a.ty * b.tx
    if 0 < cross then -1
    else if cross < 0 then 1
    else if a.kappa < b.kappa then -1
    else if b.kappa < a.kappa then 1
    else 0

/-- Per-sector structural validity for sorting around `branchId`. -/
def qcsgSectorEntryInputOk (branchId : Nat) (s : QcsgSectorModel) : Prop :=
  s.branchId = branchId ∧ s.cellCw ≠ s.cellCcw ∧ s.orientBit ≤ 1 ∧ qcsgSectorJetValid s

/-- Pairwise distinct jets across a sector slice (guarantees sort succeeds without tie). -/
def qcsgSectorSliceDistinctJets (ls : List QcsgSectorModel) : Prop :=
  ∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length),
    i ≠ j → qcsgSectorJetCmp (ls[i]'hi) (ls[j]'hj) ≠ 0

/-- Strict `qcsgSectorJetLt` sortedness across a sector slice. -/
def qcsgSectorSliceSorted (ls : List QcsgSectorModel) : Prop :=
  ∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length),
    i < j → qcsgSectorJetLt (ls[i]'hi) (ls[j]'hj)

/-- Well-formed unsorted sector-slice input for `brep_qcsg_sort_branch_sectors`. -/
def QcsgSortBranchInputOk (secFirst branchId : Nat) (slice : List QcsgSectorModel) : Prop :=
  2 ≤ slice.length ∧ slice.length ≤ qcsgMaxSectors ∧
  secFirst + slice.length ≤ qcsgMaxSectors ∧
  (∀ (k : Nat) (hk : k < slice.length), qcsgSectorEntryInputOk branchId (slice[k]'hk)) ∧
  qcsgSectorSliceDistinctJets slice

/-! ## 6. Exact 3-Cell Boolean Partition & Boundary Face-Set Producer Models -/

/-- Input validity for a single 3-cell before `kept` is produced. -/
def QcsgCellInputEntryOk (nCells c : Nat) (cl : QcsgCellModel) : Prop :=
  cl.cellId = c ∧ cl.inA ≤ 1 ∧ cl.inB ≤ 1 ∧ cl.isUnbounded ≤ 1 ∧
  cl.compId < nCells ∧ cl.flags = 1 ∧
  (c = 0 → cl.isUnbounded = 1 ∧ cl.inA = 0 ∧ cl.inB = 0) ∧
  (c ≠ 0 → cl.isUnbounded = 0)

/-- Full 3-cell input table validity for `brep_qcsg_produce_bool_3cells`. -/
def QcsgCellsInputOk (cells : List QcsgCellModel) (op : Nat) : Prop :=
  2 ≤ cells.length ∧ cells.length ≤ qcsgMaxCells ∧ op ≤ 2 ∧
  ∀ (c : Nat) (hc : c < cells.length), QcsgCellInputEntryOk cells.length c (cells[c]'hc)

/-- Pure producer updating `kept := qssiBoolOpBit op inA inB`. -/
def qcsgProduceCell (op : Nat) (cl : QcsgCellModel) : QcsgCellModel :=
  { cl with kept := qssiBoolOpBit op cl.inA cl.inB }

def qcsgProduceCells (op : Nat) (cells : List QcsgCellModel) : List QcsgCellModel :=
  cells.map (qcsgProduceCell op)

/-- Projection onto `QuadricSsi.QssiCellModel`. -/
def QcsgCellModel.toQssiCell (cl : QcsgCellModel) : QssiCellModel :=
  { cellId := cl.cellId, inA := cl.inA, inB := cl.inB, kept := cl.kept,
    isUnbounded := cl.isUnbounded, compId := cl.compId,
    flags := BitVec.ofNat 32 cl.flags, pad := 0 }

/-- Validity of produced 3-cell table (`kept` already computed). -/
def QcsgCellsProducedOk (cells : List QcsgCellModel) (op : Nat) : Prop :=
  QcsgCellsInputOk cells op ∧
  ∀ (c : Nat) (hc : c < cells.length),
    let cl := cells[c]'hc
    cl.kept = qssiBoolOpBit op cl.inA cl.inB ∧ (c = 0 → cl.kept = 0)

/-- Input validity for a single arrangement 2-face patch before boundary extraction. -/
def QcsgFacePatchInputEntryOk (nCells nSurfs f : Nat) (p : QcsgFacePatchModel) : Prop :=
  p.faceId = f ∧ p.surfId < nSurfs ∧
  p.cellPos < nCells ∧ p.cellNeg < nCells ∧ p.cellPos ≠ p.cellNeg ∧
  p.origShell ≤ 1 ∧ p.uvLoopId ≠ 0

/-- Full face-patch input validity for `brep_qcsg_extract_bool_faces`. -/
def QcsgFacePatchesInputOk (cells : List QcsgCellModel) (patches : List QcsgFacePatchModel)
    (nSurfs : Nat) : Prop :=
  2 ≤ cells.length ∧ cells.length ≤ qcsgMaxCells ∧
  1 ≤ patches.length ∧ patches.length ≤ qcsgMaxFaces ∧
  2 ≤ nSurfs ∧ nSurfs ≤ qcsgMaxSurfs ∧
  (∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).kept ≤ 1) ∧
  ∀ (f : Nat) (hf : f < patches.length),
    QcsgFacePatchInputEntryOk cells.length nSurfs f (patches[f]'hf)

/-- Pure cell-kept lookup (`0` if OOB). -/
def qcsgCellKept (cells : List QcsgCellModel) (cid : Nat) : Nat :=
  match cells[cid]? with
  | some cl => cl.kept
  | none => 0

/-- Pure per-patch boundary & orientation update matching `brep_qcsg_extract_bool_faces`. -/
def qcsgUpdateFacePatch (cells : List QcsgCellModel) (p : QcsgFacePatchModel) :
    QcsgFacePatchModel :=
  let kp := qcsgCellKept cells p.cellPos
  let kn := qcsgCellKept cells p.cellNeg
  if kp = kn then
    { p with onBoundary := 0, outOrient := 0 }
  else if kn = 1 then
    { p with onBoundary := 1, outOrient := 1 }
  else
    { p with onBoundary := 1, outOrient := -1 }

/-- Pure surviving boundary face extractor with sequential `outIdx` numbering. -/
def qcsgExtractOutFacesAux (cells : List QcsgCellModel) :
    List QcsgFacePatchModel → Nat → List QcsgOutFaceModel
  | [], _ => []
  | p :: rest, idx =>
    let kp := qcsgCellKept cells p.cellPos
    let kn := qcsgCellKept cells p.cellNeg
    if kp = kn then
      qcsgExtractOutFacesAux cells rest idx
    else
      let of : QcsgOutFaceModel :=
        if kn = 1 then
          { outIdx := idx, srcFaceId := p.faceId, surfId := p.surfId,
            origShell := p.origShell, cellIn := p.cellNeg, cellOut := p.cellPos,
            orient := 1, uvLoopId := p.uvLoopId }
        else
          { outIdx := idx, srcFaceId := p.faceId, surfId := p.surfId,
            origShell := p.origShell, cellIn := p.cellPos, cellOut := p.cellNeg,
            orient := -1, uvLoopId := p.uvLoopId }
      of :: qcsgExtractOutFacesAux cells rest (idx + 1)

def qcsgExtractOutFaces (cells : List QcsgCellModel) (patches : List QcsgFacePatchModel) :
    List QcsgOutFaceModel :=
  qcsgExtractOutFacesAux cells patches 0

/-- Count of internal `kept-kept` cancelled walls dropped by `qcsgExtractOutFaces`. -/
def qcsgDroppedWallsCount (cells : List QcsgCellModel) : List QcsgFacePatchModel → Nat
  | [] => 0
  | p :: rest =>
    let kp := qcsgCellKept cells p.cellPos
    let kn := qcsgCellKept cells p.cellNeg
    (if kp = 1 ∧ kn = 1 then 1 else 0) + qcsgDroppedWallsCount cells rest

/-- Projection of produced `QcsgFacePatchModel` onto `QuadricSsi.QssiFaceModel`. -/
def QcsgFacePatchModel.toQssiFace (cells : List QcsgCellModel) (p : QcsgFacePatchModel) :
    QssiFaceModel :=
  let kp := qcsgCellKept cells p.cellPos
  let kn := qcsgCellKept cells p.cellNeg
  let isCancel := kp = 1 ∧ kn = 1
  { faceId := p.faceId
    surfId := p.surfId
    cellPos := p.cellPos
    cellNeg := p.cellNeg
    onBoundary := p.onBoundary
    flip := if p.onBoundary = 1 ∧ p.outOrient = -1 then 1 else 0
    uvLoopId := p.uvLoopId
    flags := if isCancel then qssiFaceCancelledFlags else qssiFaceActiveFlag }

/-- Validity of produced face patch against `cells`. -/
def QcsgFacePatchProducedOk (cells : List QcsgCellModel) (nSurfs f : Nat)
    (p : QcsgFacePatchModel) : Prop :=
  QcsgFacePatchInputEntryOk cells.length nSurfs f p ∧
  let kp := qcsgCellKept cells p.cellPos
  let kn := qcsgCellKept cells p.cellNeg
  (kp = kn → p.onBoundary = 0 ∧ p.outOrient = 0) ∧
  (kn = 1 ∧ kp = 0 → p.onBoundary = 1 ∧ p.outOrient = 1) ∧
  (kn = 0 ∧ kp = 1 → p.onBoundary = 1 ∧ p.outOrient = -1)

/-! ## 7. Exact Cellular Shell Twin-Pairing Decomposer & Produced-Graph Self-Verifier -/

/-- Validity of a sorted cyclic sector ring around one SSI branch before cellular twin pairing. -/
def QcsgDecomposeRingInputOk (branchId secFirst nCells nFaces : Nat)
    (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
    (patches : List QcsgFacePatchModel) : Prop :=
  2 ≤ slice.length ∧ slice.length ≤ qcsgMaxSectors ∧
  secFirst + slice.length ≤ qcsgMaxSectors ∧
  2 ≤ nCells ∧ nCells ≤ qcsgMaxCells ∧ cells.length = nCells ∧
  1 ≤ nFaces ∧ nFaces ≤ qcsgMaxFaces ∧ patches.length = nFaces ∧
  (∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).kept ≤ 1) ∧
  (∀ (k : Nat) (hk : k < slice.length),
    let s := slice[k]'hk
    s.branchId = branchId ∧ s.faceId < nFaces ∧
    s.cellCw < nCells ∧ s.cellCcw < nCells ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ qcsgSectorJetValid s ∧
    (∀ (hf : s.faceId < patches.length),
      let fc := patches[s.faceId]'hf
      let kcw := qcsgCellKept cells s.cellCw
      let kccw := qcsgCellKept cells s.cellCcw
      (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
      (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg) ∧
      fc.onBoundary = (if kcw ≠ kccw then 1 else 0)) ∧
    (∀ (hkn : k + 1 < slice.length),
      let sn := slice[k + 1]'hkn
      qcsgSectorJetLt s sn ∧ s.cellCcw = sn.cellCw)) ∧
  (∀ (hlast : slice.length - 1 < slice.length) (h0 : 0 < slice.length),
    (slice[slice.length - 1]'hlast).cellCcw = (slice[0]'h0).cellCw)

/-- First `0 → 1` (entering-kept) boundary sector index in `slice`, or `slice.length` if none. -/
def qcsgFindFirstEnter (slice : List QcsgSectorModel) (cells : List QcsgCellModel) : Nat → Nat
  | 0 => slice.length
  | m + 1 =>
    let prev := qcsgFindFirstEnter slice cells m
    if prev < slice.length then prev
    else
      match slice[m]? with
      | none => slice.length
      | some s =>
        if qcsgCellKept cells s.cellCw = 0 ∧ qcsgCellKept cells s.cellCcw = 1 then m
        else slice.length

/-- Circular step pairing `0 → 1` entering sectors with the immediately following `1 → 0`
exiting sectors around an SSI branch (emits `k` disjoint manifold twin pairs for `2k` surviving
boundary sectors, handling both `k = 1` transverse and `k ≥ 2` non-manifold pinches!). -/
def qcsgPairWalkAux (brId secFirst : Nat) (slice : List QcsgSectorModel)
    (cells : List QcsgCellModel) (cur inWedge openSec openCell : Nat) :
    Nat → List QcsgTwinPairModel
  | 0 => []
  | rem + 1 =>
    let deg := slice.length
    let nextCur := if cur + 1 = deg then 0 else cur + 1
    match slice[cur]? with
    | none => []
    | some s =>
      let kcw := qcsgCellKept cells s.cellCw
      let kccw := qcsgCellKept cells s.cellCcw
      if kcw = 0 ∧ kccw = 1 then
        qcsgPairWalkAux brId secFirst slice cells nextCur 1 (secFirst + cur) s.cellCcw rem
      else if kcw = 1 ∧ kccw = 0 then
        { branchId := brId, secA := openSec, secB := secFirst + cur, sharedCell := openCell } ::
          qcsgPairWalkAux brId secFirst slice cells nextCur 0 0 0 rem
      else
        qcsgPairWalkAux brId secFirst slice cells nextCur inWedge openSec openCell rem

def qcsgPairBoundarySectors (brId secFirst : Nat) (slice : List QcsgSectorModel)
    (cells : List QcsgCellModel) : List QcsgTwinPairModel :=
  let start := qcsgFindFirstEnter slice cells slice.length
  if start < slice.length then
    qcsgPairWalkAux brId secFirst slice cells start 0 0 0 slice.length
  else
    []

/-- Count of boundary sectors (`kept(cw) ≠ kept(ccw)`) across `slice`. -/
def qcsgSliceBndCount (slice : List QcsgSectorModel) (cells : List QcsgCellModel) : Nat :=
  slice.foldl (fun acc s =>
    acc + if qcsgCellKept cells s.cellCw ≠ qcsgCellKept cells s.cellCcw then 1 else 0) 0

/-- Exact twin-involution lookup induced by a list of disjoint twin pairs. -/
def qcsgTwinLookup : List QcsgTwinPairModel → Nat → Option Nat
  | [], _ => none
  | pr :: rest, idx =>
    if idx = pr.secA then some pr.secB
    else if idx = pr.secB then some pr.secA
    else qcsgTwinLookup rest idx

/-- Exact validity predicate for one produced branch ring (`brep_qcsg_verify_branch_ring`). -/
def QcsgBranchRingProducedOk (br : QcsgBranchModel) (sectors : List QcsgSectorModel)
    (patches : List QcsgFacePatchModel) (nCells : Nat) : Prop :=
  2 ≤ sectors.length ∧ sectors.length ≤ qcsgMaxSectors ∧
  1 ≤ patches.length ∧ patches.length ≤ qcsgMaxFaces ∧
  2 ≤ nCells ∧ nCells ≤ qcsgMaxCells ∧
  2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
  (∀ (k : Nat) (_ : k < br.sectorDeg) (hidx : br.sectorFirst + k < sectors.length),
    let s := sectors[br.sectorFirst + k]'hidx
    s.branchId = br.branchId ∧ s.faceId < patches.length ∧
    s.cellCw < nCells ∧ s.cellCcw < nCells ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ qcsgSectorJetValid s ∧
    (∀ (hf : s.faceId < patches.length),
      let fc := patches[s.faceId]'hf
      (fc.surfId = br.surfA ∨ fc.surfId = br.surfB) ∧ fc.onBoundary ≤ 1 ∧
      (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
      (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)) ∧
    (∀ (_ : k + 1 < br.sectorDeg) (hidx2 : br.sectorFirst + k + 1 < sectors.length),
      let sn := sectors[br.sectorFirst + k + 1]'hidx2
      qcsgSectorJetLt s sn ∧ s.cellCcw = sn.cellCw)) ∧
  (∀ (hlast : br.sectorFirst + br.sectorDeg - 1 < sectors.length)
     (h0 : br.sectorFirst < sectors.length),
    (sectors[br.sectorFirst + br.sectorDeg - 1]'hlast).cellCcw =
      (sectors[br.sectorFirst]'h0).cellCw) ∧
  ((List.range br.sectorDeg).foldl (fun acc k =>
    match sectors[br.sectorFirst + k]? with
    | none => acc
    | some s =>
      match patches[s.faceId]? with
      | none => acc
      | some fc => acc + fc.onBoundary) 0) % 2 = 0

/-- Prefix sum of `sectorDeg` across the first `n` produced branches. -/
def qcsgBranchSectorPrefix (branches : List QcsgBranchModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    qcsgBranchSectorPrefix branches n +
      match branches[n]? with
      | none => 0
      | some br => br.sectorDeg

/-- Top-level composite produced-graph validity (`brep_qcsg_verify_produced_graph`). -/
def QcsgProducedGraphOk (meta_ : QcsgGraphMetaModel)
    (surfs : List QcsgSurfModel) (branches : List QcsgBranchModel)
    (sectors : List QcsgSectorModel) (cells : List QcsgCellModel)
    (patches : List QcsgFacePatchModel) : Prop :=
  meta_.nSurfs = surfs.length ∧ meta_.nBranches = branches.length ∧
  meta_.nSectors = sectors.length ∧ meta_.nCells = cells.length ∧
  meta_.nFaces = patches.length ∧
  meta_.op ≤ 2 ∧ meta_.flags = 1 ∧
  2 ≤ surfs.length ∧ surfs.length ≤ qcsgMaxSurfs ∧
  1 ≤ branches.length ∧ branches.length ≤ qcsgMaxBranches ∧
  2 ≤ sectors.length ∧ sectors.length ≤ qcsgMaxSectors ∧
  2 ≤ cells.length ∧ cells.length ≤ qcsgMaxCells ∧
  1 ≤ patches.length ∧ patches.length ≤ qcsgMaxFaces ∧
  (∀ (i : Nat) (hi : i < surfs.length),
    (surfs[i]'hi).surfId = i ∧ QcsgSurfOk (surfs[i]'hi)) ∧
  QcsgCellsProducedOk cells meta_.op ∧
  (∀ (f : Nat) (hf : f < patches.length),
    QcsgFacePatchProducedOk cells surfs.length f (patches[f]'hf)) ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.branchId = b ∧ br.surfA < surfs.length ∧ br.surfB < surfs.length ∧
    br.surfA ≠ br.surfB ∧ br.isTangent ≤ 1 ∧
    br.sectorFirst = qcsgBranchSectorPrefix branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    QcsgBranchRingProducedOk br sectors patches cells.length) ∧
  qcsgBranchSectorPrefix branches branches.length = sectors.length

/-- Projection of `QcsgSurfModel` onto `QuadricSsi.QssiSurfModel`. -/
def QcsgSurfModel.toQssiSurf (s : QcsgSurfModel) : QssiSurfModel :=
  { surfId := s.surfId
    kind := s.kind
    solidId := s.solidId
    flags := if s.inward = 1 then 3#32 else 1#32
    ax := s.ax
    ay := s.ay
    az := s.az
    param1 := if s.kind = qssiSurfPlane then 0 else s.param1
    param2 := s.param2
    denom := s.denom }

/-- Exact 2-chain flux contribution of a `QcsgFacePatchModel` summed across adjacent cells. -/
noncomputable def qcsgCellFaceFlux (cells : List QcsgCellModel) (p : QcsgFacePatchModel)
    (fluxVal : CReal) : CReal :=
  let kp := qcsgCellKept cells p.cellPos
  let kn := qcsgCellKept cells p.cellNeg
  (if kn = 1 then fluxVal else (0 : CReal)) +
    (if kp = 1 then -fluxVal else (0 : CReal))

/-- Exact 2-chain flux of the extracted oriented face patch (`0`, `+fluxVal`, or `-fluxVal`). -/
noncomputable def qcsgExtractedFaceFlux (p : QcsgFacePatchModel) (fluxVal : CReal) : CReal :=
  if p.onBoundary = 1 then
    if p.outOrient = -1 then -fluxVal else fluxVal
  else
    (0 : CReal)

/-- Total 2-chain flux across all kept 3-cells. -/
noncomputable def qcsgTotalCellsFlux (cells : List QcsgCellModel)
    (fluxFn : QcsgFacePatchModel → CReal) : List QcsgFacePatchModel → CReal
  | [] => (0 : CReal)
  | p :: rest => qcsgCellFaceFlux cells p (fluxFn p) + qcsgTotalCellsFlux cells fluxFn rest

/-- Total 2-chain flux across extracted oriented boundary faces. -/
noncomputable def qcsgTotalBoundaryFlux (fluxFn : QcsgFacePatchModel → CReal) :
    List QcsgFacePatchModel → CReal
  | [] => (0 : CReal)
  | p :: rest => qcsgExtractedFaceFlux p (fluxFn p) + qcsgTotalBoundaryFlux fluxFn rest

/-- Union of all 3-cell regions selected by predicate `sel` over `QcsgCellModel`. -/
def qcsgSelectedCellsSet3 (cells : List QcsgCellModel) (cellRegion : Nat → Set3)
    (sel : QcsgCellModel → Prop) : Set3 :=
  fun p => ∃ (c : Nat) (hc : c < cells.length), sel (cells[c]'hc) ∧ cellRegion c p

end

end LeanQbe.T.Examples.BRep.Ref
