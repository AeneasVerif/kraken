/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal

/-!
# Pure Mathematical Reference Model for Stage V4a Verified Total 3D Curved Analytic Boolean Engine
  (`BRep/Ref/VKernelAnalyticBool.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable def`, all public decls
prefixed `vkab*` / `Vkab*` for `[M7]`) backing `NativeBRepVKernelAnalyticBool`:
1. Exact 128-bit integer arithmetic & overflow-safe orthonormal-frame 5-surface analytic solid
   evaluator (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`), 128-bit world-space outward
   gradient, non-recursive bottom-up CSG DAG classifier, and algebraic ray-casting parity verifier.
2. Exact 2D DCEL face-trim validator, Fast-Path vs Total CAD Escalation detector, Fast-Path 3-cell
   complex & coincident-wall canceller (`QuadricCsgProd` wire ABI), and `T2b` 3D Collins CAD stack
   constructor + Requicha `cl(int(RawOp op A B))` regularizer + `2k`-sheet pinch decomposer +
   triple-vertex star balance verifier (`AnalyticTotal` wire ABI).
3. Canonical `VkAnalyticShell`, persistent `TopoName` emitter (with `DIFF` & `WR5` cavity flip
   parity), capacity-guarded single-cycle no-slit watertightness validator, `StepExportV3` packer,
   and exact `CReal³` (`Set3`) + `VkabWatertightCellular` semantics.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Constants, Surface/Curve Tags, & Return Codes -/

abbrev vkabCoordBound : Int := 16384
abbrev vkabFrameScaleMax : Nat := 1024
abbrev vkabFrameScaleMaxI : Int := 1024
abbrev vkabRayDirBound : Int := 1024
abbrev vkabMaxCount : Nat := 16384
abbrev vkabMaxNodes : Nat := 256
abbrev vkabMaxHits : Nat := 256
abbrev vkabMaxScaleMul : Nat := 1000000
abbrev vkabStepConeMax6 : Nat := 1570796
abbrev vkabStepConeMax3 : Nat := 1570
abbrev vkabStepMaxFlags : Nat := 3
abbrev vkabStepDirMax : Int := 1073741824

abbrev vkabEvalErr : Int := 2
abbrev vkabOk : Nat := 1
abbrev vkabErrDegenerate : Nat := 3
abbrev vkabErrCapacity : Nat := 5
abbrev vkabErrCertFail : Nat := 6

abbrev vkabClassOutside : Nat := 0
abbrev vkabClassInside : Nat := 1
abbrev vkabClassOnBoundary : Nat := 2

abbrev vkabSurfPlane : Nat := 0
abbrev vkabSurfCylinder : Nat := 1
abbrev vkabSurfCone : Nat := 2
abbrev vkabSurfSphere : Nat := 3
abbrev vkabSurfTorus : Nat := 4

abbrev vkabStepSurfPlane : Nat := 1
abbrev vkabStepSurfCylinder : Nat := 2
abbrev vkabStepSurfSphere : Nat := 3
abbrev vkabStepSurfCone : Nat := 4
abbrev vkabStepSurfTorus : Nat := 5

abbrev vkabCurveLine : Nat := 1
abbrev vkabCurveCircle : Nat := 2
abbrev vkabCurveEllipse : Nat := 3
abbrev vkabCurveBspline : Nat := 4
abbrev vkabCurveRatBspline : Nat := 5

abbrev vkabCsgLeaf : Nat := 0
abbrev vkabCsgUnion : Nat := 1
abbrev vkabCsgInter : Nat := 2
abbrev vkabCsgDiff : Nat := 3
abbrev vkabCsgComp : Nat := 4

abbrev vkabEscHigherJet : Nat := 1
abbrev vkabEscCusp : Nat := 2
abbrev vkabEscCoincident : Nat := 4
abbrev vkabEscTripleVert : Nat := 8

abbrev vkabBrActive : Nat := 1
abbrev vkabBrTangent : Nat := 2
abbrev vkabBrCusp : Nat := 4
abbrev vkabBrCoincident : Nat := 8

/-- Exact coordinate bound `|v| ≤ 16384`. -/
def vkabInCoord (v : Int) : Prop :=
  -vkabCoordBound ≤ v ∧ v ≤ vkabCoordBound

/-- Exact orthonormal frame component bound `|v| ≤ 1024`. -/
def vkabInFrame (v : Int) : Prop :=
  -vkabFrameScaleMaxI ≤ v ∧ v ≤ vkabFrameScaleMaxI

/-- Exact ray direction component bound `|v| ≤ 1024`. -/
def vkabInRayDir (v : Int) : Prop :=
  -vkabRayDirBound ≤ v ∧ v ≤ vkabRayDirBound

/-- Exact signed 64-bit two's-complement representability `[-2^63, 2^63 - 1]`. -/
def vkabInI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Exact integer sign `{-1, 0, +1}`. -/
def vkabIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

/-- Decode numeric opcode `0/1/2` to `BoolOp`. -/
def vkabOpOfNat (op : Nat) : BoolOp :=
  if op = 0 then .union else if op = 1 then .inter else .diff

/-- Exact Boolean operation on `{0, 1}` cell membership bits. -/
def vkabBoolOpBit (op inA inB : Nat) : Nat :=
  if op = 0 then
    if inA = 1 ∨ inB = 1 then 1 else 0
  else if op = 1 then
    if inA = 1 ∧ inB = 1 then 1 else 0
  else
    if inA = 1 ∧ inB = 0 then 1 else 0

/-- Map V3/Vkab surface kind (`0..4`) to StepExportV3 ISO 10303-42 kind (`1..5`, Cone/Sphere). -/
def vkabSurfKindToStepV3 (k : Nat) : Nat :=
  if k = vkabSurfPlane then vkabStepSurfPlane
  else if k = vkabSurfCylinder then vkabStepSurfCylinder
  else if k = vkabSurfSphere then vkabStepSurfSphere
  else if k = vkabSurfCone then vkabStepSurfCone
  else vkabStepSurfTorus

/-! ## 2. Exact Signed 128-Bit Integer Model -/

/-- Exact signed 128-bit integer stored as `(lo : Nat < 2^64, hi : Int ∈ [-2^63, 2^63-1])`. -/
structure VkabI128Model where
  lo : Nat
  hi : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact mathematical value `hi * 2^64 + lo`. -/
def vkabI128Val (x : VkabI128Model) : Int :=
  x.hi * (2 ^ 64 : Int) + (x.lo : Int)

/-- Encode any mathematical integer `v ∈ [-2^127, 2^127-1]` into canonical `VkabI128Model`. -/
def vkabI128OfInt (v : Int) : VkabI128Model :=
  let lo := (v % (2 ^ 64 : Int)).toNat
  let hi := (v - (lo : Int)) / (2 ^ 64 : Int)
  { lo := lo, hi := hi }

/-- Exact unsigned 64x64 high word `floor((ua * ub) / 2^64)`. -/
def vkabUmul64Hi (ua ub : Nat) : Nat :=
  (ua * ub) / (2 ^ 64)

/-- Exact signed 64x64 high word `floor((a * b) / 2^64)`. -/
def vkabMul128Hi (a b : Int) : Int :=
  Int.ediv (a * b) (2 ^ 64 : Int)

/-- Exact comparison `sign(a * b - c * d) ∈ {-1, 0, +1}`. -/
def vkabCmpMul128 (a b c d : Int) : Int :=
  vkabIntSign (a * b - c * d)

/-! ## 3. Analytic Surface, Gradient, CSG Solid, & Ray Classification Models -/

/-- 32-byte exact integer 3D point model (`BrepVkabPt3`). -/
structure VkabPt3Model where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

/-- 128-byte orthonormal-frame analytic surface model (`BrepVkabSurf`, V3 `BrepVkSsiSurf` ABI). -/
structure VkabSurfModel where
  surfId     : Nat
  kind       : Nat
  frameScale : Nat
  cx         : Int
  cy         : Int
  cz         : Int
  ux         : Int
  uy         : Int
  uz         : Int
  vx         : Int
  vy         : Int
  vz         : Int
  wx         : Int
  wy         : Int
  wz         : Int
  r1         : Int
  r2         : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact validity predicate checked by `brep_vkab_check_surf`. -/
def VkabSurfValid (s : VkabSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind ≤ vkabSurfTorus ∧
  1 ≤ s.frameScale ∧ s.frameScale ≤ vkabFrameScaleMax ∧
  vkabInCoord s.cx ∧ vkabInCoord s.cy ∧ vkabInCoord s.cz ∧
  vkabInFrame s.ux ∧ vkabInFrame s.uy ∧ vkabInFrame s.uz ∧
  vkabInFrame s.vx ∧ vkabInFrame s.vy ∧ vkabInFrame s.vz ∧
  vkabInFrame s.wx ∧ vkabInFrame s.wy ∧ vkabInFrame s.wz ∧
  vkabInCoord s.r1 ∧ vkabInCoord s.r2 ∧
  let sc : Int := (s.frameScale : Int)
  let s2 : Int := sc * sc
  s.ux * s.ux + s.uy * s.uy + s.uz * s.uz = s2 ∧
  s.vx * s.vx + s.vy * s.vy + s.vz * s.vz = s2 ∧
  s.wx * s.wx + s.wy * s.wy + s.wz * s.wz = s2 ∧
  s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
  s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
  s.wx * s.ux + s.wy * s.uy + s.wz * s.uz = 0 ∧
  (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
    (s.ux * s.vy - s.uy * s.vx) * s.wz = s2 * sc ∧
  ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) ∧
  (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2) ∧
  (s.kind = vkabSurfTorus → 0 < s.r2 ∧ s.r2 < s.r1)

/-- Local scaled coordinates `(lx, ly, lz) = s * (X, Y, Z)` of point `(px, py, pz)` on `s`. -/
def vkabSurfLocalCoords (s : VkabSurfModel) (px py pz : Int) : Int × Int × Int :=
  let dx := px - s.cx
  let dy := py - s.cy
  let dz := pz - s.cz
  ( dx * s.ux + dy * s.uy + dz * s.uz
  , dx * s.vx + dy * s.vy + dz * s.vz
  , dx * s.wx + dy * s.wy + dz * s.wz )

/-- Exact integer implicit polynomial value `F(px, py, pz)` for all 5 analytic surfaces. -/
def vkabSurfEvalRaw (s : VkabSurfModel) (px py pz : Int) : Int :=
  let (lx, ly, lz) := vkabSurfLocalCoords s px py pz
  let sc : Int := (s.frameScale : Int)
  if s.kind = vkabSurfPlane then
    lz
  else if s.kind = vkabSurfCylinder then
    let sr1 := sc * s.r1
    (lx * lx + ly * ly) - sr1 * sr1
  else if s.kind = vkabSurfCone then
    (s.r2 * s.r2) * (lx * lx + ly * ly) - (s.r1 * s.r1) * (lz * lz)
  else if s.kind = vkabSurfSphere then
    let sr1 := sc * s.r1
    (lx * lx + ly * ly + lz * lz) - sr1 * sr1
  else
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let sr1 := sc * s.r1
    let sr2 := sc * s.r2
    let sr1_2 := sr1 * sr1
    let sr2_2 := sr2 * sr2
    let q := rho2 + lz2 + sr1_2 - sr2_2
    q * q - (4 * sr1_2) * rho2

/-- Exact implicit sign `{-1, 0, +1}` with optional `inward` flip (`0/1`). -/
def vkabSurfEvalSign (s : VkabSurfModel) (px py pz : Int) (inward : Nat) : Int :=
  let sgn := vkabIntSign (vkabSurfEvalRaw s px py pz)
  if inward = 0 then sgn else -sgn

/-- Exact world-space positive-scaled outward gradient `(gx, gy, gz)` in `ℤ³`. -/
def vkabSurfGradVec (s : VkabSurfModel) (px py pz : Int) : Int × Int × Int :=
  let (lx, ly, lz) := vkabSurfLocalCoords s px py pz
  let (glx, gly, glz) : Int × Int × Int :=
    if s.kind = vkabSurfPlane then
      (0, 0, 1)
    else if s.kind = vkabSurfCylinder then
      (lx, ly, 0)
    else if s.kind = vkabSurfCone then
      let r2_2 := s.r2 * s.r2
      let r1_2 := s.r1 * s.r1
      (r2_2 * lx, r2_2 * ly, -(r1_2 * lz))
    else if s.kind = vkabSurfSphere then
      (lx, ly, lz)
    else
      let sc : Int := (s.frameScale : Int)
      let sr1 := sc * s.r1
      let sr2 := sc * s.r2
      let d2 := lx * lx + ly * ly + lz * lz
      let qxy := d2 - sr1 * sr1 - sr2 * sr2
      let qz := d2 + sr1 * sr1 - sr2 * sr2
      (lx * qxy, ly * qxy, lz * qz)
  ( glx * s.ux + gly * s.vx + glz * s.wx
  , glx * s.uy + gly * s.vy + glz * s.wy
  , glx * s.uz + gly * s.vz + glz * s.wz )

/-- 64-byte gradient + sign output model (`BrepVkabGradOut`). -/
structure VkabGradOutModel where
  gx    : VkabI128Model
  gy    : VkabI128Model
  gz    : VkabI128Model
  sign  : Int
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact `BrepVkabGradOut` computed by `brep_vkab_eval_surf_grad`. -/
def vkabComputeGradOut (s : VkabSurfModel) (px py pz : Int) : VkabGradOutModel :=
  let (gx, gy, gz) := vkabSurfGradVec s px py pz
  let sgn := vkabIntSign (vkabSurfEvalRaw s px py pz)
  let nz := if gx ≠ 0 ∨ gy ≠ 0 ∨ gz ≠ 0 then 1 else 0
  { gx := vkabI128OfInt gx, gy := vkabI128OfInt gy, gz := vkabI128OfInt gz
    sign := sgn, flags := nz }

/-- Exact `CReal³` implicit polynomial evaluation of `s` at `p : Pt3`. -/
noncomputable def vkabSurfEvalReal (s : VkabSurfModel) (p : Pt3) : CReal :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let dx := p.1 - ofI s.cx
  let dy := p.2.1 - ofI s.cy
  let dz := p.2.2 - ofI s.cz
  let lx := dx * ofI s.ux + dy * ofI s.uy + dz * ofI s.uz
  let ly := dx * ofI s.vx + dy * ofI s.vy + dz * ofI s.vz
  let lz := dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz
  let sc := ofI (s.frameScale : Int)
  if s.kind = vkabSurfPlane then
    lz
  else if s.kind = vkabSurfCylinder then
    let sr1 := sc * ofI s.r1
    (lx * lx + ly * ly) - sr1 * sr1
  else if s.kind = vkabSurfCone then
    let r1 := ofI s.r1; let r2 := ofI s.r2
    (r2 * r2) * (lx * lx + ly * ly) - (r1 * r1) * (lz * lz)
  else if s.kind = vkabSurfSphere then
    let sr1 := sc * ofI s.r1
    (lx * lx + ly * ly + lz * lz) - sr1 * sr1
  else
    let rho2 := lx * lx + ly * ly
    let lz2 := lz * lz
    let sr1 := sc * ofI s.r1; let sr2 := sc * ofI s.r2
    let sr1_2 := sr1 * sr1; let sr2_2 := sr2 * sr2
    let q := rho2 + lz2 + sr1_2 - sr2_2
    q * q - (ofI 4 * sr1_2) * rho2

/-- Exact `CReal³` half-space / closed primitive solid induced by `s` (with `inward ∈ {0, 1}`). -/
noncomputable def vkabSurfHalfSet3 (s : VkabSurfModel) (inward : Nat) : Set3 :=
  fun p =>
    let v := vkabSurfEvalReal s p
    if inward = 0 then v ≤ (0 : CReal) else (0 : CReal) ≤ v

/-- 64-byte bottom-up CSG DAG node model (`BrepVkabCsgNode`). -/
structure VkabCsgNodeModel where
  op       : Nat
  leftIdx  : Nat
  rightIdx : Nat
  hasSlab  : Nat
  zLo      : Int
  zHi      : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact CSG solid descriptor (`BrepVkabSolidDesc`). -/
structure VkabSolidDescModel where
  surfs : List VkabSurfModel
  nodes : List VkabCsgNodeModel
  deriving DecidableEq, Repr, Inhabited

/-- Validity of one CSG node at index `i` over `nSurfs` surfaces. -/
def VkabCsgNodeValid (nSurfs i : Nat) (nd : VkabCsgNodeModel) : Prop :=
  if nd.op = vkabCsgLeaf then
    nd.leftIdx < nSurfs ∧ nd.rightIdx ≤ 1 ∧ nd.hasSlab ≤ 1 ∧
    (nd.hasSlab = 1 → vkabInI64 nd.zLo ∧ vkabInI64 nd.zHi ∧ nd.zLo < nd.zHi)
  else if nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff then
    nd.leftIdx < i ∧ nd.rightIdx < i
  else if nd.op = vkabCsgComp then
    nd.leftIdx < i
  else False

/-- Validity of a complete analytic CSG solid descriptor. -/
def VkabSolidDescValid (sol : VkabSolidDescModel) : Prop :=
  0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
  0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧
  (∀ (i : Nat) (hi : i < sol.nodes.length),
    let nd := sol.nodes[i]'hi
    VkabCsgNodeValid sol.surfs.length i nd ∧
    (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default)))

/-- Exact step evaluation of node `nd` given previously evaluated scratch values `acc`. -/
def vkabEvalCsgNodeStep (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (acc : List Int) (nd : VkabCsgNodeModel) : Int :=
  if nd.op = vkabCsgLeaf then
    let s := surfs.getD nd.leftIdx default
    let base := vkabSurfEvalSign s pt.x pt.y pt.z nd.rightIdx
    if nd.hasSlab = 0 then base
    else
      let (_, _, lz) := vkabSurfLocalCoords s pt.x pt.y pt.z
      let slabS : Int :=
        if lz < nd.zLo ∨ nd.zHi < lz then 1
        else if lz = nd.zLo ∨ lz = nd.zHi then 0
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

/-- Full bottom-up CSG DAG evaluation producing the scratch sign list. -/
def vkabEvalCsgAux (surfs : List VkabSurfModel) (pt : VkabPt3Model)
    (nodes : List VkabCsgNodeModel) (acc : List Int) : List Int :=
  match nodes with
  | [] => acc
  | nd :: rest => vkabEvalCsgAux surfs pt rest (acc ++ [vkabEvalCsgNodeStep surfs pt acc nd])

/-- Final point-in-solid class (`0=OUTSIDE`, `1=INSIDE`, `2=ON_BOUNDARY`). -/
def vkabClassifyPointCsg (sol : VkabSolidDescModel) (pt : VkabPt3Model) : Nat :=
  let vals := vkabEvalCsgAux sol.surfs pt sol.nodes []
  let fin := vals.getD (sol.nodes.length - 1) 1
  if fin < 0 then vkabClassInside
  else if 0 < fin then vkabClassOutside
  else vkabClassOnBoundary

/-- Exact `CReal³` regularized solid semantics of a bottom-up CSG DAG (`VkabSolidDescModel`). -/
noncomputable def vkabSolidRawSet3Aux (surfs : List VkabSurfModel)
    (nodes : List VkabCsgNodeModel) (acc : List Set3) : List Set3 :=
  match nodes with
  | [] => acc
  | nd :: rest =>
    let cur : Set3 :=
      if nd.op = vkabCsgLeaf then
        let s := surfs.getD nd.leftIdx default
        let base := vkabSurfHalfSet3 s nd.rightIdx
        if nd.hasSlab = 0 then base
        else fun p =>
          let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
          let lz := (p.1 - ofI s.cx) * ofI s.wx + (p.2.1 - ofI s.cy) * ofI s.wy +
            (p.2.2 - ofI s.cz) * ofI s.wz
          base p ∧ ofI nd.zLo ≤ lz ∧ lz ≤ ofI nd.zHi
      else if nd.op = vkabCsgUnion then
        let sa := acc.getD nd.leftIdx (fun _ => False)
        let sb := acc.getD nd.rightIdx (fun _ => False)
        fun p => sa p ∨ sb p
      else if nd.op = vkabCsgInter then
        let sa := acc.getD nd.leftIdx (fun _ => False)
        let sb := acc.getD nd.rightIdx (fun _ => False)
        fun p => sa p ∧ sb p
      else if nd.op = vkabCsgDiff then
        let sa := acc.getD nd.leftIdx (fun _ => False)
        let sb := acc.getD nd.rightIdx (fun _ => False)
        fun p => sa p ∧ ¬ sb p
      else
        let sa := acc.getD nd.leftIdx (fun _ => False)
        fun p => ¬ sa p
    vkabSolidRawSet3Aux surfs rest (acc ++ [cur])

/-- Regularized closed `Set3` denoted by `sol`. -/
noncomputable def vkabSolidSet3 (sol : VkabSolidDescModel) : Set3 :=
  let sets := vkabSolidRawSet3Aux sol.surfs sol.nodes []
  Regularize (sets.getD (sol.nodes.length - 1) (fun _ => False))

/-- Exact ray query model (`BrepVkabRayQuery`). -/
structure VkabRayQueryModel where
  px : Int
  py : Int
  pz : Int
  dx : Int
  dy : Int
  dz : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact ray crossing hit model (`BrepVkabRayHit`). -/
structure VkabRayHitModel where
  surfId : Nat
  faceId : Nat
  tNum   : Int
  tDen   : Nat
  hitX   : Int
  hitY   : Int
  hitZ   : Int
  inTrim : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validity of ray query + strictly increasing transverse hit sequence. -/
def VkabRayClassifyValid (surfs : List VkabSurfModel) (hits : List VkabRayHitModel)
    (ray : VkabRayQueryModel) : Prop :=
  0 < surfs.length ∧ surfs.length ≤ vkabMaxCount ∧ hits.length ≤ vkabMaxHits ∧
  vkabInCoord ray.px ∧ vkabInCoord ray.py ∧ vkabInCoord ray.pz ∧
  vkabInRayDir ray.dx ∧ vkabInRayDir ray.dy ∧ vkabInRayDir ray.dz ∧
  (ray.dx ≠ 0 ∨ ray.dy ≠ 0 ∨ ray.dz ≠ 0) ∧
  (∀ (i : Nat) (hi : i < hits.length),
    let h := hits[i]'hi
    h.surfId < surfs.length ∧ 0 < h.tNum ∧ h.tNum ≤ vkabCoordBound ∧
    1 ≤ h.tDen ∧ h.tDen ≤ vkabFrameScaleMax ∧ h.inTrim ≤ 1 ∧
    vkabInCoord h.hitX ∧ vkabInCoord h.hitY ∧ vkabInCoord h.hitZ ∧
    (∀ (hp : 0 < i),
      let prev := hits[i - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hi)
      prev.tNum * (h.tDen : Int) < h.tNum * (prev.tDen : Int)) ∧
    (h.tDen : Int) * (h.hitX - ray.px) = h.tNum * ray.dx ∧
    (h.tDen : Int) * (h.hitY - ray.py) = h.tNum * ray.dy ∧
    (h.tDen : Int) * (h.hitZ - ray.pz) = h.tNum * ray.dz ∧
    let s := surfs.getD h.surfId default
    VkabSurfValid s ∧ vkabSurfEvalRaw s h.hitX h.hitY h.hitZ = 0 ∧
    let (gx, gy, gz) := vkabSurfGradVec s h.hitX h.hitY h.hitZ
    gx * ray.dx + gy * ray.dy + gz * ray.dz ≠ 0)

/-- Exact odd/even hit parity computed by `brep_vkab_ray_classify_point`. -/
def vkabRayTrimHitCount (hits : List VkabRayHitModel) : Nat :=
  (hits.filter fun h => h.inTrim == 1).length

/-! ## 4. Layer 2 Models: 2D Trim DCEL, Escalation, Fast-Path 3-Cell Complex, & CAD Escalation -/

/-- Walk `steps` links along `hes[cur].next` in a 2D DCEL arrangement. -/
def vkabDcelWalkNext (hes : List Dcel2DHeModel) (start : Nat) : Nat → Nat
  | 0 => start
  | n + 1 => (hes.getD (vkabDcelWalkNext hes start n) default).next

/-- Exact validity checked by `brep_vkab_check_trim_dcel2d` (Stage V3 / `Dcel2DCert` ABI). -/
def VkabTrimDcel2DValid (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
    (cycles : List Dcel2DCycleModel) : Prop :=
  0 < eu.nVerts ∧ eu.nVerts ≤ vkabMaxCount ∧
  0 < eu.nHe ∧ eu.nHe ≤ vkabMaxCount ∧ eu.nHe % 2 = 0 ∧
  2 ≤ eu.nFaces ∧ eu.nFaces ≤ vkabMaxCount ∧
  0 < eu.nCycles ∧ eu.nCycles ≤ vkabMaxCount ∧
  0 < eu.nComponents ∧ eu.nComponents ≤ eu.nVerts ∧
  hes.length = eu.nHe ∧ cycles.length = eu.nCycles ∧
  eu.nVerts + eu.nFaces = eu.nHe / 2 + 1 + eu.nComponents ∧
  eu.nCycles = (eu.nFaces - 1) + eu.nComponents ∧
  (∀ (h : Nat) (hh : h < hes.length),
    let e := hes[h]'hh
    e.vFrom < eu.nVerts ∧ e.vTo < eu.nVerts ∧ e.vFrom ≠ e.vTo ∧
    e.twin < eu.nHe ∧ e.twin ≠ h ∧ e.next < eu.nHe ∧ e.prev < eu.nHe ∧ e.faceId < eu.nFaces ∧
    (hes.getD e.twin default).twin = h ∧ (hes.getD e.twin default).vFrom = e.vTo ∧
    (hes.getD e.twin default).vTo = e.vFrom ∧ (hes.getD e.next default).prev = h ∧
    (hes.getD e.next default).vFrom = e.vTo ∧ (hes.getD e.prev default).next = h ∧
    (hes.getD e.next default).faceId = e.faceId) ∧
  (cycles.foldl (fun acc c => acc + c.cycleLen) 0 = eu.nHe) ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    let cy := cycles[c]'hc
    cy.repHe < eu.nHe ∧ 2 ≤ cy.cycleLen ∧ cy.faceId < eu.nFaces ∧
    (∀ (hp : 0 < c),
      (cycles[c - 1]'(Nat.lt_trans (Nat.sub_lt hp Nat.zero_lt_one) hc)).repHe < cy.repHe) ∧
    vkabDcelWalkNext hes cy.repHe cy.cycleLen = cy.repHe ∧
    ∀ step, step < cy.cycleLen →
      let cur := vkabDcelWalkNext hes cy.repHe step
      (hes.getD cur default).faceId = cy.faceId ∧ (0 < step → cy.repHe < cur))

/-- Pairwise SSI branch summary (`BrepVkabSsiBranchIn`). -/
structure VkabSsiBranchInModel where
  branchId  : Nat
  maxJetOrd : Nat
  flags     : Nat
  sectorDeg : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Vertex summary (`BrepVkabVertIn`). -/
structure VkabVertInModel where
  vertId      : Nat
  surfValence : Nat
  vertKind    : Nat
  flags       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact escalation bitmask computed by `brep_vkab_detect_escalation`. -/
def vkabEscalationMask (branches : List VkabSsiBranchInModel)
    (verts : List VkabVertInModel) : Nat :=
  let m1 := branches.foldl (fun acc b =>
    let a1 := if 2 ≤ b.maxJetOrd then acc ||| vkabEscHigherJet else acc
    let a1t := if (b.flags &&& vkabBrTangent) ≠ 0 then a1 ||| vkabEscHigherJet else a1
    let a2 := if (b.flags &&& vkabBrCusp) ≠ 0 then a1t ||| vkabEscCusp else a1t
    if (b.flags &&& vkabBrCoincident) ≠ 0 then a2 ||| vkabEscCoincident else a2) 0
  verts.foldl (fun acc v =>
    if 3 ≤ v.surfValence then acc ||| vkabEscTripleVert else acc) m1

/-- Open 3-cell witness model (`BrepVkabCellWitness`). -/
structure VkabCellWitnessModel where
  cellId      : Nat
  isUnbounded : Nat
  compId      : Nat
  wit         : VkabPt3Model
  deriving DecidableEq, Repr, Inhabited

/-- Input face-patch incidence model (`BrepVkabPatchIn`). -/
structure VkabPatchInModel where
  faceId     : Nat
  surfId     : Nat
  cellPos    : Nat
  cellNeg    : Nat
  origShell  : Nat
  uvLoopId   : Nat
  coincSense : Int
  coincOwner : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Fast-Path produced 3-cell table (`BrepQcsgCell[]`). -/
def vkabFastBuildCells (solA solB : VkabSolidDescModel) (op : Nat)
    (wits : List VkabCellWitnessModel) : List QcsgCellModel :=
  wits.map fun w =>
    let inA := if w.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA w.wit
    let inB := if w.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB w.wit
    let kept := if w.isUnbounded = 1 then 0 else vkabBoolOpBit op inA inB
    { cellId := w.cellId, inA := inA, inB := inB, kept := kept
      isUnbounded := w.isUnbounded, compId := w.compId, flags := 1, pad := 0 }

/-- Fast-Path face-patch boundary & coincident-wall cancellation. -/
def vkabFastUpdatePatch (cells : List QcsgCellModel) (p : VkabPatchInModel) : QcsgFacePatchModel :=
  let kp := (cells.getD p.cellPos default).kept
  let kn := (cells.getD p.cellNeg default).kept
  if kp = kn ∨ (p.coincSense ≠ 0 ∧ p.coincOwner = 1) then
    { faceId := p.faceId, surfId := p.surfId, cellPos := p.cellPos, cellNeg := p.cellNeg
      origShell := p.origShell, uvLoopId := p.uvLoopId, onBoundary := 0, outOrient := 0 }
  else
    let ori : Int := if kp = 1 then -1 else 1
    { faceId := p.faceId, surfId := p.surfId, cellPos := p.cellPos, cellNeg := p.cellNeg
      origShell := p.origShell, uvLoopId := p.uvLoopId, onBoundary := 1, outOrient := ori }

/-- Fast-Path extracted surviving oriented boundary faces. -/
def vkabFastExtractBndAux (cells : List QcsgCellModel) (ps : List VkabPatchInModel)
    (nextIdx : Nat) : List QcsgOutFaceModel :=
  match ps with
  | [] => []
  | p :: rest =>
    let kp := (cells.getD p.cellPos default).kept
    let kn := (cells.getD p.cellNeg default).kept
    if kp = kn ∨ (p.coincSense ≠ 0 ∧ p.coincOwner = 1) then
      vkabFastExtractBndAux cells rest nextIdx
    else
      let ori : Int := if kp = 1 then -1 else 1
      let cIn := if kp = 1 then p.cellPos else p.cellNeg
      let cOut := if kp = 1 then p.cellNeg else p.cellPos
      { outIdx := nextIdx, srcFaceId := p.faceId, surfId := p.surfId
        origShell := p.origShell, cellIn := cIn, cellOut := cOut
        orient := ori, uvLoopId := p.uvLoopId } :: vkabFastExtractBndAux cells rest (nextIdx + 1)

/-- Fast-Path extracted boundary face list. -/
def vkabFastExtractBnd (cells : List QcsgCellModel) (ps : List VkabPatchInModel) :
    List QcsgOutFaceModel :=
  vkabFastExtractBndAux cells ps 0

/-- Raw unclassified Fast-Path 3-cell records (`kept := 0`) feeding `qcsgProduceCells`. -/
def vkabFastRawCells (solA solB : VkabSolidDescModel)
    (wits : List VkabCellWitnessModel) : List QcsgCellModel :=
  wits.map fun w =>
    let inA := if w.isUnbounded = 1 then 0 else vkabClassifyPointCsg solA w.wit
    let inB := if w.isUnbounded = 1 then 0 else vkabClassifyPointCsg solB w.wit
    { cellId := w.cellId, inA := inA, inB := inB, kept := 0
      isUnbounded := w.isUnbounded, compId := w.compId, flags := 1, pad := 0 }

/-- Exact input + capacity validity predicate decided by `brep_vkab_fast_build_cells_and_walls`. -/
def VkabFastBuildValid (solA solB : VkabSolidDescModel)
    (wits : List VkabCellWitnessModel) (patches : List VkabPatchInModel)
    (scrCap op nSurfsAll cCap pCap bCap : Nat) : Prop :=
  op ≤ 2 ∧ 2 ≤ wits.length ∧ wits.length ≤ qcsgMaxCells ∧
  0 < patches.length ∧ patches.length ≤ qcsgMaxFaces ∧
  0 < nSurfsAll ∧ nSurfsAll ≤ vkabMaxCount ∧
  wits.length ≤ cCap ∧ patches.length ≤ pCap ∧ patches.length ≤ bCap ∧
  (∀ (c : Nat) (hc : c < wits.length),
    let wc := wits[c]'hc
    wc.cellId = c ∧ wc.isUnbounded = (if c = 0 then 1 else 0) ∧
    (0 < c →
      VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
      solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
      vkabInCoord wc.wit.x ∧ vkabInCoord wc.wit.y ∧ vkabInCoord wc.wit.z ∧
      vkabClassifyPointCsg solA wc.wit ≤ 1 ∧ vkabClassifyPointCsg solB wc.wit ≤ 1)) ∧
  (∀ (f : Nat) (hf : f < patches.length),
    let pf := patches[f]'hf
    pf.faceId = f ∧ pf.cellPos < wits.length ∧ pf.cellNeg < wits.length ∧
    pf.cellPos ≠ pf.cellNeg ∧ pf.origShell ≤ 1 ∧ pf.surfId < nSurfsAll ∧ pf.coincOwner ≤ 1 ∧
    (pf.coincSense = 0 ∨ pf.coincSense = 1 ∨ pf.coincSense = -1))

/-- Exact per-branch pinch-twin list emitted by `brep_vkab_decompose_branch_pinches`
(identical to `atotalDecomposeBranchPinch` with canonical `branchId := b`). -/
def vkabDecomposeBranchPinch (cells : List AtotalCadCell3Model)
    (sectors : List AtotalJetSectorModel) (b sf sd : Nat) : List AtotalPinchTwinModel :=
  (atotalDecomposeBranchPinch cells sectors sf sd).map fun t => { t with branchId := b }

/-- Exact concatenated pinch-twin list emitted across all branches. -/
def vkabDecomposeAllPinches (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) :
    List AtotalPinchTwinModel :=
  (List.range branches.length).flatMap fun b =>
    let br := branches.getD b default
    vkabDecomposeBranchPinch cells sectors b br.sectorFirst br.sectorDeg

/-- Exact input + capacity validity predicate decided by `brep_vkab_decompose_branch_pinches`. -/
def VkabDecomposePinchesValid (cells : List AtotalCadCell3Model)
    (brs : List AtotalBranchModel) (secs : List AtotalJetSectorModel) (twCap : Nat) : Prop :=
  0 < cells.length ∧ cells.length ≤ atotalMaxCells ∧
  0 < brs.length ∧ brs.length ≤ atotalMaxBranches ∧
  2 ≤ secs.length ∧ secs.length ≤ atotalMaxSectors ∧
  atotalBranchSecPrefix brs brs.length = secs.length ∧
  (∀ (b : Nat) (hb : b < brs.length),
    let br := brs[b]'hb
    br.branchId = b ∧ br.sectorFirst = atotalBranchSecPrefix brs b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ secs.length) ∧
  (∀ (k : Nat) (hk : k < secs.length), atotalJetValid (secs[k]'hk)) ∧
  ∃ secs' : List AtotalJetSectorModel,
    atotalSortAllBranchesAux secs brs = some secs' ∧
    (∀ (b : Nat) (hb : b < brs.length),
      let br := brs[b]'hb
      AtotalBranchRingWf cells secs' br.sectorFirst br.sectorDeg) ∧
    (vkabDecomposeAllPinches cells brs secs').length ≤ twCap

/-- Exact per-stack initial 3D Collins CAD cell records before Boolean regularization. -/
def vkabCadInitStack (solA solB : VkabSolidDescModel) (wits : List VkabCellWitnessModel)
    (b d2 sf sl : Nat) : List AtotalCadCell3Model :=
  (List.range sl).map fun p =>
    let cid := sf + p
    let isSec := p % 2
    let unb := if p = 0 ∨ p + 1 = sl then 1 else 0
    let inA := if d2 = 2 ∧ isSec = 0 ∧ unb = 0 then
      vkabClassifyPointCsg solA (wits.getD cid default).wit else 0
    let inB := if d2 = 2 ∧ isSec = 0 ∧ unb = 0 then
      vkabClassifyPointCsg solB (wits.getD cid default).wit else 0
    { cellId := cid, baseId := b, stackPos := p, isSection := isSec
      sigmaA := 0, sigmaB := 0, inA := inA, inB := inB
      zLo := 0, zHi := 0, surfId := 0, keep3d := 0, inClosure := 0
      flags := if unb = 1 then atotalFlagUnbounded else atotalFlagActive }

/-- Exact initial 3D Collins CAD cell table built from `(base, wits, solA, solB)`. -/
def vkabCadInitCells (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel) :
    List AtotalCadCell3Model :=
  (List.range base.length).flatMap fun b =>
    let bc := base.getD b default
    vkabCadInitStack solA solB wits b bc.dim2 bc.stackFirst bc.stackLen

/-- Exact count of lower-dimensional zero-measure cells killed by Requicha regularization. -/
def vkabCadKilledLowCount (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) : Nat :=
  (cells.filter fun c =>
    let d2 := (base.getD c.baseId default).dim2
    (d2 < 2 || c.isSection == 1) && c.inClosure == 0).length

/-- Exact input + capacity validity predicate decided by `brep_vkab_cad_escalate_regularize`. -/
def VkabCadEscalateValid (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (scrCap op cCap bCap : Nat) : Prop :=
  op ≤ 2 ∧ 0 < base.length ∧ base.length ≤ atotalMaxBase ∧
  0 < wits.length ∧ wits.length ≤ atotalMaxCells ∧
  adjs.length ≤ atotalMaxAdjs ∧ sheets.length ≤ atotalMaxSheets ∧
  wits.length ≤ cCap ∧ sheets.length ≤ bCap ∧
  atotalStackPrefixSum base base.length = wits.length ∧
  (∀ (b : Nat) (hb : b < base.length),
    let bc := base[b]'hb
    bc.baseId = b ∧ bc.dim2 ≤ 2 ∧ 1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧
    bc.stackFirst = atotalStackPrefixSum base b ∧ bc.stackFirst + bc.stackLen ≤ wits.length ∧
    ∀ p, p < bc.stackLen →
      let cid := bc.stackFirst + p
      let unb := if p = 0 ∨ p + 1 = bc.stackLen then 1 else 0
      let w := wits.getD cid default
      w.cellId = cid ∧ w.isUnbounded = unb ∧
      (bc.dim2 = 2 ∧ p % 2 = 0 ∧ unb = 0 →
        VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
        solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
        vkabInCoord w.wit.x ∧ vkabInCoord w.wit.y ∧ vkabInCoord w.wit.z ∧
        vkabClassifyPointCsg solA w.wit ≤ 1 ∧ vkabClassifyPointCsg solB w.wit ≤ 1)) ∧
  (let init := vkabCadInitCells solA solB base wits
   ∀ (a : Nat) (ha : a < adjs.length),
    let ad := adjs[a]'ha
    ad.lowCell < wits.length ∧ ad.openCell < wits.length ∧
    ¬ atotalIsOpen3DCell base init ad.lowCell ∧ atotalIsOpen3DCell base init ad.openCell) ∧
  (∀ (s : Nat) (hs : s < sheets.length),
    let sh := sheets[s]'hs
    sh.sheetId = s ∧ sh.cellBelow < wits.length ∧ sh.cellAbove < wits.length ∧
    sh.cellBelow ≠ sh.cellAbove)

/-- Exact vertex-star link-sphere balance predicate (`∂(∂C) = 0`) decided iff by
`brep_vkab_check_vertex_stars`. -/
def VkabVertStarsOk (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
    (nBranches : Nat) (verts : List AtotalVertStarModel)
    (incids : List AtotalVertIncidModel) : Prop :=
  0 < cells.length ∧ cells.length ≤ atotalMaxCells ∧
  0 < sheets.length ∧ sheets.length ≤ atotalMaxSheets ∧
  verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
  atotalVertIncPrefix verts verts.length = incids.length ∧
  ∀ (v : Nat) (hv : v < verts.length),
    let vt := verts[v]'hv
    vt.vertId = v ∧ 2 ≤ vt.surfValence ∧
    vt.incFirst = atotalVertIncPrefix verts v ∧
    vt.incFirst + vt.incCount ≤ incids.length ∧
    ∀ (j : Nat) (_ : j < vt.incCount) (hidx : vt.incFirst + j < incids.length),
      let inc := incids[vt.incFirst + j]'hidx
      inc.vertId = v ∧ inc.branchId < nBranches ∧ inc.sheetId < sheets.length ∧
      inc.dirIn ≤ 1 ∧ inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ j ∧
      ∀ (hs : inc.sheetId < sheets.length),
        let sh := sheets[inc.sheetId]'hs
        sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧
        ((cells.getD sh.cellBelow default).keep3d ≠ (cells.getD sh.cellAbove default).keep3d →
          ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
            let pr := incids[vt.incFirst + inc.pairIdx]'hp
            pr.pairIdx = j ∧ pr.sheetId = inc.sheetId ∧ pr.dirIn = 1 - inc.dirIn)

/-! ## 5. Layer 3 Models: Persistent `TopoName`, `VkAnalyticShell`, & `StepExportV3` -/

/-- Persistent topological naming record (`BrepVkabTopoName`). -/
structure VkabTopoNameModel where
  srcSolid   : Nat
  srcFace    : Nat
  ssiPartner : Nat
  branchId   : Nat
  patchId    : Nat
  orientBit  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validity of lineage entries (strict `(srcSolid, srcFace, patchId)` uniqueness). -/
def VkabLineageValid (srcs : List VkabTopoNameModel) (isVoids : List Nat) : Prop :=
  srcs.length ≤ vkabMaxCount ∧ isVoids.length = srcs.length ∧
  (∀ (i : Nat) (hi : i < srcs.length),
    let s := srcs[i]'hi
    s.srcSolid ≤ 2 ∧ s.orientBit ≤ 1 ∧ isVoids.getD i 0 ≤ 1 ∧
    ∀ (j : Nat) (hj : j < i),
      let sj := srcs[j]'(Nat.lt_trans hj hi)
      ¬ (sj.srcSolid = s.srcSolid ∧ sj.srcFace = s.srcFace ∧ sj.patchId = s.patchId))

/-- Exact emitted persistent `TopoName` list with `DIFF` & `WR5` cavity orientation flip parity. -/
def vkabEmitTopoNames (op : Nat) (srcs : List VkabTopoNameModel) (isVoids : List Nat) :
    List VkabTopoNameModel :=
  (List.range srcs.length).map fun i =>
    let s := srcs.getD i default
    let iv := isVoids.getD i 0
    let df := if op = 2 ∧ s.srcSolid = 1 then 1 else 0
    { s with orientBit := (s.orientBit ^^^ df) ^^^ iv }

/-- Mirror of Stage V4b `BrepStepV3Vec3`. -/
structure VkabStepVec3Model where
  xS : Int
  yS : Int
  zS : Int
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Frame`. -/
structure VkabStepFrameModel where
  orig   : VkabStepVec3Model
  ax     : VkabStepVec3Model
  refDir : VkabStepVec3Model
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Vert`. -/
structure VkabStepVertModel where
  geomVertId : Nat
  pt         : VkabStepVec3Model
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3CtrlPt`. -/
structure VkabStepCtrlPtModel where
  pt : VkabStepVec3Model
  wS : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Knot`. -/
structure VkabStepKnotModel where
  uS   : Int
  mult : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Pt2`. -/
structure VkabStepPt2Model where
  uS : Int
  vS : Int
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Pcurve`. -/
structure VkabStepPcurveModel where
  faceId    : Nat
  deg       : Nat
  ptStart   : Nat
  ptCnt     : Nat
  knotStart : Nat
  knotCnt   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Edge`. -/
structure VkabStepEdgeModel where
  geomEdgeId : Nat
  curveKind  : Nat
  vStart     : Nat
  vEnd       : Nat
  hePos      : Nat
  heNeg      : Nat
  bsDeg      : Nat
  bsCtrlSt   : Nat
  bsCtrlCnt  : Nat
  bsKnotSt   : Nat
  bsKnotCnt  : Nat
  pcStart    : Nat
  pcCnt      : Nat
  frame      : VkabStepFrameModel
  param0S    : Nat
  param1S    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3He`. -/
structure VkabStepHeModel where
  geomEdgeId : Nat
  sense      : Nat
  loopId     : Nat
  twin       : Nat
  next       : Nat
  prev       : Nat
  shellId    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Loop`. -/
structure VkabStepLoopModel where
  heStart : Nat
  heCnt   : Nat
  isOuter : Nat
  faceId  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `VkAnalyticShell` face record (`BrepVkabFace`). -/
structure VkabFaceModel where
  faceId     : Nat
  shellId    : Nat
  surfId     : Nat
  orient     : Nat
  loopStart  : Nat
  loopCnt    : Nat
  coneROrigS : Nat
  coneSemiS  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Face`. -/
structure VkabStepFaceModel where
  faceId    : Nat
  shellId   : Nat
  surfKind  : Nat
  orient    : Nat
  loopStart : Nat
  loopCnt   : Nat
  frame     : VkabStepFrameModel
  rMajorS   : Nat
  rMinorS   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Shell`. -/
structure VkabStepShellModel where
  shellId   : Nat
  solidId   : Nat
  isVoid    : Nat
  faceStart : Nat
  faceCnt   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of Stage V4b `BrepStepV3Solid`. -/
structure VkabStepSolidModel where
  solidId    : Nat
  shellStart : Nat
  shellCnt   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `VkAnalyticShell` counts header (`BrepVkabShellHdr`). -/
structure VkabShellHdrModel where
  nVerts     : Nat
  nSurfs     : Nat
  nCtrlPts   : Nat
  nKnots     : Nat
  nPcurvePts : Nat
  nPcurves   : Nat
  nEdges     : Nat
  nHes       : Nat
  nLoops     : Nat
  nFaces     : Nat
  nShells    : Nat
  nSolids    : Nat
  coordScale : Nat
  flags      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Complete canonical `VkAnalyticShell` model. -/
structure VkabShellModel where
  hdr       : VkabShellHdrModel
  verts     : List VkabStepVertModel
  surfs     : List VkabSurfModel
  ctrlPts   : List VkabStepCtrlPtModel
  knots     : List VkabStepKnotModel
  pcurvePts : List VkabStepPt2Model
  pcurves   : List VkabStepPcurveModel
  edges     : List VkabStepEdgeModel
  hes       : List VkabStepHeModel
  loops     : List VkabStepLoopModel
  faces     : List VkabFaceModel
  shells    : List VkabStepShellModel
  solids    : List VkabStepSolidModel
  deriving DecidableEq, Repr, Inhabited

/-- Walk `steps` links along `hes[cur].next` starting at `start`. -/
def vkabWalkHeNext (hes : List VkabStepHeModel) (start : Nat) : Nat → Nat
  | 0 => start
  | n + 1 => (hes.getD (vkabWalkHeNext hes start n) default).next

/-- End vertex of an oriented half-edge `(geomEdgeId, sense)`. -/
def vkabHeEndVert (eds : List VkabStepEdgeModel) (h : VkabStepHeModel) : Nat :=
  let e := eds.getD h.geomEdgeId default
  if h.sense = 0 then e.vStart else e.vEnd

/-- Start vertex of an oriented half-edge `(geomEdgeId, sense)`. -/
def vkabHeStartVert (eds : List VkabStepEdgeModel) (h : VkabStepHeModel) : Nat :=
  let e := eds.getD h.geomEdgeId default
  if h.sense = 0 then e.vEnd else e.vStart

/-- Exact structural loop, partition, & AIC 514 `WR5` cavity-void validity (`check_shell_loops`). -/
def VkabShellLoopsOk (sh : VkabShellModel) : Prop :=
  let h := sh.hdr
  0 < h.nVerts ∧ h.nVerts ≤ vkabMaxCount ∧ sh.verts.length = h.nVerts ∧
  0 < h.nSurfs ∧ h.nSurfs ≤ vkabMaxCount ∧ sh.surfs.length = h.nSurfs ∧
  h.nCtrlPts ≤ vkabMaxCount ∧ sh.ctrlPts.length = h.nCtrlPts ∧
  h.nKnots ≤ vkabMaxCount ∧ sh.knots.length = h.nKnots ∧
  h.nPcurvePts ≤ vkabMaxCount ∧ sh.pcurvePts.length = h.nPcurvePts ∧
  h.nPcurves ≤ vkabMaxCount ∧ sh.pcurves.length = h.nPcurves ∧
  0 < h.nEdges ∧ h.nEdges ≤ vkabMaxCount ∧ sh.edges.length = h.nEdges ∧
  0 < h.nHes ∧ h.nHes ≤ vkabMaxCount ∧ h.nHes = h.nEdges * 2 ∧ sh.hes.length = h.nHes ∧
  0 < h.nLoops ∧ h.nLoops ≤ vkabMaxCount ∧ sh.loops.length = h.nLoops ∧
  0 < h.nFaces ∧ h.nFaces ≤ vkabMaxCount ∧ sh.faces.length = h.nFaces ∧
  0 < h.nShells ∧ h.nShells ≤ vkabMaxCount ∧ sh.shells.length = h.nShells ∧
  0 < h.nSolids ∧ h.nSolids ≤ vkabMaxCount ∧ sh.solids.length = h.nSolids ∧
  1 ≤ h.coordScale ∧ h.coordScale ≤ vkabMaxScaleMul ∧
  (sh.solids.foldl (fun a x => a + x.shellCnt) 0 = h.nShells) ∧
  (sh.shells.foldl (fun a x => a + x.faceCnt) 0 = h.nFaces) ∧
  (sh.faces.foldl (fun a x => a + x.loopCnt) 0 = h.nLoops) ∧
  (sh.loops.foldl (fun a x => a + x.heCnt) 0 = h.nHes) ∧
  (∀ (sol : Nat) (hsol : sol < sh.solids.length),
    let s := sh.solids[sol]'hsol
    s.solidId = sol ∧ 0 < s.shellCnt ∧
    s.shellStart = (sh.solids.take sol).foldl (fun a x => a + x.shellCnt) 0 ∧
    s.shellStart + s.shellCnt ≤ h.nShells ∧
    (sh.shells.getD s.shellStart default).solidId = sol ∧
    (sh.shells.getD s.shellStart default).isVoid = 0 ∧
    ∀ k, 1 ≤ k → k < s.shellCnt →
      (sh.shells.getD (s.shellStart + k) default).solidId = sol ∧
      (sh.shells.getD (s.shellStart + k) default).isVoid = 1) ∧
  (∀ (si : Nat) (hsi : si < sh.shells.length),
    let sc := sh.shells[si]'hsi
    sc.shellId = si ∧ 0 < sc.faceCnt ∧
    sc.faceStart = (sh.shells.take si).foldl (fun a x => a + x.faceCnt) 0 ∧
    sc.faceStart + sc.faceCnt ≤ h.nFaces ∧
    ∀ k, k < sc.faceCnt → (sh.faces.getD (sc.faceStart + k) default).shellId = si) ∧
  (∀ (fi : Nat) (hfi : fi < sh.faces.length),
    let fc := sh.faces[fi]'hfi
    fc.faceId = fi ∧ fc.surfId < h.nSurfs ∧ fc.orient ≤ 1 ∧ 0 < fc.loopCnt ∧
    fc.loopStart = (sh.faces.take fi).foldl (fun a x => a + x.loopCnt) 0 ∧
    fc.loopStart + fc.loopCnt ≤ h.nLoops ∧
    (((List.range fc.loopCnt).filter fun k =>
      (sh.loops.getD (fc.loopStart + k) default).isOuter == 1).length ≤ 1) ∧
    ∀ k, k < fc.loopCnt →
      (sh.loops.getD (fc.loopStart + k) default).faceId = fi ∧
      (sh.loops.getD (fc.loopStart + k) default).isOuter ≤ 1) ∧
  (∀ (li : Nat) (hli : li < sh.loops.length),
    let lp := sh.loops[li]'hli
    0 < lp.heCnt ∧
    lp.heStart = (sh.loops.take li).foldl (fun a x => a + x.heCnt) 0 ∧
    lp.heStart + lp.heCnt ≤ h.nHes ∧ lp.faceId < h.nFaces ∧
    vkabWalkHeNext sh.hes lp.heStart lp.heCnt = lp.heStart ∧
    ∀ k, k < lp.heCnt →
      let cur := vkabWalkHeNext sh.hes lp.heStart k
      let he := sh.hes.getD cur default
      let nx := sh.hes.getD he.next default
      lp.heStart ≤ cur ∧ cur < lp.heStart + lp.heCnt ∧
      (0 < k → cur ≠ lp.heStart) ∧
      he.next < h.nHes ∧ he.prev < h.nHes ∧ he.loopId = li ∧
      he.shellId = (sh.faces.getD lp.faceId default).shellId ∧
      nx.prev = cur ∧ (sh.hes.getD he.prev default).next = cur ∧
      he.geomEdgeId < h.nEdges ∧ nx.geomEdgeId < h.nEdges ∧ he.sense ≤ 1 ∧ nx.sense ≤ 1 ∧
      vkabHeEndVert sh.edges he = vkabHeStartVert sh.edges nx)

/-- Full post-production watertight & structural predicate (`check_shell_watertight`). -/
def VkabShellWatertight (sh : VkabShellModel) : Prop :=
  VkabShellLoopsOk sh ∧
  (∀ s ∈ sh.surfs, VkabSurfValid s) ∧
  (∀ (e : Nat) (he : e < sh.edges.length),
    let ed := sh.edges[e]'he
    ed.geomEdgeId = e ∧ ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧
    ed.hePos < sh.hdr.nHes ∧ ed.heNeg < sh.hdr.nHes ∧ ed.hePos ≠ ed.heNeg ∧
    vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveRatBspline ∧
    (ed.curveKind = vkabCurveLine → ed.vStart ≠ ed.vEnd) ∧
    (sh.hes.getD ed.hePos default).geomEdgeId = e ∧
    (sh.hes.getD ed.hePos default).sense = 1 ∧
    (sh.hes.getD ed.hePos default).twin = ed.heNeg ∧
    (sh.hes.getD ed.heNeg default).geomEdgeId = e ∧
    (sh.hes.getD ed.heNeg default).sense = 0 ∧
    (sh.hes.getD ed.heNeg default).twin = ed.hePos ∧
    (sh.hes.getD ed.hePos default).shellId = (sh.hes.getD ed.heNeg default).shellId) ∧
  (∀ (hi : Nat) (hhi : hi < sh.hes.length),
    let he := sh.hes[hi]'hhi
    let tw := sh.hes.getD he.twin default
    he.twin < sh.hdr.nHes ∧ he.twin ≠ hi ∧ he.geomEdgeId < sh.hdr.nEdges ∧ he.sense ≤ 1 ∧
    tw.twin = hi ∧ tw.geomEdgeId = he.geomEdgeId ∧ tw.sense = 1 - he.sense ∧
    tw.shellId = he.shellId ∧
    (if he.sense = 1 then hi = (sh.edges.getD he.geomEdgeId default).hePos
     else hi = (sh.edges.getD he.geomEdgeId default).heNeg))

/-- Exact `StepExportV3` face record packed from `(sf, su, coordScale)`. -/
def vkabPackStepV3Face (fi : Nat) (sf : VkabFaceModel) (su : VkabSurfModel) (cs : Int) :
    VkabStepFaceModel :=
  let sk := vkabSurfKindToStepV3 su.kind
  let rmaj : Nat :=
    if su.kind = vkabSurfPlane then 0
    else if su.kind = vkabSurfCylinder ∨ su.kind = vkabSurfSphere ∨ su.kind = vkabSurfTorus then
      (su.r1 * cs).toNat
    else sf.coneROrigS
  let rmin : Nat :=
    if su.kind = vkabSurfCone then sf.coneSemiS
    else if su.kind = vkabSurfTorus then (su.r2 * cs).toNat
    else 0
  { faceId := fi, shellId := sf.shellId, surfKind := sk, orient := sf.orient
    loopStart := sf.loopStart, loopCnt := sf.loopCnt
    frame := { orig := { xS := su.cx * cs, yS := su.cy * cs, zS := su.cz * cs }
               ax := { xS := su.wx, yS := su.wy, zS := su.wz }
               refDir := { xS := su.ux, yS := su.uy, zS := su.uz } }
    rMajorS := rmaj, rMinorS := rmin }

/-- Non-collinear `AXIS2_PLACEMENT_3D` frame validity matching `StepExportV3.check_ax2`. -/
def VkabStepAx2Valid (fr : VkabStepFrameModel) : Prop :=
  -vkabStepDirMax ≤ fr.ax.xS ∧ fr.ax.xS ≤ vkabStepDirMax ∧
  -vkabStepDirMax ≤ fr.ax.yS ∧ fr.ax.yS ≤ vkabStepDirMax ∧
  -vkabStepDirMax ≤ fr.ax.zS ∧ fr.ax.zS ≤ vkabStepDirMax ∧
  -vkabStepDirMax ≤ fr.refDir.xS ∧ fr.refDir.xS ≤ vkabStepDirMax ∧
  -vkabStepDirMax ≤ fr.refDir.yS ∧ fr.refDir.yS ≤ vkabStepDirMax ∧
  -vkabStepDirMax ≤ fr.refDir.zS ∧ fr.refDir.zS ≤ vkabStepDirMax ∧
  let cx := fr.ax.yS * fr.refDir.zS - fr.ax.zS * fr.refDir.yS
  let cy := fr.ax.zS * fr.refDir.xS - fr.ax.xS * fr.refDir.zS
  let cz := fr.ax.xS * fr.refDir.yS - fr.ax.yS * fr.refDir.xS
  cx ≠ 0 ∨ cy ≠ 0 ∨ cz ≠ 0

/-- Flagship cellular watertightness predicate (`∂C = 0`, exact twin involution even at pinches,
AIC 514 `WR5` cavity orientation). -/
def VkabWatertightCellular (sh : VkabShellModel)
    (pinchTwins : List (List AtotalPinchTwinModel)) : Prop :=
  VkabShellWatertight sh ∧
  (∀ brTwins ∈ pinchTwins, AtotalPinchTwinsValid brTwins)

/-- Exact cone semi-angle ceiling for `stepFlags` (`1570` if `scale3`, else `1570796`). -/
def vkabStepConeMax (stepFlags : Nat) : Nat :=
  if (stepFlags &&& 2) ≠ 0 then vkabStepConeMax3 else vkabStepConeMax6

/-- Cone semi-angle validity checked at runtime by `brep_vkab_pack_step_v3_desc`. -/
def VkabShellConesOk (sh : VkabShellModel) (stepFlags : Nat) : Prop :=
  ∀ (f : Nat) (hf : f < sh.faces.length),
    let sf := sh.faces[f]'hf
    let su := sh.surfs.getD sf.surfId default
    su.kind = vkabSurfCone → 0 < sf.coneSemiS ∧ sf.coneSemiS ≤ vkabStepConeMax stepFlags

/-- Exact vertex array packed by `brep_vkab_pack_step_v3_geom` (`geomVertId := i`). -/
def vkabPackStepV3Verts (sh : VkabShellModel) : List VkabStepVertModel :=
  (List.range sh.verts.length).map fun i =>
    { sh.verts.getD i default with geomVertId := i }

/-- Exact edge array packed by `brep_vkab_pack_step_v3_geom` (`geomEdgeId := i`). -/
def vkabPackStepV3Edges (sh : VkabShellModel) : List VkabStepEdgeModel :=
  (List.range sh.edges.length).map fun i =>
    { sh.edges.getD i default with geomEdgeId := i }

/-- Exact analytic face array packed by `brep_vkab_pack_step_v3_desc`. -/
def vkabPackStepV3Faces (sh : VkabShellModel) : List VkabStepFaceModel :=
  (List.range sh.faces.length).map fun i =>
    let sf := sh.faces.getD i default
    let su := sh.surfs.getD sf.surfId default
    vkabPackStepV3Face i sf su (sh.hdr.coordScale : Int)

end

end LeanQbe.T.Examples.BRep.Ref
