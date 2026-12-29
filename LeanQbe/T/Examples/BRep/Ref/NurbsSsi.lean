/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Pure Mathematical Reference Model for `NativeBRepNurbsSsi` (`BRep/Ref/NurbsSsi.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/Src
imports, `100%` `@[expose]`, all `CReal`/pure-math helpers marked `noncomputable`, all public
declarations prefixed `nurbsSsi*` / `NurbsSsi*`) backing all `7` exported kernels:
1. `brep_nurbs_eval_rat_curve` — clamped rational B-spline evaluation + hodograph tangent.
2. `brep_nurbs_knot_insert_curve` — exact rational Böhm knot insertion / Bézier extraction.
3. `brep_nurbs_subdivide_patch_uv` — exact rational de Casteljau midpoint subdivision + AABB.
4. `brep_nurbs_revolve_curve_patch` — exact 4-quadrant `(1, 1, 2)` revolved NURBS surface.
5. `brep_nurbs_analytic_hull_prune` — Analytic (`Plane`/`Cyl`/`Cone`/`Sphere`) ∩ NURBS pruning.
6. `brep_nurbs_patch_pair_prune_and_cone` — NURBS ∩ NURBS AABB & normal-cone transversality.
7. `brep_nurbs_ray_patch_krawczyk_cert` — 3D Ray–NURBS AABB exclusion & Krawczyk certifier.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Constants & Pure Data Models (1-to-1 with `brep_nurbs_ssi_types.h`) -/

abbrev nurbsSsiOk : Nat := 1
abbrev nurbsSsiFail : Nat := 0

abbrev nurbsSsiMayIntersect : Int := 0
abbrev nurbsSsiPrunePos : Int := 1
abbrev nurbsSsiPruneNeg : Int := -1

abbrev nurbsSsiPairIndet : Nat := 0
abbrev nurbsSsiPairDisjoint : Nat := 1
abbrev nurbsSsiPairTransverse : Nat := 2

abbrev nurbsSsiRayIndet : Nat := 0
abbrev nurbsSsiRayUniqueHit : Nat := 1
abbrev nurbsSsiRayNoHit : Nat := 2

abbrev nurbsSsiAabbScale : Int := 1024
abbrev nurbsSsiBernScale : Int := 16384
abbrev nurbsSsiNormShiftLim : Int := 268435456
abbrev nurbsSsiNormShiftDen : Nat := 65536

/-- 32-byte homogeneous weighted integer control point `(wx, wy, wz, w)` (`w > 0`). -/
structure NurbsSsiCtrlPtModel where
  wx : Int
  wy : Int
  wz : Int
  w  : Int
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte rational 3D AABB `[xmin/scaleDen, xmax/scaleDen] × ...`. -/
structure NurbsSsiBox3Model where
  xmin     : Int
  xmax     : Int
  ymin     : Int
  ymax     : Int
  zmin     : Int
  zmax     : Int
  scaleDen : Int
  deriving DecidableEq, Repr, Inhabited

/-- 704-byte clamped rational B-spline curve (`1 ≤ deg ≤ 3`, `deg + 1 ≤ nCtrl ≤ 16`). -/
structure NurbsSsiCurveModel where
  deg       : Nat
  nCtrl     : Nat
  knotScale : Int
  ctrl      : List NurbsSsiCtrlPtModel
  knots     : List Int
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte exact rational curve evaluation + hodograph tangent output. -/
structure NurbsSsiEvalOutModel where
  x  : Int
  y  : Int
  z  : Int
  w  : Int
  dx : Int
  dy : Int
  dz : Int
  deriving DecidableEq, Repr, Inhabited

/-- 528-byte tensor-product rational Bézier patch (`1 ≤ degU, degV ≤ 3`, stride-4 grid). -/
structure NurbsSsiPatchModel where
  degU : Nat
  degV : Nat
  ctrl : List NurbsSsiCtrlPtModel
  deriving DecidableEq, Repr, Inhabited

/-- 16-byte NURBS ∩ NURBS separation / normal-cone transversality output. -/
structure NurbsSsiPairOutModel where
  status : Nat
  axis   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte exact rational 3D ray `R(t) = (O + t · D) / scaleDen` (`t > 0`). -/
structure NurbsSsiRayModel where
  ox       : Int
  oy       : Int
  oz       : Int
  dx       : Int
  dy       : Int
  dz       : Int
  scaleDen : Int
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte candidate rational box `[uLo, uHi] × [vLo, vHi] × [tLo, tHi] / boxDen`. -/
structure NurbsSsiRayBoxModel where
  uLo    : Int
  uHi    : Int
  vLo    : Int
  vHi    : Int
  tLo    : Int
  tHi    : Int
  boxDen : Int
  deriving DecidableEq, Repr, Inhabited

/-- 80-byte untrusted approximate inverse Jacobian hint `Y = Y_int / yDen`. -/
structure NurbsSsiHintModel where
  y    : List Int
  yDen : Int
  deriving DecidableEq, Repr, Inhabited

/-- 32-byte ray-patch Krawczyk certification output. -/
structure NurbsSsiRayOutModel where
  status  : Nat
  normNum : Int
  normDen : Int
  detY    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Safe control-point lookup (total on `Nat`). -/
def nurbsSsiCtrlAt (cs : List NurbsSsiCtrlPtModel) (i : Nat) : NurbsSsiCtrlPtModel :=
  cs.getD i ⟨0, 0, 0, 0⟩

/-- Safe knot lookup (total on `Nat`). -/
def nurbsSsiKnotAt (ks : List Int) (i : Nat) : Int :=
  ks.getD i 0

/-- Safe hint matrix entry lookup. -/
def nurbsSsiHintAt (h : NurbsSsiHintModel) (i : Nat) : Int :=
  h.y.getD i 0

/-- Component extractor (`0=wx, 1=wy, 2=wz, _=w`). -/
def nurbsSsiCtrlComp (p : NurbsSsiCtrlPtModel) (comp : Nat) : Int :=
  if comp = 0 then p.wx else if comp = 1 then p.wy else if comp = 2 then p.wz else p.w

/-- Ray origin component (`0=ox, 1=oy, _=oz`). -/
def nurbsSsiRayO (r : NurbsSsiRayModel) (axis : Nat) : Int :=
  if axis = 0 then r.ox else if axis = 1 then r.oy else r.oz

/-- Ray direction component (`0=dx, 1=dy, _=dz`). -/
def nurbsSsiRayD (r : NurbsSsiRayModel) (axis : Nat) : Int :=
  if axis = 0 then r.dx else if axis = 1 then r.dy else r.dz

/-! ## 2. Exact Integer Arithmetic & Validation Predicates -/

/-- Exact floor division `⌊v / d⌋` for `d > 0`. -/
def nurbsSsiFloorDiv (v : Int) (d : Nat) : Int :=
  Int.ediv v (d : Int)

/-- Exact ceiling division `⌈v / d⌉ = -⌊(-v) / d⌋` for `d > 0`. -/
def nurbsSsiCeilDiv (v : Int) (d : Nat) : Int :=
  -Int.ediv (-v) (d : Int)

/-- Exact interval product endpoint (`isMax = false` → min, `isMax = true` → max). -/
def nurbsSsiIvMul (aLo aHi bLo bHi : Int) (isMax : Bool) : Int :=
  let p0 := aLo * bLo
  let p1 := aLo * bHi
  let p2 := aHi * bLo
  let p3 := aHi * bHi
  if !isMax then
    let r1 := if p1 < p0 then p1 else p0
    let r2 := if p2 < r1 then p2 else r1
    if p3 < r2 then p3 else r2
  else
    let r1 := if p1 > p0 then p1 else p0
    let r2 := if p2 > r1 then p2 else r1
    if p3 > r2 then p3 else r2

/-- Exact minimum of `x²` over `[lo, hi]`. -/
def nurbsSsiMinSq (lo hi : Int) : Int :=
  if 0 < lo then lo * lo else if hi < 0 then hi * hi else 0

/-- Exact maximum of `x²` over `[lo, hi]`. -/
def nurbsSsiMaxSq (lo hi : Int) : Int :=
  let a := lo * lo
  let b := hi * hi
  if b ≤ a then a else b

/-- Exact bounded interval check `-bnd ≤ v ≤ bnd`. -/
def nurbsSsiInSym (v bnd : Int) : Prop :=
  -bnd ≤ v ∧ v ≤ bnd

/-- Clamped rational B-spline curve validity predicate. -/
def NurbsSsiCurveValid (c : NurbsSsiCurveModel) (maxCtrl : Nat) (coordBnd wBnd : Int) : Prop :=
  c.ctrl.length = 16 ∧ c.knots.length = 20 ∧
  1 ≤ c.deg ∧ c.deg ≤ 3 ∧
  c.deg + 1 ≤ c.nCtrl ∧ c.nCtrl ≤ maxCtrl ∧
  1 ≤ c.knotScale ∧ c.knotScale ≤ 8 ∧
  (∀ i, i < c.nCtrl →
    let p := nurbsSsiCtrlAt c.ctrl i
    nurbsSsiInSym p.wx coordBnd ∧ nurbsSsiInSym p.wy coordBnd ∧
    nurbsSsiInSym p.wz coordBnd ∧ 1 ≤ p.w ∧ p.w ≤ wBnd) ∧
  (∀ j, j < c.nCtrl + c.deg + 1 →
    let kj := nurbsSsiKnotAt c.knots j
    (j ≤ c.deg → kj = 0) ∧
    (c.nCtrl ≤ j → kj = c.knotScale) ∧
    0 ≤ kj ∧ kj ≤ c.knotScale ∧
    (0 < j → nurbsSsiKnotAt c.knots (j - 1) ≤ kj)) ∧
  nurbsSsiKnotAt c.knots (c.nCtrl - 1) < c.knotScale

/-- Tensor-product rational Bézier patch validity predicate. -/
def NurbsSsiPatchValid (p : NurbsSsiPatchModel) (coordBnd wBnd : Int) : Prop :=
  p.ctrl.length = 16 ∧
  1 ≤ p.degU ∧ p.degU ≤ 3 ∧
  1 ≤ p.degV ∧ p.degV ≤ 3 ∧
  ∀ i j, i ≤ p.degU → j ≤ p.degV →
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    nurbsSsiInSym pt.wx coordBnd ∧ nurbsSsiInSym pt.wy coordBnd ∧
    nurbsSsiInSym pt.wz coordBnd ∧ 1 ≤ pt.w ∧ pt.w ≤ wBnd

/-- Right-handed orthonormal frame validity in `VkabSurfModel`. -/
def NurbsSsiFrameValid (f : VkabSurfModel) (scMax : Nat) (cBnd : Int) : Prop :=
  1 ≤ f.frameScale ∧ f.frameScale ≤ scMax ∧
  nurbsSsiInSym f.cx cBnd ∧ nurbsSsiInSym f.cy cBnd ∧ nurbsSsiInSym f.cz cBnd ∧
  let fm : Int := (scMax : Int)
  nurbsSsiInSym f.ux fm ∧ nurbsSsiInSym f.uy fm ∧ nurbsSsiInSym f.uz fm ∧
  nurbsSsiInSym f.vx fm ∧ nurbsSsiInSym f.vy fm ∧ nurbsSsiInSym f.vz fm ∧
  nurbsSsiInSym f.wx fm ∧ nurbsSsiInSym f.wy fm ∧ nurbsSsiInSym f.wz fm ∧
  let sc : Int := (f.frameScale : Int)
  let s2 : Int := sc * sc
  f.ux * f.ux + f.uy * f.uy + f.uz * f.uz = s2 ∧
  f.vx * f.vx + f.vy * f.vy + f.vz * f.vz = s2 ∧
  f.wx * f.wx + f.wy * f.wy + f.wz * f.wz = s2 ∧
  f.ux * f.vx + f.uy * f.vy + f.uz * f.vz = 0 ∧
  f.vx * f.wx + f.vy * f.wy + f.vz * f.wz = 0 ∧
  f.wx * f.ux + f.wy * f.uy + f.wz * f.uz = 0 ∧
  (f.uy * f.vz - f.uz * f.vy) * f.wx + (f.uz * f.vx - f.ux * f.vz) * f.wy +
    (f.ux * f.vy - f.uy * f.vx) * f.wz = s2 * sc

/-- Analytic surface validity for Export 5 (`Plane`, `Cylinder`, `Cone`, `Sphere`). -/
def NurbsSsiAnalyticSurfValid (s : VkabSurfModel) : Prop :=
  NurbsSsiFrameValid s 64 1024 ∧
  s.kind ≤ vkabSurfSphere ∧
  nurbsSsiInSym s.r1 256 ∧ nurbsSsiInSym s.r2 256 ∧
  ((s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere) → 0 < s.r1) ∧
  (s.kind = vkabSurfCone → 0 < s.r1 ∧ 0 < s.r2)

/-- 2D profile validity for Export 4 (`r_j = wx ≥ 0`, `z_j = wy`, `w_j > 0`). -/
def NurbsSsiProfileValid (prof : List NurbsSsiCtrlPtModel) (degV : Nat) : Prop :=
  1 ≤ degV ∧ degV ≤ 3 ∧ degV + 1 ≤ prof.length ∧
  ∀ j, j ≤ degV →
    let pt := nurbsSsiCtrlAt prof j
    0 ≤ pt.wx ∧ pt.wx ≤ 16384 ∧
    nurbsSsiInSym pt.wy 16384 ∧
    1 ≤ pt.w ∧ pt.w ≤ 1024

/-- Ray + candidate box + Krawczyk hint input validity for Export 7. -/
def NurbsSsiRayInputsValid (ray : NurbsSsiRayModel) (box : NurbsSsiRayBoxModel)
    (hint : NurbsSsiHintModel) : Prop :=
  1 ≤ ray.scaleDen ∧ ray.scaleDen ≤ 16 ∧
  nurbsSsiInSym ray.ox 256 ∧ nurbsSsiInSym ray.oy 256 ∧ nurbsSsiInSym ray.oz 256 ∧
  nurbsSsiInSym ray.dx 256 ∧ nurbsSsiInSym ray.dy 256 ∧ nurbsSsiInSym ray.dz 256 ∧
  (ray.dx ≠ 0 ∨ ray.dy ≠ 0 ∨ ray.dz ≠ 0) ∧
  1 ≤ box.boxDen ∧ box.boxDen ≤ 1024 ∧
  0 ≤ box.uLo ∧ box.uLo < box.uHi ∧ box.uHi ≤ box.boxDen ∧
  0 ≤ box.vLo ∧ box.vLo < box.vHi ∧ box.vHi ≤ box.boxDen ∧
  0 < box.tLo ∧ box.tLo < box.tHi ∧ box.tHi ≤ 16 * box.boxDen ∧
  hint.y.length = 9 ∧ 1 ≤ hint.yDen ∧ hint.yDen ≤ 1024 ∧
  ∀ k, k < 9 → nurbsSsiInSym (nurbsSsiHintAt hint k) 4096

/-! ## 3. Exact Integer Reference Semantics for Exports 1–7 -/

/-- Scan helper for `nurbsSsiFindSpan` at `tNum < tDen`. -/
def nurbsSsiFindSpanLtAux (knots : List Int) (tauQ tDen : Int) (n : Nat) : Nat → Nat
  | k =>
    if h : k + 1 < n then
      if tauQ < tDen * nurbsSsiKnotAt knots (k + 1) then k
      else nurbsSsiFindSpanLtAux knots tauQ tDen n (k + 1)
    else n - 1
termination_by k => n - k

/-- Exact active knot span `k ∈ [deg, nCtrl - 1]` matching `brep_nurbs_find_span`. -/
def nurbsSsiFindSpan (c : NurbsSsiCurveModel) (tNum tDen : Int) : Nat :=
  if tNum = tDen then c.nCtrl - 1
  else nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg

/-- Exact degree-1 de Boor evaluation + tangent matching `brep_nurbs_eval_deg1`. -/
def nurbsSsiEvalDeg1 (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) :
    NurbsSsiEvalOutModel :=
  let tauQ := c.knotScale * tNum
  let a0 := tDen * nurbsSsiKnotAt c.knots (k + 1) - tauQ
  let a1 := tauQ - tDen * nurbsSsiKnotAt c.knots k
  let p0 := nurbsSsiCtrlAt c.ctrl (k - 1)
  let p1 := nurbsSsiCtrlAt c.ctrl k
  { x  := a0 * p0.wx + a1 * p1.wx
    y  := a0 * p0.wy + a1 * p1.wy
    z  := a0 * p0.wz + a1 * p1.wz
    w  := a0 * p0.w  + a1 * p1.w
    dx := p0.w * p1.wx - p0.wx * p1.w
    dy := p0.w * p1.wy - p0.wy * p1.w
    dz := p0.w * p1.wz - p0.wz * p1.w }

/-- Exact degree-2 de Boor evaluation + tangent matching `brep_nurbs_eval_deg2`. -/
def nurbsSsiEvalDeg2 (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) :
    NurbsSsiEvalOutModel :=
  let tauQ := c.knotScale * tNum
  let ukm1 := nurbsSsiKnotAt c.knots (k - 1)
  let uk   := nurbsSsiKnotAt c.knots k
  let ukp1 := nurbsSsiKnotAt c.knots (k + 1)
  let ukp2 := nurbsSsiKnotAt c.knots (k + 2)
  let d0 := ukp1 - ukm1
  let d1 := ukp2 - uk
  let r00 := tDen * ukp1 - tauQ; let r01 := tauQ - tDen * ukm1
  let r10 := tDen * ukp2 - tauQ; let r11 := tauQ - tDen * uk
  let p0 := nurbsSsiCtrlAt c.ctrl (k - 2)
  let p1 := nurbsSsiCtrlAt c.ctrl (k - 1)
  let p2 := nurbsSsiCtrlAt c.ctrl k
  let q0x := r00 * p0.wx + r01 * p1.wx
  let q0y := r00 * p0.wy + r01 * p1.wy
  let q0z := r00 * p0.wz + r01 * p1.wz
  let q0w := r00 * p0.w  + r01 * p1.w
  let q1x := r10 * p1.wx + r11 * p2.wx
  let q1y := r10 * p1.wy + r11 * p2.wy
  let q1z := r10 * p1.wz + r11 * p2.wz
  let q1w := r10 * p1.w  + r11 * p2.w
  let c0 := (tDen * ukp1 - tauQ) * d1
  let c1 := (tauQ - tDen * uk) * d0
  { x  := c0 * q0x + c1 * q1x
    y  := c0 * q0y + c1 * q1y
    z  := c0 * q0z + c1 * q1z
    w  := c0 * q0w + c1 * q1w
    dx := q0w * q1x - q0x * q1w
    dy := q0w * q1y - q0y * q1w
    dz := q0w * q1z - q0z * q1w }

/-- Exact degree-3 level-2 de Boor component matching `brep_nurbs_deg3_q_comp`. -/
def nurbsSsiDeg3QComp (c : NurbsSsiCurveModel) (k comp : Nat) (tNum tDen : Int)
    (isQ1 : Bool) : Int :=
  let tauQ := c.knotScale * tNum
  let base := if !isQ1 then k - 3 else k - 2
  let p0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl base) comp
  let p1 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 1)) comp
  let p2 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 2)) comp
  let kb := if !isQ1 then k - 2 else k - 1
  let u0 := nurbsSsiKnotAt c.knots kb
  let u1 := nurbsSsiKnotAt c.knots (kb + 1)
  let u3 := nurbsSsiKnotAt c.knots (kb + 3)
  let u4 := nurbsSsiKnotAt c.knots (kb + 4)
  let da := u3 - u0
  let db := u4 - u1
  let ra := (tDen * u3 - tauQ) * p0 + (tauQ - tDen * u0) * p1
  let rb := (tDen * u4 - tauQ) * p1 + (tauQ - tDen * u1) * p2
  (tDen * u3 - tauQ) * db * ra + (tauQ - tDen * u1) * da * rb

/-- Exact degree-3 de Boor evaluation + tangent matching `brep_nurbs_eval_deg3`. -/
def nurbsSsiEvalDeg3 (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) :
    NurbsSsiEvalOutModel :=
  let q0x := nurbsSsiDeg3QComp c k 0 tNum tDen false
  let q0y := nurbsSsiDeg3QComp c k 1 tNum tDen false
  let q0z := nurbsSsiDeg3QComp c k 2 tNum tDen false
  let q0w := nurbsSsiDeg3QComp c k 3 tNum tDen false
  let q1x := nurbsSsiDeg3QComp c k 0 tNum tDen true
  let q1y := nurbsSsiDeg3QComp c k 1 tNum tDen true
  let q1z := nurbsSsiDeg3QComp c k 2 tNum tDen true
  let q1w := nurbsSsiDeg3QComp c k 3 tNum tDen true
  let tauQ := c.knotScale * tNum
  let d0 := nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2)
  let d2 := nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k
  let d20 := nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1)
  let d21 := nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k
  let c0 := (tDen * nurbsSsiKnotAt c.knots (k + 1) - tauQ) * (d2 * d21)
  let c1 := (tauQ - tDen * nurbsSsiKnotAt c.knots k) * (d0 * d20)
  { x  := c0 * q0x + c1 * q1x
    y  := c0 * q0y + c1 * q1y
    z  := c0 * q0z + c1 * q1z
    w  := c0 * q0w + c1 * q1w
    dx := q0w * q1x - q0x * q1w
    dy := q0w * q1y - q0y * q1w
    dz := q0w * q1z - q0z * q1w }

/-- Exact Export 1 output model. -/
def nurbsSsiEvalCurve (c : NurbsSsiCurveModel) (tNum tDen : Int) : NurbsSsiEvalOutModel :=
  let k := nurbsSsiFindSpan c tNum tDen
  if c.deg = 1 then nurbsSsiEvalDeg1 c k tNum tDen
  else if c.deg = 2 then nurbsSsiEvalDeg2 c k tNum tDen
  else nurbsSsiEvalDeg3 c k tNum tDen

/-- Inserted knot at index `i` (Export 2). -/
def nurbsSsiInsertKnotAt (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int) (i : Nat) : Int :=
  if i ≤ k then nurbsSsiKnotAt c.knots i * tDen
  else if i = k + 1 then c.knotScale * tNum
  else nurbsSsiKnotAt c.knots (i - 1) * tDen

/-- Inserted control point at index `i` (Export 2). -/
def nurbsSsiInsertCtrlAt (c : NurbsSsiCurveModel) (k : Nat) (tNum tDen : Int)
    (i : Nat) : NurbsSsiCtrlPtModel :=
  let deg := c.deg
  let tauQ := c.knotScale * tNum
  let d0 := nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - deg)
  let d1 := if 2 ≤ deg then nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - deg)
            else 1
  let d2 := if deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1
  let dAll := tDen * d0 * d1 * d2
  let firstAff := k + 1 - deg
  if i < firstAff then
    let p := nurbsSsiCtrlAt c.ctrl i
    ⟨dAll * p.wx, dAll * p.wy, dAll * p.wz, dAll * p.w⟩
  else if i ≤ k then
    let off := i - firstAff
    let other := if off = 0 then d1 * d2 else if off = 1 then d0 * d2 else d0 * d1
    let rem := tDen * nurbsSsiKnotAt c.knots (i + deg) - tauQ
    let num := tauQ - tDen * nurbsSsiKnotAt c.knots i
    let pm := nurbsSsiCtrlAt c.ctrl (i - 1)
    let pi := nurbsSsiCtrlAt c.ctrl i
    ⟨other * (rem * pm.wx + num * pi.wx),
     other * (rem * pm.wy + num * pi.wy),
     other * (rem * pm.wz + num * pi.wz),
     other * (rem * pm.w  + num * pi.w)⟩
  else
    let p := nurbsSsiCtrlAt c.ctrl (i - 1)
    ⟨dAll * p.wx, dAll * p.wy, dAll * p.wz, dAll * p.w⟩

/-- Exact Export 2 inserted curve model (matching `brep_nurbs_knot_insert_curve`). -/
def nurbsSsiKnotInsert (c : NurbsSsiCurveModel) (tNum tDen : Int) : NurbsSsiCurveModel :=
  let k := nurbsSsiFindSpan c tNum tDen
  let mNew := c.nCtrl + c.deg + 2
  { deg       := c.deg
    nCtrl     := c.nCtrl + 1
    knotScale := c.knotScale * tDen
    ctrl      := List.ofFn (fun (i : Fin 16) =>
      if i.1 ≤ c.nCtrl then nurbsSsiInsertCtrlAt c k tNum tDen i.1 else ⟨0, 0, 0, 0⟩)
    knots     := List.ofFn (fun (i : Fin 20) =>
      if i.1 < mNew then nurbsSsiInsertKnotAt c k tNum tDen i.1 else 0) }

/-- Active `(i, j)` control-point grid indices for a patch. -/
def nurbsSsiPatchIndices (du dv : Nat) : List (Nat × Nat) :=
  (List.range (du + 1)).flatMap fun i => (List.range (dv + 1)).map fun j => (i, j)

/-- Exact convex-hull AABB axis bound (scale 1024) matching `brep_nurbs_patch_axis_bound`. -/
def nurbsSsiPatchAxisBound (p : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool) : Int :=
  let vals := (nurbsSsiPatchIndices p.degU p.degV).map fun (i, j) =>
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    let num := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale
    if !isMax then nurbsSsiFloorDiv num pt.w.toNat else nurbsSsiCeilDiv num pt.w.toNat
  match vals with
  | [] => 0
  | v0 :: vs => vs.foldl (fun acc v =>
      if !isMax then (if v < acc then v else acc) else (if acc < v then v else acc)) v0

/-- Exact convex-hull 3D AABB model matching `brep_nurbs_patch_write_aabb`. -/
def nurbsSsiPatchAABB (p : NurbsSsiPatchModel) : NurbsSsiBox3Model :=
  { xmin     := nurbsSsiPatchAxisBound p 0 false
    xmax     := nurbsSsiPatchAxisBound p 0 true
    ymin     := nurbsSsiPatchAxisBound p 1 false
    ymax     := nurbsSsiPatchAxisBound p 1 true
    zmin     := nurbsSsiPatchAxisBound p 2 false
    zmax     := nurbsSsiPatchAxisBound p 2 true
    scaleDen := nurbsSsiAabbScale }

/-- Scale a homogeneous control point by an integer factor `k`. -/
def nurbsSsiCtrlScale (k : Int) (p : NurbsSsiCtrlPtModel) : NurbsSsiCtrlPtModel :=
  ⟨k * p.wx, k * p.wy, k * p.wz, k * p.w⟩

/-- Add two homogeneous control points. -/
def nurbsSsiCtrlAdd (a b : NurbsSsiCtrlPtModel) : NurbsSsiCtrlPtModel :=
  ⟨a.wx + b.wx, a.wy + b.wy, a.wz + b.wz, a.w + b.w⟩

/-- 1D midpoint de Casteljau subdivision (`2^d`-scaled) returning `(lo[idx], hi[idx])`. -/
def nurbsSsiSubdiv1D (deg : Nat) (p0 p1 p2 p3 : NurbsSsiCtrlPtModel)
    (idx : Nat) (isHi : Bool) : NurbsSsiCtrlPtModel :=
  if deg = 1 then
    let m := nurbsSsiCtrlAdd p0 p1
    if !isHi then
      if idx = 0 then nurbsSsiCtrlScale 2 p0 else m
    else
      if idx = 0 then m else nurbsSsiCtrlScale 2 p1
  else if deg = 2 then
    let m := nurbsSsiCtrlAdd (nurbsSsiCtrlAdd p0 (nurbsSsiCtrlScale 2 p1)) p2
    if !isHi then
      if idx = 0 then nurbsSsiCtrlScale 4 p0
      else if idx = 1 then nurbsSsiCtrlScale 2 (nurbsSsiCtrlAdd p0 p1)
      else m
    else
      if idx = 0 then m
      else if idx = 1 then nurbsSsiCtrlScale 2 (nurbsSsiCtrlAdd p1 p2)
      else nurbsSsiCtrlScale 4 p2
  else
    let m := nurbsSsiCtrlAdd
      (nurbsSsiCtrlAdd p0 (nurbsSsiCtrlScale 3 p1))
      (nurbsSsiCtrlAdd (nurbsSsiCtrlScale 3 p2) p3)
    if !isHi then
      if idx = 0 then nurbsSsiCtrlScale 8 p0
      else if idx = 1 then nurbsSsiCtrlScale 4 (nurbsSsiCtrlAdd p0 p1)
      else if idx = 2 then
        nurbsSsiCtrlScale 2 (nurbsSsiCtrlAdd (nurbsSsiCtrlAdd p0 (nurbsSsiCtrlScale 2 p1)) p2)
      else m
    else
      if idx = 0 then m
      else if idx = 1 then
        nurbsSsiCtrlScale 2 (nurbsSsiCtrlAdd (nurbsSsiCtrlAdd p1 (nurbsSsiCtrlScale 2 p2)) p3)
      else if idx = 2 then nurbsSsiCtrlScale 4 (nurbsSsiCtrlAdd p2 p3)
      else nurbsSsiCtrlScale 8 p3

/-- Exact Export 3 subdivided half patch (`isHi = false` → lo, `true` → hi). -/
def nurbsSsiSubdivideHalf (p : NurbsSsiPatchModel) (splitDir : Nat) (isHi : Bool) :
    NurbsSsiPatchModel :=
  { degU := p.degU
    degV := p.degV
    ctrl := List.ofFn (fun (idx : Fin 16) =>
      let i := idx.1 / 4
      let j := idx.1 % 4
      if i ≤ p.degU ∧ j ≤ p.degV then
        if splitDir = 0 then
          nurbsSsiSubdiv1D p.degU
            (nurbsSsiCtrlAt p.ctrl j) (nurbsSsiCtrlAt p.ctrl (4 + j))
            (nurbsSsiCtrlAt p.ctrl (8 + j)) (nurbsSsiCtrlAt p.ctrl (12 + j)) i isHi
        else
          nurbsSsiSubdiv1D p.degV
            (nurbsSsiCtrlAt p.ctrl (i * 4)) (nurbsSsiCtrlAt p.ctrl (i * 4 + 1))
            (nurbsSsiCtrlAt p.ctrl (i * 4 + 2)) (nurbsSsiCtrlAt p.ctrl (i * 4 + 3)) j isHi
      else ⟨0, 0, 0, 0⟩) }

/-- Exact Export 4 revolved quadrant `qIdx ∈ {0, 1, 2, 3}` matching `brep_nurbs_revolve_quad`. -/
def nurbsSsiRevolveQuad (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel)
    (degV qIdx : Nat) : NurbsSsiPatchModel :=
  let (e0x, e0y, e0z) :=
    if qIdx = 0 then (frame.ux, frame.uy, frame.uz)
    else if qIdx = 1 then (frame.vx, frame.vy, frame.vz)
    else if qIdx = 2 then (-frame.ux, -frame.uy, -frame.uz)
    else (-frame.vx, -frame.vy, -frame.vz)
  let (e1x, e1y, e1z) :=
    if qIdx = 0 then (frame.vx, frame.vy, frame.vz)
    else if qIdx = 1 then (-frame.ux, -frame.uy, -frame.uz)
    else if qIdx = 2 then (-frame.vx, -frame.vy, -frame.vz)
    else (frame.ux, frame.uy, frame.uz)
  let sc : Int := (frame.frameScale : Int)
  { degU := 2
    degV := degV
    ctrl := List.ofFn (fun (idx : Fin 16) =>
      let i := idx.1 / 4
      let j := idx.1 % 4
      if i ≤ 2 ∧ j ≤ degV then
        let pt := nurbsSsiCtrlAt prof j
        let rj := pt.wx; let zj := pt.wy; let wj := pt.w
        let sw := sc * wj
        let ox := sw * frame.cx + zj * frame.wx
        let oy := sw * frame.cy + zj * frame.wy
        let oz := sw * frame.cz + zj * frame.wz
        if i = 0 then ⟨ox + rj * e0x, oy + rj * e0y, oz + rj * e0z, sw⟩
        else if i = 1 then
          ⟨ox + rj * (e0x + e1x), oy + rj * (e0y + e1y), oz + rj * (e0z + e1z), sw⟩
        else ⟨2 * (ox + rj * e1x), 2 * (oy + rj * e1y), 2 * (oz + rj * e1z), 2 * sw⟩
      else ⟨0, 0, 0, 0⟩) }

/-- Homogeneous local coordinate `w * l_axis(P)` matching `brep_nurbs_local_hl`. -/
def nurbsSsiLocalHl (s : VkabSurfModel) (pt : NurbsSsiCtrlPtModel) (axis : Nat) : Int :=
  let dx := pt.wx - pt.w * s.cx
  let dy := pt.wy - pt.w * s.cy
  let dz := pt.wz - pt.w * s.cz
  if axis = 0 then dx * s.ux + dy * s.uy + dz * s.uz
  else if axis = 1 then dx * s.vx + dy * s.vy + dz * s.vz
  else dx * s.wx + dy * s.wy + dz * s.wz

/-- Exact Export 5 analytic-vs-NURBS hull pruning classifier. -/
noncomputable def nurbsSsiAnalyticPrune (s : VkabSurfModel) (p : NurbsSsiPatchModel) : Int :=
  let sc : Int := (s.frameScale : Int)
  let sr1 := sc * s.r1
  let sr1_2 := sr1 * sr1
  let idxs := nurbsSsiPatchIndices p.degU p.degV
  let hlVals (axis : Nat) := idxs.map fun (i, j) =>
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    (nurbsSsiLocalHl s pt axis, pt.w)
  let allPosPlane := idxs.all fun (i, j) =>
    0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2
  let allNegPlane := idxs.all fun (i, j) =>
    nurbsSsiLocalHl s (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 2 < 0
  let allNegCyl := idxs.all fun (i, j) =>
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    let hlx := nurbsSsiLocalHl s pt 0
    let hly := nurbsSsiLocalHl s pt 1
    let rhs := (pt.w * sr1) * (pt.w * sr1)
    hlx * hlx + hly * hly < rhs
  let allNegSph := idxs.all fun (i, j) =>
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    let hlx := nurbsSsiLocalHl s pt 0
    let hly := nurbsSsiLocalHl s pt 1
    let hlz := nurbsSsiLocalHl s pt 2
    let rhs := (pt.w * sr1) * (pt.w * sr1)
    hlx * hlx + hly * hly + hlz * hlz < rhs
  let locBound (axis : Nat) (isMax : Bool) : Int :=
    match (hlVals axis).map (fun (hl, w) =>
      if !isMax then nurbsSsiFloorDiv hl w.toNat else nurbsSsiCeilDiv hl w.toNat) with
    | [] => 0
    | v0 :: vs => vs.foldl (fun acc v =>
        if !isMax then (if v < acc then v else acc) else (if acc < v then v else acc)) v0
  if s.kind = vkabSurfPlane then
    if allPosPlane then nurbsSsiPrunePos
    else if allNegPlane then nurbsSsiPruneNeg
    else nurbsSsiMayIntersect
  else
    let lxLo := locBound 0 false; let lxHi := locBound 0 true
    let lyLo := locBound 1 false; let lyHi := locBound 1 true
    let lzLo := locBound 2 false; let lzHi := locBound 2 true
    let rho2Min := nurbsSsiMinSq lxLo lxHi + nurbsSsiMinSq lyLo lyHi
    let rho2Max := nurbsSsiMaxSq lxLo lxHi + nurbsSsiMaxSq lyLo lyHi
    let lz2Min := nurbsSsiMinSq lzLo lzHi
    let lz2Max := nurbsSsiMaxSq lzLo lzHi
    if s.kind = vkabSurfCylinder then
      if allNegCyl then nurbsSsiPruneNeg
      else if sr1_2 < rho2Min then nurbsSsiPrunePos
      else nurbsSsiMayIntersect
    else if s.kind = vkabSurfSphere then
      if allNegSph then nurbsSsiPruneNeg
      else if sr1_2 < rho2Min + lz2Min then nurbsSsiPrunePos
      else nurbsSsiMayIntersect
    else
      let r1_2 := s.r1 * s.r1
      let r2_2 := s.r2 * s.r2
      if r1_2 * lz2Max < r2_2 * rho2Min then nurbsSsiPrunePos
      else if r2_2 * rho2Max < r1_2 * lz2Min then nurbsSsiPruneNeg
      else nurbsSsiMayIntersect

/-- List min / max helper with default `0`. -/
def nurbsSsiListMin (xs : List Int) : Int :=
  match xs with | [] => 0 | v0 :: vs => vs.foldl (fun a b => if b < a then b else a) v0

def nurbsSsiListMax (xs : List Int) : Int :=
  match xs with | [] => 0 | v0 :: vs => vs.foldl (fun a b => if a < b then b else a) v0

/-- Exact control-net tangent interval endpoint matching `brep_nurbs_patch_tan_bound`. -/
def nurbsSsiPatchTanBound (p : NurbsSsiPatchModel) (dir axis : Nat) (isMax : Bool) : Int :=
  let idxs := nurbsSsiPatchIndices p.degU p.degV
  let ws := idxs.map fun (i, j) => (nurbsSsiCtrlAt p.ctrl (i * 4 + j)).w
  let hs := idxs.map fun (i, j) => nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis
  let uLim := if dir = 0 then p.degU - 1 else p.degU
  let vLim := if dir = 0 then p.degV else p.degV - 1
  let step := if dir = 0 then 4 else 1
  let didxs := nurbsSsiPatchIndices uLim vLim
  let dws := didxs.map fun (i, j) =>
    let k0 := i * 4 + j
    (nurbsSsiCtrlAt p.ctrl (k0 + step)).w - (nurbsSsiCtrlAt p.ctrl k0).w
  let dhs := didxs.map fun (i, j) =>
    let k0 := i * 4 + j
    nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (k0 + step)) axis -
      nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl k0) axis
  let wLo := nurbsSsiListMin ws; let wHi := nurbsSsiListMax ws
  let hLo := nurbsSsiListMin hs; let hHi := nurbsSsiListMax hs
  let dwLo := nurbsSsiListMin dws; let dwHi := nurbsSsiListMax dws
  let dhLo := nurbsSsiListMin dhs; let dhHi := nurbsSsiListMax dhs
  if !isMax then
    nurbsSsiIvMul wLo wHi dhLo dhHi false - nurbsSsiIvMul hLo hHi dwLo dwHi true
  else
    nurbsSsiIvMul wLo wHi dhLo dhHi true - nurbsSsiIvMul hLo hHi dwLo dwHi false

/-- Exact normal-cone interval endpoint `N = Tu × Tv` matching `brep_nurbs_patch_norm_bound`. -/
def nurbsSsiPatchNormBound (p : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool) : Int :=
  let a := if axis = 0 then 1 else if axis = 1 then 2 else 0
  let b := if axis = 0 then 2 else if axis = 1 then 0 else 1
  let tuaLo := nurbsSsiPatchTanBound p 0 a false
  let tuaHi := nurbsSsiPatchTanBound p 0 a true
  let tubLo := nurbsSsiPatchTanBound p 0 b false
  let tubHi := nurbsSsiPatchTanBound p 0 b true
  let tvaLo := nurbsSsiPatchTanBound p 1 a false
  let tvaHi := nurbsSsiPatchTanBound p 1 a true
  let tvbLo := nurbsSsiPatchTanBound p 1 b false
  let tvbHi := nurbsSsiPatchTanBound p 1 b true
  if !isMax then
    nurbsSsiIvMul tuaLo tuaHi tvbLo tvbHi false - nurbsSsiIvMul tubLo tubHi tvaLo tvaHi true
  else
    nurbsSsiIvMul tuaLo tuaHi tvbLo tvbHi true - nurbsSsiIvMul tubLo tubHi tvaLo tvaHi false

/-- Exact normal-cone transversality test on `axis` matching `brep_nurbs_cones_transverse_axis`. -/
def nurbsSsiConesTransverseAxis (p1 p2 : NurbsSsiPatchModel) (axis : Nat) : Bool :=
  let a := if axis = 0 then 1 else if axis = 1 then 2 else 0
  let b := if axis = 0 then 2 else if axis = 1 then 0 else 1
  let scalePair (p : NurbsSsiPatchModel) :=
    let naLo := nurbsSsiPatchNormBound p a false
    let naHi := nurbsSsiPatchNormBound p a true
    let nbLo := nurbsSsiPatchNormBound p b false
    let nbHi := nurbsSsiPatchNormBound p b true
    if naLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < naHi ∨
       nbLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < nbHi then
      (nurbsSsiFloorDiv naLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv naHi nurbsSsiNormShiftDen,
       nurbsSsiFloorDiv nbLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv nbHi nurbsSsiNormShiftDen)
    else (naLo, naHi, nbLo, nbHi)
  let (n1aLo, n1aHi, n1bLo, n1bHi) := scalePair p1
  let (n2aLo, n2aHi, n2bLo, n2bHi) := scalePair p2
  let cLo := nurbsSsiIvMul n1aLo n1aHi n2bLo n2bHi false -
             nurbsSsiIvMul n1bLo n1bHi n2aLo n2aHi true
  let cHi := nurbsSsiIvMul n1aLo n1aHi n2bLo n2bHi true -
             nurbsSsiIvMul n1bLo n1bHi n2aLo n2aHi false
  0 < cLo ∨ cHi < 0

/-- Exact Export 6 patch-pair AABB & normal-cone gate output. -/
def nurbsSsiPatchPairGate (p1 p2 : NurbsSsiPatchModel) : NurbsSsiPairOutModel :=
  let sepAxis (ax : Nat) : Bool :=
    let lo1 := nurbsSsiPatchAxisBound p1 ax false
    let hi1 := nurbsSsiPatchAxisBound p1 ax true
    let lo2 := nurbsSsiPatchAxisBound p2 ax false
    let hi2 := nurbsSsiPatchAxisBound p2 ax true
    hi1 < lo2 ∨ hi2 < lo1
  if sepAxis 0 then ⟨nurbsSsiPairDisjoint, 0⟩
  else if sepAxis 1 then ⟨nurbsSsiPairDisjoint, 1⟩
  else if sepAxis 2 then ⟨nurbsSsiPairDisjoint, 2⟩
  else if nurbsSsiConesTransverseAxis p1 p2 0 then ⟨nurbsSsiPairTransverse, 0⟩
  else if nurbsSsiConesTransverseAxis p1 p2 1 then ⟨nurbsSsiPairTransverse, 1⟩
  else if nurbsSsiConesTransverseAxis p1 p2 2 then ⟨nurbsSsiPairTransverse, 2⟩
  else ⟨nurbsSsiPairIndet, 0⟩

/-- Exact Bernstein interval endpoint scaled by `16384` matching `brep_nurbs_bern_bound`. -/
def nurbsSsiBernBound (d idx : Nat) (loS hiS : Int) (isMax : Bool) : Int :=
  if d = 0 then nurbsSsiBernScale
  else
    let u : Nat := (if !isMax then loS else hiS).toNat
    let s : Nat := (if !isMax then nurbsSsiBernScale - hiS else nurbsSsiBernScale - loS).toNat
    let rnd : Nat := if !isMax then 0 else 16383
    if d = 1 then
      if idx = 0 then (s : Int) else (u : Int)
    else if d = 2 then
      if idx = 0 then (((s * s + rnd) / 16384) : Int)
      else if idx = 1 then ((2 * ((u * s + rnd) / 16384)) : Int)
      else (((u * u + rnd) / 16384) : Int)
    else
      if idx = 0 then
        let s2 := (s * s + rnd) / 16384
        (((s2 * s + rnd) / 16384) : Int)
      else if idx = 1 then
        let s2 := (s * s + rnd) / 16384
        ((3 * ((u * s2 + rnd) / 16384)) : Int)
      else if idx = 2 then
        let u2 := (u * u + rnd) / 16384
        ((3 * ((u2 * s + rnd) / 16384)) : Int)
      else
        let u2 := (u * u + rnd) / 16384
        (((u2 * u + rnd) / 16384) : Int)

/-- Exact patch `H/W/dH_u/dW_u/dH_v/dW_v` interval endpoint scaled by `16384`. -/
noncomputable def nurbsSsiPatchValIv (p : NurbsSsiPatchModel) (uLoS uHiS vLoS vHiS : Int)
    (mode comp : Nat) (isMax : Bool) : Int :=
  let buDeg := if mode = 1 then p.degU - 1 else p.degU
  let bvDeg := if mode = 2 then p.degV - 1 else p.degV
  let mult : Int := if mode = 1 then (p.degU : Int) else if mode = 2 then (p.degV : Int) else 1
  (nurbsSsiPatchIndices buDeg bvDeg).foldl (fun acc (i, j) =>
    let buLo := (nurbsSsiBernBound buDeg i uLoS uHiS false).toNat
    let buHi := (nurbsSsiBernBound buDeg i uLoS uHiS true).toNat
    let bvLo := (nurbsSsiBernBound bvDeg j vLoS vHiS false).toNat
    let bvHi := (nurbsSsiBernBound bvDeg j vLoS vHiS true).toNat
    let bLo : Int := ((buLo * bvLo) / 16384 : Nat)
    let bHi : Int := ((buHi * bvHi + 16383) / 16384 : Nat)
    let idx0 := i * 4 + j
    let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx0) comp
    let coeff :=
      if mode = 0 then v0
      else
        let idx1 := if mode = 1 then idx0 + 4 else idx0 + 1
        mult * (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl idx1) comp - v0)
    let term :=
      if !isMax then (if 0 ≤ coeff then coeff * bLo else coeff * bHi)
      else (if 0 ≤ coeff then coeff * bHi else coeff * bLo)
    acc + term) 0

/-- Exact residual `F(m)` or Jacobian `J(B)` interval endpoint scaled by `16384`. -/
noncomputable def nurbsSsiRayFIv (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (mode axis : Nat) (isMax : Bool) : Int :=
  let bden := box.boxDen.toNat
  let u0 := if mode = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2 else box.uLo
  let u1 := if mode = 0 then u0 else box.uHi
  let v0 := if mode = 0 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2 else box.vLo
  let v1 := if mode = 0 then v0 else box.vHi
  let t0 := if mode = 0 then nurbsSsiFloorDiv (box.tLo + box.tHi) 2 else box.tLo
  let t1 := if mode = 0 then t0 else box.tHi
  let uLoS := nurbsSsiFloorDiv (u0 * nurbsSsiBernScale) bden
  let uHiS := nurbsSsiCeilDiv  (u1 * nurbsSsiBernScale) bden
  let vLoS := nurbsSsiFloorDiv (v0 * nurbsSsiBernScale) bden
  let vHiS := nurbsSsiCeilDiv  (v1 * nurbsSsiBernScale) bden
  let da := nurbsSsiRayD ray axis
  if mode = 3 then
    let wLo := nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS 0 3 false
    let wHi := nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS 0 3 true
    nurbsSsiIvMul wLo wHi (-da) (-da) isMax
  else
    let oa := nurbsSsiRayO ray axis
    let tsLo := nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) bden
    let tsHi := nurbsSsiCeilDiv  (t1 * nurbsSsiBernScale) bden
    let rLo := oa * nurbsSsiBernScale + nurbsSsiIvMul tsLo tsHi da da false
    let rHi := oa * nurbsSsiBernScale + nurbsSsiIvMul tsLo tsHi da da true
    let hVal := ray.scaleDen * nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS mode axis isMax
    let wLo := nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS mode 3 false
    let wHi := nurbsSsiPatchValIv p uLoS uHiS vLoS vHiS mode 3 true
    if !isMax then
      hVal - nurbsSsiCeilDiv (nurbsSsiIvMul wLo wHi rLo rHi true) 16384
    else
      hVal - nurbsSsiFloorDiv (nurbsSsiIvMul wLo wHi rLo rHi false) 16384

/-- Exact `(I - Y * J(B))_{row,col}` interval endpoint scaled by `16384 * yDen`. -/
noncomputable def nurbsSsiKrawczykMEntry (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (row col : Nat) (isMax : Bool) : Int :=
  let jMode := col + 1
  let term (k : Nat) : Int :=
    let yik := nurbsSsiHintAt hint (row * 3 + k)
    let jLo := nurbsSsiRayFIv ray p box jMode k false
    let jHi := nurbsSsiRayFIv ray p box jMode k true
    nurbsSsiIvMul yik yik jLo jHi (!isMax)
  let sum := term 0 + term 1 + term 2
  let diag := if row = col then nurbsSsiBernScale * hint.yDen else 0
  diag - sum

/-- Exact `(Y * F(m))_{row}` interval endpoint scaled by `16384 * yDen`. -/
noncomputable def nurbsSsiKrawczykYfEntry (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (row : Nat) (isMax : Bool) : Int :=
  let term (k : Nat) : Int :=
    let yik := nurbsSsiHintAt hint (row * 3 + k)
    let fLo := nurbsSsiRayFIv ray p box 0 k false
    let fHi := nurbsSsiRayFIv ray p box 0 k true
    nurbsSsiIvMul yik yik fLo fHi isMax
  term 0 + term 1 + term 2

/-- One-axis slab step for `nurbsSsiRayMissesAabb`. -/
def nurbsSsiRaySlabStep (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel) (axis : Nat)
    (st : Bool × Int × Int × Bool × Int × Int) : Bool × Int × Int × Bool × Int × Int :=
  let (missed, minN, minD, hasMax, maxN, maxD) := st
  if missed then st
  else
    let lo := nurbsSsiPatchAxisBound p axis false
    let hi := nurbsSsiPatchAxisBound p axis true
    let oa := nurbsSsiRayO ray axis
    let da := nurbsSsiRayD ray axis
    let aLo := lo * ray.scaleDen - nurbsSsiAabbScale * oa
    let aHi := hi * ray.scaleDen - nurbsSsiAabbScale * oa
    if da = 0 then
      if 0 < aLo ∨ aHi < 0 then (true, minN, minD, hasMax, maxN, maxD) else st
    else
      let cLo := if 0 < da then aLo else -aHi
      let cHi := if 0 < da then aHi else -aLo
      let cD  := if 0 < da then nurbsSsiAabbScale * da else -(nurbsSsiAabbScale * da)
      if cHi ≤ 0 then (true, minN, minD, hasMax, maxN, maxD)
      else
        let (minN', minD') :=
          if minN * cD < cLo * minD then (cLo, cD) else (minN, minD)
        let (hasMax', maxN', maxD') :=
          if !hasMax ∨ cHi * maxD < maxN * cD then (true, cHi, cD) else (hasMax, maxN, maxD)
        (false, minN', minD', hasMax', maxN', maxD')

/-- Exact AABB ray-exclusion slab test matching `brep_nurbs_ray_misses_aabb`. -/
def nurbsSsiRayMissesAabb (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel) : Bool :=
  let st0 := (false, (0 : Int), (1 : Int), false, (0 : Int), (1 : Int))
  let st1 := nurbsSsiRaySlabStep ray p 0 st0
  let st2 := nurbsSsiRaySlabStep ray p 1 st1
  let (missed, minN, minD, hasMax, maxN, maxD) := nurbsSsiRaySlabStep ray p 2 st2
  missed ∨ (hasMax ∧ maxN * minD < minN * maxD)

/-- 3x3 integer determinant of `hint.y`. -/
def nurbsSsiHintDet (h : NurbsSsiHintModel) : Int :=
  let y := nurbsSsiHintAt h
  let c0 := y 4 * y 8 - y 5 * y 7
  let c1 := y 3 * y 8 - y 5 * y 6
  let c2 := y 3 * y 7 - y 4 * y 6
  y 0 * c0 - y 1 * c1 + y 2 * c2

/-- Exact Export 7 ray-patch Krawczyk certification output model. -/
noncomputable def nurbsSsiRayKrawczyk (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) : NurbsSsiRayOutModel :=
  if nurbsSsiRayMissesAabb ray p then
    ⟨nurbsSsiRayNoHit, 0, 1, 0⟩
  else
    let sm := nurbsSsiBernScale * hint.yDen
    let detY := nurbsSsiHintDet hint
    if detY = 0 then
      ⟨nurbsSsiRayIndet, 0, sm, 0⟩
    else
      let um := nurbsSsiFloorDiv (box.uLo + box.uHi) 2
      let vm := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
      let tm := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
      let ru := box.uHi - um; let rv := box.vHi - vm; let rt := box.tHi - tm
      let ma (r c : Nat) : Int :=
        let lo := nurbsSsiKrawczykMEntry ray p box hint r c false
        let hi := nurbsSsiKrawczykMEntry ray p box hint r c true
        let a0 := if lo < 0 then -lo else lo
        let a1 := if hi < 0 then -hi else hi
        if a1 ≤ a0 then a0 else a1
      let rowStep (r : Nat) (acc : Int × Bool) : Int × Bool :=
        let (normInf, allIn) := acc
        let ma0 := ma r 0; let ma1 := ma r 1; let ma2 := ma r 2
        let rowSum := ma0 + ma1 + ma2
        let normInf' := if normInf < rowSum then rowSum else normInf
        let ok0 := allIn ∧ ma0 < sm ∧ ma1 < sm ∧ ma2 < sm ∧ rowSum < sm
        let mRad := (if ma0 < sm then ma0 * ru else 0) +
                    (if ma1 < sm then ma1 * rv else 0) +
                    (if ma2 < sm then ma2 * rt else 0)
        let ok1 :=
          if !ok0 then false
          else
            let yfLo := nurbsSsiKrawczykYfEntry ray p box hint r false
            let yfHi := nurbsSsiKrawczykYfEntry ray p box hint r true
            let lim := 16 * sm
            let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
            let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
            let mI  := if r = 0 then um else if r = 1 then vm else tm
            if yfLo < -lim ∨ lim < yfLo ∨ yfHi < -lim ∨ lim < yfHi then false
            else
              let lhsLo := (mI - loI) * sm
              let rhsLo := yfHi * box.boxDen + mRad
              let lhsHi := (hiI - mI) * sm
              let rhsHi := (-yfLo) * box.boxDen + mRad
              rhsLo < lhsLo ∧ rhsHi < lhsHi
        (normInf', ok1)
      let (normInf, allIn) := rowStep 2 (rowStep 1 (rowStep 0 (0, true)))
      if allIn ∧ normInf < sm then
        ⟨nurbsSsiRayUniqueHit, normInf, sm, detY⟩
      else
        ⟨nurbsSsiRayIndet, normInf, sm, detY⟩

/-! ## 4. Continuous `CReal³` Semantics (B-Splines, NURBS Patches, Surfaces, Rays) -/

/-- Lift exact integer into `CReal`. -/
noncomputable def nurbsSsiCRealOfInt (z : Int) : CReal :=
  CReal.ofRat (z : Rat)

/-- Total `CReal` division with `0 / 0 = 0` convention for Cox-de Boor recursion. -/
noncomputable def nurbsSsiCdiv (a b : CReal) : CReal :=
  letI := Classical.propDecidable (b = 0)
  if b = 0 then 0 else a / b

/-- General Cox-de Boor B-spline basis function `N_{i, p}(t)` in `CReal`. -/
noncomputable def nurbsSsiBSplineBasis (u : Nat → CReal) : Nat → Nat → CReal → CReal
  | 0, i, t =>
    letI := Classical.propDecidable (u i ≤ t ∧ t < u (i + 1))
    if u i ≤ t ∧ t < u (i + 1) then 1 else 0
  | p + 1, i, t =>
    nurbsSsiCdiv (t - u i) (u (i + p + 1) - u i) * nurbsSsiBSplineBasis u p i t +
    nurbsSsiCdiv (u (i + p + 2) - t) (u (i + p + 2) - u (i + 1)) *
      nurbsSsiBSplineBasis u p (i + 1) t

/-- Exact `CReal³` evaluation of a clamped rational B-spline curve `c` on `t ∈ [0, 1]`. -/
noncomputable def nurbsSsiCurveEvalCReal (c : NurbsSsiCurveModel) (t : CReal) : Pt3 :=
  letI := Classical.propDecidable (t = 1)
  if t = 1 then
    let p := nurbsSsiCtrlAt c.ctrl (c.nCtrl - 1)
    let w := nurbsSsiCRealOfInt p.w
    (nurbsSsiCRealOfInt p.wx / w, nurbsSsiCRealOfInt p.wy / w, nurbsSsiCRealOfInt p.wz / w)
  else
    let τ := nurbsSsiCRealOfInt c.knotScale * t
    let u := fun i => nurbsSsiCRealOfInt (nurbsSsiKnotAt c.knots i)
    let nLast := c.nCtrl - 1
    let den := sumUpTo (fun i =>
      nurbsSsiBSplineBasis u c.deg i τ * nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).w) nLast
    let nx := sumUpTo (fun i =>
      nurbsSsiBSplineBasis u c.deg i τ * nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wx) nLast
    let ny := sumUpTo (fun i =>
      nurbsSsiBSplineBasis u c.deg i τ * nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wy) nLast
    let nz := sumUpTo (fun i =>
      nurbsSsiBSplineBasis u c.deg i τ * nurbsSsiCRealOfInt (nurbsSsiCtrlAt c.ctrl i).wz) nLast
    (nx / den, ny / den, nz / den)

/-- Convert `NurbsSsiPatchModel` to `Ref.Geom.RatBezierPatch` in `CReal³`. -/
noncomputable def nurbsSsiPatchToGeom (p : NurbsSsiPatchModel) : RatBezierPatch :=
  { degU := p.degU
    degV := p.degV
    ctrl := fun i j =>
      let c := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
      let w := nurbsSsiCRealOfInt c.w
      { x := nurbsSsiCRealOfInt c.wx / w
        y := nurbsSsiCRealOfInt c.wy / w
        z := nurbsSsiCRealOfInt c.wz / w
        w := w } }

/-- Noncomputable `CReal` natural power (zero `@[csimp]` IR). -/
noncomputable def nurbsSsiCPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nurbsSsiCPow x n

/-- Noncomputable Bernstein basis polynomial `B_{i,n}(t) = C(n, i) * t^i * (1 - t)^(n - i)`. -/
noncomputable def nurbsSsiBernstein (n i : Nat) (t : CReal) : CReal :=
  CReal.ofRat (Int.ofNat (binomNat n i)) * nurbsSsiCPow t i *
    nurbsSsiCPow ((1 : CReal) - t) (n - i)

/-- Direct homogeneous tensor-product Bézier sum `H_comp(u, v)` (`comp ∈ 0..3`) in `CReal`. -/
noncomputable def nurbsSsiPatchHomog (p : NurbsSsiPatchModel) (comp : Nat) (u v : CReal) : CReal :=
  sumUpTo (fun i =>
    sumUpTo (fun j =>
      nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp))
      p.degV) p.degU

/-- Exact `u`-partial derivative `∂_u H_comp(u, v)` in `CReal`. -/
noncomputable def nurbsSsiPatchDuHomog (p : NurbsSsiPatchModel) (comp : Nat)
    (u v : CReal) : CReal :=
  nurbsSsiCRealOfInt (p.degU : Int) *
    sumUpTo (fun i =>
      sumUpTo (fun j =>
        nurbsSsiBernstein (p.degU - 1) i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt
            (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl ((i + 1) * 4 + j)) comp -
             nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp))
        p.degV) (p.degU - 1)

/-- Exact `v`-partial derivative `∂_v H_comp(u, v)` in `CReal`. -/
noncomputable def nurbsSsiPatchDvHomog (p : NurbsSsiPatchModel) (comp : Nat)
    (u v : CReal) : CReal :=
  nurbsSsiCRealOfInt (p.degV : Int) *
    sumUpTo (fun i =>
      sumUpTo (fun j =>
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein (p.degV - 1) j v *
          nurbsSsiCRealOfInt
            (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j + 1)) comp -
             nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp))
        (p.degV - 1)) p.degU

/-- Exact `CReal³` evaluation of a rational Bézier patch `S(u, v)`. -/
noncomputable def nurbsSsiPatchEvalCReal (p : NurbsSsiPatchModel) (u v : CReal) : Pt3 :=
  let w := nurbsSsiPatchHomog p 3 u v
  (nurbsSsiPatchHomog p 0 u v / w,
   nurbsSsiPatchHomog p 1 u v / w,
   nurbsSsiPatchHomog p 2 u v / w)

/-- Exact `CReal³` unnormalized surface normal `(W⁴ / (du·dv)) · (∂_u S × ∂_v S)`. -/
noncomputable def nurbsSsiPatchNormalCReal (p : NurbsSsiPatchModel) (u v : CReal) : Pt3 :=
  let w := nurbsSsiPatchHomog p 3 u v
  let hx := nurbsSsiPatchHomog p 0 u v
  let hy := nurbsSsiPatchHomog p 1 u v
  let hz := nurbsSsiPatchHomog p 2 u v
  let dux := nurbsSsiPatchDuHomog p 0 u v; let duy := nurbsSsiPatchDuHomog p 1 u v
  let duz := nurbsSsiPatchDuHomog p 2 u v; let duw := nurbsSsiPatchDuHomog p 3 u v
  let dvx := nurbsSsiPatchDvHomog p 0 u v; let dvy := nurbsSsiPatchDvHomog p 1 u v
  let dvz := nurbsSsiPatchDvHomog p 2 u v; let dvw := nurbsSsiPatchDvHomog p 3 u v
  let tux := w * dux - hx * duw; let tuy := w * duy - hy * duw; let tuz := w * duz - hz * duw
  let tvx := w * dvx - hx * dvw; let tvy := w * dvy - hy * dvw; let tvz := w * dvz - hz * dvw
  (tuy * tvz - tuz * tvy, tuz * tvx - tux * tvz, tux * tvy - tuy * tvx)

/-- `NurbsSsiBox3Model` lifted to `Box3Rat`. -/
noncomputable def nurbsSsiBoxToRat (b : NurbsSsiBox3Model) : Box3Rat :=
  let s : Rat := (b.scaleDen : Rat)
  { xmin := (b.xmin : Rat) / s, xmax := (b.xmax : Rat) / s
    ymin := (b.ymin : Rat) / s, ymax := (b.ymax : Rat) / s
    zmin := (b.zmin : Rat) / s, zmax := (b.zmax : Rat) / s }

/-- Exact 2D rational Bézier profile evaluation `(r(v), z(v))` in `CReal²`. -/
noncomputable def nurbsSsiProfileEvalCReal (prof : List NurbsSsiCtrlPtModel) (degV : Nat)
    (v : CReal) : CReal × CReal :=
  let den := sumUpTo (fun j =>
    nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV
  let nr := sumUpTo (fun j =>
    nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wx) degV
  let nz := sumUpTo (fun j =>
    nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wy) degV
  (nr / den, nz / den)

/-- Exact local scaled coordinates `(lx, ly, lz) = s * (X, Y, Z)` in `CReal³`. -/
noncomputable def nurbsSsiSurfLocalCReal (s : VkabSurfModel) (pt : Pt3) : Pt3 :=
  let dx := pt.1 - nurbsSsiCRealOfInt s.cx
  let dy := pt.2.1 - nurbsSsiCRealOfInt s.cy
  let dz := pt.2.2 - nurbsSsiCRealOfInt s.cz
  ( dx * nurbsSsiCRealOfInt s.ux + dy * nurbsSsiCRealOfInt s.uy + dz * nurbsSsiCRealOfInt s.uz
  , dx * nurbsSsiCRealOfInt s.vx + dy * nurbsSsiCRealOfInt s.vy + dz * nurbsSsiCRealOfInt s.vz
  , dx * nurbsSsiCRealOfInt s.wx + dy * nurbsSsiCRealOfInt s.wy + dz * nurbsSsiCRealOfInt s.wz )

/-- Exact squared radial distance from revolution axis `(O, W/s)` in `CReal`. -/
noncomputable def nurbsSsiAxisRadialDistSq (frame : VkabSurfModel) (pt : Pt3) : CReal :=
  let (lx, ly, _) := nurbsSsiSurfLocalCReal frame pt
  let sc := nurbsSsiCRealOfInt (frame.frameScale : Int)
  (lx * lx + ly * ly) / (sc * sc)

/-- Exact analytic surface implicit polynomial `F_surf(pt)` in `CReal` (`Plane`..`Sphere`). -/
noncomputable def nurbsSsiSurfEvalCReal (s : VkabSurfModel) (pt : Pt3) : CReal :=
  let (lx, ly, lz) := nurbsSsiSurfLocalCReal s pt
  let sc := nurbsSsiCRealOfInt (s.frameScale : Int)
  if s.kind = vkabSurfPlane then
    lz
  else if s.kind = vkabSurfCylinder then
    let sr1 := sc * nurbsSsiCRealOfInt s.r1
    (lx * lx + ly * ly) - sr1 * sr1
  else if s.kind = vkabSurfCone then
    let r1 := nurbsSsiCRealOfInt s.r1
    let r2 := nurbsSsiCRealOfInt s.r2
    (r2 * r2) * (lx * lx + ly * ly) - (r1 * r1) * (lz * lz)
  else
    let sr1 := sc * nurbsSsiCRealOfInt s.r1
    (lx * lx + ly * ly + lz * lz) - sr1 * sr1

/-- Exact 3D ray point `R(t) = (O + t · D) / scaleDen` in `CReal³`. -/
noncomputable def nurbsSsiRayEvalCReal (ray : NurbsSsiRayModel) (t : CReal) : Pt3 :=
  let sr := nurbsSsiCRealOfInt ray.scaleDen
  ((nurbsSsiCRealOfInt ray.ox + t * nurbsSsiCRealOfInt ray.dx) / sr,
   (nurbsSsiCRealOfInt ray.oy + t * nurbsSsiCRealOfInt ray.dy) / sr,
   (nurbsSsiCRealOfInt ray.oz + t * nurbsSsiCRealOfInt ray.dz) / sr)

/-- Exact polynomial ray-patch residual `F(u, v, t) = s_r * H(u, v) - W(u, v) * (O + t * D)`. -/
noncomputable def nurbsSsiRayResCReal (ray : NurbsSsiRayModel) (p : NurbsSsiPatchModel)
    (u v t : CReal) : Pt3 :=
  let sr := nurbsSsiCRealOfInt ray.scaleDen
  let w := nurbsSsiPatchHomog p 3 u v
  ( sr * nurbsSsiPatchHomog p 0 u v -
      w * (nurbsSsiCRealOfInt ray.ox + t * nurbsSsiCRealOfInt ray.dx)
  , sr * nurbsSsiPatchHomog p 1 u v -
      w * (nurbsSsiCRealOfInt ray.oy + t * nurbsSsiCRealOfInt ray.dy)
  , sr * nurbsSsiPatchHomog p 2 u v -
      w * (nurbsSsiCRealOfInt ray.oz + t * nurbsSsiCRealOfInt ray.dz) )

/-- Point membership `(u, v, t) ∈ box` in `CReal³`. -/
def NurbsSsiInRayBoxCReal (box : NurbsSsiRayBoxModel) (u v t : CReal) : Prop :=
  let bd := nurbsSsiCRealOfInt box.boxDen
  nurbsSsiCRealOfInt box.uLo / bd ≤ u ∧ u ≤ nurbsSsiCRealOfInt box.uHi / bd ∧
  nurbsSsiCRealOfInt box.vLo / bd ≤ v ∧ v ≤ nurbsSsiCRealOfInt box.vHi / bd ∧
  nurbsSsiCRealOfInt box.tLo / bd ≤ t ∧ t ≤ nurbsSsiCRealOfInt box.tHi / bd

end

end LeanQbe.T.Examples.BRep.Ref
