/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec

/-!
# Pure Mathematical Reference Model for Stage V4b `NativeBRepStepExportV3`
  (`BRep/Ref/StepExportV3.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs marked `noncomputable def`, all public
names prefixed `stepV3*`/`StepV3*`) for the Dual-Arch Verified Pure-GPR Canonical AP214 Ed.3 /
AP242 STEP Exporter v3:
1. Exact Part 21:2002 integer fixed-point decimal formatter (`scale_pow10 ∈ {3, 6}`, normalized
   `-0.0 → 0.`, mandatory `.`).
2. All 5 analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`,
   `CONICAL_SURFACE` with `0 < semi_angle < π/2`, `TOROIDAL_SURFACE` non-spindle `R > r > 0`).
3. All 5 edge curve representations (`LINE`, `CIRCLE`, `ELLIPSE` `a ≥ b > 0`, degree-1..3
   `B_SPLINE_CURVE_WITH_KNOTS`, strictly ASCII-sorted `RATIONAL_B_SPLINE_CURVE` complex entity)
   plus optional 2D `PCURVE` + `SURFACE_CURVE` wrappers.
4. Multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION` and hollow cavities via `BREP_WITH_VOIDS` +
   AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`).
5. Closed-form 10-tier pairwise-disjoint STEP `#id` allocation (`#1..#18` roots, `#20+`
   geometry/topology/shells/solids/`ABSR`/`SDR`), watertightness predicates, and pure byte-level
   reference encoder `stepV3ExportBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Constants, Bounds, & Kind Tags -/

/-- Sticky overflow sentinel returned by low-level buffer emitters on capacity exhaustion. -/
def stepV3Ovf : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

/-- Upper bound on each flat entity table count (`< 2^26`, keeping all 10-tier IDs `< 2^31`). -/
def stepV3MaxCount : Nat := 0x03FFFFFF

/-- Upper bound on caller buffer capacity (`< 2^60`, strictly disjoint from `stepV3Ovf`). -/
def stepV3MaxCap : Nat := 0x0FFFFFFFFFFFFFFF

/-- Maximum magnitude `2^30` for direction vector components (overflow-free `i64` cross prod). -/
def stepV3DirMax : Int := 1073741824

/-- Maximum `CONICAL_SURFACE` semi-angle at `scale_pow10 = 6` (`1.570796 < π/2`). -/
def stepV3ConeMaxAng6 : Nat := 1570796

/-- Maximum `CONICAL_SURFACE` semi-angle at `scale_pow10 = 3` (`1.570 < π/2`). -/
def stepV3ConeMaxAng3 : Nat := 1570

/-- Analytic surface kind tags. -/
def stepV3SurfPlane    : Nat := 1
def stepV3SurfCylinder : Nat := 2
def stepV3SurfSphere   : Nat := 3
def stepV3SurfCone     : Nat := 4
def stepV3SurfTorus    : Nat := 5

/-- Edge curve kind tags. -/
def stepV3CurveLine       : Nat := 1
def stepV3CurveCircle     : Nat := 2
def stepV3CurveEllipse    : Nat := 3
def stepV3CurveBSpline    : Nat := 4
def stepV3CurveRatBSpline : Nat := 5

/-- Flags bits (`bit 0`: AP242, `bit 1`: `scale_pow10 = 3` else `6`). -/
def stepV3MaxFlags : Nat := 3

def stepV3IsAp242 (flags : Nat) : Bool := (flags % 2) == 1
def stepV3IsScale3 (flags : Nat) : Bool := ((flags / 2) % 2) == 1

def stepV3ScaleDenom (flags : Nat) : Nat :=
  if stepV3IsScale3 flags then 1000 else 1000000

def stepV3ConeMaxAng (flags : Nat) : Nat :=
  if stepV3IsScale3 flags then stepV3ConeMaxAng3 else stepV3ConeMaxAng6

/-! ## 2. Pure Scene Data Models (Mirroring LP64 C0 Structs) -/

/-- 3D integer fixed-point vector/point (`BrepStepV3Vec3`, 24 bytes). -/
structure StepV3Vec3Model where
  xS : Int
  yS : Int
  zS : Int
  deriving Inhabited, DecidableEq

/-- 3D `AXIS2_PLACEMENT_3D` frame (`BrepStepV3Frame`, 72 bytes). -/
structure StepV3FrameModel where
  orig : StepV3Vec3Model
  ax   : StepV3Vec3Model
  ref  : StepV3Vec3Model
  deriving Inhabited, DecidableEq

/-- Canonical `GeomVert` (`BrepStepV3Vert`, 32 bytes). -/
structure StepV3VertModel where
  geomVertId : Nat
  pt         : StepV3Vec3Model
  deriving Inhabited

/-- 3D B-spline control point + NURBS weight (`BrepStepV3CtrlPt`, 32 bytes). -/
structure StepV3CtrlPtModel where
  pt : StepV3Vec3Model
  wS : Nat
  deriving Inhabited

/-- Distinct B-spline knot + multiplicity (`BrepStepV3Knot`, 16 bytes). -/
structure StepV3KnotModel where
  uS   : Int
  mult : Nat
  deriving Inhabited

/-- 2D `PCURVE` control point (`BrepStepV3Pt2`, 16 bytes). -/
structure StepV3Pt2Model where
  uS : Int
  vS : Int
  deriving Inhabited

/-- 2D parametric curve on a basis surface (`BrepStepV3Pcurve`, 32 bytes). -/
structure StepV3PcurveModel where
  faceId    : Nat
  deg       : Nat
  ptStart   : Nat
  ptCnt     : Nat
  knotStart : Nat
  knotCnt   : Nat
  deriving Inhabited

/-- Canonical `GeomEdge` (`BrepStepV3Edge`, 144 bytes). -/
structure StepV3EdgeModel where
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
  frame      : StepV3FrameModel
  param0S    : Nat
  param1S    : Nat
  deriving Inhabited

/-- Oriented half-edge with twin/next/prev/shell links (`BrepStepV3He`, 32 bytes). -/
structure StepV3HeModel where
  geomEdgeId : Nat
  sense      : Nat
  loopId     : Nat
  twin       : Nat
  next       : Nat
  prev       : Nat
  shellId    : Nat
  deriving Inhabited

/-- Edge-loop record (`BrepStepV3Loop`, 16 bytes). -/
structure StepV3LoopModel where
  heStart : Nat
  heCnt   : Nat
  isOuter : Nat
  faceId  : Nat
  deriving Inhabited

/-- Analytic face record (`BrepStepV3Face`, 128 bytes). -/
structure StepV3FaceModel where
  faceId    : Nat
  shellId   : Nat
  surfKind  : Nat
  orient    : Nat
  loopStart : Nat
  loopCnt   : Nat
  frame     : StepV3FrameModel
  rMajorS   : Nat
  rMinorS   : Nat
  deriving Inhabited

/-- Closed shell record (`BrepStepV3Shell`, 32 bytes). -/
structure StepV3ShellModel where
  shellId   : Nat
  solidId   : Nat
  isVoid    : Nat
  faceStart : Nat
  faceCnt   : Nat
  deriving Inhabited

/-- Solid record (`BrepStepV3Solid`, 16 bytes). -/
structure StepV3SolidModel where
  solidId    : Nat
  shellStart : Nat
  shellCnt   : Nat
  deriving Inhabited

/-- Top-level STEP v3 scene model (`BrepStepV3Desc`, 192 bytes). -/
structure StepV3SceneModel where
  verts     : List StepV3VertModel
  ctrlPts   : List StepV3CtrlPtModel
  knots     : List StepV3KnotModel
  pcurvePts : List StepV3Pt2Model
  pcurves   : List StepV3PcurveModel
  edges     : List StepV3EdgeModel
  hes       : List StepV3HeModel
  loops     : List StepV3LoopModel
  faces     : List StepV3FaceModel
  shells    : List StepV3ShellModel
  solids    : List StepV3SolidModel
  flags     : Nat
  deriving Inhabited

/-! ## 3. Closed-Form 10-Tier Pairwise-Disjoint STEP `#id` Layout -/

/-- Tier 1a: `CARTESIAN_POINT` ID for `GeomVert i` (`20 + 2*i > 18`). -/
def stepV3CpId (i : Nat) : Nat := 20 + 2 * i

/-- Tier 1b: `VERTEX_POINT` ID for `GeomVert i` (`20 + 2*i + 1`). -/
def stepV3VpId (i : Nat) : Nat := 20 + 2 * i + 1

/-- Tier 2: 3D B-spline control point `CARTESIAN_POINT` IDs. -/
def stepV3CtrlBase (nv : Nat) : Nat := 20 + 2 * nv
def stepV3CtrlCpId (nv c : Nat) : Nat := stepV3CtrlBase nv + c

/-- Tier 3: 2D `PCURVE` control point `CARTESIAN_POINT` IDs. -/
def stepV3PcPtBase (nv nc : Nat) : Nat := stepV3CtrlBase nv + nc
def stepV3PcPtId (nv nc q : Nat) : Nat := stepV3PcPtBase nv nc + q

/-- Tier 4: `PCURVE` triple IDs (`2D B_SPLINE`, `DEFINITIONAL_REPRESENTATION`, `PCURVE`). -/
def stepV3PcBase (nv nc np2 : Nat) : Nat := stepV3PcPtBase nv nc + np2
def stepV3PcCrvId (nv nc np2 p : Nat) : Nat := stepV3PcBase nv nc np2 + 3 * p
def stepV3PcDrId (nv nc np2 p : Nat) : Nat := stepV3PcBase nv nc np2 + 3 * p + 1
def stepV3PcEntId (nv nc np2 p : Nat) : Nat := stepV3PcBase nv nc np2 + 3 * p + 2

/-- Tier 5: Edge 7-slot ID block (`+0..+3` frame/dir+vec, `+4` curve, `+5` surf_crv, `+6` EC). -/
def stepV3EdgeBase (nv nc np2 npc : Nat) : Nat := stepV3PcBase nv nc np2 + 3 * npc
def stepV3EdgeSubId (nv nc np2 npc e off : Nat) : Nat :=
  stepV3EdgeBase nv nc np2 npc + 7 * e + off
def stepV3EdgeCrvId (nv nc np2 npc e : Nat) : Nat := stepV3EdgeSubId nv nc np2 npc e 4
def stepV3EdgeScId (nv nc np2 npc e : Nat) : Nat := stepV3EdgeSubId nv nc np2 npc e 5
def stepV3EdgeEcId (nv nc np2 npc e : Nat) : Nat := stepV3EdgeSubId nv nc np2 npc e 6

/-- Tier 6: Half-edge `ORIENTED_EDGE` IDs. -/
def stepV3HeBase (nv nc np2 npc ne : Nat) : Nat :=
  stepV3EdgeBase nv nc np2 npc + 7 * ne
def stepV3OeId (nv nc np2 npc ne h : Nat) : Nat :=
  stepV3HeBase nv nc np2 npc ne + h

/-- Tier 7: Loop `EDGE_LOOP` & `FACE_OUTER_BOUND`/`FACE_BOUND` IDs. -/
def stepV3LoopBase (nv nc np2 npc ne nh : Nat) : Nat :=
  stepV3HeBase nv nc np2 npc ne + nh
def stepV3ElId (nv nc np2 npc ne nh l : Nat) : Nat :=
  stepV3LoopBase nv nc np2 npc ne nh + 2 * l
def stepV3FbId (nv nc np2 npc ne nh l : Nat) : Nat :=
  stepV3LoopBase nv nc np2 npc ne nh + 2 * l + 1

/-- Tier 8: Face 6-slot ID block (`+0..+3` frame, `+4` surface, `+5` `ADVANCED_FACE`). -/
def stepV3FaceBase (nv nc np2 npc ne nh nl : Nat) : Nat :=
  stepV3LoopBase nv nc np2 npc ne nh + 2 * nl
def stepV3FaceSubId (nv nc np2 npc ne nh nl f off : Nat) : Nat :=
  stepV3FaceBase nv nc np2 npc ne nh nl + 6 * f + off
def stepV3FaceSurfId (nv nc np2 npc ne nh nl f : Nat) : Nat :=
  stepV3FaceSubId nv nc np2 npc ne nh nl f 4
def stepV3FaceAfId (nv nc np2 npc ne nh nl f : Nat) : Nat :=
  stepV3FaceSubId nv nc np2 npc ne nh nl f 5

/-- Tier 9: Shell 2-slot ID block (`+0` `CLOSED_SHELL`, `+1` void `ORIENTED_CLOSED_SHELL`). -/
def stepV3ShellBase (nv nc np2 npc ne nh nl nf : Nat) : Nat :=
  stepV3FaceBase nv nc np2 npc ne nh nl + 6 * nf
def stepV3CsId (nv nc np2 npc ne nh nl nf sh : Nat) : Nat :=
  stepV3ShellBase nv nc np2 npc ne nh nl nf + 2 * sh
def stepV3OcsId (nv nc np2 npc ne nh nl nf sh : Nat) : Nat :=
  stepV3ShellBase nv nc np2 npc ne nh nl nf + 2 * sh + 1

/-- Tier 10: Solid IDs (`MANIFOLD_SOLID_BREP` / `BREP_WITH_VOIDS`) + `ABSR` + `SDR`. -/
def stepV3SolidBase (nv nc np2 npc ne nh nl nf nsh : Nat) : Nat :=
  stepV3ShellBase nv nc np2 npc ne nh nl nf + 2 * nsh
def stepV3SolidId (nv nc np2 npc ne nh nl nf nsh s : Nat) : Nat :=
  stepV3SolidBase nv nc np2 npc ne nh nl nf nsh + s
def stepV3AbsrId (nv nc np2 npc ne nh nl nf nsh nsol : Nat) : Nat :=
  stepV3SolidBase nv nc np2 npc ne nh nl nf nsh + nsol
def stepV3SdrId (nv nc np2 npc ne nh nl nf nsh nsol : Nat) : Nat :=
  stepV3AbsrId nv nc np2 npc ne nh nl nf nsh nsol + 1

/-! ## 4. Exact Mathematical & Topological Validity Predicates -/

/-- Exact rational interpretation of an integer fixed-point value at `scale_pow10`. -/
noncomputable def stepV3IntRat (flags : Nat) (v : Int) : Rat :=
  (v : Rat) / ((stepV3ScaleDenom flags : Nat) : Rat)

/-- Exact rational interpretation of an unsigned fixed-point value at `scale_pow10`. -/
noncomputable def stepV3NatRat (flags : Nat) (v : Nat) : Rat :=
  (v : Rat) / ((stepV3ScaleDenom flags : Nat) : Rat)

/-- Exact `CReal` interpretation of an unsigned fixed-point value at `scale_pow10`. -/
noncomputable def stepV3NatCReal (flags : Nat) (v : Nat) : CReal :=
  CReal.ofRat (stepV3NatRat flags v)

/-- Bounded non-collinear `AXIS2_PLACEMENT_3D` frame (`|ax_i|, |ref_i| ≤ 2^30`, `ax × ref ≠ 0`). -/
def StepV3FrameValid (fr : StepV3FrameModel) : Prop :=
  -stepV3DirMax ≤ fr.ax.xS ∧ fr.ax.xS ≤ stepV3DirMax ∧
  -stepV3DirMax ≤ fr.ax.yS ∧ fr.ax.yS ≤ stepV3DirMax ∧
  -stepV3DirMax ≤ fr.ax.zS ∧ fr.ax.zS ≤ stepV3DirMax ∧
  -stepV3DirMax ≤ fr.ref.xS ∧ fr.ref.xS ≤ stepV3DirMax ∧
  -stepV3DirMax ≤ fr.ref.yS ∧ fr.ref.yS ≤ stepV3DirMax ∧
  -stepV3DirMax ≤ fr.ref.zS ∧ fr.ref.zS ≤ stepV3DirMax ∧
  let cx := fr.ax.yS * fr.ref.zS - fr.ax.zS * fr.ref.yS
  let cy := fr.ax.zS * fr.ref.xS - fr.ax.xS * fr.ref.zS
  let cz := fr.ax.xS * fr.ref.yS - fr.ax.yS * fr.ref.xS
  (cx ≠ 0 ∨ cy ≠ 0 ∨ cz ≠ 0)

/-- Sum of knot multiplicities in `knots[kst .. kst + kcnt)`. -/
def stepV3KnotMultSum (knots : List StepV3KnotModel) (kst : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stepV3KnotMultSum knots kst k + (knots.getD (kst + k) default).mult

/-- B-spline curve parameter validity (degree `1..3`, control/knot ranges, strictly increasing
knots, multiplicity bounds, exact `sum(mult) = n_ctrl + deg + 1`, positive rational weights). -/
def StepV3BSplineParamsValid (poolLen : Nat) (knots : List StepV3KnotModel)
    (ctrlPts : List StepV3CtrlPtModel) (isRat : Bool)
    (deg cst ccnt kst kcnt : Nat) : Prop :=
  1 ≤ deg ∧ deg ≤ 3 ∧
  deg + 1 ≤ ccnt ∧ cst + ccnt ≤ poolLen ∧
  2 ≤ kcnt ∧ kst + kcnt ≤ knots.length ∧
  (∀ j, j < kcnt →
    let kn := knots.getD (kst + j) default
    1 ≤ kn.mult ∧ (if j = 0 ∨ j + 1 = kcnt then kn.mult ≤ deg + 1 else kn.mult ≤ deg)) ∧
  (∀ j, j + 1 < kcnt →
    (knots.getD (kst + j) default).uS < (knots.getD (kst + j + 1) default).uS) ∧
  stepV3KnotMultSum knots kst kcnt = ccnt + deg + 1 ∧
  (isRat = true → ∀ k, k < ccnt → 0 < (ctrlPts.getD (cst + k) default).wS)

/-- Table count & flags upper bounds (`0 < core tables`, `≤ stepV3MaxCount`,
`n_hes = 2 * n_edges`). -/
def StepV3CountsValid (sc : StepV3SceneModel) : Prop :=
  sc.flags ≤ stepV3MaxFlags ∧
  0 < sc.verts.length ∧ sc.verts.length ≤ stepV3MaxCount ∧
  sc.ctrlPts.length ≤ stepV3MaxCount ∧
  sc.knots.length ≤ stepV3MaxCount ∧
  sc.pcurvePts.length ≤ stepV3MaxCount ∧
  sc.pcurves.length ≤ stepV3MaxCount ∧
  0 < sc.edges.length ∧ sc.edges.length ≤ stepV3MaxCount ∧
  0 < sc.hes.length ∧ sc.hes.length ≤ stepV3MaxCount ∧
  sc.hes.length = 2 * sc.edges.length ∧
  0 < sc.loops.length ∧ sc.loops.length ≤ stepV3MaxCount ∧
  0 < sc.faces.length ∧ sc.faces.length ≤ stepV3MaxCount ∧
  0 < sc.shells.length ∧ sc.shells.length ≤ stepV3MaxCount ∧
  0 < sc.solids.length ∧ sc.solids.length ≤ stepV3MaxCount

/-- Per-edge geometric & topological curve parameter validity. -/
def StepV3EdgeGeomValid (sc : StepV3SceneModel) (e : Nat) (ed : StepV3EdgeModel) : Prop :=
  ed.geomEdgeId = e ∧
  ed.vStart < sc.verts.length ∧ ed.vEnd < sc.verts.length ∧
  ed.hePos < sc.hes.length ∧ ed.heNeg < sc.hes.length ∧ ed.hePos ≠ ed.heNeg ∧
  ed.pcCnt ≤ 2 ∧ (ed.pcCnt > 0 → ed.pcStart + ed.pcCnt ≤ sc.pcurves.length) ∧
  ((ed.curveKind = stepV3CurveLine ∧ ed.vStart ≠ ed.vEnd ∧ 0 < ed.param0S ∧
      (ed.frame.ax.xS ≠ 0 ∨ ed.frame.ax.yS ≠ 0 ∨ ed.frame.ax.zS ≠ 0)) ∨
   (ed.curveKind = stepV3CurveCircle ∧ StepV3FrameValid ed.frame ∧ 0 < ed.param0S) ∨
   (ed.curveKind = stepV3CurveEllipse ∧ StepV3FrameValid ed.frame ∧
      0 < ed.param1S ∧ ed.param1S ≤ ed.param0S) ∨
   (ed.curveKind = stepV3CurveBSpline ∧
      StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts false
        ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt) ∨
   (ed.curveKind = stepV3CurveRatBSpline ∧
      StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts true
        ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt))

/-- Per-pcurve geometric validity. -/
def StepV3PcurveGeomValid (sc : StepV3SceneModel) (pc : StepV3PcurveModel) : Prop :=
  pc.faceId < sc.faces.length ∧
  StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
    pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt

/-- Stage 1 validation predicate: counts, vertices, edges, and pcurves. -/
def StepV3VertsEdgesValid (sc : StepV3SceneModel) : Prop :=
  StepV3CountsValid sc ∧
  (∀ (i : Nat) (hi : i < sc.verts.length), (sc.verts[i]'hi).geomVertId = i) ∧
  (∀ (e : Nat) (he : e < sc.edges.length), StepV3EdgeGeomValid sc e (sc.edges[e]'he)) ∧
  (∀ (p : Nat) (hp : p < sc.pcurves.length), StepV3PcurveGeomValid sc (sc.pcurves[p]'hp))

/-- Per-face analytic surface parameter validity (all 5 analytic surfaces fail-closed!). -/
def StepV3FaceSurfValid (flags : Nat) (fc : StepV3FaceModel) : Prop :=
  StepV3FrameValid fc.frame ∧
  ((fc.surfKind = stepV3SurfPlane) ∨
   (fc.surfKind = stepV3SurfCylinder ∧ 0 < fc.rMajorS) ∨
   (fc.surfKind = stepV3SurfSphere ∧ 0 < fc.rMajorS) ∨
   (fc.surfKind = stepV3SurfCone ∧ 0 < fc.rMinorS ∧ fc.rMinorS ≤ stepV3ConeMaxAng flags) ∨
   (fc.surfKind = stepV3SurfTorus ∧ 0 < fc.rMinorS ∧ fc.rMinorS < fc.rMajorS))

/-- Contiguous partition sum helpers for solids → shells → faces → loops → hes. -/
def stepV3SumSolidShells (solids : List StepV3SolidModel) : Nat → Nat
  | 0 => 0
  | k + 1 => stepV3SumSolidShells solids k + (solids.getD k default).shellCnt

def stepV3SumShellFaces (shells : List StepV3ShellModel) : Nat → Nat
  | 0 => 0
  | k + 1 => stepV3SumShellFaces shells k + (shells.getD k default).faceCnt

def stepV3SumFaceLoops (faces : List StepV3FaceModel) : Nat → Nat
  | 0 => 0
  | k + 1 => stepV3SumFaceLoops faces k + (faces.getD k default).loopCnt

def stepV3SumLoopHes (loops : List StepV3LoopModel) : Nat → Nat
  | 0 => 0
  | k + 1 => stepV3SumLoopHes loops k + (loops.getD k default).heCnt

/-- Stage 2 validation predicate: analytic faces + exact contiguous solid/shell/face partition
and AIC 514 outer/void shell structure. -/
def StepV3FacesShellsValid (sc : StepV3SceneModel) : Prop :=
  StepV3VertsEdgesValid sc ∧
  (∀ (f : Nat) (hf : f < sc.faces.length),
    let fc := sc.faces[f]'hf
    fc.faceId = f ∧ fc.shellId < sc.shells.length ∧ fc.orient ≤ 1 ∧
    1 ≤ fc.loopCnt ∧ fc.loopStart + fc.loopCnt ≤ sc.loops.length ∧
    StepV3FaceSurfValid sc.flags fc) ∧
  (∀ (sh : Nat) (hsh : sh < sc.shells.length),
    let s := sc.shells[sh]'hsh
    s.shellId = sh ∧ s.solidId < sc.solids.length ∧ s.isVoid ≤ 1 ∧
    1 ≤ s.faceCnt ∧ s.faceStart = stepV3SumShellFaces sc.shells sh ∧
    s.faceStart + s.faceCnt ≤ sc.faces.length ∧
    ∀ k, k < s.faceCnt → (sc.faces.getD (s.faceStart + k) default).shellId = sh) ∧
  stepV3SumShellFaces sc.shells sc.shells.length = sc.faces.length ∧
  (∀ (sol : Nat) (hsol : sol < sc.solids.length),
    let so := sc.solids[sol]'hsol
    so.solidId = sol ∧ 1 ≤ so.shellCnt ∧
    so.shellStart = stepV3SumSolidShells sc.solids sol ∧
    so.shellStart + so.shellCnt ≤ sc.shells.length ∧
    (sc.shells.getD so.shellStart default).solidId = sol ∧
    (sc.shells.getD so.shellStart default).isVoid = 0 ∧
    ∀ k, 1 ≤ k → k < so.shellCnt →
      (sc.shells.getD (so.shellStart + k) default).solidId = sol ∧
      (sc.shells.getD (so.shellStart + k) default).isVoid = 1) ∧
  stepV3SumSolidShells sc.solids sc.solids.length = sc.shells.length

/-- Effective start `GeomVert` index of oriented half-edge `h`. -/
def stepV3HeStartVert (sc : StepV3SceneModel) (h : Nat) : Nat :=
  let he := sc.hes.getD h default
  let ed := sc.edges.getD he.geomEdgeId default
  if he.sense ≠ 0 then ed.vStart else ed.vEnd

/-- Effective end `GeomVert` index of oriented half-edge `h`. -/
def stepV3HeEndVert (sc : StepV3SceneModel) (h : Nat) : Nat :=
  let he := sc.hes.getD h default
  let ed := sc.edges.getD he.geomEdgeId default
  if he.sense ≠ 0 then ed.vEnd else ed.vStart

/-- Stage 3 validation predicate: contiguous face→loop→half-edge partition (`sum_l = n_loops`,
`sum_h = n_hes`), `≤ 1` `FACE_OUTER_BOUND` per face, single-cycle `next`/`prev` loop walk with
exact `VERTEX_POINT` closure, twin involution, and exact degree-2 opposite-sense edge pairing on
every closed shell! -/
def StepV3LoopsTwinsValid (sc : StepV3SceneModel) : Prop :=
  (∀ (f : Nat) (hf : f < sc.faces.length),
    let fc := sc.faces[f]'hf
    fc.loopStart = stepV3SumFaceLoops sc.faces f ∧
    (∀ k, k < fc.loopCnt →
      let lp := sc.loops.getD (fc.loopStart + k) default
      lp.faceId = f ∧ lp.isOuter ≤ 1) ∧
    ((List.range fc.loopCnt).filter fun k =>
      (sc.loops.getD (fc.loopStart + k) default).isOuter == 1).length ≤ 1) ∧
  stepV3SumFaceLoops sc.faces sc.faces.length = sc.loops.length ∧
  (∀ (l : Nat) (hl : l < sc.loops.length),
    let lp := sc.loops[l]'hl
    1 ≤ lp.heCnt ∧ lp.heStart = stepV3SumLoopHes sc.loops l ∧
    lp.heStart + lp.heCnt ≤ sc.hes.length ∧
    lp.faceId < sc.faces.length ∧ lp.isOuter ≤ 1 ∧
    ∀ k, k < lp.heCnt →
      let h := lp.heStart + k
      let he := sc.hes.getD h default
      let hNext := lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)
      let hPrev := lp.heStart + (if k = 0 then lp.heCnt - 1 else k - 1)
      he.loopId = l ∧
      he.shellId = (sc.faces.getD lp.faceId default).shellId ∧
      he.next = hNext ∧ he.prev = hPrev ∧
      stepV3HeEndVert sc h = stepV3HeStartVert sc hNext) ∧
  stepV3SumLoopHes sc.loops sc.loops.length = sc.hes.length ∧
  (∀ (e : Nat) (he : e < sc.edges.length),
    let ed := sc.edges[e]'he
    let hp := sc.hes.getD ed.hePos default
    let hn := sc.hes.getD ed.heNeg default
    hp.geomEdgeId = e ∧ hp.sense = 1 ∧ hp.twin = ed.heNeg ∧
    hn.geomEdgeId = e ∧ hn.sense = 0 ∧ hn.twin = ed.hePos ∧
    hp.shellId = hn.shellId) ∧
  (∀ (h : Nat) (hh : h < sc.hes.length),
    let he := sc.hes[h]'hh
    he.geomEdgeId < sc.edges.length ∧ he.sense ≤ 1 ∧
    he.loopId < sc.loops.length ∧ he.shellId < sc.shells.length ∧
    he.twin < sc.hes.length ∧ he.twin ≠ h ∧
    let tw := sc.hes.getD he.twin default
    tw.twin = h ∧ tw.geomEdgeId = he.geomEdgeId ∧
    tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId ∧
    let ed := sc.edges.getD he.geomEdgeId default
    (if he.sense = 1 then h = ed.hePos else h = ed.heNeg))

/-- Complete upfront watertightness & geometry validity predicate for `StepExportV3`. -/
def StepV3SceneValid (sc : StepV3SceneModel) : Prop :=
  StepV3FacesShellsValid sc ∧ StepV3LoopsTwinsValid sc

/-- AIC 514 `WR5` relational validity predicate over a `StepEnv` for every hollow solid in `sc`:
every cavity shell `v` (`1 ≤ v < so.shellCnt`) is bound by `BREP_WITH_VOIDS` via an
`ORIENTED_CLOSED_SHELL('', *, #<cs>, .F.)` (`orient = false`). -/
def StepV3Wr5Valid (sc : StepV3SceneModel) (env : StepEnv) : Prop :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let nf := sc.faces.length
  let nsh := sc.shells.length
  ∀ (sol : Nat) (hsol : sol < sc.solids.length),
    let so := sc.solids[sol]'hsol
    2 ≤ so.shellCnt →
    let sid := stepV3SolidId nv nc np2 npc ne nh nl nf nsh sol
    let outerCs := stepV3CsId nv nc np2 npc ne nh nl nf so.shellStart
    let voidOcs := (List.range (so.shellCnt - 1)).map fun v =>
      stepV3OcsId nv nc np2 npc ne nh nl nf (so.shellStart + 1 + v)
    env sid = some (.brepWithVoids s!"solid_{sol}" outerCs voidOcs) ∧
    ∀ v, v < so.shellCnt - 1 →
      let sh := so.shellStart + 1 + v
      let ocsId := stepV3OcsId nv nc np2 npc ne nh nl nf sh
      let csId := stepV3CsId nv nc np2 npc ne nh nl nf sh
      env ocsId = some (.orientShell "" csId false)

/-! ## 5. Pure Byte-Level ISO-10303-21 AP214 Ed.3 / AP242 Reference Encoder -/

/-- Decode `len` little-endian bytes from packed 64-bit word `w`. -/
def stepV3ChunkBytesLE (w : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (w % 256) :: stepV3ChunkBytesLE (w / 256) n

/-- Pure ASCII byte list of `s`. -/
def stepV3AsciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- Fixed-width zero-padded base-10 ASCII encoding of `n mod 10^d` (MSB first). -/
def stepV3DecFixedBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | d + 1, n => stepV3DecFixedBytes d (n / 10) ++ [UInt8.ofNat (48 + n % 10)]

/-- Fuel-bounded digit counter (`21` suffices for all `u64`). -/
def stepV3DecNatLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + stepV3DecNatLenAux fuel (n / 10)

/-- Base-10 ASCII digit count of `n` (`stepV3DecNatLen 0 = 1`). -/
def stepV3DecNatLen (n : Nat) : Nat :=
  if n < 10 then 1 else stepV3DecNatLenAux 21 n

/-- Base-10 ASCII digits of `n` (MSB first, `"0"` for `0`). -/
def stepV3DecNatBytes (n : Nat) : List UInt8 :=
  stepV3DecFixedBytes (stepV3DecNatLen n) n

/-- Unsigned Part 21:2002 fixed-point `REAL` (`0` → `"0."`; else `<w>.<zpad3/6>`). -/
def stepV3FixedU64Bytes (scale3 : Bool) (mag : Nat) : List UInt8 :=
  if mag = 0 then stepV3AsciiBytes "0."
  else if scale3 then
    stepV3DecNatBytes (mag / 1000) ++ stepV3AsciiBytes "." ++
      stepV3DecFixedBytes 3 (mag % 1000)
  else
    stepV3DecNatBytes (mag / 1000000) ++ stepV3AsciiBytes "." ++
      stepV3DecFixedBytes 6 (mag % 1000000)

/-- Signed Part 21:2002 fixed-point `REAL` (normalizing `0 → "0."`, `-0.0` impossible). -/
def stepV3FixedI64Bytes (scale3 : Bool) (v : Int) : List UInt8 :=
  if v < 0 then stepV3AsciiBytes "-" ++ stepV3FixedU64Bytes scale3 v.natAbs
  else stepV3FixedU64Bytes scale3 v.natAbs

/-- STEP entity reference token `#<id>`. -/
def stepV3RefBytes (id : Nat) : List UInt8 :=
  stepV3AsciiBytes "#" ++ stepV3DecNatBytes id

/-- STEP Boolean literal `.T.` (nonzero) or `.F.` (zero). -/
def stepV3BoolBytes (b : Nat) : List UInt8 :=
  if b ≠ 0 then stepV3AsciiBytes ".T." else stepV3AsciiBytes ".F."

/-- STEP 3D vector/point tuple `(<x>,<y>,<z>)`. -/
def stepV3Vec3Bytes (scale3 : Bool) (v : StepV3Vec3Model) : List UInt8 :=
  stepV3AsciiBytes "(" ++ stepV3FixedI64Bytes scale3 v.xS ++
  stepV3AsciiBytes "," ++ stepV3FixedI64Bytes scale3 v.yS ++
  stepV3AsciiBytes "," ++ stepV3FixedI64Bytes scale3 v.zS ++
  stepV3AsciiBytes ")"

/-- Concatenate `f 0 ++ f 1 ++ ... ++ f (n - 1)`. -/
def stepV3RangeBytes (n : Nat) (f : Nat → List UInt8) : List UInt8 :=
  (List.range n).flatMap f

/-- Comma-separated `#id` sequence for `cnt` items at `base + stride * k`. -/
def stepV3IdSeqBytes (base stride cnt : Nat) : List UInt8 :=
  stepV3RangeBytes cnt fun k =>
    (if k = 0 then [] else stepV3AsciiBytes ",") ++ stepV3RefBytes (base + stride * k)

/-- Emit 4-entity `AXIS2_PLACEMENT_3D` block at `baseId .. baseId + 3`. -/
def stepV3Ax2Bytes (scale3 : Bool) (baseId : Nat) (fr : StepV3FrameModel) : List UInt8 :=
  stepV3RefBytes baseId ++ stepV3AsciiBytes "=CARTESIAN_POINT(''," ++
    stepV3Vec3Bytes scale3 fr.orig ++ stepV3AsciiBytes ");\n" ++
  stepV3RefBytes (baseId + 1) ++ stepV3AsciiBytes "=DIRECTION(''," ++
    stepV3Vec3Bytes scale3 fr.ax ++ stepV3AsciiBytes ");\n" ++
  stepV3RefBytes (baseId + 2) ++ stepV3AsciiBytes "=DIRECTION(''," ++
    stepV3Vec3Bytes scale3 fr.ref ++ stepV3AsciiBytes ");\n" ++
  stepV3RefBytes (baseId + 3) ++ stepV3AsciiBytes "=AXIS2_PLACEMENT_3D(''," ++
    stepV3RefBytes baseId ++ stepV3AsciiBytes "," ++
    stepV3RefBytes (baseId + 1) ++ stepV3AsciiBytes "," ++
    stepV3RefBytes (baseId + 2) ++ stepV3AsciiBytes ");\n"

/-- Shared product & ASCII-sorted SI unit entities `#3..#11` (`437` bytes). -/
def stepV3RootsABytes : List UInt8 :=
  stepV3AsciiBytes
    ("#3=PRODUCT_CONTEXT('',#1,'mechanical');\n" ++
     "#4=PRODUCT('brep','brep','',(#3));\n" ++
     "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n" ++
     "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n" ++
     "#7=PRODUCT_DEFINITION('design','',#5,#6);\n" ++
     "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n" ++
     "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n" ++
     "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n" ++
     "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n")

/-- Shared uncertainty, ASCII-sorted 3D/2D contexts & origin `#12..#18` (`536` bytes). -/
def stepV3RootsBBytes : List UInt8 :=
  stepV3AsciiBytes
    ("#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9," ++
       "'distance_accuracy_value','confusion accuracy');\n" ++
     "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)" ++
       "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))" ++
       "GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))" ++
       "REPRESENTATION_CONTEXT('Context #1','3D Context'));\n" ++
     "#14=CARTESIAN_POINT('',(0.,0.,0.));\n" ++
     "#15=DIRECTION('',(0.,0.,1.));\n" ++
     "#16=DIRECTION('',(1.,0.,0.));\n" ++
     "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n" ++
     "#18=(GEOMETRIC_REPRESENTATION_CONTEXT(2)" ++
       "PARAMETRIC_REPRESENTATION_CONTEXT()" ++
       "REPRESENTATION_CONTEXT('2D SPACE',''));\n")

/-- AP214 Ed.3 header prefix (`ISO-10303-21;`..`DATA;` + `#1..#2`, year `2010`, `350` bytes). -/
def stepV3HeaderAp214PrefixBytes : List UInt8 :=
  stepV3AsciiBytes
    ("ISO-10303-21;\n" ++
     "HEADER;\n" ++
     "FILE_DESCRIPTION(('LeanQbe BRep V3 AP214'),'2;1');\n" ++
     "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
     "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n" ++
     "ENDSEC;\n" ++
     "DATA;\n" ++
     "#1=APPLICATION_CONTEXT('automotive design');\n" ++
     "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
       "'automotive_design',2010,#1);\n")

/-- AP242 header prefix (`ISO-10303-21;`..`DATA;` + `#1..#2`, year `2013`, `420` bytes). -/
def stepV3HeaderAp242PrefixBytes : List UInt8 :=
  stepV3AsciiBytes
    ("ISO-10303-21;\n" ++
     "HEADER;\n" ++
     "FILE_DESCRIPTION(('LeanQbe BRep V3 AP242'),'2;1');\n" ++
     "FILE_NAME('brep.stp','2026-12-20T00:00:00',('brep'),(''),'','','');\n" ++
     "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF " ++
       "{ 1 0 10303 442 1 1 4 }'));\n" ++
     "ENDSEC;\n" ++
     "DATA;\n" ++
     "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
     "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
       "'ap242_managed_model_based_3d_engineering',2013,#1);\n")

/-- Full schema-selected header + `#1..#18` roots. -/
def stepV3HeaderBytes (isAp242 : Bool) : List UInt8 :=
  (if isAp242 then stepV3HeaderAp242PrefixBytes else stepV3HeaderAp214PrefixBytes) ++
  stepV3RootsABytes ++ stepV3RootsBBytes

/-- Canonical ISO-10303-21 footer (`26` bytes). -/
def stepV3FooterBytes : List UInt8 :=
  stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n"

/-- Tiers 1..3: canonical vertices, 3D B-spline control points, and 2D pcurve points. -/
def stepV3VertOneBytes (scale3 : Bool) (i : Nat) (v : StepV3VertModel) : List UInt8 :=
  let cp := stepV3CpId i
  let vp := stepV3VpId i
  stepV3RefBytes cp ++ stepV3AsciiBytes "=CARTESIAN_POINT('gv_" ++ stepV3DecNatBytes i ++
    stepV3AsciiBytes "'," ++ stepV3Vec3Bytes scale3 v.pt ++ stepV3AsciiBytes ");\n" ++
  stepV3RefBytes vp ++ stepV3AsciiBytes "=VERTEX_POINT('vp_" ++ stepV3DecNatBytes i ++
    stepV3AsciiBytes "'," ++ stepV3RefBytes cp ++ stepV3AsciiBytes ");\n"

def stepV3VertsPtsBytes (sc : StepV3SceneModel) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  stepV3RangeBytes nv (fun i => stepV3VertOneBytes s3 i (sc.verts.getD i default)) ++
  stepV3RangeBytes nc (fun c =>
    let pt := (sc.ctrlPts.getD c default).pt
    stepV3RefBytes (stepV3CtrlCpId nv c) ++ stepV3AsciiBytes "=CARTESIAN_POINT(''," ++
      stepV3Vec3Bytes s3 pt ++ stepV3AsciiBytes ");\n") ++
  stepV3RangeBytes sc.pcurvePts.length (fun q =>
    let p2 := sc.pcurvePts.getD q default
    stepV3RefBytes (stepV3PcPtId nv nc q) ++ stepV3AsciiBytes "=CARTESIAN_POINT('',(" ++
      stepV3FixedI64Bytes s3 p2.uS ++ stepV3AsciiBytes "," ++
      stepV3FixedI64Bytes s3 p2.vS ++ stepV3AsciiBytes "));\n")

/-- Comma-separated knot multiplicities and knot values for `knots[kst .. kst + kcnt)`. -/
def stepV3KnotMultsBytes (knots : List StepV3KnotModel) (kst kcnt : Nat) : List UInt8 :=
  stepV3RangeBytes kcnt fun j =>
    (if j = 0 then [] else stepV3AsciiBytes ",") ++
      stepV3DecNatBytes (knots.getD (kst + j) default).mult

def stepV3KnotValsBytes (scale3 : Bool) (knots : List StepV3KnotModel)
    (kst kcnt : Nat) : List UInt8 :=
  stepV3RangeBytes kcnt fun j =>
    (if j = 0 then [] else stepV3AsciiBytes ",") ++
      stepV3FixedI64Bytes scale3 (knots.getD (kst + j) default).uS

/-- Comma-separated positive NURBS weights for `ctrlPts[cst .. cst + ccnt)`. -/
def stepV3WeightsBytes (scale3 : Bool) (ctrlPts : List StepV3CtrlPtModel)
    (cst ccnt : Nat) : List UInt8 :=
  stepV3RangeBytes ccnt fun k =>
    (if k = 0 then [] else stepV3AsciiBytes ",") ++
      stepV3FixedU64Bytes scale3 (ctrlPts.getD (cst + k) default).wS

/-- Tier 4: 2D `PCURVE` entities (`2D B_SPLINE`, `DEFINITIONAL_REPRESENTATION`, `PCURVE`). -/
def stepV3PcurveOneBytes (sc : StepV3SceneModel) (p : Nat) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let pc := sc.pcurves.getD p default
  let crvId := stepV3PcCrvId nv nc np2 p
  let drId := stepV3PcDrId nv nc np2 p
  let pcId := stepV3PcEntId nv nc np2 p
  let surfId := stepV3FaceSurfId nv nc np2 npc ne nh nl pc.faceId
  stepV3RefBytes crvId ++ stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS(''," ++
    stepV3DecNatBytes pc.deg ++ stepV3AsciiBytes ",(" ++
    stepV3IdSeqBytes (stepV3PcPtId nv nc pc.ptStart) 1 pc.ptCnt ++
    stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,(" ++
    stepV3KnotMultsBytes sc.knots pc.knotStart pc.knotCnt ++
    stepV3AsciiBytes "),(" ++
    stepV3KnotValsBytes s3 sc.knots pc.knotStart pc.knotCnt ++
    stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
  stepV3RefBytes drId ++ stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',(" ++
    stepV3RefBytes crvId ++ stepV3AsciiBytes "),#18);\n" ++
  stepV3RefBytes pcId ++ stepV3AsciiBytes "=PCURVE(''," ++
    stepV3RefBytes surfId ++ stepV3AsciiBytes "," ++
    stepV3RefBytes drId ++ stepV3AsciiBytes ");\n"

def stepV3PcurvesBytes (sc : StepV3SceneModel) : List UInt8 :=
  stepV3RangeBytes sc.pcurves.length fun p => stepV3PcurveOneBytes sc p

/-- Tier 5: One edge (`LINE` / `CIRCLE` / `ELLIPSE` / `B_SPLINE` / `RATIONAL_B_SPLINE`,
optional `SURFACE_CURVE`, and `EDGE_CURVE`). -/
def stepV3EdgeOneBytes (sc : StepV3SceneModel) (e : Nat) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ed := sc.edges.getD e default
  let eb := stepV3EdgeBase nv nc np2 npc + 7 * e
  let crvId := eb + 4
  let scId := eb + 5
  let ecId := eb + 6
  let crvBytes :=
    if ed.curveKind = stepV3CurveLine then
      stepV3RefBytes eb ++ stepV3AsciiBytes "=DIRECTION(''," ++
        stepV3Vec3Bytes s3 ed.frame.ax ++ stepV3AsciiBytes ");\n" ++
      stepV3RefBytes (eb + 1) ++ stepV3AsciiBytes "=VECTOR(''," ++
        stepV3RefBytes eb ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes s3 ed.param0S ++ stepV3AsciiBytes ");\n" ++
      stepV3RefBytes crvId ++ stepV3AsciiBytes "=LINE('gc_" ++ stepV3DecNatBytes e ++
        stepV3AsciiBytes "'," ++ stepV3RefBytes (stepV3CpId ed.vStart) ++
        stepV3AsciiBytes "," ++ stepV3RefBytes (eb + 1) ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveCircle then
      stepV3Ax2Bytes s3 eb ed.frame ++
      stepV3RefBytes crvId ++ stepV3AsciiBytes "=CIRCLE('gc_" ++ stepV3DecNatBytes e ++
        stepV3AsciiBytes "'," ++ stepV3RefBytes (eb + 3) ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes s3 ed.param0S ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveEllipse then
      stepV3Ax2Bytes s3 eb ed.frame ++
      stepV3RefBytes crvId ++ stepV3AsciiBytes "=ELLIPSE('gc_" ++ stepV3DecNatBytes e ++
        stepV3AsciiBytes "'," ++ stepV3RefBytes (eb + 3) ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes s3 ed.param0S ++ stepV3AsciiBytes "," ++
        stepV3FixedU64Bytes s3 ed.param1S ++ stepV3AsciiBytes ");\n"
    else if ed.curveKind = stepV3CurveBSpline then
      stepV3RefBytes crvId ++ stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS('gc_" ++
        stepV3DecNatBytes e ++ stepV3AsciiBytes "'," ++ stepV3DecNatBytes ed.bsDeg ++
        stepV3AsciiBytes ",(" ++
        stepV3IdSeqBytes (stepV3CtrlCpId nv ed.bsCtrlSt) 1 ed.bsCtrlCnt ++
        stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,(" ++
        stepV3KnotMultsBytes sc.knots ed.bsKnotSt ed.bsKnotCnt ++
        stepV3AsciiBytes "),(" ++
        stepV3KnotValsBytes s3 sc.knots ed.bsKnotSt ed.bsKnotCnt ++
        stepV3AsciiBytes "),.UNSPECIFIED.);\n"
    else
      stepV3RefBytes crvId ++
        stepV3AsciiBytes "=(BOUNDED_CURVE()B_SPLINE_CURVE(" ++
        stepV3DecNatBytes ed.bsDeg ++ stepV3AsciiBytes ",(" ++
        stepV3IdSeqBytes (stepV3CtrlCpId nv ed.bsCtrlSt) 1 ed.bsCtrlCnt ++
        stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((" ++
        stepV3KnotMultsBytes sc.knots ed.bsKnotSt ed.bsKnotCnt ++
        stepV3AsciiBytes "),(" ++
        stepV3KnotValsBytes s3 sc.knots ed.bsKnotSt ed.bsKnotCnt ++
        stepV3AsciiBytes
          "),.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((" ++
        stepV3WeightsBytes s3 sc.ctrlPts ed.bsCtrlSt ed.bsCtrlCnt ++
        stepV3AsciiBytes "))REPRESENTATION_ITEM('gc_" ++ stepV3DecNatBytes e ++
        stepV3AsciiBytes "'));\n"
  let scBytes :=
    if ed.pcCnt > 0 then
      stepV3RefBytes scId ++ stepV3AsciiBytes "=SURFACE_CURVE(''," ++
        stepV3RefBytes crvId ++ stepV3AsciiBytes ",(" ++
        stepV3IdSeqBytes (stepV3PcEntId nv nc np2 ed.pcStart) 3 ed.pcCnt ++
        stepV3AsciiBytes "),.CURVE_3D.);\n"
    else []
  let geomRef := if ed.pcCnt > 0 then scId else crvId
  crvBytes ++ scBytes ++
  stepV3RefBytes ecId ++ stepV3AsciiBytes "=EDGE_CURVE('ec_" ++ stepV3DecNatBytes e ++
    stepV3AsciiBytes "'," ++ stepV3RefBytes (stepV3VpId ed.vStart) ++
    stepV3AsciiBytes "," ++ stepV3RefBytes (stepV3VpId ed.vEnd) ++
    stepV3AsciiBytes "," ++ stepV3RefBytes geomRef ++ stepV3AsciiBytes ",.T.);\n"

/-- Tiers 5..7: edges, half-edges (`ORIENTED_EDGE`), and loops (`EDGE_LOOP` + `FACE_*BOUND`). -/
def stepV3EdgesHesLoopsBytes (sc : StepV3SceneModel) : List UInt8 :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  stepV3RangeBytes ne (fun e => stepV3EdgeOneBytes sc e) ++
  stepV3RangeBytes nh (fun h =>
    let he := sc.hes.getD h default
    stepV3RefBytes (stepV3OeId nv nc np2 npc ne h) ++
      stepV3AsciiBytes "=ORIENTED_EDGE('',*,*," ++
      stepV3RefBytes (stepV3EdgeEcId nv nc np2 npc he.geomEdgeId) ++
      stepV3AsciiBytes "," ++ stepV3BoolBytes he.sense ++ stepV3AsciiBytes ");\n") ++
  stepV3RangeBytes sc.loops.length (fun l =>
    let lp := sc.loops.getD l default
    let elId := stepV3ElId nv nc np2 npc ne nh l
    let fbId := stepV3FbId nv nc np2 npc ne nh l
    let kw := if lp.isOuter ≠ 0 then "=FACE_OUTER_BOUND(''," else "=FACE_BOUND('',"
    stepV3RefBytes elId ++ stepV3AsciiBytes "=EDGE_LOOP('',(" ++
      stepV3IdSeqBytes (stepV3OeId nv nc np2 npc ne lp.heStart) 1 lp.heCnt ++
      stepV3AsciiBytes "));\n" ++
    stepV3RefBytes fbId ++ stepV3AsciiBytes kw ++
      stepV3RefBytes elId ++ stepV3AsciiBytes ",.T.);\n")

/-- Tier 8: One face (`AXIS2_PLACEMENT_3D` + analytic surface + `ADVANCED_FACE`). -/
def stepV3FaceOneBytes (sc : StepV3SceneModel) (f : Nat) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let fc := sc.faces.getD f default
  let fb := stepV3FaceBase nv nc np2 npc ne nh nl + 6 * f
  let fax2 := fb + 3
  let fsurf := fb + 4
  let faf := fb + 5
  let surfBytes :=
    if fc.surfKind = stepV3SurfPlane then
      stepV3RefBytes fsurf ++ stepV3AsciiBytes "=PLANE('f_" ++ stepV3DecNatBytes f ++
        stepV3AsciiBytes "'," ++ stepV3RefBytes fax2 ++ stepV3AsciiBytes ");\n"
    else if fc.surfKind = stepV3SurfCylinder then
      stepV3RefBytes fsurf ++ stepV3AsciiBytes "=CYLINDRICAL_SURFACE('f_" ++
        stepV3DecNatBytes f ++ stepV3AsciiBytes "'," ++ stepV3RefBytes fax2 ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMajorS ++ stepV3AsciiBytes ");\n"
    else if fc.surfKind = stepV3SurfSphere then
      stepV3RefBytes fsurf ++ stepV3AsciiBytes "=SPHERICAL_SURFACE('f_" ++
        stepV3DecNatBytes f ++ stepV3AsciiBytes "'," ++ stepV3RefBytes fax2 ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMajorS ++ stepV3AsciiBytes ");\n"
    else if fc.surfKind = stepV3SurfCone then
      stepV3RefBytes fsurf ++ stepV3AsciiBytes "=CONICAL_SURFACE('f_" ++
        stepV3DecNatBytes f ++ stepV3AsciiBytes "'," ++ stepV3RefBytes fax2 ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMajorS ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMinorS ++ stepV3AsciiBytes ");\n"
    else
      stepV3RefBytes fsurf ++ stepV3AsciiBytes "=TOROIDAL_SURFACE('f_" ++
        stepV3DecNatBytes f ++ stepV3AsciiBytes "'," ++ stepV3RefBytes fax2 ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMajorS ++
        stepV3AsciiBytes "," ++ stepV3FixedU64Bytes s3 fc.rMinorS ++ stepV3AsciiBytes ");\n"
  stepV3Ax2Bytes s3 fb fc.frame ++
  surfBytes ++
  stepV3RefBytes faf ++ stepV3AsciiBytes "=ADVANCED_FACE('af_" ++ stepV3DecNatBytes f ++
    stepV3AsciiBytes "',(" ++
    stepV3IdSeqBytes (stepV3FbId nv nc np2 npc ne nh fc.loopStart) 2 fc.loopCnt ++
    stepV3AsciiBytes ")," ++ stepV3RefBytes fsurf ++ stepV3AsciiBytes "," ++
    stepV3BoolBytes fc.orient ++ stepV3AsciiBytes ");\n"

/-- Tiers 8..10: faces, shells (`CLOSED_SHELL` + void `ORIENTED_CLOSED_SHELL .F.`), solids
(`MANIFOLD_SOLID_BREP` / `BREP_WITH_VOIDS`), `ABSR`, and `SDR`. -/
def stepV3ShellOneBytes (sc : StepV3SceneModel) (sh : Nat) : List UInt8 :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let nf := sc.faces.length
  let s := sc.shells.getD sh default
  let csId := stepV3CsId nv nc np2 npc ne nh nl nf sh
  let ocsId := stepV3OcsId nv nc np2 npc ne nh nl nf sh
  let csBytes :=
    stepV3RefBytes csId ++ stepV3AsciiBytes "=CLOSED_SHELL('sheet_" ++ stepV3DecNatBytes sh ++
      stepV3AsciiBytes "',(" ++
      stepV3IdSeqBytes (stepV3FaceAfId nv nc np2 npc ne nh nl s.faceStart) 6 s.faceCnt ++
      stepV3AsciiBytes "));\n"
  if s.isVoid ≠ 0 then
    csBytes ++
    stepV3RefBytes ocsId ++ stepV3AsciiBytes "=ORIENTED_CLOSED_SHELL('',*," ++
      stepV3RefBytes csId ++ stepV3AsciiBytes ",.F.);\n"
  else
    csBytes

def stepV3SolidOneBytes (sc : StepV3SceneModel) (sol : Nat) : List UInt8 :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let nf := sc.faces.length
  let nsh := sc.shells.length
  let so := sc.solids.getD sol default
  let sid := stepV3SolidId nv nc np2 npc ne nh nl nf nsh sol
  let outerCs := stepV3CsId nv nc np2 npc ne nh nl nf so.shellStart
  if so.shellCnt ≤ 1 then
    stepV3RefBytes sid ++ stepV3AsciiBytes "=MANIFOLD_SOLID_BREP('solid_" ++
      stepV3DecNatBytes sol ++ stepV3AsciiBytes "'," ++
      stepV3RefBytes outerCs ++ stepV3AsciiBytes ");\n"
  else
    stepV3RefBytes sid ++ stepV3AsciiBytes "=BREP_WITH_VOIDS('solid_" ++
      stepV3DecNatBytes sol ++ stepV3AsciiBytes "'," ++
      stepV3RefBytes outerCs ++ stepV3AsciiBytes ",(" ++
      stepV3IdSeqBytes (stepV3OcsId nv nc np2 npc ne nh nl nf (so.shellStart + 1)) 2
        (so.shellCnt - 1) ++
      stepV3AsciiBytes "));\n"

def stepV3AbsrSdrBytes (sc : StepV3SceneModel) : List UInt8 :=
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ne := sc.edges.length
  let nh := sc.hes.length
  let nl := sc.loops.length
  let nf := sc.faces.length
  let nsh := sc.shells.length
  let nsol := sc.solids.length
  let absrId := stepV3AbsrId nv nc np2 npc ne nh nl nf nsh nsol
  let sdrId := stepV3SdrId nv nc np2 npc ne nh nl nf nsh nsol
  stepV3RefBytes absrId ++
    stepV3AsciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17" ++
    stepV3RangeBytes nsol (fun s =>
      stepV3AsciiBytes "," ++
        stepV3RefBytes (stepV3SolidId nv nc np2 npc ne nh nl nf nsh s)) ++
    stepV3AsciiBytes "),#13);\n" ++
  stepV3RefBytes sdrId ++ stepV3AsciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," ++
    stepV3RefBytes absrId ++ stepV3AsciiBytes ");\n"

def stepV3FacesShellsSolidsBytes (sc : StepV3SceneModel) : List UInt8 :=
  stepV3RangeBytes sc.faces.length (fun f => stepV3FaceOneBytes sc f) ++
  stepV3RangeBytes sc.shells.length (fun sh => stepV3ShellOneBytes sc sh) ++
  stepV3RangeBytes sc.solids.length (fun sol => stepV3SolidOneBytes sc sol) ++
  stepV3AbsrSdrBytes sc

/-- Complete canonical ISO-10303-21 AP214 Ed.3 / AP242 v3 byte stream for scene `sc`. -/
def stepV3ExportBytes (sc : StepV3SceneModel) : List UInt8 :=
  stepV3HeaderBytes (stepV3IsAp242 sc.flags) ++
  stepV3VertsPtsBytes sc ++
  stepV3PcurvesBytes sc ++
  stepV3EdgesHesLoopsBytes sc ++
  stepV3FacesShellsSolidsBytes sc ++
  stepV3FooterBytes

end

end LeanQbe.T.Examples.BRep.Ref
