/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V4b `NativeBRepStepExportV3`
  (`BRep/Spec/StepExportV3.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `33` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/StepExportV3.lean`:
* Exact Part 21:2002 integer fixed-point formatter (`scale_pow10 ∈ {3, 6}`, normalized `0.`).
* All 5 analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`,
  `CONICAL_SURFACE`, `TOROIDAL_SURFACE`) & all 5 curve kinds (`LINE`, `CIRCLE`, `ELLIPSE`,
  `B_SPLINE_CURVE_WITH_KNOTS`, strictly ASCII-sorted `RATIONAL_B_SPLINE_CURVE` complex entity)
  plus optional 2D `PCURVE` + `SURFACE_CURVE`.
* Multi-solid `ADVANCED_BREP_SHAPE_REPRESENTATION` and hollow cavities via `BREP_WITH_VOIDS` +
  AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`).
* Upfront watertightness validation (exact contiguous partition sums, single-cycle loop walk,
  twin involution, exact degree-2 opposite-sense edge pairing, non-collinear `AXIS2_PLACEMENT_3D`,
  positive radii/weights, `0 < cone_ang < π/2`, non-spindle torus `R > r > 0`).
* Fail-closed NULL pointer guards and sticky-sentinel capacity checks (`BREP_ERR_CAPACITY = 5`).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `100%` `@[expose]`, `[M7]`-prefixed).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Buffer, & Read-Only Struct Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def stepV3InI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Bounded append-only output buffer state with sticky overflow sentinel `stepV3Ovf`. -/
@[expose] public def StepV3BufState (bufPtr : BitVec 64) (cap : Nat) (pos : BitVec 64)
    (emitted : List UInt8) (m : Mem 64) : Prop :=
  cap ≤ stepV3MaxCap ∧
  if emitted.length ≤ cap then
    pos = BitVec.ofNat 64 emitted.length ∧
    (bytes bufPtr emitted ⋆
      region (bufPtr + BitVec.ofNat 64 emitted.length) (cap - emitted.length)) m
  else
    pos = stepV3Ovf ∧ region bufPtr cap m

/-- Read-only 24-byte `BrepStepV3Vec3` footprint. -/
@[expose] public def StepV3Vec3At (p : BitVec 64) (v : StepV3Vec3Model) (m : Mem 64) : Prop :=
  stepV3InI64 v.xS ∧ stepV3InI64 v.yS ∧ stepV3InI64 v.zS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.xS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.yS) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.zS)

/-- Read-only 72-byte `BrepStepV3Frame` footprint (`orig`, `ax`, `ref`). -/
@[expose] public def StepV3FrameAt (p : BitVec 64) (fr : StepV3FrameModel) (m : Mem 64) : Prop :=
  StepV3Vec3At p fr.orig m ∧
  StepV3Vec3At (p + 24#64) fr.ax m ∧
  StepV3Vec3At (p + 48#64) fr.ref m

/-- Read-only 32-byte `BrepStepV3Vert` footprint. -/
@[expose] public def StepV3VertAt (p : BitVec 64) (v : StepV3VertModel) (m : Mem 64) : Prop :=
  v.geomVertId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 v.geomVertId) ∧
  StepV3Vec3At (p + 8#64) v.pt m

@[expose] public def StepV3VertArrayAt (base : BitVec 64) (vs : List StepV3VertModel)
    (m : Mem 64) : Prop :=
  vs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < vs.length),
    StepV3VertAt (base + BitVec.ofNat 64 (32 * i)) (vs[i]'hi) m

/-- Read-only 32-byte `BrepStepV3CtrlPt` footprint. -/
@[expose] public def StepV3CtrlPtAt (p : BitVec 64) (c : StepV3CtrlPtModel) (m : Mem 64) : Prop :=
  c.wS < 2 ^ 64 ∧
  StepV3Vec3At p c.pt m ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.wS)

@[expose] public def StepV3CtrlPtArrayAt (base : BitVec 64) (cs : List StepV3CtrlPtModel)
    (m : Mem 64) : Prop :=
  cs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < cs.length),
    StepV3CtrlPtAt (base + BitVec.ofNat 64 (32 * i)) (cs[i]'hi) m

/-- Read-only 16-byte `BrepStepV3Knot` footprint. -/
@[expose] public def StepV3KnotAt (p : BitVec 64) (kn : StepV3KnotModel) (m : Mem 64) : Prop :=
  stepV3InI64 kn.uS ∧ kn.mult < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 kn.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 kn.mult)

@[expose] public def StepV3KnotArrayAt (base : BitVec 64) (ks : List StepV3KnotModel)
    (m : Mem 64) : Prop :=
  ks.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < ks.length),
    StepV3KnotAt (base + BitVec.ofNat 64 (16 * i)) (ks[i]'hi) m

/-- Read-only 16-byte `BrepStepV3Pt2` footprint. -/
@[expose] public def StepV3Pt2At (p : BitVec 64) (q : StepV3Pt2Model) (m : Mem 64) : Prop :=
  stepV3InI64 q.uS ∧ stepV3InI64 q.vS ∧
  loadVal m i64 p = some (BitVec.ofInt 64 q.uS) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 q.vS)

@[expose] public def StepV3Pt2ArrayAt (base : BitVec 64) (qs : List StepV3Pt2Model)
    (m : Mem 64) : Prop :=
  qs.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < qs.length),
    StepV3Pt2At (base + BitVec.ofNat 64 (16 * i)) (qs[i]'hi) m

/-- Read-only 32-byte `BrepStepV3Pcurve` footprint. -/
@[expose] public def StepV3PcurveAt (p : BitVec 64) (pc : StepV3PcurveModel) (m : Mem 64) : Prop :=
  pc.faceId < 2 ^ 32 ∧ pc.deg < 2 ^ 32 ∧ pc.ptStart < 2 ^ 32 ∧
  pc.ptCnt < 2 ^ 32 ∧ pc.knotStart < 2 ^ 32 ∧ pc.knotCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 pc.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 pc.deg) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 pc.ptStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 pc.ptCnt) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 pc.knotStart) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 pc.knotCnt)

@[expose] public def StepV3PcurveArrayAt (base : BitVec 64) (pcs : List StepV3PcurveModel)
    (m : Mem 64) : Prop :=
  pcs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < pcs.length),
    StepV3PcurveAt (base + BitVec.ofNat 64 (32 * i)) (pcs[i]'hi) m

/-- Read-only 144-byte `BrepStepV3Edge` footprint. -/
@[expose] public def StepV3EdgeAt (p : BitVec 64) (ed : StepV3EdgeModel) (m : Mem 64) : Prop :=
  ed.geomEdgeId < 2 ^ 32 ∧ ed.curveKind < 2 ^ 32 ∧ ed.vStart < 2 ^ 32 ∧ ed.vEnd < 2 ^ 32 ∧
  ed.hePos < 2 ^ 32 ∧ ed.heNeg < 2 ^ 32 ∧ ed.bsDeg < 2 ^ 32 ∧
  ed.bsCtrlSt < 2 ^ 32 ∧ ed.bsCtrlCnt < 2 ^ 32 ∧ ed.bsKnotSt < 2 ^ 32 ∧
  ed.bsKnotCnt < 2 ^ 32 ∧ ed.pcStart < 2 ^ 32 ∧ ed.pcCnt < 2 ^ 32 ∧
  ed.param0S < 2 ^ 64 ∧ ed.param1S < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 ed.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 ed.curveKind) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 ed.vStart) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 ed.vEnd) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 ed.hePos) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 ed.heNeg) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 ed.bsDeg) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 ed.bsCtrlSt) ∧
  loadVal m i32 (p + 32#64) = some (BitVec.ofNat 32 ed.bsCtrlCnt) ∧
  loadVal m i32 (p + 36#64) = some (BitVec.ofNat 32 ed.bsKnotSt) ∧
  loadVal m i32 (p + 40#64) = some (BitVec.ofNat 32 ed.bsKnotCnt) ∧
  loadVal m i32 (p + 44#64) = some (BitVec.ofNat 32 ed.pcStart) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 ed.pcCnt) ∧
  StepV3FrameAt (p + 56#64) ed.frame m ∧
  loadVal m i64 (p + 128#64) = some (BitVec.ofNat 64 ed.param0S) ∧
  loadVal m i64 (p + 136#64) = some (BitVec.ofNat 64 ed.param1S)

@[expose] public def StepV3EdgeArrayAt (base : BitVec 64) (es : List StepV3EdgeModel)
    (m : Mem 64) : Prop :=
  es.length < 2 ^ 53 ∧
  ∀ (i : Nat) (hi : i < es.length),
    StepV3EdgeAt (base + BitVec.ofNat 64 (144 * i)) (es[i]'hi) m

/-- Read-only 32-byte `BrepStepV3He` footprint. -/
@[expose] public def StepV3HeAt (p : BitVec 64) (h : StepV3HeModel) (m : Mem 64) : Prop :=
  h.geomEdgeId < 2 ^ 32 ∧ h.sense < 2 ^ 32 ∧ h.loopId < 2 ^ 32 ∧
  h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧ h.prev < 2 ^ 32 ∧ h.shellId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 h.geomEdgeId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 h.sense) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 h.loopId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 h.twin) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 h.next) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 h.prev) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 h.shellId)

@[expose] public def StepV3HeArrayAt (base : BitVec 64) (hs : List StepV3HeModel)
    (m : Mem 64) : Prop :=
  hs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < hs.length),
    StepV3HeAt (base + BitVec.ofNat 64 (32 * i)) (hs[i]'hi) m

/-- Read-only 16-byte `BrepStepV3Loop` footprint. -/
@[expose] public def StepV3LoopAt (p : BitVec 64) (lp : StepV3LoopModel) (m : Mem 64) : Prop :=
  lp.heStart < 2 ^ 32 ∧ lp.heCnt < 2 ^ 32 ∧ lp.isOuter < 2 ^ 32 ∧ lp.faceId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 lp.heStart) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 lp.heCnt) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 lp.isOuter) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 lp.faceId)

@[expose] public def StepV3LoopArrayAt (base : BitVec 64) (lps : List StepV3LoopModel)
    (m : Mem 64) : Prop :=
  lps.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < lps.length),
    StepV3LoopAt (base + BitVec.ofNat 64 (16 * i)) (lps[i]'hi) m

/-- Read-only 128-byte `BrepStepV3Face` footprint. -/
@[expose] public def StepV3FaceAt (p : BitVec 64) (fc : StepV3FaceModel) (m : Mem 64) : Prop :=
  fc.faceId < 2 ^ 32 ∧ fc.shellId < 2 ^ 32 ∧ fc.surfKind < 2 ^ 32 ∧
  fc.orient < 2 ^ 32 ∧ fc.loopStart < 2 ^ 32 ∧ fc.loopCnt < 2 ^ 32 ∧
  fc.rMajorS < 2 ^ 64 ∧ fc.rMinorS < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 fc.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 fc.shellId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 fc.surfKind) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 fc.orient) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 fc.loopStart) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 fc.loopCnt) ∧
  StepV3FrameAt (p + 24#64) fc.frame m ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 fc.rMajorS) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 fc.rMinorS)

@[expose] public def StepV3FaceArrayAt (base : BitVec 64) (fcs : List StepV3FaceModel)
    (m : Mem 64) : Prop :=
  fcs.length < 2 ^ 54 ∧
  ∀ (i : Nat) (hi : i < fcs.length),
    StepV3FaceAt (base + BitVec.ofNat 64 (128 * i)) (fcs[i]'hi) m

/-- Read-only 32-byte `BrepStepV3Shell` footprint. -/
@[expose] public def StepV3ShellAt (p : BitVec 64) (sh : StepV3ShellModel) (m : Mem 64) : Prop :=
  sh.shellId < 2 ^ 32 ∧ sh.solidId < 2 ^ 32 ∧ sh.isVoid < 2 ^ 32 ∧
  sh.faceStart < 2 ^ 32 ∧ sh.faceCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 sh.shellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 sh.solidId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 sh.isVoid) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 sh.faceStart) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 sh.faceCnt)

@[expose] public def StepV3ShellArrayAt (base : BitVec 64) (shs : List StepV3ShellModel)
    (m : Mem 64) : Prop :=
  shs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < shs.length),
    StepV3ShellAt (base + BitVec.ofNat 64 (32 * i)) (shs[i]'hi) m

/-- Read-only 16-byte `BrepStepV3Solid` footprint. -/
@[expose] public def StepV3SolidAt (p : BitVec 64) (so : StepV3SolidModel) (m : Mem 64) : Prop :=
  so.solidId < 2 ^ 32 ∧ so.shellStart < 2 ^ 32 ∧ so.shellCnt < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 so.solidId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 so.shellStart) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 so.shellCnt)

@[expose] public def StepV3SolidArrayAt (base : BitVec 64) (sos : List StepV3SolidModel)
    (m : Mem 64) : Prop :=
  sos.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < sos.length),
    StepV3SolidAt (base + BitVec.ofNat 64 (16 * i)) (sos[i]'hi) m

/-- Read-only 192-byte `BrepStepV3Desc` footprint (allows NULL array pointers for fail-closed
checking in `brep_stepv3_validate_counts_verts`; non-NULL pointers back their arrays). -/
@[expose] public def StepV3SceneAt (descPtr : BitVec 64) (sc : StepV3SceneModel)
    (m : Mem 64) : Prop :=
  sc.flags < 2 ^ 64 ∧
  sc.verts.length < 2 ^ 56 ∧ sc.ctrlPts.length < 2 ^ 56 ∧ sc.knots.length < 2 ^ 57 ∧
  sc.pcurvePts.length < 2 ^ 57 ∧ sc.pcurves.length < 2 ^ 56 ∧ sc.edges.length < 2 ^ 53 ∧
  sc.hes.length < 2 ^ 56 ∧ sc.loops.length < 2 ^ 57 ∧ sc.faces.length < 2 ^ 54 ∧
  sc.shells.length < 2 ^ 56 ∧ sc.solids.length < 2 ^ 57 ∧
  ∃ vPtr cPtr kPtr p2Ptr pcPtr ePtr hPtr lPtr fPtr shPtr solPtr : BitVec 64,
    loadVal m i64 descPtr = some vPtr ∧
    loadVal m i64 (descPtr + 8#64) = some (BitVec.ofNat 64 sc.verts.length) ∧
    loadVal m i64 (descPtr + 16#64) = some cPtr ∧
    loadVal m i64 (descPtr + 24#64) = some (BitVec.ofNat 64 sc.ctrlPts.length) ∧
    loadVal m i64 (descPtr + 32#64) = some kPtr ∧
    loadVal m i64 (descPtr + 40#64) = some (BitVec.ofNat 64 sc.knots.length) ∧
    loadVal m i64 (descPtr + 48#64) = some p2Ptr ∧
    loadVal m i64 (descPtr + 56#64) = some (BitVec.ofNat 64 sc.pcurvePts.length) ∧
    loadVal m i64 (descPtr + 64#64) = some pcPtr ∧
    loadVal m i64 (descPtr + 72#64) = some (BitVec.ofNat 64 sc.pcurves.length) ∧
    loadVal m i64 (descPtr + 80#64) = some ePtr ∧
    loadVal m i64 (descPtr + 88#64) = some (BitVec.ofNat 64 sc.edges.length) ∧
    loadVal m i64 (descPtr + 96#64) = some hPtr ∧
    loadVal m i64 (descPtr + 104#64) = some (BitVec.ofNat 64 sc.hes.length) ∧
    loadVal m i64 (descPtr + 112#64) = some lPtr ∧
    loadVal m i64 (descPtr + 120#64) = some (BitVec.ofNat 64 sc.loops.length) ∧
    loadVal m i64 (descPtr + 128#64) = some fPtr ∧
    loadVal m i64 (descPtr + 136#64) = some (BitVec.ofNat 64 sc.faces.length) ∧
    loadVal m i64 (descPtr + 144#64) = some shPtr ∧
    loadVal m i64 (descPtr + 152#64) = some (BitVec.ofNat 64 sc.shells.length) ∧
    loadVal m i64 (descPtr + 160#64) = some solPtr ∧
    loadVal m i64 (descPtr + 168#64) = some (BitVec.ofNat 64 sc.solids.length) ∧
    loadVal m i64 (descPtr + 176#64) = some (BitVec.ofNat 64 sc.flags) ∧
    (vPtr ≠ 0#64 → StepV3VertArrayAt vPtr sc.verts m) ∧
    (cPtr ≠ 0#64 → StepV3CtrlPtArrayAt cPtr sc.ctrlPts m) ∧
    (kPtr ≠ 0#64 → StepV3KnotArrayAt kPtr sc.knots m) ∧
    (p2Ptr ≠ 0#64 → StepV3Pt2ArrayAt p2Ptr sc.pcurvePts m) ∧
    (pcPtr ≠ 0#64 → StepV3PcurveArrayAt pcPtr sc.pcurves m) ∧
    (ePtr ≠ 0#64 → StepV3EdgeArrayAt ePtr sc.edges m) ∧
    (hPtr ≠ 0#64 → StepV3HeArrayAt hPtr sc.hes m) ∧
    (lPtr ≠ 0#64 → StepV3LoopArrayAt lPtr sc.loops m) ∧
    (fPtr ≠ 0#64 → StepV3FaceArrayAt fPtr sc.faces m) ∧
    (shPtr ≠ 0#64 → StepV3ShellArrayAt shPtr sc.shells m) ∧
    (solPtr ≠ 0#64 → StepV3SolidArrayAt solPtr sc.solids m)

/-- All required array pointers in `BrepStepV3Desc` are non-NULL (checked upfront by
`brep_stepv3_validate_counts_verts`). -/
@[expose] public def StepV3ScenePtrsOk (descPtr : BitVec 64) (sc : StepV3SceneModel)
    (m : Mem 64) : Prop :=
  ∃ vPtr cPtr kPtr p2Ptr pcPtr ePtr hPtr lPtr fPtr shPtr solPtr : BitVec 64,
    loadVal m i64 descPtr = some vPtr ∧ vPtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 16#64) = some cPtr ∧ (sc.ctrlPts.length > 0 → cPtr ≠ 0#64) ∧
    loadVal m i64 (descPtr + 32#64) = some kPtr ∧ (sc.knots.length > 0 → kPtr ≠ 0#64) ∧
    loadVal m i64 (descPtr + 48#64) = some p2Ptr ∧ (sc.pcurvePts.length > 0 → p2Ptr ≠ 0#64) ∧
    loadVal m i64 (descPtr + 64#64) = some pcPtr ∧ (sc.pcurves.length > 0 → pcPtr ≠ 0#64) ∧
    loadVal m i64 (descPtr + 80#64) = some ePtr ∧ ePtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 96#64) = some hPtr ∧ hPtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 112#64) = some lPtr ∧ lPtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 128#64) = some fPtr ∧ fPtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 144#64) = some shPtr ∧ shPtr ≠ 0#64 ∧
    loadVal m i64 (descPtr + 160#64) = some solPtr ∧ solPtr ≠ 0#64

/-- Combined read-only live scene predicate (`StepV3SceneAt` with non-NULL required pointers). -/
@[expose] public def StepV3SceneLiveAt (descPtr : BitVec 64) (sc : StepV3SceneModel)
    (m : Mem 64) : Prop :=
  StepV3SceneAt descPtr sc m ∧ StepV3ScenePtrsOk descPtr sc m

/-! ## 2. `Spec.XFree` Contracts — Tier A/B Byte, Decimal, Vec3 & Ax2 Emitters (`1`–`11`) -/

/-- 1. `brep_stepv3_put_chunk(buf, cap, pos, packed, len) -> pos'`. -/
@[expose] public def brepStepV3PutChunkSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, packedBv, lenBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      lenBv.toNat ≤ 8 ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3ChunkBytesLE packedBv.toNat lenBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 2. `brep_stepv3_put_str16(buf, cap, pos, w0, w1) -> pos'`. -/
@[expose] public def brepStepV3PutStr16Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, w0Bv, w1Bv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3ChunkBytesLE w0Bv.toNat 8 ++
            stepV3ChunkBytesLE w1Bv.toNat 8) ⋆ R) m' →
        Q (pos', ()) m'

/-- 3. `brep_stepv3_dec_len(v) -> len`. -/
@[expose] public def brepStepV3DecLenSpec : Spec [i64] [i64] :=
  fun (vBv, ()) m Q _ =>
    Q (BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat), ()) m

/-- 4. `brep_stepv3_put_u64(buf, cap, pos, v) -> pos'`. -/
@[expose] public def brepStepV3PutU64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3DecNatBytes vBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 5. `brep_stepv3_put_u64_zpad(buf, cap, pos, v, digits) -> pos'` (`1 ≤ digits ≤ 6`). -/
@[expose] public def brepStepV3PutU64ZpadSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, digitsBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      1 ≤ digitsBv.toNat ∧ digitsBv.toNat ≤ 6 ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3DecFixedBytes digitsBv.toNat vBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 6. `brep_stepv3_put_u64_fixed(buf, cap, pos, mag, scale3) -> pos'`. -/
@[expose] public def brepStepV3PutU64FixedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, magBv, s3Bv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3FixedU64Bytes (s3Bv.toNat ≠ 0) magBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 7. `brep_stepv3_put_fixed(buf, cap, pos, v, scale3) -> pos'`. -/
@[expose] public def brepStepV3PutFixedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vBv, s3Bv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3FixedI64Bytes (s3Bv.toNat ≠ 0) vBv.toInt) ⋆ R) m' →
        Q (pos', ()) m'

/-- 8. `brep_stepv3_put_ref(buf, cap, pos, id) -> pos'`. -/
@[expose] public def brepStepV3PutRefSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, idBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3RefBytes idBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 9. `brep_stepv3_put_bool(buf, cap, pos, b) -> pos'`. -/
@[expose] public def brepStepV3PutBoolSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, bBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3BoolBytes bBv.toNat) ⋆ R) m' →
        Q (pos', ()) m'

/-- 10. `brep_stepv3_put_vec3(buf, cap, pos, vec, scale3) -> pos'`. -/
@[expose] public def brepStepV3PutVec3Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, vecPtr, s3Bv, ()) m Q _ =>
    ∃ (v : StepV3Vec3Model) (emitted : List UInt8) (P R : Mem 64 → Prop),
      (∀ m0, P m0 → StepV3Vec3At vecPtr v m0) ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ P ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3Vec3Bytes (s3Bv.toNat ≠ 0) v) ⋆ P ⋆ R) m' →
        Q (pos', ()) m'

/-- 11. `brep_stepv3_emit_ax2(buf, cap, pos, base_id, fr, scale3) -> pos'`. -/
@[expose] public def brepStepV3EmitAx2Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, baseIdBv, frPtr, s3Bv, ()) m Q _ =>
    ∃ (fr : StepV3FrameModel) (emitted : List UInt8) (P R : Mem 64 → Prop),
      baseIdBv.toNat + 3 < 2 ^ 64 ∧
      (∀ m0, P m0 → StepV3FrameAt frPtr fr m0) ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ P ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3Ax2Bytes (s3Bv.toNat ≠ 0) baseIdBv.toNat fr) ⋆ P ⋆ R) m' →
        Q (pos', ()) m'

/-! ## 3. `Spec.XFree` Contracts — Tier C Framing & Upfront Validators (`12`–`22`) -/

/-- 12. `brep_stepv3_emit_roots_a(buf, cap, pos) -> pos'` appends `#3..#11`. -/
@[expose] public def brepStepV3EmitRootsASpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3RootsABytes) ⋆ R) m' →
        Q (pos', ()) m'

/-- 13. `brep_stepv3_emit_roots_b(buf, cap, pos, mode) -> pos'`:
`mode == 0` emits `#12..#18`; `mode != 0` emits footer `ENDSEC;\nEND-ISO-10303-21;\n`. -/
@[expose] public def brepStepV3EmitRootsBSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, modeBv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      let frag := if modeBv.toNat = 0 then stepV3RootsBBytes else stepV3FooterBytes
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ frag) ⋆ R) m' →
        Q (pos', ()) m'

/-- 14. `brep_stepv3_emit_header(buf, cap, pos, is_ap242) -> pos'`. -/
@[expose] public def brepStepV3EmitHeaderSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (bufPtr, capBv, posBv, ap242Bv, ()) m Q _ =>
    ∃ (emitted : List UInt8) (R : Mem 64 → Prop),
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3HeaderBytes (ap242Bv.toNat ≠ 0)) ⋆ R) m' →
        Q (pos', ()) m'

/-- 15. `brep_stepv3_check_ax2(fr) -> {0, 1}` decides `StepV3FrameValid fr`. -/
@[expose] public def brepStepV3CheckAx2Spec : Spec [i64] [i64] :=
  fun (frPtr, ()) m Q _ =>
    ∃ (fr : StepV3FrameModel),
      StepV3FrameAt frPtr fr m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 → StepV3FrameValid fr) →
        (rc = 0#64 → ¬ StepV3FrameValid fr) →
        Q (rc, ()) m

/-- 16. `brep_stepv3_validate_bspline(desc, is_pcurve, idx) -> {1, 6}` decides
`StepV3BSplineParamsValid` for edge `idx` (`is_pcurve = 0`) or pcurve `idx` (`is_pcurve ≠ 0`). -/
@[expose] public def brepStepV3ValidateBSplineSpec : Spec [i64, i64, i64] [i64] :=
  fun (descPtr, isPcBv, idxBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3CountsValid sc ∧
      (if isPcBv.toNat = 0 then idxBv.toNat < sc.edges.length
       else idxBv.toNat < sc.pcurves.length) ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      let P : Prop :=
        if isPcBv.toNat = 0 then
          let ed := sc.edges.getD idxBv.toNat default
          StepV3BSplineParamsValid sc.ctrlPts.length sc.knots sc.ctrlPts
            (ed.curveKind == stepV3CurveRatBSpline)
            ed.bsDeg ed.bsCtrlSt ed.bsCtrlCnt ed.bsKnotSt ed.bsKnotCnt
        else
          let pc := sc.pcurves.getD idxBv.toNat default
          StepV3BSplineParamsValid sc.pcurvePts.length sc.knots sc.ctrlPts false
            pc.deg pc.ptStart pc.ptCnt pc.knotStart pc.knotCnt
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → P) →
        (rc = 6#64 → ¬ P) →
        Q (rc, ()) m

/-- Intermediate predicate after `validate_counts_verts`: counts valid + vertex IDs sequential. -/
@[expose] public def StepV3CountsVertsValid (sc : StepV3SceneModel) : Prop :=
  StepV3CountsValid sc ∧
  ∀ (i : Nat) (hi : i < sc.verts.length), (sc.verts[i]'hi).geomVertId = i

/-- Intermediate predicate after `validate_faces`: verts/edges valid + all 5 face surfaces valid. -/
@[expose] public def StepV3FacesOnlyValid (sc : StepV3SceneModel) : Prop :=
  StepV3VertsEdgesValid sc ∧
  ∀ (f : Nat) (hf : f < sc.faces.length),
    let fc := sc.faces[f]'hf
    fc.faceId = f ∧ fc.shellId < sc.shells.length ∧ fc.orient ≤ 1 ∧
    1 ≤ fc.loopCnt ∧ fc.loopStart + fc.loopCnt ≤ sc.loops.length ∧
    StepV3FaceSurfValid sc.flags fc

/-- Intermediate predicate after `validate_loops`: face->loop->he partitions & vertex closure. -/
@[expose] public def StepV3LoopsOnlyValid (sc : StepV3SceneModel) : Prop :=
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
  stepV3SumLoopHes sc.loops sc.loops.length = sc.hes.length

/-- 17. `brep_stepv3_validate_counts_verts(desc) -> {1, 6}` decides counts, non-NULL pointers,
and sequential vertex IDs. -/
@[expose] public def brepStepV3ValidateCountsVertsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      (StepV3SceneAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m) →
        (rc = 6#64 → ¬ (StepV3CountsVertsValid sc ∧ (StepV3SceneLiveAt descPtr sc ⋆ R) m)) →
        Q (rc, ()) m

/-- 18. `brep_stepv3_validate_edges_pcurves(desc) -> {1, 6}` decides `StepV3VertsEdgesValid`. -/
@[expose] public def brepStepV3ValidateEdgesPcurvesSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3CountsVertsValid sc ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3VertsEdgesValid sc) →
        (rc = 6#64 → ¬ StepV3VertsEdgesValid sc) →
        Q (rc, ()) m

/-- 19. `brep_stepv3_validate_faces(desc) -> {1, 6}` decides `StepV3FacesOnlyValid`. -/
@[expose] public def brepStepV3ValidateFacesSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3VertsEdgesValid sc ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3FacesOnlyValid sc) →
        (rc = 6#64 → ¬ StepV3FacesOnlyValid sc) →
        Q (rc, ()) m

/-- 20. `brep_stepv3_validate_shells_solids(desc) -> {1, 6}` decides `StepV3FacesShellsValid`. -/
@[expose] public def brepStepV3ValidateShellsSolidsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3FacesOnlyValid sc ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3FacesShellsValid sc) →
        (rc = 6#64 → ¬ StepV3FacesShellsValid sc) →
        Q (rc, ()) m

/-- 21. `brep_stepv3_validate_loops(desc) -> {1, 6}` decides loop partition & vertex closure. -/
@[expose] public def brepStepV3ValidateLoopsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3FacesShellsValid sc ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3LoopsOnlyValid sc) →
        (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
        Q (rc, ()) m

/-- 22. `brep_stepv3_validate_twins(desc) -> {1, 6}` decides `StepV3LoopsTwinsValid`. -/
@[expose] public def brepStepV3ValidateTwinsSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (R : Mem 64 → Prop),
      StepV3FacesShellsValid sc ∧ StepV3LoopsOnlyValid sc ∧
      (StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → StepV3LoopsTwinsValid sc) →
        (rc = 6#64 → ¬ StepV3LoopsTwinsValid sc) →
        Q (rc, ()) m

/-! ## 4. `Spec.XFree` Contracts — Tier D Entity & Section Emitters (`23`–`32`) -/

/-- Pure byte fragment for non-rational `B_SPLINE_CURVE_WITH_KNOTS` edge `e`. -/
@[expose] public def stepV3EdgeBSplineBytes (sc : StepV3SceneModel) (e : Nat) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ed := sc.edges.getD e default
  let crvId := stepV3EdgeBase nv nc np2 npc + 7 * e + 4
  stepV3RefBytes crvId ++ stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS('gc_" ++
    stepV3DecNatBytes e ++ stepV3AsciiBytes "'," ++ stepV3DecNatBytes ed.bsDeg ++
    stepV3AsciiBytes ",(" ++
    stepV3IdSeqBytes (stepV3CtrlCpId nv ed.bsCtrlSt) 1 ed.bsCtrlCnt ++
    stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,(" ++
    stepV3KnotMultsBytes sc.knots ed.bsKnotSt ed.bsKnotCnt ++
    stepV3AsciiBytes "),(" ++
    stepV3KnotValsBytes s3 sc.knots ed.bsKnotSt ed.bsKnotCnt ++
    stepV3AsciiBytes "),.UNSPECIFIED.);\n"

/-- Pure byte fragment for rational `RATIONAL_B_SPLINE_CURVE` complex edge `e`. -/
@[expose] public def stepV3EdgeRatBSplineBytes (sc : StepV3SceneModel) (e : Nat) : List UInt8 :=
  let s3 := stepV3IsScale3 sc.flags
  let nv := sc.verts.length
  let nc := sc.ctrlPts.length
  let np2 := sc.pcurvePts.length
  let npc := sc.pcurves.length
  let ed := sc.edges.getD e default
  let crvId := stepV3EdgeBase nv nc np2 npc + 7 * e + 4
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

/-- Pure byte fragment for `AXIS2_PLACEMENT_3D` + analytic surface of face `f`. -/
@[expose] public def stepV3FaceSurfBytes (sc : StepV3SceneModel) (f : Nat) : List UInt8 :=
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
  stepV3Ax2Bytes s3 fb fc.frame ++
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

/-- Pure byte fragment for Tiers 8..9 (faces + shells). -/
@[expose] public def stepV3FacesShellsBytes (sc : StepV3SceneModel) : List UInt8 :=
  stepV3RangeBytes sc.faces.length (fun f => stepV3FaceOneBytes sc f) ++
  stepV3RangeBytes sc.shells.length (fun sh => stepV3ShellOneBytes sc sh)

/-- Pure byte fragment for Tier 10 (solids + `ABSR` + `SDR`). -/
@[expose] public def stepV3SolidsAbsrBytes (sc : StepV3SceneModel) : List UInt8 :=
  stepV3RangeBytes sc.solids.length (fun sol => stepV3SolidOneBytes sc sol) ++
  stepV3AbsrSdrBytes sc

/-- 23. `brep_stepv3_emit_verts_pts(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitVertsPtsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3VertsPtsBytes sc) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 24. `brep_stepv3_emit_pcurves(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitPcurvesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3PcurvesBytes sc) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 25. `brep_stepv3_emit_edge_bspline(desc, ei, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitEdgeBSplineSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, eiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (P R : Mem 64 → Prop),
      StepV3SceneValid sc ∧ eiBv.toNat < sc.edges.length ∧
      (sc.edges.getD eiBv.toNat default).curveKind = stepV3CurveBSpline ∧
      (∀ m0, P m0 → StepV3SceneLiveAt descPtr sc m0) ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ P ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3EdgeBSplineBytes sc eiBv.toNat) ⋆
          P ⋆ R) m' →
        Q (pos', ()) m'

/-- 26. `brep_stepv3_emit_edge_rat_bspline(desc, ei, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitEdgeRatBSplineSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, eiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (P R : Mem 64 → Prop),
      StepV3SceneValid sc ∧ eiBv.toNat < sc.edges.length ∧
      (sc.edges.getD eiBv.toNat default).curveKind = stepV3CurveRatBSpline ∧
      (∀ m0, P m0 → StepV3SceneLiveAt descPtr sc m0) ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ P ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos'
          (emitted ++ stepV3EdgeRatBSplineBytes sc eiBv.toNat) ⋆
          P ⋆ R) m' →
        Q (pos', ()) m'

/-- 27. `brep_stepv3_emit_edge_one(desc, ei, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitEdgeOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, eiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧ eiBv.toNat < sc.edges.length ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3EdgeOneBytes sc eiBv.toNat) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 28. `brep_stepv3_emit_edges_hes_loops(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitEdgesHesLoopsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3EdgesHesLoopsBytes sc) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 29. `brep_stepv3_emit_face_surf(desc, fi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitFaceSurfSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, fiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧ fiBv.toNat < sc.faces.length ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3FaceSurfBytes sc fiBv.toNat) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 30. `brep_stepv3_emit_face_one(desc, fi, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitFaceOneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (descPtr, fiBv, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧ fiBv.toNat < sc.faces.length ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3FaceOneBytes sc fiBv.toNat) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 31. `brep_stepv3_emit_faces_shells(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitFacesShellsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3FacesShellsBytes sc) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-- 32. `brep_stepv3_emit_solids_absr(desc, buf, cap, pos) -> pos'`. -/
@[expose] public def brepStepV3EmitSolidsAbsrSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, posBv, ()) m Q _ =>
    ∃ (sc : StepV3SceneModel) (emitted : List UInt8) (R : Mem 64 → Prop),
      StepV3SceneValid sc ∧
      (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m ∧
      ∀ (pos' : BitVec 64) (m' : Mem 64),
        (StepV3BufState bufPtr capBv.toNat pos' (emitted ++ stepV3SolidsAbsrBytes sc) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R) m' →
        Q (pos', ()) m'

/-! ## 5. `Spec.XFree` Contract — Tier E Top-Level Exporter (`33`) -/

/-- 33. `brep_stepv3_export(desc, buf, cap, out_len) -> {1, 5, 6}`:
* NULL `out_len` → returns `6` (`BREP_ERR_CERT_FAIL`), memory untouched.
* Non-NULL `out_len` with NULL `desc` or NULL `buf` → `*out_len = 0`, returns `6`.
* Non-NULL `desc, buf, out_len`:
  - `1` (`BREP_OK`): `StepV3SceneValid sc`, `(stepV3ExportBytes sc).length ≤ cap`,
    `*out_len = (stepV3ExportBytes sc).length`, `buf[0..out_len)` holds `stepV3ExportBytes sc`.
  - `5` (`BREP_ERR_CAPACITY`): `cap > stepV3MaxCap ∨ cap < (stepV3ExportBytes sc).length`,
    `*out_len = 0`, `[buf, buf + cap)` preserved as a bounded `region`.
  - `6` (`BREP_ERR_CERT_FAIL`): scene failed validation or had NULL array pointer,
    `*out_len = 0`, `[buf, buf + cap)` preserved untouched as a `region`. -/
@[expose] public def brepStepV3ExportSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (descPtr, bufPtr, capBv, outLenPtr, ()) m Q _ =>
    (outLenPtr = 0#64 ∧ Q (6#64, ()) m) ∨
    (outLenPtr ≠ 0#64 ∧ (descPtr = 0#64 ∨ bufPtr = 0#64) ∧
      ∃ (oldLen : BitVec 64) (R : Mem 64 → Prop),
        (cell64 outLenPtr oldLen ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (6#64, ()) m') ∨
    (outLenPtr ≠ 0#64 ∧ descPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧
      ∃ (sc : StepV3SceneModel) (oldLen : BitVec 64) (R : Mem 64 → Prop),
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
          StepV3SceneAt descPtr sc ⋆ R) m ∧
        ∀ (rc : BitVec 64) (m' : Mem 64),
          (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
          (rc = 1#64 →
            StepV3SceneValid sc ∧
            capBv.toNat ≤ stepV3MaxCap ∧
            (stepV3ExportBytes sc).length ≤ capBv.toNat ∧
            (bytes bufPtr (stepV3ExportBytes sc) ⋆
              region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
                (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
              StepV3SceneLiveAt descPtr sc ⋆ R) m') →
          (rc = 5#64 →
            (stepV3MaxCap < capBv.toNat ∨
              (StepV3SceneValid sc ∧ capBv.toNat < (stepV3ExportBytes sc).length)) ∧
            (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
              StepV3SceneAt descPtr sc ⋆ R) m') →
          (rc = 6#64 →
            capBv.toNat ≤ stepV3MaxCap ∧
            (¬ StepV3SceneValid sc ∨
              ¬ (StepV3SceneLiveAt descPtr sc ⋆
                  (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m') ∧
            (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
              StepV3SceneAt descPtr sc ⋆ R) m') →
          Q (rc, ()) m')

/-- Full ordered specification table matching `brepStepExportV3_fns` (`33` functions). -/
@[expose] public def brepStepExportV3Specs : List SpecEntry :=
  [ { name := "brep_stepv3_put_chunk", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutChunkSpec }
  , { name := "brep_stepv3_put_str16", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutStr16Spec }
  , { name := "brep_stepv3_dec_len", as := [i64], rs := [i64],
      spec := brepStepV3DecLenSpec }
  , { name := "brep_stepv3_put_u64", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutU64Spec }
  , { name := "brep_stepv3_put_u64_zpad", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutU64ZpadSpec }
  , { name := "brep_stepv3_put_u64_fixed", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutU64FixedSpec }
  , { name := "brep_stepv3_put_fixed", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutFixedSpec }
  , { name := "brep_stepv3_put_ref", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutRefSpec }
  , { name := "brep_stepv3_put_bool", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutBoolSpec }
  , { name := "brep_stepv3_put_vec3", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3PutVec3Spec }
  , { name := "brep_stepv3_emit_ax2", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitAx2Spec }
  , { name := "brep_stepv3_emit_roots_a", as := [i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitRootsASpec }
  , { name := "brep_stepv3_emit_roots_b", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitRootsBSpec }
  , { name := "brep_stepv3_emit_header", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitHeaderSpec }
  , { name := "brep_stepv3_check_ax2", as := [i64], rs := [i64],
      spec := brepStepV3CheckAx2Spec }
  , { name := "brep_stepv3_validate_bspline", as := [i64, i64, i64], rs := [i64],
      spec := brepStepV3ValidateBSplineSpec }
  , { name := "brep_stepv3_validate_counts_verts", as := [i64], rs := [i64],
      spec := brepStepV3ValidateCountsVertsSpec }
  , { name := "brep_stepv3_validate_edges_pcurves", as := [i64], rs := [i64],
      spec := brepStepV3ValidateEdgesPcurvesSpec }
  , { name := "brep_stepv3_validate_faces", as := [i64], rs := [i64],
      spec := brepStepV3ValidateFacesSpec }
  , { name := "brep_stepv3_validate_shells_solids", as := [i64], rs := [i64],
      spec := brepStepV3ValidateShellsSolidsSpec }
  , { name := "brep_stepv3_validate_loops", as := [i64], rs := [i64],
      spec := brepStepV3ValidateLoopsSpec }
  , { name := "brep_stepv3_validate_twins", as := [i64], rs := [i64],
      spec := brepStepV3ValidateTwinsSpec }
  , { name := "brep_stepv3_emit_verts_pts", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitVertsPtsSpec }
  , { name := "brep_stepv3_emit_pcurves", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitPcurvesSpec }
  , { name := "brep_stepv3_emit_edge_bspline", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitEdgeBSplineSpec }
  , { name := "brep_stepv3_emit_edge_rat_bspline", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitEdgeRatBSplineSpec }
  , { name := "brep_stepv3_emit_edge_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitEdgeOneSpec }
  , { name := "brep_stepv3_emit_edges_hes_loops", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitEdgesHesLoopsSpec }
  , { name := "brep_stepv3_emit_face_surf", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitFaceSurfSpec }
  , { name := "brep_stepv3_emit_face_one", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitFaceOneSpec }
  , { name := "brep_stepv3_emit_faces_shells", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitFacesShellsSpec }
  , { name := "brep_stepv3_emit_solids_absr", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3EmitSolidsAbsrSpec }
  , { name := "brep_stepv3_export", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepStepV3ExportSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
