/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.VKernelPoly
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool

/-!
# Pure Mathematical Reference Model for Stage P2 Analytic Rigid Transform & Promotion
  (`BRep/Ref/VKernelAnalyticXform.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Src/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable def`, all public decls
prefixed `vkax*` / `Vkax*` for `[M7]`) backing `NativeBRepVKernelAnalyticXform`:
1. Exact orthogonal rigid/mirror matrix `VkaxMat3Model` (`M^T M = s^2 I_3`, `det(M) = ±s^3`) and
   exact Euclidean isometry `vkaxApplyRigidReal` / inverse `vkaxApplyRigidInvReal` on `CReal³`.
2. Exact analytic surface rigid/mirror transform (`vkaxXformSurf`) across all 5 surface kinds
   (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`), bottom-up CSG DAG transform (`vkaxXformCsg`),
   and complete `VkabShellModel` transform (`vkaxXformShell`) with `det = -1` loop reversal.
3. General polyhedral-to-analytic promotion: Householder `SO(3)` / orthogonal `Plane` frame
   builder (`vkaxBuildPlaneFrame`), `Bsp3D` topological DAG to bottom-up `VkabSolidDesc` CSG DAG
   translation (`vkaxPromotePolyToCsg`), and watertight planar `VkPolyShell` to `VkabShellModel`
   promotion (`vkaxPromotePolyShell`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Bounds & Exact Integer Helpers -/

abbrev vkaxMatScaleMax : Int := 1024
abbrev vkaxMatEntryBound : Int := 1024
abbrev vkaxStepCoordBound : Int := 16384000000
abbrev vkaxStepDirBound : Int := 1073741824
abbrev vkaxSlabBound : Int := 281474976710656
abbrev vkaxMaxBspNodes : Nat := 50

/-- Exact matrix entry bound `|v| ≤ 1024`. -/
def vkaxInMatEntry (v : Int) : Prop :=
  -vkaxMatEntryBound ≤ v ∧ v ≤ vkaxMatEntryBound

/-- Exact scaled STEP coordinate bound `|v| ≤ 16,384,000,000`. -/
def vkaxInStepCoord (v : Int) : Prop :=
  -vkaxStepCoordBound ≤ v ∧ v ≤ vkaxStepCoordBound

/-- Exact STEP direction component bound `|v| ≤ 2^30`. -/
def vkaxInStepDir (v : Int) : Prop :=
  -vkaxStepDirBound ≤ v ∧ v ≤ vkaxStepDirBound

/-- Exact slab coordinate bound `|v| ≤ 2^48` for scale-changing CSG leaves. -/
def vkaxInSlab (v : Int) : Prop :=
  -vkaxSlabBound ≤ v ∧ v ≤ vkaxSlabBound

/-- Exact signed truncation-toward-zero division by a positive `Nat` divisor. -/
def vkaxSDivPos (v : Int) (d : Nat) : Int :=
  if v < 0 then -((v.natAbs / d : Nat) : Int) else ((v.natAbs / d : Nat) : Int)

/-- Exact integer square root via 16-step binary search matching `brep_vkax_isqrt_u64`. -/
def vkaxIsqrtAux (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then vkaxIsqrtAux n mid hi fuel
      else vkaxIsqrtAux n lo mid fuel
    else lo

/-- Exact integer square root `floor(sqrt(n))` for `n < 2^32`. -/
def vkaxIsqrt (n : Nat) : Nat :=
  if n = 0 then 0 else vkaxIsqrtAux n 0 65536 20

/-! ## 2. Exact Orthogonal Rigid/Mirror Matrix Model & `CReal³` Isometry -/

/-- 128-byte scaled orthogonal rigid/mirror matrix `T(p) = (M · p) / s + t`. -/
structure VkaxMat3Model where
  m00     : Int
  m01     : Int
  m02     : Int
  m10     : Int
  m11     : Int
  m12     : Int
  m20     : Int
  m21     : Int
  m22     : Int
  s       : Int
  tx      : Int
  ty      : Int
  tz      : Int
  detSign : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact `3×3` integer determinant `det(M)`. -/
def vkaxMatDet (mat : VkaxMat3Model) : Int :=
  mat.m00 * (mat.m11 * mat.m22 - mat.m12 * mat.m21) -
  mat.m01 * (mat.m10 * mat.m22 - mat.m12 * mat.m20) +
  mat.m02 * (mat.m10 * mat.m21 - mat.m11 * mat.m20)

/-- Exact orthogonality, bounds, and `det(M) = ±s^3` predicate decided by
`brep_vkax_check_rigid_mat`. -/
def VkaxRigidMatOk (mat : VkaxMat3Model) : Prop :=
  1 ≤ mat.s ∧ mat.s ≤ vkaxMatScaleMax ∧
  vkaxInMatEntry mat.m00 ∧ vkaxInMatEntry mat.m01 ∧ vkaxInMatEntry mat.m02 ∧
  vkaxInMatEntry mat.m10 ∧ vkaxInMatEntry mat.m11 ∧ vkaxInMatEntry mat.m12 ∧
  vkaxInMatEntry mat.m20 ∧ vkaxInMatEntry mat.m21 ∧ vkaxInMatEntry mat.m22 ∧
  vkabInCoord mat.tx ∧ vkabInCoord mat.ty ∧ vkabInCoord mat.tz ∧
  let s2 := mat.s * mat.s
  let s3 := s2 * mat.s
  mat.m00 * mat.m00 + mat.m10 * mat.m10 + mat.m20 * mat.m20 = s2 ∧
  mat.m01 * mat.m01 + mat.m11 * mat.m11 + mat.m21 * mat.m21 = s2 ∧
  mat.m02 * mat.m02 + mat.m12 * mat.m12 + mat.m22 * mat.m22 = s2 ∧
  mat.m00 * mat.m01 + mat.m10 * mat.m11 + mat.m20 * mat.m21 = 0 ∧
  mat.m00 * mat.m02 + mat.m10 * mat.m12 + mat.m20 * mat.m22 = 0 ∧
  mat.m01 * mat.m02 + mat.m11 * mat.m12 + mat.m21 * mat.m22 = 0 ∧
  (vkaxMatDet mat = s3 ∨ vkaxMatDet mat = -s3)

/-- Determinant sign returned by `brep_vkax_mat_det_sign` (`+1`, `-1`, or `0` if invalid). -/
def vkaxMatDetSign (mat : VkaxMat3Model) : Int :=
  if vkaxMatDet mat = mat.s * mat.s * mat.s then 1
  else if vkaxMatDet mat = -(mat.s * mat.s * mat.s) then -1
  else 0

/-- Exact `CReal³` rigid/mirror isometry `T(p) = (1/s) * (M · p) + t`. -/
noncomputable def vkaxApplyRigidReal (mat : VkaxMat3Model) (p : Pt3) : Pt3 :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let invS : CReal := (ofI mat.s)⁻¹
  ( invS * (ofI mat.m00 * p.1 + ofI mat.m01 * p.2.1 + ofI mat.m02 * p.2.2) + ofI mat.tx
  , invS * (ofI mat.m10 * p.1 + ofI mat.m11 * p.2.1 + ofI mat.m12 * p.2.2) + ofI mat.ty
  , invS * (ofI mat.m20 * p.1 + ofI mat.m21 * p.2.1 + ofI mat.m22 * p.2.2) + ofI mat.tz )

/-- Exact `CReal³` inverse isometry `T⁻¹(q) = (1/s) * M^T · (q - t)`. -/
noncomputable def vkaxApplyRigidInvReal (mat : VkaxMat3Model) (q : Pt3) : Pt3 :=
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let invS : CReal := (ofI mat.s)⁻¹
  let rx := q.1 - ofI mat.tx
  let ry := q.2.1 - ofI mat.ty
  let rz := q.2.2 - ofI mat.tz
  ( invS * (ofI mat.m00 * rx + ofI mat.m10 * ry + ofI mat.m20 * rz)
  , invS * (ofI mat.m01 * rx + ofI mat.m11 * ry + ofI mat.m21 * rz)
  , invS * (ofI mat.m02 * rx + ofI mat.m12 * ry + ofI mat.m22 * rz) )

/-! ## 3. Function Group 1 Models: Surface, CSG DAG, & Shell Rigid Transform -/

/-- Matrix-vector product `M · (x, y, z)`. -/
def vkaxMatMulVec (mat : VkaxMat3Model) (x y z : Int) : Int × Int × Int :=
  ( mat.m00 * x + mat.m01 * y + mat.m02 * z
  , mat.m10 * x + mat.m11 * y + mat.m12 * z
  , mat.m20 * x + mat.m21 * y + mat.m22 * z )

/-- Exact GCD factor computed by `brep_vkax_xform_surf` over `(s*fs, U, V, W)`. -/
def vkaxXformSurfGcd (mat : VkaxMat3Model) (s : VkabSurfModel) : Nat :=
  let ds := vkaxMatDetSign mat
  let (ux, uy, uz) := vkaxMatMulVec mat s.ux s.uy s.uz
  let (vx0, vy0, vz0) := vkaxMatMulVec mat s.vx s.vy s.vz
  let (vx, vy, vz) := if ds < 0 then (-vx0, -vy0, -vz0) else (vx0, vy0, vz0)
  let (wx, wy, wz) := vkaxMatMulVec mat s.wx s.wy s.wz
  let g0 := mat.s.natAbs * s.frameScale
  let g1 := Nat.gcd g0 ux.natAbs
  let g2 := Nat.gcd g1 uy.natAbs
  let g3 := Nat.gcd g2 uz.natAbs
  let g4 := Nat.gcd g3 vx.natAbs
  let g5 := Nat.gcd g4 vy.natAbs
  let g6 := Nat.gcd g5 vz.natAbs
  let g7 := Nat.gcd g6 wx.natAbs
  let g8 := Nat.gcd g7 wy.natAbs
  Nat.gcd g8 wz.natAbs

/-- Exact transformed `VkabSurfModel` produced by `brep_vkax_xform_surf`. -/
def vkaxXformSurf (mat : VkaxMat3Model) (s : VkabSurfModel) : VkabSurfModel :=
  let ds := vkaxMatDetSign mat
  let us := mat.s.natAbs
  let (ncx, ncy, ncz) := vkaxMatMulVec mat s.cx s.cy s.cz
  let ocx := vkaxSDivPos ncx us + mat.tx
  let ocy := vkaxSDivPos ncy us + mat.ty
  let ocz := vkaxSDivPos ncz us + mat.tz
  let (ux, uy, uz) := vkaxMatMulVec mat s.ux s.uy s.uz
  let (vx0, vy0, vz0) := vkaxMatMulVec mat s.vx s.vy s.vz
  let (vx, vy, vz) := if ds < 0 then (-vx0, -vy0, -vz0) else (vx0, vy0, vz0)
  let (wx, wy, wz) := vkaxMatMulVec mat s.wx s.wy s.wz
  let g := vkaxXformSurfGcd mat s
  { surfId := s.surfId
    kind := s.kind
    frameScale := (us * s.frameScale) / g
    cx := ocx, cy := ocy, cz := ocz
    ux := vkaxSDivPos ux g, uy := vkaxSDivPos uy g, uz := vkaxSDivPos uz g
    vx := vkaxSDivPos vx g, vy := vkaxSDivPos vy g, vz := vkaxSDivPos vz g
    wx := vkaxSDivPos wx g, wy := vkaxSDivPos wy g, wz := vkaxSDivPos wz g
    r1 := s.r1, r2 := s.r2 }

/-- Exact domain & divisibility predicate for `brep_vkax_xform_surf` returning `BREP_OK`. -/
def VkaxXformSurfOk (mat : VkaxMat3Model) (s : VkabSurfModel) : Prop :=
  VkaxRigidMatOk mat ∧ VkabSurfValid s ∧
  let us := mat.s.natAbs
  let (ncx, ncy, ncz) := vkaxMatMulVec mat s.cx s.cy s.cz
  (ncx.natAbs / us) * us = ncx.natAbs ∧
  (ncy.natAbs / us) * us = ncy.natAbs ∧
  (ncz.natAbs / us) * us = ncz.natAbs ∧
  let out := vkaxXformSurf mat s
  vkabInCoord out.cx ∧ vkabInCoord out.cy ∧ vkabInCoord out.cz ∧
  1 ≤ out.frameScale ∧ out.frameScale ≤ vkabFrameScaleMax

/-- Exact transformed STEP scaled point (`brep_vkax_xform_step_pt`). -/
def vkaxXformStepPt (mat : VkaxMat3Model) (p : VkabStepVec3Model) (cs : Int) :
    VkabStepVec3Model :=
  let us := mat.s.natAbs
  let (nx, ny, nz) := vkaxMatMulVec mat p.xS p.yS p.zS
  { xS := vkaxSDivPos nx us + mat.tx * cs
    yS := vkaxSDivPos ny us + mat.ty * cs
    zS := vkaxSDivPos nz us + mat.tz * cs }

/-- Exact validity predicate for `brep_vkax_xform_step_pt`. -/
def VkaxXformStepPtOk (mat : VkaxMat3Model) (p : VkabStepVec3Model) (cs : Int) : Prop :=
  vkaxInStepCoord p.xS ∧ vkaxInStepCoord p.yS ∧ vkaxInStepCoord p.zS ∧
  let us := mat.s.natAbs
  let (nx, ny, nz) := vkaxMatMulVec mat p.xS p.yS p.zS
  (nx.natAbs / us) * us = nx.natAbs ∧
  (ny.natAbs / us) * us = ny.natAbs ∧
  (nz.natAbs / us) * us = nz.natAbs ∧
  let out := vkaxXformStepPt mat p cs
  vkaxInStepCoord out.xS ∧ vkaxInStepCoord out.yS ∧ vkaxInStepCoord out.zS

/-- Exact transformed STEP direction vector (`brep_vkax_xform_dir3`). -/
def vkaxXformDir3 (mat : VkaxMat3Model) (d : VkabStepVec3Model) (flipSign : Int) :
    VkabStepVec3Model :=
  let (nx0, ny0, nz0) := vkaxMatMulVec mat d.xS d.yS d.zS
  let (nx, ny, nz) := if flipSign < 0 then (-nx0, -ny0, -nz0) else (nx0, ny0, nz0)
  let g := Nat.gcd nx.natAbs (Nat.gcd ny.natAbs nz.natAbs)
  if 1 < g then
    { xS := vkaxSDivPos nx g, yS := vkaxSDivPos ny g, zS := vkaxSDivPos nz g }
  else
    { xS := nx, yS := ny, zS := nz }

/-- Exact validity predicate for `brep_vkax_xform_dir3`. -/
def VkaxXformDir3Ok (mat : VkaxMat3Model) (d : VkabStepVec3Model) (flipSign : Int) : Prop :=
  vkaxInStepDir d.xS ∧ vkaxInStepDir d.yS ∧ vkaxInStepDir d.zS ∧
  let out := vkaxXformDir3 mat d flipSign
  vkaxInStepDir out.xS ∧ vkaxInStepDir out.yS ∧ vkaxInStepDir out.zS

/-- Exact transformed CSG node (scaling `zLo, zHi` by `fsOut / fsIn` when `hasSlab = 1`). -/
def vkaxXformCsgNode (mat : VkaxMat3Model) (inSurfs : List VkabSurfModel)
    (nd : VkabCsgNodeModel) : VkabCsgNodeModel :=
  if nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1 then
    let sIn := inSurfs.getD nd.leftIdx default
    let fsIn := sIn.frameScale
    let fsOut := (vkaxXformSurf mat sIn).frameScale
    if fsIn = fsOut then nd
    else
      { nd with
        zLo := vkaxSDivPos (nd.zLo * (fsOut : Int)) fsIn
        zHi := vkaxSDivPos (nd.zHi * (fsOut : Int)) fsIn }
  else nd

/-- Exact transformed `VkabSolidDescModel` produced by `brep_vkax_xform_csg`. -/
def vkaxXformCsg (mat : VkaxMat3Model) (sol : VkabSolidDescModel) : VkabSolidDescModel :=
  { surfs := sol.surfs.map (vkaxXformSurf mat)
    nodes := sol.nodes.map (vkaxXformCsgNode mat sol.surfs) }

/-- Exact per-node slab scaling fit predicate for `brep_vkax_xform_csg`. -/
def VkaxXformCsgNodeOk (mat : VkaxMat3Model) (inSurfs : List VkabSurfModel) (i : Nat)
    (nd : VkabCsgNodeModel) : Prop :=
  VkabCsgNodeValid inSurfs.length i nd ∧
  (nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
    let sIn := inSurfs.getD nd.leftIdx default
    let fsIn := sIn.frameScale
    let fsOut := (vkaxXformSurf mat sIn).frameScale
    fsIn ≠ fsOut →
      vkaxInSlab nd.zLo ∧ vkaxInSlab nd.zHi ∧
      let nlo := nd.zLo * (fsOut : Int)
      let nhi := nd.zHi * (fsOut : Int)
      (nlo.natAbs / fsIn) * fsIn = nlo.natAbs ∧
      (nhi.natAbs / fsIn) * fsIn = nhi.natAbs)

/-- Exact total-correctness precondition for `brep_vkax_xform_csg`. -/
def VkaxXformCsgOk (mat : VkaxMat3Model) (sol : VkabSolidDescModel)
    (surfsCap nodesCap : Nat) : Prop :=
  VkaxRigidMatOk mat ∧
  0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
  0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧
  sol.surfs.length ≤ surfsCap ∧ sol.nodes.length ≤ nodesCap ∧
  (∀ (i : Nat) (hi : i < sol.surfs.length), VkaxXformSurfOk mat (sol.surfs[i]'hi)) ∧
  (∀ (i : Nat) (hi : i < sol.nodes.length), VkaxXformCsgNodeOk mat sol.surfs i (sol.nodes[i]'hi))

/-- Surface-kind classifier for pcurve point `ptIdx` (`brep_vkax_pcurve_pt_kind`):
scans `pcurves` for the first pcurve containing `ptIdx` (`ptStart ≤ ptIdx < ptStart + ptCnt`),
returning `0` (`PLANE` or unowned), `1` (curved surface `kind ≠ 0`), or `2` (OOB `faceId`/`surfId`).
-/
def vkaxPcurvePtKindAux (sh : VkabShellModel) (ptIdx : Nat) : List VkabStepPcurveModel → Nat
  | [] => 0
  | pc :: rest =>
    if pc.ptStart ≤ ptIdx ∧ ptIdx - pc.ptStart < pc.ptCnt then
      if pc.faceId < sh.hdr.nFaces then
        let sid := (sh.faces.getD pc.faceId default).surfId
        if sid < sh.hdr.nSurfs then
          if (sh.surfs.getD sid default).kind ≠ 0 then 1 else 0
        else 2
      else 2
    else vkaxPcurvePtKindAux sh ptIdx rest

/-- Surface-kind classifier for pcurve point `ptIdx` in shell `sh`. -/
def vkaxPcurvePtKind (sh : VkabShellModel) (ptIdx : Nat) : Nat :=
  vkaxPcurvePtKindAux sh ptIdx sh.pcurves

/-- Closed-form loop-slice reversal involution `π(h) = st + (st + cnt - 1 - h)` matching
`brep_vkax_mirror_he_idx` (`none` iff `h`, its `loopId`, or its loop slice is out of bounds). -/
def vkaxMirrorHeIdx? (sh : VkabShellModel) (h : Nat) : Option Nat :=
  if h < sh.hdr.nHes then
    let lid := (sh.hes.getD h default).loopId
    if lid < sh.hdr.nLoops then
      let lp := sh.loops.getD lid default
      if 0 < lp.heCnt ∧ lp.heStart ≤ sh.hdr.nHes ∧ lp.heCnt ≤ sh.hdr.nHes - lp.heStart ∧
         lp.heStart ≤ h ∧ h < lp.heStart + lp.heCnt then
        some (lp.heStart + (lp.heStart + lp.heCnt - 1 - h))
      else none
    else none
  else none

/-- Exact transformed STEP edge (`frame` transformed for `LINE`/`CIRCLE`/`ELLIPSE`,
`hePos := π(heNeg)` and `heNeg := π(hePos)` under mirror `detSign = -1`). -/
def vkaxXformStepEdge (mat : VkaxMat3Model) (sh : VkabShellModel) (cs : Int)
    (ed : VkabStepEdgeModel) : VkabStepEdgeModel :=
  let ds := vkaxMatDetSign mat
  let hp := if ds < 0 then (vkaxMirrorHeIdx? sh ed.heNeg).getD 0 else ed.hePos
  let hn := if ds < 0 then (vkaxMirrorHeIdx? sh ed.hePos).getD 0 else ed.heNeg
  let fr :=
    if vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse then
      let axFlip : Int := if ds < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
      let refFlip : Int := if ds < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
      { orig := vkaxXformStepPt mat ed.frame.orig cs
        ax := vkaxXformDir3 mat ed.frame.ax axFlip
        refDir := vkaxXformDir3 mat ed.frame.refDir refFlip }
    else ed.frame
  { ed with hePos := hp, heNeg := hn, frame := fr }

/-- Exact transformed STEP half-edge at output index `i` (under mirror `det = -1`, pulls source
`src = π(i)`, flips `sense`, swaps `next <-> prev`, and remaps `twin`/`next`/`prev` via `π`). -/
def vkaxXformStepHeAt (mat : VkaxMat3Model) (sh : VkabShellModel) (i : Nat) : VkabStepHeModel :=
  if vkaxMatDetSign mat < 0 then
    let src := (vkaxMirrorHeIdx? sh i).getD 0
    let he := sh.hes.getD src default
    { he with
      sense := 1 - he.sense
      twin := (vkaxMirrorHeIdx? sh he.twin).getD 0
      next := (vkaxMirrorHeIdx? sh he.prev).getD 0
      prev := (vkaxMirrorHeIdx? sh he.next).getD 0 }
  else sh.hes.getD i default

/-- Exact transformed `VkabShellModel` produced by `brep_vkax_xform_shell`. -/
def vkaxXformShell (mat : VkaxMat3Model) (sh : VkabShellModel) : VkabShellModel :=
  let ds := vkaxMatDetSign mat
  let cs : Int := (sh.hdr.coordScale : Int)
  { hdr := sh.hdr
    verts := sh.verts.map fun v => { v with pt := vkaxXformStepPt mat v.pt cs }
    surfs := sh.surfs.map (vkaxXformSurf mat)
    ctrlPts := sh.ctrlPts.map fun c => { c with pt := vkaxXformStepPt mat c.pt cs }
    knots := sh.knots
    pcurvePts := (List.range sh.pcurvePts.length).map fun i =>
      let p := sh.pcurvePts.getD i default
      if ds < 0 then
        if vkaxPcurvePtKind sh i = 1 then { p with uS := -p.uS } else { p with vS := -p.vS }
      else p
    pcurves := sh.pcurves
    edges := sh.edges.map (vkaxXformStepEdge mat sh cs)
    hes := (List.range sh.hes.length).map (vkaxXformStepHeAt mat sh)
    loops := sh.loops
    faces := sh.faces
    shells := sh.shells
    solids := sh.solids }

/-- Contiguous `StepExportV3` `EDGE_LOOP` half-edge ordering predicate (`StepV3LoopsTwinsValid`
loop clause: every loop `l` has `he[st + k].next = st + (k + 1) % cnt` and `prev = st + (k - 1)`).
-/
def VkaxShellStepV3LoopsOk (sh : VkabShellModel) : Prop :=
  ∀ (li : Nat) (hli : li < sh.loops.length),
    let lp := sh.loops[li]'hli
    0 < lp.heCnt ∧ lp.heStart + lp.heCnt ≤ sh.hes.length ∧
    ∀ k, k < lp.heCnt →
      let h := lp.heStart + k
      let he := sh.hes.getD h default
      let hNext := lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0)
      let hPrev := lp.heStart + (if k = 0 then lp.heCnt - 1 else k - 1)
      he.loopId = li ∧ he.next = hNext ∧ he.prev = hPrev

/-- Explicit 12-array capacity bundle for `BrepVkabShellBufs` / `BrepVkaxShellMutBufs`. -/
structure VkaxShellCaps where
  vertsCap    : Nat
  surfsCap    : Nat
  ctrlCap     : Nat
  knotsCap    : Nat
  pcurvePtCap : Nat
  pcurvesCap  : Nat
  edgesCap    : Nat
  hesCap      : Nat
  loopsCap    : Nat
  facesCap    : Nat
  shellsCap   : Nat
  solidsCap   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Capacity sufficiency of `caps` for shell header `h`. -/
def VkaxShellCapsOk (h : VkabShellHdrModel) (caps : VkaxShellCaps) : Prop :=
  h.nVerts ≤ caps.vertsCap ∧ h.nSurfs ≤ caps.surfsCap ∧
  h.nCtrlPts ≤ caps.ctrlCap ∧ h.nKnots ≤ caps.knotsCap ∧
  h.nPcurvePts ≤ caps.pcurvePtCap ∧ h.nPcurves ≤ caps.pcurvesCap ∧
  h.nEdges ≤ caps.edgesCap ∧ h.nHes ≤ caps.hesCap ∧
  h.nLoops ≤ caps.loopsCap ∧ h.nFaces ≤ caps.facesCap ∧
  h.nShells ≤ caps.shellsCap ∧ h.nSolids ≤ caps.solidsCap

/-- Header count bounds checked by `brep_vkax_xform_shell`. -/
def VkaxShellHdrOk (sh : VkabShellModel) : Prop :=
  let h := sh.hdr
  0 < h.nVerts ∧ h.nVerts ≤ vkabMaxCount ∧ sh.verts.length = h.nVerts ∧
  0 < h.nSurfs ∧ h.nSurfs ≤ vkabMaxCount ∧ sh.surfs.length = h.nSurfs ∧
  h.nCtrlPts ≤ vkabMaxCount ∧ sh.ctrlPts.length = h.nCtrlPts ∧
  h.nKnots ≤ vkabMaxCount ∧ sh.knots.length = h.nKnots ∧
  h.nPcurvePts ≤ vkabMaxCount ∧ sh.pcurvePts.length = h.nPcurvePts ∧
  h.nPcurves ≤ vkabMaxCount ∧ sh.pcurves.length = h.nPcurves ∧
  0 < h.nEdges ∧ h.nEdges ≤ vkabMaxCount ∧ sh.edges.length = h.nEdges ∧
  0 < h.nHes ∧ h.nHes ≤ vkabMaxCount ∧ sh.hes.length = h.nHes ∧
  0 < h.nLoops ∧ h.nLoops ≤ vkabMaxCount ∧ sh.loops.length = h.nLoops ∧
  0 < h.nFaces ∧ h.nFaces ≤ vkabMaxCount ∧ sh.faces.length = h.nFaces ∧
  0 < h.nShells ∧ h.nShells ≤ vkabMaxCount ∧ sh.shells.length = h.nShells ∧
  0 < h.nSolids ∧ h.nSolids ≤ vkabMaxCount ∧ sh.solids.length = h.nSolids ∧
  1 ≤ h.coordScale ∧ h.coordScale ≤ vkabMaxScaleMul

/-- Exact total-correctness precondition for `brep_vkax_xform_shell`. -/
def VkaxXformShellOk (mat : VkaxMat3Model) (sh : VkabShellModel)
    (inCaps outCaps : VkaxShellCaps) : Prop :=
  VkaxRigidMatOk mat ∧ VkaxShellHdrOk sh ∧
  VkaxShellCapsOk sh.hdr inCaps ∧ VkaxShellCapsOk sh.hdr outCaps ∧
  let ds := vkaxMatDetSign mat
  let cs : Int := (sh.hdr.coordScale : Int)
  (∀ v ∈ sh.verts, VkaxXformStepPtOk mat v.pt cs) ∧
  (∀ s ∈ sh.surfs, VkaxXformSurfOk mat s) ∧
  (∀ c ∈ sh.ctrlPts, VkaxXformStepPtOk mat c.pt cs) ∧
  (ds < 0 → ∀ (i : Nat) (hi : i < sh.pcurvePts.length),
    let pk := vkaxPcurvePtKind sh i
    let p := sh.pcurvePts[i]'hi
    pk < 2 ∧ (if pk = 1 then vkaxInStepCoord p.uS else vkaxInStepCoord p.vS)) ∧
  (∀ ed ∈ sh.edges,
    (ds < 0 → (vkaxMirrorHeIdx? sh ed.heNeg).isSome = true ∧
      (vkaxMirrorHeIdx? sh ed.hePos).isSome = true) ∧
    (vkabCurveLine ≤ ed.curveKind ∧ ed.curveKind ≤ vkabCurveEllipse →
      let axFlip : Int := if ds < 0 ∧ ed.curveKind ≠ vkabCurveLine then -1 else 1
      let refFlip : Int := if ds < 0 ∧ ed.curveKind = vkabCurveLine then -1 else 1
      VkaxXformStepPtOk mat ed.frame.orig cs ∧
      VkaxXformDir3Ok mat ed.frame.ax axFlip ∧
      VkaxXformDir3Ok mat ed.frame.refDir refFlip)) ∧
  (if ds < 0 then
    ∀ (i : Nat), i < sh.hes.length →
      ∃ src, vkaxMirrorHeIdx? sh i = some src ∧
        let he := sh.hes.getD src default
        he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.next).isSome = true
   else ∀ he ∈ sh.hes, he.sense ≤ 1)

/-! ## 4. Function Group 2 Models: General Polyhedral-to-Analytic Promotion -/

/-- Canonical valid `z = 0` plane surface with id `sid`. -/
def vkaxCanonPlaneSurf (sid : Nat) : VkabSurfModel :=
  { surfId := sid, kind := vkabSurfPlane, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0
    vx := 0, vy := 1, vz := 0
    wx := 0, wy := 0, wz := 1
    r1 := 0, r2 := 0 }

/-- Reduced normal `(na, nb, nc) = (a, b, c) / gcd(|a|, |b|, |c|)`. -/
def vkaxReduceNormal (a b c : Int) : Int × Int × Int :=
  let g := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
  (vkaxSDivPos a g, vkaxSDivPos b g, vkaxSDivPos c g)

/-- Exact plane frame construction matching `brep_vkax_build_plane_frame`
(Householder `SO(3)` when Pythagorean & `fs' ≤ 1024`, else right-handed orthogonal `Plane`). -/
def vkaxBuildPlaneFrame (a b c : Int) (sid : Nat) (ox oy oz : Int) : VkabSurfModel :=
  let (na, nb, nc) := vkaxReduceNormal a b c
  let n2 : Nat := (na * na + nb * nb + nc * nc).toNat
  let sr : Nat := vkaxIsqrt n2
  if sr * sr = n2 ∧ sr ≤ vkabFrameScaleMax then
    let si : Int := (sr : Int)
    let pv : Int := if nc < 0 then si - nc else si + nc
    let sp : Int := si * pv
    let u0x := if nc < 0 then sp - na * na else na * na - sp
    let u0y := if nc < 0 then -(na * nb) else na * nb
    let u0z := na * pv
    let v0x := na * nb
    let v0y := nb * nb - sp
    let v0z := if nc < 0 then -(nb * pv) else nb * pv
    let w0x := pv * na
    let w0y := pv * nb
    let w0z := pv * nc
    let g0 := sp.natAbs
    let g1 := Nat.gcd g0 u0x.natAbs
    let g2 := Nat.gcd g1 u0y.natAbs
    let g3 := Nat.gcd g2 u0z.natAbs
    let g4 := Nat.gcd g3 v0x.natAbs
    let g5 := Nat.gcd g4 v0y.natAbs
    let g6 := Nat.gcd g5 v0z.natAbs
    let g7 := Nat.gcd g6 w0x.natAbs
    let g8 := Nat.gcd g7 w0y.natAbs
    let gf := Nat.gcd g8 w0z.natAbs
    let fsCand := sp.natAbs / gf
    if 1 ≤ fsCand ∧ fsCand ≤ vkabFrameScaleMax then
      { surfId := sid, kind := vkabSurfPlane, frameScale := fsCand
        cx := ox, cy := oy, cz := oz
        ux := vkaxSDivPos u0x gf, uy := vkaxSDivPos u0y gf, uz := vkaxSDivPos u0z gf
        vx := vkaxSDivPos v0x gf, vy := vkaxSDivPos v0y gf, vz := vkaxSDivPos v0z gf
        wx := vkaxSDivPos w0x gf, wy := vkaxSDivPos w0y gf, wz := vkaxSDivPos w0z gf
        r1 := 0, r2 := 0 }
    else
      let (u1x, u1y, u1z) := if na ≠ 0 ∨ nb ≠ 0 then (-nb, na, (0 : Int)) else (1, 0, 0)
      let gu := Nat.gcd u1x.natAbs u1y.natAbs
      let ux := if 1 < gu then vkaxSDivPos u1x gu else u1x
      let uy := if 1 < gu then vkaxSDivPos u1y gu else u1y
      let uz := u1z
      let v1x := nb * uz - nc * uy
      let v1y := nc * ux - na * uz
      let v1z := na * uy - nb * ux
      let gv := Nat.gcd v1x.natAbs (Nat.gcd v1y.natAbs v1z.natAbs)
      let vx := if 1 < gv then vkaxSDivPos v1x gv else v1x
      let vy := if 1 < gv then vkaxSDivPos v1y gv else v1y
      let vz := if 1 < gv then vkaxSDivPos v1z gv else v1z
      { surfId := sid, kind := vkabSurfPlane, frameScale := 1
        cx := ox, cy := oy, cz := oz
        ux := ux, uy := uy, uz := uz, vx := vx, vy := vy, vz := vz
        wx := na, wy := nb, wz := nc, r1 := 0, r2 := 0 }
  else
    let (u1x, u1y, u1z) := if na ≠ 0 ∨ nb ≠ 0 then (-nb, na, (0 : Int)) else (1, 0, 0)
    let gu := Nat.gcd u1x.natAbs u1y.natAbs
    let ux := if 1 < gu then vkaxSDivPos u1x gu else u1x
    let uy := if 1 < gu then vkaxSDivPos u1y gu else u1y
    let uz := u1z
    let v1x := nb * uz - nc * uy
    let v1y := nc * ux - na * uz
    let v1z := na * uy - nb * ux
    let gv := Nat.gcd v1x.natAbs (Nat.gcd v1y.natAbs v1z.natAbs)
    let vx := if 1 < gv then vkaxSDivPos v1x gv else v1x
    let vy := if 1 < gv then vkaxSDivPos v1y gv else v1y
    let vz := if 1 < gv then vkaxSDivPos v1z gv else v1z
    { surfId := sid, kind := vkabSurfPlane, frameScale := 1
      cx := ox, cy := oy, cz := oz
      ux := ux, uy := uy, uz := uz, vx := vx, vy := vy, vz := vz
      wx := na, wy := nb, wz := nc, r1 := 0, r2 := 0 }

/-- General `Plane`-valid surface predicate (holds for BOTH Pythagorean AND non-Pythagorean
oblique prism planes; upgrades to full `VkabSurfValid` when Pythagorean & `fs ≤ 1024`). -/
def VkaxPlaneSurfValid (s : VkabSurfModel) (pl : Plane3D) : Prop :=
  s.kind = vkabSurfPlane ∧ 1 ≤ s.frameScale ∧ s.frameScale ≤ vkabFrameScaleMax ∧
  vkabInCoord s.cx ∧ vkabInCoord s.cy ∧ vkabInCoord s.cz ∧
  pl.a * s.cx + pl.b * s.cy + pl.c * s.cz + pl.d = 0 ∧
  (∃ (kNum kDen : Int), 0 < kNum ∧ 0 < kDen ∧
    kDen * s.wx = kNum * pl.a ∧ kDen * s.wy = kNum * pl.b ∧ kDen * s.wz = kNum * pl.c) ∧
  s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
  s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
  s.wx * s.ux + s.wy * s.uy + s.wz * s.uz = 0 ∧
  0 < (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
    (s.ux * s.vy - s.uy * s.vx) * s.wz

/-- Exact axis-intercept origin finder matching `brep_vkax_find_orig_axis`. -/
def vkaxFindOrigAxis? (a b c d : Int) : Option (Int × Int × Int) :=
  let nd := -d
  let andU := nd.natAbs
  if a ≠ 0 ∧ (andU / a.natAbs) * a.natAbs = andU ∧ andU / a.natAbs ≤ vkabCoordBound.toNat then
    let q : Int := (andU / a.natAbs : Nat)
    let ox := if (nd < 0 ∧ 0 < a) ∨ (0 < nd ∧ a < 0) then -q else q
    some (ox, 0, 0)
  else if b ≠ 0 ∧ (andU / b.natAbs) * b.natAbs = andU ∧
      andU / b.natAbs ≤ vkabCoordBound.toNat then
    let q : Int := (andU / b.natAbs : Nat)
    let oy := if (nd < 0 ∧ 0 < b) ∨ (0 < nd ∧ b < 0) then -q else q
    some (0, oy, 0)
  else if c ≠ 0 ∧ (andU / c.natAbs) * c.natAbs = andU ∧
      andU / c.natAbs ≤ vkabCoordBound.toNat then
    let q : Int := (andU / c.natAbs : Nat)
    let oz := if (nd < 0 ∧ 0 < c) ∨ (0 < nd ∧ c < 0) then -q else q
    some (0, 0, oz)
  else none

/-- Scan integer-grid shell vertices (`w = 1`, `|x,y,z| ≤ 16384`) for an on-plane origin. -/
def vkaxScanVertsOrig? (verts : List VkPolyVertModel) (a b c d : Int) :
    Option (Int × Int × Int) :=
  match verts with
  | [] => none
  | v :: rest =>
    if v.w = 1 ∧ -vkabCoordBound ≤ v.x ∧ v.x ≤ vkabCoordBound ∧
       -vkabCoordBound ≤ v.y ∧ v.y ≤ vkabCoordBound ∧
       -vkabCoordBound ≤ v.z ∧ v.z ≤ vkabCoordBound ∧
       a * v.x + b * v.y + c * v.z + d = 0 then
      some (v.x, v.y, v.z)
    else vkaxScanVertsOrig? rest a b c d

/-- Exact on-plane origin finder matching `brep_vkax_find_plane_orig`. -/
def vkaxFindPlaneOrig? (verts : List VkPolyVertModel) (a b c d : Int) :
    Option (Int × Int × Int) :=
  match vkaxScanVertsOrig? verts a b c d with
  | some p => some p
  | none => vkaxFindOrigAxis? a b c d

/-- Single-plane promotability predicate (reduced normal fits in `[-1024, 1024]` and an
exact on-plane origin exists). -/
def VkaxPlanePromotable (verts : List VkPolyVertModel) (pl : Plane3D) : Prop :=
  pl.Bounded ∧
  let (na, nb, nc) := vkaxReduceNormal pl.a pl.b pl.c
  vkabInFrame na ∧ vkabInFrame nb ∧ vkabInFrame nc ∧
  (vkaxFindPlaneOrig? verts pl.a pl.b pl.c pl.d).isSome = true

/-- Exact 4 constant CSG preamble nodes (`H_-, H_+, TRUE = ℝ³, FALSE = ∅`). -/
def vkaxConstCsgNodes : List VkabCsgNodeModel :=
  [ { op := vkabCsgLeaf,  leftIdx := 0, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
  , { op := vkabCsgLeaf,  leftIdx := 0, rightIdx := 1, hasSlab := 0, zLo := 0, zHi := 0 }
  , { op := vkabCsgUnion, leftIdx := 0, rightIdx := 1, hasSlab := 0, zLo := 0, zHi := 0 }
  , { op := vkabCsgComp,  leftIdx := 2, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 } ]

/-- Exact 5 CSG nodes emitted for reverse step `r` (`bidx = n - 1 - r`). -/
def vkaxPromoteBspStepNodes (n r : Nat) (nd : Bsp3DNodeModel) : List VkabCsgNodeModel :=
  let sid := 1 + r
  let base := 4 + 5 * r
  if nd.isLeaf = 1 then
    let cidx := if nd.solid = 1 then 2 else 3
    List.replicate 5
      { op := vkabCsgUnion, leftIdx := cidx, rightIdx := cidx, hasSlab := 0, zLo := 0, zHi := 0 }
  else
    let rneg := 8 + 5 * ((n - 1) - nd.childNeg)
    let rpos := 8 + 5 * ((n - 1) - nd.childPos)
    [ { op := vkabCsgLeaf,  leftIdx := sid,      rightIdx := 0,
        hasSlab := 0, zLo := 0, zHi := 0 }
    , { op := vkabCsgLeaf,  leftIdx := sid,      rightIdx := 1,
        hasSlab := 0, zLo := 0, zHi := 0 }
    , { op := vkabCsgInter, leftIdx := base,     rightIdx := rneg,
        hasSlab := 0, zLo := 0, zHi := 0 }
    , { op := vkabCsgInter, leftIdx := base + 1, rightIdx := rpos,
        hasSlab := 0, zLo := 0, zHi := 0 }
    , { op := vkabCsgUnion, leftIdx := base + 2, rightIdx := base + 3,
        hasSlab := 0, zLo := 0, zHi := 0 } ]

/-- Exact surface emitted for reverse step `r` (`bidx = n - 1 - r`). -/
def vkaxPromoteBspStepSurf (verts : List VkPolyVertModel) (r : Nat) (nd : Bsp3DNodeModel) :
    VkabSurfModel :=
  let sid := 1 + r
  if nd.isLeaf = 1 then vkaxCanonPlaneSurf sid
  else
    let (ox, oy, oz) := (vkaxFindPlaneOrig? verts nd.a nd.b nd.c nd.d).getD (0, 0, 0)
    vkaxBuildPlaneFrame nd.a nd.b nd.c sid ox oy oz

/-- Exact `VkabSolidDescModel` produced by `brep_vkax_promote_poly_to_csg`. -/
def vkaxPromotePolyToCsg (verts : List VkPolyVertModel) (bspNodes : List Bsp3DNodeModel) :
    VkabSolidDescModel :=
  let n := bspNodes.length
  let surfs := vkaxCanonPlaneSurf 0 ::
    (List.range n).map fun r =>
      vkaxPromoteBspStepSurf verts r (bspNodes.getD (n - 1 - r) default)
  let nodes := vkaxConstCsgNodes ++
    (List.range n).flatMap fun r =>
      vkaxPromoteBspStepNodes n r (bspNodes.getD (n - 1 - r) default)
  { surfs := surfs, nodes := nodes }

/-- Exact total-correctness precondition for `brep_vkax_promote_poly_to_csg`. -/
def VkaxPromoteCsgOk (verts : List VkPolyVertModel) (bspNodes : List Bsp3DNodeModel)
    (gridDen surfsCap nodesCap : Nat) : Prop :=
  Bsp3DFlatWf bspNodes ∧ bspNodes.length ≤ vkaxMaxBspNodes ∧
  1 ≤ gridDen ∧ gridDen ≤ vkabMaxScaleMul ∧
  verts.length ≤ vkabMaxCount ∧
  1 + bspNodes.length ≤ surfsCap ∧ 4 + 5 * bspNodes.length ≤ nodesCap ∧
  (∀ (i : Nat) (hi : i < bspNodes.length),
    let nd := bspNodes[i]'hi
    nd.isLeaf = 0 → VkaxPlanePromotable verts nd.plane)

/-- Canonical `LINE` edge list emitted by `brep_vkax_promote_poly_edges` (in increasing `h < twin`
order). -/
def vkaxPromotePolyEdgesAux (verts : List VkPolyVertModel) (sd : Int) (hes : List VkPolyHeModel) :
    Nat → Nat → List VkabStepEdgeModel
  | 0, _ => []
  | rem + 1, ne =>
    let h := hes.length - (rem + 1)
    let he := hes.getD h default
    if h < he.twin then
      let v0 := verts.getD he.v0 default
      let v1 := verts.getD he.v1 default
      let dx0 := v1.x - v0.x
      let dy0 := v1.y - v0.y
      let dz0 := v1.z - v0.z
      let g := Nat.gcd dx0.natAbs (Nat.gcd dy0.natAbs dz0.natAbs)
      let dx := if 1 < g then vkaxSDivPos dx0 g else dx0
      let dy := if 1 < g then vkaxSDivPos dy0 g else dy0
      let dz := if 1 < g then vkaxSDivPos dz0 g else dz0
      let (rx, ry, rz) := if dx ≠ 0 ∨ dy ≠ 0 then (-dy, dx, (0 : Int)) else (1, 0, 0)
      let ed : VkabStepEdgeModel :=
        { geomEdgeId := ne, curveKind := vkabCurveLine, vStart := he.v0, vEnd := he.v1
          hePos := h, heNeg := he.twin
          bsDeg := 0, bsCtrlSt := 0, bsCtrlCnt := 0, bsKnotSt := 0, bsKnotCnt := 0
          pcStart := 0, pcCnt := 0
          frame :=
            { orig := { xS := v0.x * sd, yS := v0.y * sd, zS := v0.z * sd }
              ax := { xS := dx, yS := dy, zS := dz }
              refDir := { xS := rx, yS := ry, zS := rz } }
          param0S := 1, param1S := 0 }
      ed :: vkaxPromotePolyEdgesAux verts sd hes rem (ne + 1)
    else vkaxPromotePolyEdgesAux verts sd hes rem ne

/-- Edge ID assigned to half-edge `h` (rank of `min(h, twin(h))` among all `k < twin(k)`). -/
def vkaxPromoteHeEdgeId (hes : List VkPolyHeModel) (h : Nat) : Nat :=
  let key := Nat.min h (hes.getD h default).twin
  ((List.range key).filter fun k => k < (hes.getD k default).twin).length

/-- Exact `VkabShellModel` produced by `brep_vkax_promote_poly_shell`. -/
def vkaxPromotePolyShell (sh : VkPolyShellModel) : VkabShellModel :=
  let sd := sh.hdr.scaleDen
  let nv := sh.hdr.nVerts
  let nsu := sh.hdr.nSurfs
  let nf := sh.hdr.nFaces
  let nl := sh.hdr.nLoops
  let nhe := sh.hdr.nHes
  let ne := nhe / 2
  { hdr :=
      { nVerts := nv, nSurfs := nsu, nCtrlPts := 0, nKnots := 0
        nPcurvePts := 0, nPcurves := 0, nEdges := ne, nHes := nhe
        nLoops := nl, nFaces := nf, nShells := 1, nSolids := 1
        coordScale := sd.toNat, flags := 0 }
    verts := (List.range nv).map fun i =>
      let v := sh.verts.getD i default
      { geomVertId := i, pt := { xS := v.x * sd, yS := v.y * sd, zS := v.z * sd } }
    surfs := (List.range nsu).map fun i =>
      let sf := sh.surfs.getD i default
      let pl := sf.toPlane3D
      let (ox, oy, oz) := (vkaxFindPlaneOrig? sh.verts pl.a pl.b pl.c pl.d).getD (0, 0, 0)
      vkaxBuildPlaneFrame pl.a pl.b pl.c i ox oy oz
    ctrlPts := []
    knots := []
    pcurvePts := []
    pcurves := []
    edges := vkaxPromotePolyEdgesAux sh.verts sd sh.hes sh.hes.length 0
    hes := (List.range nhe).map fun h =>
      let he := sh.hes.getD h default
      { geomEdgeId := vkaxPromoteHeEdgeId sh.hes h
        sense := if h < he.twin then 1 else 0
        loopId := he.loopId, twin := he.twin, next := he.next, prev := he.prev
        shellId := 0 }
    loops := sh.loops.map fun lp =>
      { heStart := lp.firstHe, heCnt := lp.nHes, isOuter := 1 - lp.isHole, faceId := lp.faceId }
    faces := (List.range nf).map fun f =>
      let fc := sh.faces.getD f default
      { faceId := f, shellId := 0, surfId := fc.surfId, orient := 1
        loopStart := fc.firstLoop, loopCnt := fc.nLoops, coneROrigS := 0, coneSemiS := 0 }
    shells := [{ shellId := 0, solidId := 0, isVoid := 0, faceStart := 0, faceCnt := nf }]
    solids := [{ solidId := 0, shellStart := 0, shellCnt := 1 }] }

/-- Exact total-correctness precondition for `brep_vkax_promote_poly_shell`. -/
def VkaxPromoteShellOk (sh : VkPolyShellModel) (heScratchCap : Nat)
    (outCaps : VkaxShellCaps) : Prop :=
  VkPolyPlanarGridShellWf sh ∧
  sh.hdr.nVerts ≤ vkabMaxCount ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
  sh.hdr.nFaces ≤ vkabMaxCount ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
  sh.hdr.nHes ≤ vkabMaxCount ∧ sh.hdr.nHes % 2 = 0 ∧
  sh.hdr.scaleDen ≤ (vkabMaxScaleMul : Int) ∧
  sh.hdr.nHes ≤ heScratchCap ∧
  VkaxShellCapsOk (vkaxPromotePolyShell sh).hdr outCaps ∧
  (∀ v ∈ sh.verts, vkabInCoord v.x ∧ vkabInCoord v.y ∧ vkabInCoord v.z) ∧
  (∀ sf ∈ sh.surfs, sf.kind = vkPolySurfPlane ∧ VkaxPlanePromotable sh.verts sf.toPlane3D) ∧
  (∀ he ∈ sh.hes,
    let v0 := sh.verts.getD he.v0 default
    let v1 := sh.verts.getD he.v1 default
    v1.x ≠ v0.x ∨ v1.y ≠ v0.y ∨ v1.z ≠ v0.z) ∧
  (∀ (l : Nat) (hl : l < sh.loops.length),
    let lp := sh.loops[l]'hl
    lp.firstHe = (sh.loops.take l).foldl (fun a x => a + x.nHes) 0 ∧
    ∀ k, k < lp.nHes →
      let cur := vkPolyHeWalk sh.hes lp.firstHe k
      lp.firstHe ≤ cur ∧ cur < lp.firstHe + lp.nHes) ∧
  (∀ (f : Nat) (hf : f < sh.faces.length),
    let fc := sh.faces[f]'hf
    fc.firstLoop = (sh.faces.take f).foldl (fun a x => a + x.nLoops) 0 ∧
    ∀ k, 1 ≤ k → k < fc.nLoops →
      (sh.loops.getD (fc.firstLoop + k) default).isHole = 1)

end

end LeanQbe.T.Examples.BRep.Ref
