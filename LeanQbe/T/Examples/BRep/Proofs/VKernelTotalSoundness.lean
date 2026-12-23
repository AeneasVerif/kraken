/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi
public import LeanQbe.T.Examples.BRep.Ref.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Spec.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiMath
import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdMath
import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Unit
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolUnit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Flagship End-to-End Soundness & Conditional Totality for Verified 3D Curved Analytic Booleans
  (`BRep/Proofs/VKernelTotalSoundness.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` `admit`, `0` ISA imports, `0` `Flint.Proofs.RealGrind`,
`0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`) flagship end-to-end theorems compositionally
bundling all six verified layers (`V2 → V3 → T2a/T2b → V4a → V4b`) of the curved analytic B-Rep
Boolean kernel (with explicit `V4a → V4b` packing bridge in `vkab_pack_to_stepv3_scene_valid`):
* **Stage V2 (`VKernelAlgMath`)**: Sturm real-root isolation & algebraic real comparison;
* **Stage V3 (`VKernelCurvedSsiMath`)**: exact rational chart parametrization across all `5`
  analytic surfaces, cleared bivariate SSI implicit curve exactness across all `25` ordered
  surface pairs, and 2D UV trim `Dcel2DAllOk` + Euler–Poincaré;
* **Track T2a (`QuadricCsgProdMath`)**: Fast-Path 3-cell `Set3` regularized Boolean semantics,
  internal wall cancellation, and cellular pairing watertightness;
* **Track T2b (`AnalyticTotalMath`)**: Total Collins CAD Escalation (`jet_ord <= 8`), zero-measure
  artifact elimination, `2k`-sheet non-manifold pinch twin involution, and `d >= 3` triple-surface
  vertex-star link balance (`∂(∂C) = 0`);
* **Stage V4a (`VKernelAnalyticBoolMath`, `VKernelAnalyticBoolWp`, `VKernelAnalyticBoolUnit`)**:
  closed `26`-function `ModuleOk`, exact `5`-surface zero-`sqrt` implicit sign, Fast-Path vs CAD
  escalation dispatch, persistent `TopoName` uniqueness & `DIFF`/`WR5` flip parity, watertight
  shell certification, and `StepExportV3` face/shell packing;
* **Stage V4b (`StepExportV3Math`, `StepExportV3Wp`, `StepExportV3Unit`)**: closed `33`-function
  `ModuleOk`, `StepV3SceneValid` bridge from `VkabShellWatertight`, and end-to-end AP214 Ed.3 /
  AP242 curved & hollow (`BREP_WITH_VOIDS`, AIC 514 `WR5`) STEP byte-stream soundness!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure `V4a → V4b` Packing Map (`vkabShellToStepV3Scene`) & Contiguous Partition Helpers -/

@[expose] public def vkabVec3ToStepV3 (v : VkabStepVec3Model) : StepV3Vec3Model :=
  ⟨v.xS, v.yS, v.zS⟩

@[expose] public def vkabFrameToStepV3 (fr : VkabStepFrameModel) : StepV3FrameModel :=
  ⟨vkabVec3ToStepV3 fr.orig, vkabVec3ToStepV3 fr.ax, vkabVec3ToStepV3 fr.refDir⟩

@[expose] public def vkabVertToStepV3 (v : VkabStepVertModel) : StepV3VertModel :=
  ⟨v.geomVertId, vkabVec3ToStepV3 v.pt⟩

@[expose] public def vkabCtrlPtToStepV3 (c : VkabStepCtrlPtModel) : StepV3CtrlPtModel :=
  ⟨vkabVec3ToStepV3 c.pt, c.wS⟩

@[expose] public def vkabKnotToStepV3 (k : VkabStepKnotModel) : StepV3KnotModel :=
  ⟨k.uS, k.mult⟩

@[expose] public def vkabPt2ToStepV3 (p : VkabStepPt2Model) : StepV3Pt2Model :=
  ⟨p.uS, p.vS⟩

@[expose] public def vkabPcurveToStepV3 (p : VkabStepPcurveModel) : StepV3PcurveModel :=
  ⟨p.faceId, p.deg, p.ptStart, p.ptCnt, p.knotStart, p.knotCnt⟩

@[expose] public def vkabEdgeToStepV3 (e : VkabStepEdgeModel) : StepV3EdgeModel :=
  ⟨e.geomEdgeId, e.curveKind, e.vStart, e.vEnd, e.hePos, e.heNeg,
   e.bsDeg, e.bsCtrlSt, e.bsCtrlCnt, e.bsKnotSt, e.bsKnotCnt,
   e.pcStart, e.pcCnt, vkabFrameToStepV3 e.frame, e.param0S, e.param1S⟩

@[expose] public def vkabHeToStepV3 (h : VkabStepHeModel) : StepV3HeModel :=
  ⟨h.geomEdgeId, h.sense, h.loopId, h.twin, h.next, h.prev, h.shellId⟩

@[expose] public def vkabLoopToStepV3 (l : VkabStepLoopModel) : StepV3LoopModel :=
  ⟨l.heStart, l.heCnt, l.isOuter, l.faceId⟩

@[expose] public def vkabFaceToStepV3 (sh : VkabShellModel) (fi : Nat) : StepV3FaceModel :=
  let sf := sh.faces.getD fi default
  let su := sh.surfs.getD sf.surfId default
  let df := vkabPackStepV3Face fi sf su (sh.hdr.coordScale : Int)
  ⟨df.faceId, df.shellId, df.surfKind, df.orient, df.loopStart, df.loopCnt,
   vkabFrameToStepV3 df.frame, df.rMajorS, df.rMinorS⟩

@[expose] public def vkabShellRecToStepV3 (s : VkabStepShellModel) : StepV3ShellModel :=
  ⟨s.shellId, s.solidId, s.isVoid, s.faceStart, s.faceCnt⟩

@[expose] public def vkabSolidToStepV3 (s : VkabStepSolidModel) : StepV3SolidModel :=
  ⟨s.solidId, s.shellStart, s.shellCnt⟩

/-- Exact pure mirror of `brep_vkab_pack_step_v3_geom` + `brep_vkab_pack_step_v3_desc`: packs a
verified `VkabShellModel` and `stepFlags` into a Stage V4b `StepV3SceneModel`. -/
@[expose] public def vkabShellToStepV3Scene (sh : VkabShellModel) (stepFlags : Nat) :
    StepV3SceneModel :=
  { verts := sh.verts.map vkabVertToStepV3
    ctrlPts := sh.ctrlPts.map vkabCtrlPtToStepV3
    knots := sh.knots.map vkabKnotToStepV3
    pcurvePts := sh.pcurvePts.map vkabPt2ToStepV3
    pcurves := sh.pcurves.map vkabPcurveToStepV3
    edges := sh.edges.map vkabEdgeToStepV3
    hes := sh.hes.map vkabHeToStepV3
    loops := sh.loops.map vkabLoopToStepV3
    faces := (List.range sh.faces.length).map (vkabFaceToStepV3 sh)
    shells := sh.shells.map vkabShellRecToStepV3
    solids := sh.solids.map vkabSolidToStepV3
    flags := stepFlags }

/-- Geometric curve/pcurve/cone/canonical-loop readiness side-conditions linking a packed
`VkabShellModel` to `StepExportV3` (topological counts, analytic face frames/radii, shell/solid
partitions, `WR5` voids, loop closure, and twin involution are derived from
`VkabShellWatertight`). -/
@[expose] public def VkabShellStepGeomReady (sh : VkabShellModel) (stepFlags : Nat) : Prop :=
  let sc := vkabShellToStepV3Scene sh stepFlags
  (∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i) ∧
  (∀ (e : Nat) (he : e < sc.edges.length), StepV3EdgeGeomValid sc e (sc.edges[e]'he)) ∧
  (∀ (p : Nat) (hp : p < sc.pcurves.length), StepV3PcurveGeomValid sc (sc.pcurves[p]'hp)) ∧
  (∀ (f : Nat) (hf : f < sh.faces.length),
    let sf := sh.faces[f]'hf
    let su := sh.surfs.getD sf.surfId default
    su.kind = vkabSurfCone → 0 < sf.coneSemiS ∧ sf.coneSemiS ≤ stepV3ConeMaxAng stepFlags) ∧
  (∀ (l : Nat) (hl : l < sh.loops.length),
    let lp := sh.loops[l]'hl
    ∀ k, k < lp.heCnt →
      let he := sh.hes.getD (lp.heStart + k) default
      he.next = lp.heStart + (if k + 1 < lp.heCnt then k + 1 else 0) ∧
      he.prev = lp.heStart + (if k = 0 then lp.heCnt - 1 else k - 1))

private theorem vkab_foldl_add_take_step {α : Type} (xs : List α) (w : α → Nat)
    {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).foldl (fun a x => a + w x) 0 =
      (xs.take k).foldl (fun a x => a + w x) 0 + w (xs[k]'hk) := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl

private theorem vkab_partition_owner {α : Type} (xs : List α) (st cnt : α → Nat) (total : Nat)
    (hTot : xs.foldl (fun a x => a + cnt x) 0 = total)
    (hSt : ∀ (i : Nat) (hi : i < xs.length),
      st (xs[i]'hi) = (xs.take i).foldl (fun a x => a + cnt x) 0) :
    ∀ idx, idx < total →
      ∃ (i : Nat) (hi : i < xs.length) (k : Nat),
        k < cnt (xs[i]'hi) ∧ st (xs[i]'hi) + k = idx := by
  have hAux : ∀ m (hm : m ≤ xs.length) idx,
      idx < (xs.take m).foldl (fun a x => a + cnt x) 0 →
      ∃ (i : Nat) (hi : i < xs.length) (k : Nat),
        k < cnt (xs[i]'hi) ∧ st (xs[i]'hi) + k = idx := by
    intro m; induction m with
    | zero => intro _ idx hlt; simp at hlt
    | succ m ih =>
      intro hm idx hlt
      have hmLt : m < xs.length := by omega
      rw [vkab_foldl_add_take_step xs cnt hmLt] at hlt
      by_cases hprev : idx < (xs.take m).foldl (fun a x => a + cnt x) 0
      · exact ih (by omega) idx hprev
      · refine ⟨m, hmLt, idx - (xs.take m).foldl (fun a x => a + cnt x) 0, by omega, ?_⟩
        rw [hSt m hmLt]; omega
  intro idx hidx
  have hlen : (xs.take xs.length).foldl (fun a x => a + cnt x) 0 = total := by
    rw [List.take_length]; exact hTot
  exact hAux xs.length (Nat.le_refl _) idx (by omega)

private theorem vkab_getD_map_eq {α β : Type} [Inhabited α] [Inhabited β]
    (xs : List α) (f : α → β) {i : Nat} (hi : i < xs.length) :
    (xs.map f).getD i default = f (xs.getD i default) := by
  have hi' : i < (xs.map f).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

private theorem vkab_sum_solids_eq (xs : List VkabStepSolidModel) (k : Nat) (hk : k ≤ xs.length) :
    stepV3SumSolidShells (xs.map vkabSolidToStepV3) k =
      (xs.take k).foldl (fun a x => a + x.shellCnt) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < xs.length := by omega
    rw [stepV3SumSolidShells, ih (by omega), vkab_foldl_add_take_step xs (·.shellCnt) hkLt,
        vkab_getD_map_eq xs vkabSolidToStepV3 hkLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl

private theorem vkab_sum_shells_eq (xs : List VkabStepShellModel) (k : Nat) (hk : k ≤ xs.length) :
    stepV3SumShellFaces (xs.map vkabShellRecToStepV3) k =
      (xs.take k).foldl (fun a x => a + x.faceCnt) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < xs.length := by omega
    rw [stepV3SumShellFaces, ih (by omega), vkab_foldl_add_take_step xs (·.faceCnt) hkLt,
        vkab_getD_map_eq xs vkabShellRecToStepV3 hkLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl

private theorem vkab_sum_faces_eq (sh : VkabShellModel) (k : Nat) (hk : k ≤ sh.faces.length) :
    stepV3SumFaceLoops ((List.range sh.faces.length).map (vkabFaceToStepV3 sh)) k =
      (sh.faces.take k).foldl (fun a x => a + x.loopCnt) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < sh.faces.length := by omega
    have hkR : k < ((List.range sh.faces.length).map (vkabFaceToStepV3 sh)).length := by
      simp [hkLt]
    rw [stepV3SumFaceLoops, ih (by omega), vkab_foldl_add_take_step sh.faces (·.loopCnt) hkLt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkR, Option.getD_some,
        List.getElem_map, List.getElem_range]
    simp only [vkabFaceToStepV3, vkabPackStepV3Face]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl

private theorem vkab_sum_loops_eq (xs : List VkabStepLoopModel) (k : Nat) (hk : k ≤ xs.length) :
    stepV3SumLoopHes (xs.map vkabLoopToStepV3) k =
      (xs.take k).foldl (fun a x => a + x.heCnt) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < xs.length := by omega
    rw [stepV3SumLoopHes, ih (by omega), vkab_foldl_add_take_step xs (·.heCnt) hkLt,
        vkab_getD_map_eq xs vkabLoopToStepV3 hkLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]; rfl

private theorem vkab_walk_he_canon {hes : List VkabStepHeModel} {st cnt : Nat}
    (hCanon : ∀ k, k < cnt →
      (hes.getD (st + k) default).next = st + (if k + 1 < cnt then k + 1 else 0)) :
    ∀ k, k < cnt → vkabWalkHeNext hes st k = st + k := by
  intro k; induction k with
  | zero => intro _; simp [vkabWalkHeNext]
  | succ k ih =>
    intro hk
    rw [vkabWalkHeNext, ih (by omega), hCanon k (by omega)]
    simp [hk]

private theorem vkab_ax2_to_stepV3 {fr : VkabStepFrameModel} (h : VkabStepAx2Valid fr) :
    StepV3FrameValid (vkabFrameToStepV3 fr) := h

private theorem vkab_face_surf_valid_bridge {fi cs flags : Nat}
    {sf : VkabFaceModel} {su : VkabSurfModel}
    (hSu : VkabSurfValid su) (hCs : 1 ≤ cs ∧ cs ≤ vkabMaxScaleMul)
    (hCone : su.kind = vkabSurfCone → 0 < sf.coneSemiS ∧ sf.coneSemiS ≤ stepV3ConeMaxAng flags) :
    let df := vkabPackStepV3Face fi sf su (cs : Int)
    StepV3FaceSurfValid flags
      ⟨df.faceId, df.shellId, df.surfKind, df.orient, df.loopStart, df.loopCnt,
       vkabFrameToStepV3 df.frame, df.rMajorS, df.rMinorS⟩ := by
  have hPack := vkab_pack_step_v3_face_valid (fi := fi) (cs := cs)
    (coneMax := stepV3ConeMaxAng flags) hSu hCs hCone
  obtain ⟨hAx, hPl, hCy, hSp, hCo, hTo⟩ := hPack
  have hkLe : su.kind ≤ 4 := hSu.2.1
  refine ⟨vkab_ax2_to_stepV3 hAx, ?_⟩
  rcases (by omega : su.kind = 0 ∨ su.kind = 1 ∨ su.kind = 2 ∨ su.kind = 3 ∨ su.kind = 4) with
    h0 | h1 | h2 | h3 | h4
  · exact Or.inl (hPl h0)
  · exact Or.inr (Or.inl (hCy h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hCo h2))))
  · exact Or.inr (Or.inr (Or.inl (hSp h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hTo h4))))

/-! ## 2. Exact `V4a → V4b` Packing Validity & STEP v3 Soundness Bridge -/

/-- **Bridge Theorem (`V4a → V4b`)**: Every watertight `VkabShellModel` (`VkabShellWatertight sh`)
with valid `stepFlags ≤ 3` and curve/pcurve/cone/canonical-loop readiness (`VkabShellStepGeomReady`)
packs via `vkabShellToStepV3Scene` into a provably `StepV3SceneValid` Stage V4b scene! -/
public theorem vkab_pack_to_stepv3_scene_valid {sh : VkabShellModel} {stepFlags : Nat}
    (hWt : VkabShellWatertight sh) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hGeom : VkabShellStepGeomReady sh stepFlags) :
    StepV3SceneValid (vkabShellToStepV3Scene sh stepFlags) := by
  obtain ⟨hLoops, hSurfs, hEds, hHes⟩ := hWt
  obtain ⟨hvPos, hvMax, hvLen, hsPos, hsMax, hsLen, hcMax, hcLen, hkMax, hkLen,
    hp2Max, hp2Len, hpcMax, hpcLen, hePos, heMax, heLen, hhPos, hhMax, hh2e, hhLen,
    hlPos, hlMax, hlLen, hfPos, hfMax, hfLen, hshPos, hshMax, hshLen, hsoPos, hsoMax, hsoLen,
    hCs1, hCsMax, hSumSol, hSumSh, hSumFc, hSumLp, hSols, hShs, hFcs, hLps⟩ := hLoops
  obtain ⟨hVertId, hEdGeom, hPcGeom, hConeOk, hCanon⟩ := hGeom
  have hMaxLe : vkabMaxCount ≤ stepV3MaxCount := by decide
  have hCounts : StepV3CountsValid (vkabShellToStepV3Scene sh stepFlags) := by
    refine ⟨hFl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> simp [vkabShellToStepV3Scene] <;> omega
  have hVE : StepV3VertsEdgesValid (vkabShellToStepV3Scene sh stepFlags) := by
    refine ⟨hCounts, fun i hi => ?_, hEdGeom, hPcGeom⟩
    have hi' : i < sh.verts.length := by simpa [vkabShellToStepV3Scene] using hi
    simpa [vkabShellToStepV3Scene, vkabVertToStepV3] using hVertId i hi'
  have hFaceShLt : ∀ f, f < sh.faces.length →
      (sh.faces.getD f default).shellId < sh.shells.length := by
    intro f hf
    obtain ⟨si, hsi, k, hk, hEq⟩ := vkab_partition_owner sh.shells (·.faceStart) (·.faceCnt)
      sh.hdr.nFaces hSumSh (fun i hi => (hShs i hi).2.2.1) f (by omega)
    rw [← hEq, (hShs si hsi).2.2.2.2 k hk]; exact hsi
  have hShSolLt : ∀ si, si < sh.shells.length →
      (sh.shells.getD si default).solidId < sh.solids.length := by
    intro si hsi
    obtain ⟨so, hso, k, hk, hEq⟩ := vkab_partition_owner sh.solids (·.shellStart) (·.shellCnt)
      sh.hdr.nShells hSumSol (fun i hi => (hSols i hi).2.2.1) si (by omega)
    rw [← hEq]
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.add_zero, (hSols so hso).2.2.2.2.1]; exact hso
    · rw [((hSols so hso).2.2.2.2.2.2 k (by omega) hk).1]; exact hso
  have hLpOuter : ∀ li, li < sh.loops.length → (sh.loops.getD li default).isOuter ≤ 1 := by
    intro li hli
    obtain ⟨fi, hfi, k, hk, hEq⟩ := vkab_partition_owner sh.faces (·.loopStart) (·.loopCnt)
      sh.hdr.nLoops hSumFc (fun i hi => (hFcs i hi).2.2.2.2.1) li (by omega)
    rw [← hEq]; exact ((hFcs fi hfi).2.2.2.2.2.2.2 k hk).2
  have hHeOwn : ∀ hi, hi < sh.hes.length →
      (sh.hes.getD hi default).loopId < sh.loops.length ∧
      (sh.hes.getD hi default).shellId < sh.shells.length := by
    intro hi hhi
    obtain ⟨li, hli, k, hk, hEq⟩ := vkab_partition_owner sh.loops (·.heStart) (·.heCnt)
      sh.hdr.nHes hSumLp (fun i hi' => (hLps i hi').2.1) hi (by omega)
    have hWalk := vkab_walk_he_canon (fun j hj => (hCanon li hli j hj).1) k hk
    have hCur := (hLps li hli).2.2.2.2.2 k hk
    rw [hWalk, hEq] at hCur
    refine ⟨by rw [hCur.2.2.2.2.2.1]; exact hli, ?_⟩
    rw [hCur.2.2.2.2.2.2.1]
    exact hFaceShLt _ (by have := (hLps li hli).2.2.2.1; omega)
  have hFS : StepV3FacesShellsValid (vkabShellToStepV3Scene sh stepFlags) := by
    refine ⟨hVE, fun f hf => ?_, fun si hsi => ?_, ?_, fun sol hsol => ?_, ?_⟩
    · have hf' : f < sh.faces.length := by simpa [vkabShellToStepV3Scene] using hf
      have hF := hFcs f hf'
      have hDf : sh.faces.getD f default = sh.faces[f]'hf' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf']; rfl
      have hSuLt : (sh.faces[f]'hf').surfId < sh.surfs.length := by omega
      have hSuD : sh.surfs.getD (sh.faces[f]'hf').surfId default =
          sh.surfs[(sh.faces[f]'hf').surfId]'hSuLt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSuLt]; rfl
      have hSuV : VkabSurfValid (sh.surfs.getD (sh.faces[f]'hf').surfId default) := by
        rw [hSuD]; exact hSurfs _ (List.getElem_mem hSuLt)
      have hShF := hFaceShLt f hf'; rw [hDf] at hShF
      simp only [vkabShellToStepV3Scene, List.getElem_map, List.getElem_range, List.length_map,
        vkabFaceToStepV3, hDf]
      refine ⟨rfl, hShF, hF.2.2.1, hF.2.2.2.1, ?_, ?_⟩
      · simp only [vkabPackStepV3Face]; omega
      · exact vkab_face_surf_valid_bridge hSuV ⟨hCs1, hCsMax⟩ (hConeOk f hf')
    · have hsi' : si < sh.shells.length := by simpa [vkabShellToStepV3Scene] using hsi
      have hS := hShs si hsi'
      have hDs : sh.shells.getD si default = sh.shells[si]'hsi' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi']; rfl
      have hSolS := hShSolLt si hsi'; rw [hDs] at hSolS
      have hIsV : (sh.shells[si]'hsi').isVoid ≤ 1 := by
        obtain ⟨so, hso, k, hk, hEq⟩ := vkab_partition_owner sh.solids (·.shellStart) (·.shellCnt)
          sh.hdr.nShells hSumSol (fun i hi => (hSols i hi).2.2.1) si (by omega)
        rw [← hDs, ← hEq]
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.add_zero, (hSols so hso).2.2.2.2.2.1]; omega
        · rw [((hSols so hso).2.2.2.2.2.2 k (by omega) hk).2]; omega
      simp only [vkabShellToStepV3Scene, List.getElem_map, List.length_map, List.length_range,
        vkabShellRecToStepV3]
      refine ⟨hS.1, hSolS, hIsV, hS.2.1, ?_, by omega, fun k hk => ?_⟩
      · rw [vkab_sum_shells_eq sh.shells si (Nat.le_of_lt hsi')]; exact hS.2.2.1
      · have hfk : (sh.shells[si]'hsi').faceStart + k < sh.faces.length := by omega
        have hfkR : (sh.shells[si]'hsi').faceStart + k <
            ((List.range sh.faces.length).map (vkabFaceToStepV3 sh)).length := by simp [hfk]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfkR, Option.getD_some,
            List.getElem_map, List.getElem_range]
        simpa [vkabFaceToStepV3, vkabPackStepV3Face] using hS.2.2.2.2 k hk
    · simp only [vkabShellToStepV3Scene, List.length_map, List.length_range]
      rw [vkab_sum_shells_eq sh.shells sh.shells.length (Nat.le_refl _), List.take_length, hSumSh]
      omega
    · have hsol' : sol < sh.solids.length := by simpa [vkabShellToStepV3Scene] using hsol
      have hSo := hSols sol hsol'
      simp only [vkabShellToStepV3Scene, List.getElem_map, List.length_map, vkabSolidToStepV3]
      refine ⟨hSo.1, hSo.2.1, ?_, by omega, ?_, ?_, fun k hk1 hk2 => ?_⟩
      · rw [vkab_sum_solids_eq sh.solids sol (Nat.le_of_lt hsol')]; exact hSo.2.2.1
      · rw [vkab_getD_map_eq sh.shells vkabShellRecToStepV3 (by omega)]; exact hSo.2.2.2.2.1
      · rw [vkab_getD_map_eq sh.shells vkabShellRecToStepV3 (by omega)]; exact hSo.2.2.2.2.2.1
      · rw [vkab_getD_map_eq sh.shells vkabShellRecToStepV3 (by omega)]
        exact hSo.2.2.2.2.2.2 k hk1 hk2
    · simp only [vkabShellToStepV3Scene, List.length_map]
      rw [vkab_sum_solids_eq sh.solids sh.solids.length (Nat.le_refl _), List.take_length, hSumSol]
      omega
  refine ⟨hFS, fun f hf => ?_, ?_, fun l hl => ?_, ?_, fun e he => ?_, fun h hh => ?_⟩
  · have hf' : f < sh.faces.length := by simpa [vkabShellToStepV3Scene] using hf
    have hF := hFcs f hf'
    have hDf : sh.faces.getD f default = sh.faces[f]'hf' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf']; rfl
    simp only [vkabShellToStepV3Scene, List.getElem_map, List.getElem_range, vkabFaceToStepV3,
      vkabPackStepV3Face, hDf]
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · rw [vkab_sum_faces_eq sh f (Nat.le_of_lt hf')]; exact hF.2.2.2.2.1
    · rw [vkab_getD_map_eq sh.loops vkabLoopToStepV3 (by omega)]; exact hF.2.2.2.2.2.2.2 k hk
    · have hFilt : (List.range (sh.faces[f]'hf').loopCnt).filter (fun k =>
          ((sh.loops.map vkabLoopToStepV3).getD ((sh.faces[f]'hf').loopStart + k) default).isOuter
            == 1) =
        (List.range (sh.faces[f]'hf').loopCnt).filter (fun k =>
          (sh.loops.getD ((sh.faces[f]'hf').loopStart + k) default).isOuter == 1) := by
        apply List.filter_congr; intro k hk
        have hkLt : k < (sh.faces[f]'hf').loopCnt := List.mem_range.mp hk
        rw [vkab_getD_map_eq sh.loops vkabLoopToStepV3 (by omega)]; rfl
      rw [hFilt]; exact hF.2.2.2.2.2.2.1
  · simp only [vkabShellToStepV3Scene, List.length_map, List.length_range]
    rw [vkab_sum_faces_eq sh sh.faces.length (Nat.le_refl _), List.take_length, hSumFc]; omega
  · have hl' : l < sh.loops.length := by simpa [vkabShellToStepV3Scene] using hl
    have hL := hLps l hl'
    have hDl : sh.loops.getD l default = sh.loops[l]'hl' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
    have hOutL := hLpOuter l hl'; rw [hDl] at hOutL
    simp only [vkabShellToStepV3Scene, List.getElem_map, List.length_map, List.length_range,
      vkabLoopToStepV3]
    refine ⟨hL.1, ?_, by omega, by omega, hOutL, fun k hk => ?_⟩
    · rw [vkab_sum_loops_eq sh.loops l (Nat.le_of_lt hl')]; exact hL.2.1
    · have hWalk := vkab_walk_he_canon (fun j hj => (hCanon l hl' j hj).1) k hk
      have hCur := hL.2.2.2.2.2 k hk
      rw [hWalk] at hCur
      obtain ⟨_, _, _, _, _, hLoId, hShId, _, _, hGe1, hGe2, _, _, hVertEq⟩ := hCur
      have hHkLt : (sh.loops[l]'hl').heStart + k < sh.hes.length := by omega
      have hNxIdx : (sh.loops[l]'hl').heStart + (if k + 1 < (sh.loops[l]'hl').heCnt
          then k + 1 else 0) < sh.hes.length := by split <;> omega
      have hNextEq : (sh.hes.getD ((sh.loops[l]'hl').heStart + k) default).next =
          (sh.loops[l]'hl').heStart + (if k + 1 < (sh.loops[l]'hl').heCnt then k + 1 else 0) :=
        (hCanon l hl' k hk).1
      have hPrevEq : (sh.hes.getD ((sh.loops[l]'hl').heStart + k) default).prev =
          (sh.loops[l]'hl').heStart + (if k = 0 then (sh.loops[l]'hl').heCnt - 1 else k - 1) :=
        (hCanon l hl' k hk).2
      rw [vkab_getD_map_eq sh.hes vkabHeToStepV3 hHkLt]
      have hFcR : (sh.loops[l]'hl').faceId <
          ((List.range sh.faces.length).map (vkabFaceToStepV3 sh)).length := by simp; omega
      have hFcSh : (((List.range sh.faces.length).map (vkabFaceToStepV3 sh)).getD
          (sh.loops[l]'hl').faceId default).shellId =
          (sh.faces.getD (sh.loops[l]'hl').faceId default).shellId := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hFcR, Option.getD_some,
            List.getElem_map, List.getElem_range]; rfl
      refine ⟨hLoId, by rw [hFcSh]; exact hShId, hNextEq, hPrevEq, ?_⟩
      have hVEnd : stepV3HeEndVert (vkabShellToStepV3Scene sh stepFlags)
          ((sh.loops[l]'hl').heStart + k) =
          vkabHeEndVert sh.edges (sh.hes.getD ((sh.loops[l]'hl').heStart + k) default) := by
        unfold stepV3HeEndVert vkabHeEndVert
        have hHeM := vkab_getD_map_eq sh.hes vkabHeToStepV3 hHkLt
        have hEdM := vkab_getD_map_eq sh.edges vkabEdgeToStepV3 (by omega :
          (sh.hes.getD ((sh.loops[l]'hl').heStart + k) default).geomEdgeId < sh.edges.length)
        dsimp only [vkabShellToStepV3Scene]
        simp only [hHeM, vkabHeToStepV3, hEdM, vkabEdgeToStepV3]
        by_cases hs0 : (sh.hes.getD ((sh.loops[l]'hl').heStart + k) default).sense = 0
        · simp only [hs0, ne_eq, not_true_eq_false, ↓reduceIte]
        · simp only [hs0, ne_eq, not_false_eq_true, ↓reduceIte]
      have hVSt : stepV3HeStartVert (vkabShellToStepV3Scene sh stepFlags)
          ((sh.loops[l]'hl').heStart +
            if k + 1 < (sh.loops[l]'hl').heCnt then k + 1 else 0) =
          vkabHeStartVert sh.edges
            (sh.hes.getD ((sh.hes.getD ((sh.loops[l]'hl').heStart + k) default).next) default) := by
        rw [hNextEq] at hGe2 ⊢; unfold stepV3HeStartVert vkabHeStartVert
        have hHeM := vkab_getD_map_eq sh.hes vkabHeToStepV3 hNxIdx
        have hEdM := vkab_getD_map_eq sh.edges vkabEdgeToStepV3 (by omega :
          (sh.hes.getD ((sh.loops[l]'hl').heStart +
            if k + 1 < (sh.loops[l]'hl').heCnt then k + 1 else 0) default).geomEdgeId <
            sh.edges.length)
        dsimp only [vkabShellToStepV3Scene]
        simp only [hHeM, vkabHeToStepV3, hEdM, vkabEdgeToStepV3]
        by_cases hs0 : (sh.hes.getD ((sh.loops[l]'hl').heStart +
            if k + 1 < (sh.loops[l]'hl').heCnt then k + 1 else 0) default).sense = 0
        · simp only [hs0, ne_eq, not_true_eq_false, ↓reduceIte]
        · simp only [hs0, ne_eq, not_false_eq_true, ↓reduceIte]
      change stepV3HeEndVert (vkabShellToStepV3Scene sh stepFlags) _ =
        stepV3HeStartVert (vkabShellToStepV3Scene sh stepFlags) _
      rw [hVEnd, hVSt]; exact hVertEq
  · simp only [vkabShellToStepV3Scene, List.length_map]
    rw [vkab_sum_loops_eq sh.loops sh.loops.length (Nat.le_refl _), List.take_length, hSumLp]; omega
  · have he' : e < sh.edges.length := by simpa [vkabShellToStepV3Scene] using he
    have hE := hEds e he'
    simp only [vkabShellToStepV3Scene, List.getElem_map, vkabEdgeToStepV3]
    rw [vkab_getD_map_eq sh.hes vkabHeToStepV3 (by omega),
        vkab_getD_map_eq sh.hes vkabHeToStepV3 (by omega)]
    exact ⟨hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hh' : h < sh.hes.length := by simpa [vkabShellToStepV3Scene] using hh
    have hH := hHes h hh'
    have hDh : sh.hes.getD h default = sh.hes[h]'hh' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh']; rfl
    have hOwn := hHeOwn h hh'; rw [hDh] at hOwn
    simp only [vkabShellToStepV3Scene, List.getElem_map, List.length_map, vkabHeToStepV3]
    rw [vkab_getD_map_eq sh.hes vkabHeToStepV3 (by omega),
        vkab_getD_map_eq sh.edges vkabEdgeToStepV3 (by omega)]
    exact ⟨by omega, hH.2.2.2.1, hOwn.1, hOwn.2, by omega, hH.2.1,
      hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2⟩

/-- **Flagship STEP v3 Export Soundness (`V4a → V4b`)**: For every watertight `VkabShellModel`
packed via `vkabShellToStepV3Scene` (`brep_vkab_pack_step_v3_desc`), proves:
1. `StepV3SceneValid sc` (Stage V4b scene validity bridge);
2. ISO-10303-21 `HEADER`/`ENDSEC`/`END-ISO-10303-21`, AP214 Ed.3 / AP242 schema, and `ABSR`/`SDR`
   byte-stream framing (`stepV3ExportBytes sc`);
3. `< 2^31` entity ID bound (`stepV3SdrId < 2^31`);
4. AIC 514 `WR5` hollow-cavity validity (`StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc)`);
5. Per-face analytic validity (non-collinear frames, positive cylinder/sphere radii, exact cone
   semi-angle bounds, and non-spindle torus `0 < r < R`). -/
public theorem vkab_boolean_step_valid {sh : VkabShellModel} {stepFlags : Nat}
    (hWt : VkabShellWatertight sh) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hGeom : VkabShellStepGeomReady sh stepFlags) :
    let sc := vkabShellToStepV3Scene sh stepFlags
    let out := stepV3ExportBytes sc
    StepV3SceneValid sc ∧
    ((∃ suf, out = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
     (∃ pre, out = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
     (stepV3IsAp242 sc.flags = false →
       ∃ pre suf,
         out = pre ++ stepV3AsciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++ suf) ∧
     (stepV3IsAp242 sc.flags = true →
       ∃ pre suf,
         out = pre ++
           stepV3AsciiBytes
             "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++ suf) ∧
     (∃ pre suf, out = pre ++ stepV3AbsrSdrBytes sc ++ suf)) ∧
    stepV3SdrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
      sc.edges.length sc.hes.length sc.loops.length sc.faces.length sc.shells.length
      sc.solids.length < 2 ^ 31 ∧
    StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
    (∀ f (hf : f < sc.faces.length),
      let fc := sc.faces[f]'hf
      StepV3FrameValid fc.frame ∧
      (fc.surfKind = stepV3SurfCylinder ∨ fc.surfKind = stepV3SurfSphere → 0 < fc.rMajorS) ∧
      (fc.surfKind = stepV3SurfCone →
        0 < fc.rMinorS ∧ fc.rMinorS ≤ stepV3ConeMaxAng sc.flags) ∧
      (fc.surfKind = stepV3SurfTorus → 0 < fc.rMinorS ∧ fc.rMinorS < fc.rMajorS)) := by
  have hV := vkab_pack_to_stepv3_scene_valid hWt hFl hGeom
  refine ⟨hV,
    ⟨stepV3ExportBytes_starts_with_iso _,
     stepV3ExportBytes_ends_with_end_iso _,
     stepV3ExportBytes_contains_ap214_schema _,
     stepV3ExportBytes_contains_ap242_schema _,
     stepV3ExportBytes_contains_absr_sdr _⟩,
    stepV3SdrId_lt_2_31 hV.1.1.1,
    (stepV3_wr5_void_shells_valid hV).1, ?_⟩
  intro f hf
  have hF := (hV.1.2.1 f hf).2.2.2.2.2
  refine ⟨hF.1, fun hCS => ?_, fun hCo => ?_, fun hTo => ?_⟩
  · rcases hF.2 with hP | ⟨_, hR⟩ | ⟨_, hR⟩ | ⟨hC, _, _⟩ | ⟨hT, _, _⟩
    · exfalso; rcases hCS with h1 | h2 <;>
        simp_all [stepV3SurfPlane, stepV3SurfCylinder, stepV3SurfSphere]
    · exact hR
    · exact hR
    · exfalso; rcases hCS with h1 | h2 <;>
        simp_all [stepV3SurfCone, stepV3SurfCylinder, stepV3SurfSphere]
    · exfalso; rcases hCS with h1 | h2 <;>
        simp_all [stepV3SurfTorus, stepV3SurfCylinder, stepV3SurfSphere]
  · rcases hF.2 with hP | ⟨hCy, _⟩ | ⟨hSp, _⟩ | ⟨_, hA, hB⟩ | ⟨hT, _, _⟩
    · exfalso; simp_all [stepV3SurfPlane, stepV3SurfCone]
    · exfalso; simp_all [stepV3SurfCylinder, stepV3SurfCone]
    · exfalso; simp_all [stepV3SurfSphere, stepV3SurfCone]
    · exact ⟨hA, hB⟩
    · exfalso; simp_all [stepV3SurfTorus, stepV3SurfCone]
  · rcases hF.2 with hP | ⟨hCy, _⟩ | ⟨hSp, _⟩ | ⟨hC, _, _⟩ | ⟨_, hA, hB⟩
    · exfalso; simp_all [stepV3SurfPlane, stepV3SurfTorus]
    · exfalso; simp_all [stepV3SurfCylinder, stepV3SurfTorus]
    · exfalso; simp_all [stepV3SurfSphere, stepV3SurfTorus]
    · exfalso; simp_all [stepV3SurfCone, stepV3SurfTorus]
    · exact ⟨hA, hB⟩

/-- Companion `CReal` `cPi / 2` cone semi-angle & full `brep_stepv3_export_soundness` bridge
(carries `#assert_std3` + `#print axioms <= std3`; separated from `vkab_boolean_step_valid` so
fast `audit_axioms` groups avoid traversing `Flint.Proofs.PiBounds` Machin terms). -/
public theorem vkab_boolean_step_valid_cpi {sh : VkabShellModel} {stepFlags : Nat}
    (hWt : VkabShellWatertight sh) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hGeom : VkabShellStepGeomReady sh stepFlags) :
    let sc := vkabShellToStepV3Scene sh stepFlags
    ∀ f (hf : f < sc.faces.length),
      let fc := sc.faces[f]'hf
      fc.surfKind = stepV3SurfCone →
        (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
        stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal) := by
  have hV := vkab_pack_to_stepv3_scene_valid hWt hFl hGeom
  have hS := brep_stepv3_export_soundness hV
  dsimp only
  intro f hf hCo
  exact (hS.2.2.2.2.2.2.2.2.1 f hf).2.2.1 hCo

/-! ## 2b. Heap-Level Shared-Witness `V4a → V4b` Packing Bridge -/

private theorem vkab_ts_array64_load {base : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  induction ws generalizing base i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array64] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell64 (fperm% hm : (cell64 base w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : base + 8#64 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hR := ih hj (fperm% hm : (array64 (base + 8#64) rest ⋆ _) m)
      simpa [hA] using hR

private theorem vkab_ts_array32_load {base : BitVec 64} {ws : List (BitVec 32)} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) base ws ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 (4 * i)) = some (ws[i]'hi) := by
  induction ws generalizing base i R m with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [array] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact loadVal_cell (t := i32) (by decide) (fperm% hm : (cell (t := i32) base w ⋆ _) m)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : base + 4#64 + BitVec.ofNat 64 (4 * j) = base + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hR := ih hj (fperm% hm : (array (t := i32) (base + 4#64) rest ⋆ _) m)
      simpa [hA] using hR

private theorem vkab_ts_list_elem {α β : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) (Q : BitVec 64 → β → Mem 64 → Prop) (f : α → β)
    (Arr : BitVec 64 → List α → Mem 64 → Prop)
    (hCons : ∀ base x rest,
      Arr base (x :: rest) = (P base x ⋆ Arr (base + BitVec.ofNat 64 stride) rest))
    (hOne : ∀ base x R m, (P base x ⋆ R) m → Q base (f x) m)
    (base : BitVec 64) (xs : List α) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Arr base xs ⋆ R) m) :
    ∀ (i : Nat) (hi : i < xs.length),
      Q (base + BitVec.ofNat 64 (stride * i)) (f (xs[i]'hi)) m := by
  induction xs generalizing base R m with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi; rw [hCons] at hm
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact hOne base x _ m (fperm% hm)
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hA : base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * j) =
          base + BitVec.ofNat 64 (stride * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
      have hR := ih (base + BitVec.ofNat 64 stride) (fperm% hm) j hj
      simpa [hA] using hR

private theorem vkab_ts_add_assoc (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm

private theorem vkab_ts_packVerts_eq {sh : VkabShellModel}
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i) :
    vkabPackStepV3Verts sh = sh.verts := by
  apply List.ext_getElem (by simp [vkabPackStepV3Verts])
  intro i h1 h2
  simp only [vkabPackStepV3Verts, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  cases hv : sh.verts[i]'h2 with
  | mk gid pt =>
    have hg := hVertId i h2; rw [hv] at hg; dsimp only at hg; simp [hg]

private theorem vkab_ts_packEdges_eq {sh : VkabShellModel} (hWt : VkabShellWatertight sh) :
    vkabPackStepV3Edges sh = sh.edges := by
  apply List.ext_getElem (by simp [vkabPackStepV3Edges])
  intro i h1 h2
  simp only [vkabPackStepV3Edges, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have hg := (hWt.2.2.1 i h2).1
  cases he : sh.edges[i]'h2 with
  | mk gid ck vs ve hp hn bd bcs bcc bks bkc pcs pcc fr p0 p1 =>
    rw [he] at hg; dsimp only at hg; simp [hg]

private theorem vkab_ts_vec3_of_arr {p : BitVec 64} {v : VkabStepVec3Model}
    {ws : List (BitVec 64)} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hx : vkabInI64 v.xS) (hy : vkabInI64 v.yS) (hz : vkabInI64 v.zS)
    (hk2 : k + 2 < ws.length)
    (h0 : ws[k]'(by omega) = BitVec.ofInt 64 v.xS)
    (h1 : ws[k + 1]'(by omega) = BitVec.ofInt 64 v.yS)
    (h2 : ws[k + 2]'hk2 = BitVec.ofInt 64 v.zS)
    (hm : (array64 p ws ⋆ R) m) :
    StepV3Vec3At (p + BitVec.ofNat 64 (8 * k)) (vkabVec3ToStepV3 v) m := by
  have l0 := vkab_ts_array64_load (i := k) (by omega) hm
  have l1 := vkab_ts_array64_load (i := k + 1) (by omega) hm
  have l2 := vkab_ts_array64_load (i := k + 2) hk2 hm
  rw [h0] at l0; rw [h1] at l1; rw [h2] at l2
  refine ⟨hx, hy, hz, l0, ?_, ?_⟩
  · rw [vkab_ts_add_assoc p (8 * k) 8, show 8 * k + 8 = 8 * (k + 1) by omega]; exact l1
  · rw [vkab_ts_add_assoc p (8 * k) 16, show 8 * k + 16 = 8 * (k + 2) by omega]; exact l2

/-- **Heap-Level `V4a → V4b` Shared-Witness Packing Bridge:**
The exact memory footprint `VkabStepV3PackedSceneAt descPtr sh stepFlags` written by Stage V4a
`brep_vkab_pack_step_v3_desc` directly implies Stage V4b
`StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags)` — so `brep_stepv3_export`
consumes the C0 packer's output buffer in-place with zero marshaling gap! -/
public theorem vkab_packed_desc_implies_stepV3SceneLiveAt
    {descPtr : BitVec 64} {sh : VkabShellModel} {stepFlags : Nat} {m : Mem 64}
    (hWt : VkabShellWatertight sh) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i)
    (hPack : VkabStepV3PackedSceneAt descPtr sh stepFlags m) :
    StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags) m := by
  rcases hWt.1 with ⟨_, hNVm, hLV, _, _, _, hNCm, hLC, hNKm, hLK, hNP2m, hLP2, hNPCm, hLPC,
    _, hNEm, hLE, _, hNHm, _, hLH, _, hNLm, hLL, _, hNFm, hLF, _, hNShm, hLSh, _, hNSoM, hLSo,
    _, _, _, _, _, _, _, _, _, _⟩
  unfold vkabMaxCount at hNVm hNCm hNKm hNP2m hNPCm hNEm hNHm hNLm hNFm hNShm hNSoM
  rcases hPack with ⟨dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
    hdvpNe, hdepNe, hdhpNe, hdlpNe, hdfpNe, hdshpNe, hdsopNe, hdcpNe, hdkpNe, hdp2pNe, hdpcpNe,
    hAll⟩
  rw [vkab_ts_packVerts_eq hVertId, vkab_ts_packEdges_eq hWt] at hAll
  have hDesc : (VkabStepV3DescAt descPtr dvp dcp dkp dp2p dpcp dep dhp dlp dfp dshp dsop
      sh.hdr stepFlags ⋆ _) m := fperm% hAll
  have ld := fun (i : Nat) (hi : i < 24) => vkab_ts_array64_load (i := i) (by simp; omega) hDesc
  have hV : StepV3VertArrayAt dvp (sh.verts.map vkabVertToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.verts.length := by simpa using hi
    have hE := vkab_ts_list_elem 32 VkabStepVertAt StepV3VertAt vkabVertToStepV3
      VkabStepVertArrayAt (fun _ _ _ => rfl) (fun p v R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨hg, hx, hy, hz, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array64 p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        have l0 := vkab_ts_array64_load (i := 0) (by simp) hA
        have hv3 := vkab_ts_vec3_of_arr (k := 1) hx hy hz (by simp) rfl rfl rfl hA
        exact ⟨hg, by simpa [vkabVertToStepV3] using l0, by simpa [vkabVertToStepV3] using hv3⟩)
      dvp sh.verts (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hC : StepV3CtrlPtArrayAt dcp (sh.ctrlPts.map vkabCtrlPtToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.ctrlPts.length := by simpa using hi
    have hE := vkab_ts_list_elem 32 VkabStepCtrlPtAt StepV3CtrlPtAt vkabCtrlPtToStepV3
      VkabStepCtrlPtArrayAt (fun _ _ _ => rfl) (fun p c R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨hx, hy, hz, hw, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array64 p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        have hv3 := vkab_ts_vec3_of_arr (k := 0) hx hy hz (by simp) rfl rfl rfl hA
        have l3 := vkab_ts_array64_load (i := 3) (by simp) hA
        exact ⟨hw, by simpa [vkabCtrlPtToStepV3] using hv3,
          by simpa [vkabCtrlPtToStepV3] using l3⟩)
      dcp sh.ctrlPts (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hK : StepV3KnotArrayAt dkp (sh.knots.map vkabKnotToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.knots.length := by simpa using hi
    have hE := vkab_ts_list_elem 16 VkabStepKnotAt StepV3KnotAt vkabKnotToStepV3
      VkabStepKnotArrayAt (fun _ _ _ => rfl) (fun p k R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨hu', hm', ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array64 p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        exact ⟨hu', hm',
          by simpa [vkabKnotToStepV3] using vkab_ts_array64_load (i := 0) (by simp) hA,
          by simpa [vkabKnotToStepV3] using vkab_ts_array64_load (i := 1) (by simp) hA⟩)
      dkp sh.knots (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hP2 : StepV3Pt2ArrayAt dp2p (sh.pcurvePts.map vkabPt2ToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.pcurvePts.length := by simpa using hi
    have hE := vkab_ts_list_elem 16 VkabStepPt2At StepV3Pt2At vkabPt2ToStepV3
      VkabStepPt2ArrayAt (fun _ _ _ => rfl) (fun p q R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨hu', hv', ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array64 p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        exact ⟨hu', hv',
          by simpa [vkabPt2ToStepV3] using vkab_ts_array64_load (i := 0) (by simp) hA,
          by simpa [vkabPt2ToStepV3] using vkab_ts_array64_load (i := 1) (by simp) hA⟩)
      dp2p sh.pcurvePts (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hPc : StepV3PcurveArrayAt dpcp (sh.pcurves.map vkabPcurveToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.pcurves.length := by simpa using hi
    have hE := vkab_ts_list_elem 32 VkabStepPcurveAt StepV3PcurveAt vkabPcurveToStepV3
      VkabStepPcurveArrayAt (fun _ _ _ => rfl) (fun p pc R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array (t := i32) p _ ⋆ _) mx :=
          fperm% (sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩ : ((array (t := i32) p _ ⋆ _) ⋆ Eq mb) mx)
        exact ⟨b0, b1, b2, b3, b4, b5,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 0) (by simp) hA,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 1) (by simp) hA,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 2) (by simp) hA,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 3) (by simp) hA,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 4) (by simp) hA,
          by simpa [vkabPcurveToStepV3] using vkab_ts_array32_load (i := 5) (by simp) hA⟩)
      dpcp sh.pcurves (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hEd : StepV3EdgeArrayAt dep (sh.edges.map vkabEdgeToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.edges.length := by simpa using hi
    have hE := vkab_ts_list_elem 144 VkabStepEdgeAt StepV3EdgeAt vkabEdgeToStepV3
      VkabStepEdgeArrayAt (fun _ _ _ => rfl) (fun p e R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
          x0, x1, x2, x3, x4, x5, x6, x7, x8, ha⟩, hb⟩ := sep_iff.mp hmx
        have hPair : ((array (t := i32) p _ ⋆ array64 (p + 56#64) _) ⋆ Eq mb) mx :=
          sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        have h32 : (array (t := i32) p _ ⋆ _) mx := fperm% hPair
        have h64 : (array64 (p + 56#64) _ ⋆ _) mx := fperm% hPair
        have hFr : StepV3FrameAt (p + 56#64) (vkabFrameToStepV3 e.frame) mx :=
          ⟨by simpa [vkabFrameToStepV3] using
             vkab_ts_vec3_of_arr (k := 0) x0 x1 x2 (by simp) rfl rfl rfl h64,
           by simpa [vkabFrameToStepV3, vkab_ts_add_assoc] using
             vkab_ts_vec3_of_arr (k := 3) x3 x4 x5 (by simp) rfl rfl rfl h64,
           by simpa [vkabFrameToStepV3, vkab_ts_add_assoc] using
             vkab_ts_vec3_of_arr (k := 6) x6 x7 x8 (by simp) rfl rfl rfl h64⟩
        exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 0) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 1) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 2) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 3) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 4) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 5) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 6) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 7) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 8) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 9) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 10) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 11) (by simp) h32,
          by simpa [vkabEdgeToStepV3] using vkab_ts_array32_load (i := 12) (by simp) h32, hFr,
          by simpa [vkabEdgeToStepV3, vkab_ts_add_assoc] using
            vkab_ts_array64_load (i := 9) (by simp) h64,
          by simpa [vkabEdgeToStepV3, vkab_ts_add_assoc] using
            vkab_ts_array64_load (i := 10) (by simp) h64⟩)
      dep sh.edges (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hHe : StepV3HeArrayAt dhp (sh.hes.map vkabHeToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.hes.length := by simpa using hi
    have hE := vkab_ts_list_elem 32 VkabStepHeAt StepV3HeAt vkabHeToStepV3
      VkabStepHeArrayAt (fun _ _ _ => rfl) (fun p h R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array (t := i32) p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        exact ⟨b0, b1, b2, b3, b4, b5, b6,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 0) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 1) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 2) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 3) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 4) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 5) (by simp) hA,
          by simpa [vkabHeToStepV3] using vkab_ts_array32_load (i := 6) (by simp) hA⟩)
      dhp sh.hes (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hLp : StepV3LoopArrayAt dlp (sh.loops.map vkabLoopToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.loops.length := by simpa using hi
    have hE := vkab_ts_list_elem 16 VkabStepLoopAt StepV3LoopAt vkabLoopToStepV3
      VkabStepLoopArrayAt (fun _ _ _ => rfl) (fun p lp R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array (t := i32) p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        exact ⟨b0, b1, b2, b3,
          by simpa [vkabLoopToStepV3] using vkab_ts_array32_load (i := 0) (by simp) hA,
          by simpa [vkabLoopToStepV3] using vkab_ts_array32_load (i := 1) (by simp) hA,
          by simpa [vkabLoopToStepV3] using vkab_ts_array32_load (i := 2) (by simp) hA,
          by simpa [vkabLoopToStepV3] using vkab_ts_array32_load (i := 3) (by simp) hA⟩)
      dlp sh.loops (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  let fMap : VkabStepFaceModel → StepV3FaceModel := fun df =>
    ⟨df.faceId, df.shellId, df.surfKind, df.orient, df.loopStart, df.loopCnt,
     vkabFrameToStepV3 df.frame, df.rMajorS, df.rMinorS⟩
  have hFc : StepV3FaceArrayAt dfp ((List.range sh.faces.length).map (vkabFaceToStepV3 sh)) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < (vkabPackStepV3Faces sh).length := by simp [vkabPackStepV3Faces]; simpa using hi
    have hE := vkab_ts_list_elem 128 VkabStepFaceAt StepV3FaceAt fMap
      VkabStepFaceArrayAt (fun _ _ _ => rfl) (fun p df R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, b7,
          x0, x1, x2, x3, x4, x5, x6, x7, x8, ha⟩, hb⟩ := sep_iff.mp hmx
        have hPair : ((array (t := i32) p _ ⋆ array64 (p + 24#64) _) ⋆ Eq mb) mx :=
          sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        have h32 : (array (t := i32) p _ ⋆ _) mx := fperm% hPair
        have h64 : (array64 (p + 24#64) _ ⋆ _) mx := fperm% hPair
        have hFr : StepV3FrameAt (p + 24#64) (vkabFrameToStepV3 df.frame) mx :=
          ⟨by simpa [vkabFrameToStepV3] using
             vkab_ts_vec3_of_arr (k := 0) x0 x1 x2 (by simp) rfl rfl rfl h64,
           by simpa [vkabFrameToStepV3, vkab_ts_add_assoc] using
             vkab_ts_vec3_of_arr (k := 3) x3 x4 x5 (by simp) rfl rfl rfl h64,
           by simpa [vkabFrameToStepV3, vkab_ts_add_assoc] using
             vkab_ts_vec3_of_arr (k := 6) x6 x7 x8 (by simp) rfl rfl rfl h64⟩
        exact ⟨b0, b1, b2, b3, b4, b5, b6, b7,
          by simpa [fMap] using vkab_ts_array32_load (i := 0) (by simp) h32,
          by simpa [fMap] using vkab_ts_array32_load (i := 1) (by simp) h32,
          by simpa [fMap] using vkab_ts_array32_load (i := 2) (by simp) h32,
          by simpa [fMap] using vkab_ts_array32_load (i := 3) (by simp) h32,
          by simpa [fMap] using vkab_ts_array32_load (i := 4) (by simp) h32,
          by simpa [fMap] using vkab_ts_array32_load (i := 5) (by simp) h32, hFr,
          by simpa [fMap, vkab_ts_add_assoc] using vkab_ts_array64_load (i := 9) (by simp) h64,
          by simpa [fMap, vkab_ts_add_assoc] using vkab_ts_array64_load (i := 10) (by simp) h64⟩)
      dfp (vkabPackStepV3Faces sh) (fperm% hAll) i hi'
    simpa [vkabPackStepV3Faces, vkabFaceToStepV3, fMap, List.getElem_map, List.getElem_range]
      using hE
  have hSh : StepV3ShellArrayAt dshp (sh.shells.map vkabShellRecToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.shells.length := by simpa using hi
    have hE := vkab_ts_list_elem 32 VkabStepShellAt StepV3ShellAt vkabShellRecToStepV3
      VkabStepShellArrayAt (fun _ _ _ => rfl) (fun p sc R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array (t := i32) p _ ⋆ _) mx :=
          fperm% (sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩ : ((array (t := i32) p _ ⋆ _) ⋆ Eq mb) mx)
        exact ⟨b0, b1, b2, b3, b4,
          by simpa [vkabShellRecToStepV3] using vkab_ts_array32_load (i := 0) (by simp) hA,
          by simpa [vkabShellRecToStepV3] using vkab_ts_array32_load (i := 1) (by simp) hA,
          by simpa [vkabShellRecToStepV3] using vkab_ts_array32_load (i := 2) (by simp) hA,
          by simpa [vkabShellRecToStepV3] using vkab_ts_array32_load (i := 3) (by simp) hA,
          by simpa [vkabShellRecToStepV3] using vkab_ts_array32_load (i := 4) (by simp) hA⟩)
      dshp sh.shells (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  have hSo : StepV3SolidArrayAt dsop (sh.solids.map vkabSolidToStepV3) m := by
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : i < sh.solids.length := by simpa using hi
    have hE := vkab_ts_list_elem 16 VkabStepSolidAt StepV3SolidAt vkabSolidToStepV3
      VkabStepSolidArrayAt (fun _ _ _ => rfl) (fun p so R mx hmx => by
        obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, ha⟩, hb⟩ := sep_iff.mp hmx
        have hA : (array (t := i32) p _ ⋆ Eq mb) mx := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, rfl⟩
        exact ⟨b0, b1, b2,
          by simpa [vkabSolidToStepV3] using vkab_ts_array32_load (i := 0) (by simp) hA,
          by simpa [vkabSolidToStepV3] using vkab_ts_array32_load (i := 1) (by simp) hA,
          by simpa [vkabSolidToStepV3] using vkab_ts_array32_load (i := 2) (by simp) hA⟩)
      dsop sh.solids (fperm% hAll) i hi'
    simpa [List.getElem_map] using hE
  refine ⟨⟨by simp [vkabShellToStepV3Scene]; unfold stepV3MaxFlags at hFl; omega,
    by simp [vkabShellToStepV3Scene]; omega, by simp [vkabShellToStepV3Scene]; omega,
    by simp [vkabShellToStepV3Scene]; omega, by simp [vkabShellToStepV3Scene]; omega,
    by simp [vkabShellToStepV3Scene]; omega, by simp [vkabShellToStepV3Scene]; omega,
    by simp [vkabShellToStepV3Scene]; omega, by simp [vkabShellToStepV3Scene]; omega,
    by simp [vkabShellToStepV3Scene]; omega, by simp [vkabShellToStepV3Scene]; omega,
    by simp [vkabShellToStepV3Scene]; omega,
    dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
    by simpa using ld 0 (by decide), by simpa [vkabShellToStepV3Scene, hLV] using ld 1 (by decide),
    by simpa using ld 2 (by decide), by simpa [vkabShellToStepV3Scene, hLC] using ld 3 (by decide),
    by simpa using ld 4 (by decide), by simpa [vkabShellToStepV3Scene, hLK] using ld 5 (by decide),
    by simpa using ld 6 (by decide), by simpa [vkabShellToStepV3Scene, hLP2] using ld 7 (by decide),
    by simpa using ld 8 (by decide), by simpa [vkabShellToStepV3Scene, hLPC] using ld 9 (by decide),
    by simpa using ld 10 (by decide),
    by simpa [vkabShellToStepV3Scene, hLE] using ld 11 (by decide),
    by simpa using ld 12 (by decide),
    by simpa [vkabShellToStepV3Scene, hLH] using ld 13 (by decide),
    by simpa using ld 14 (by decide),
    by simpa [vkabShellToStepV3Scene, hLL] using ld 15 (by decide),
    by simpa using ld 16 (by decide),
    by simpa [vkabShellToStepV3Scene, hLF] using ld 17 (by decide),
    by simpa using ld 18 (by decide),
    by simpa [vkabShellToStepV3Scene, hLSh] using ld 19 (by decide),
    by simpa using ld 20 (by decide),
    by simpa [vkabShellToStepV3Scene, hLSo] using ld 21 (by decide),
    by simpa [vkabShellToStepV3Scene] using ld 22 (by decide),
    fun _ => hV, fun _ => hC, fun _ => hK, fun _ => hP2, fun _ => hPc, fun _ => hEd,
    fun _ => hHe, fun _ => hLp, fun _ => hFc, fun _ => hSh, fun _ => hSo⟩,
   ⟨dvp, dcp, dkp, dp2p, dpcp, dep, dhp, dlp, dfp, dshp, dsop,
    by simpa using ld 0 (by decide), hdvpNe,
    by simpa using ld 2 (by decide), fun h => hdcpNe (by simpa [vkabShellToStepV3Scene] using h),
    by simpa using ld 4 (by decide), fun h => hdkpNe (by simpa [vkabShellToStepV3Scene] using h),
    by simpa using ld 6 (by decide), fun h => hdp2pNe (by simpa [vkabShellToStepV3Scene] using h),
    by simpa using ld 8 (by decide), fun h => hdpcpNe (by simpa [vkabShellToStepV3Scene] using h),
    by simpa using ld 10 (by decide), hdepNe,
    by simpa using ld 12 (by decide), hdhpNe,
    by simpa using ld 14 (by decide), hdlpNe,
    by simpa using ld 16 (by decide), hdfpNe,
    by simpa using ld 18 (by decide), hdshpNe,
    by simpa using ld 20 (by decide), hdsopNe⟩⟩

/-- **Shared-Witness `V4a → V4b` C0 Spec Composition Theorem:**
Threads ONE concrete `VkabShellModel sh` across Stage V4a `brep_vkab_pack_step_v3_desc` and
Stage V4b `brep_stepv3_export`: whenever the packer succeeds (`rc = 1#64`) with a disjoint output
buffer `region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R` fitting `stepV3ExportBytes sc`,
the resulting post-pack heap `m1` directly satisfies `brepStepV3ExportSpec` for
`sc := vkabShellToStepV3Scene sh stepFlags`, yielding `rc = 1#64 ∨ rc = 6#64` (ruling out
`rc = 5#64`; on `rc = 1#64` exact `stepV3ExportBytes sc` with `StepV3SceneValid sc` and
`StepV3SceneLiveAt`; on `rc = 6#64`, `¬ (StepV3SceneLiveAt descPtr sc ⋆ ...)` on `m2`). -/
public theorem vkab_shared_witness_pack_to_stepv3_export
    {descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sh : VkabShellModel} {stepFlags : Nat} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hDescNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64) (hOutNe : outLenPtr ≠ 0#64)
    (hWt : VkabShellWatertight sh) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hGeom : VkabShellStepGeomReady sh stepFlags)
    (hCapLe : capBv.toNat ≤ stepV3MaxCap)
    (hFit : (stepV3ExportBytes (vkabShellToStepV3Scene sh stepFlags)).length ≤ capBv.toNat)
    (hm1 : (VkabStepV3PackedSceneAt descPtr sh stepFlags ⋆
      region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R) m1) :
    let sc := vkabShellToStepV3Scene sh stepFlags
    brepStepV3ExportSpec (descPtr, bufPtr, capBv, outLenPtr, ()) m1
      (fun (rc, ()) m2 =>
        (rc = 1#64 ∨ rc = 6#64) ∧
        (rc = 1#64 →
          StepV3SceneValid sc ∧
          (bytes bufPtr (stepV3ExportBytes sc) ⋆
            region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
              (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
            cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R) m2) ∧
        (rc = 6#64 →
          ¬ (StepV3SceneLiveAt descPtr sc ⋆
              (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R)) m2))
      (fun _ _ _ _ => False) := by
  let sc := vkabShellToStepV3Scene sh stepFlags
  have hScValid : StepV3SceneValid sc := vkab_pack_to_stepv3_scene_valid hWt hFl hGeom
  have hLive : (StepV3SceneLiveAt descPtr sc ⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R)) m1 :=
    sep_mono (fun _ h => vkab_packed_desc_implies_stepV3SceneLiveAt hWt hFl hGeom.1 h)
      (fperm% hm1 : (VkabStepV3PackedSceneAt descPtr sh stepFlags ⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R)) m1)
  have hAt : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
      StepV3SceneAt descPtr sc ⋆ R) m1 := by
    have h1 : (StepV3SceneAt descPtr sc ⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R)) m1 :=
      sep_mono (fun _ (h : StepV3SceneLiveAt descPtr sc _) => h.1) hLive
    fperm h1
  refine Or.inr (Or.inr ⟨hOutNe, hDescNe, hBufNe, sc, oldLen, R, hAt,
    fun rc m2 hRng hOk hCap hFail => ?_⟩)
  rcases hRng with rfl | rfl | rfl
  · obtain ⟨_, _, _, hM2⟩ := hOk rfl
    exact ⟨Or.inl rfl, fun _ => ⟨hScValid, hM2⟩, fun h => absurd h (by decide)⟩
  · exfalso; obtain ⟨hBad, _⟩ := hCap rfl; rcases hBad with h1 | ⟨_, h2⟩
    · omega
    · dsimp only [sc] at h2; omega
  · obtain ⟨_, hBad, _⟩ := hFail rfl
    rcases hBad with hN | hNL
    · exact absurd hScValid hN
    · exact ⟨Or.inr rfl, fun h => absurd h (by decide), fun _ => hNL⟩

/-! ## 3. Exact Requicha `Set3` Regularized Semantics, Totality, Watertightness, & `TopoName` -/

/-- **Flagship Exact Requicha `Set3` Regularized Semantics (Bundle: `V3 + T2a + T2b + V4a`)**:
Compositionally bundles across ALL 5 analytic surfaces `{Plane, Cylinder, Cone, Sphere, Torus}`
and ALL 3 Boolean operations `{UNION, INTER, DIFF}`:
1. Exact zero-`sqrt` implicit sign over `CReal³` (`vkab_surf_eval_sign_exact_set3`);
2. Exact bottom-up CSG DAG point-in-solid classification against Requicha's regularized
   `vkabSolidSet3` (`vkab_classify_point_csg_sound`);
3. Exact rational chart & cleared bivariate SSI curve exactness across all `25` ordered surface
   pairs (`vkSsi_chart_on_surface`, `vkSsi_implicit_curve_exact`);
4. Exact Track T2a Fast-Path 3-cell `Set3` regularization (`qcsg_produce_bool_3cells_set3_exact`);
5. Exact Track T2b Total Collins CAD Escalation `Set3` regularization
   (`analyticTotal_conditional_totality_set3`). -/
public theorem vkab_boolean_set3_sound
    {s : VkabSurfModel} {px py pz : Int} {inw : Nat} (hinw : inw ≤ 1)
    {sol : VkabSolidDescModel} (hSol : VkabSolidDescValid sol) (pt : VkabPt3Model)
    {sa sb : VkSsiSurfModel} (hsa : VkSsiSurfValid sa) (hsb : VkSsiSurfValid sb)
    {fCells : List QcsgCellModel} {fOp : Nat} {fReg : Nat → Set3}
    (hFIn : QcsgCellsInputOk fCells fOp) (hFDisj : QssiCellsDisjoint fCells.length fReg)
    {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {A B K : Set3} {cellRegion : Nat → Set3} {op capF capT : Nat}
    (hop : op ≤ 2) (hCadWf : AtotalCadWf base cells adjs)
    (hSem : AtotalCad3DSemantic base cells A B K cellRegion)
    (hSheets : AtotalSheetsWf (atotalRegularizeBool3D base cells adjs op) sheets)
    (hBrWf : AtotalBranchesWf branches sectors.length verts.length)
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ sectors', atotalSortAllBranchesAux sectors branches = some sectors' →
      AtotalAllBranchRingsWf (atotalRegularizeBool3D base cells adjs op) branches sectors')
    (hVertStars : AtotalVertStarsOk (atotalRegularizeBool3D base cells adjs op)
      sheets branches.length verts incids)
    (hCapF : sheets.length ≤ capF ∧ capF ≤ atotalMaxSheets)
    (hCapT : sectors.length ≤ capT ∧ capT ≤ atotalMaxSectors) :
    (let p : Pt3 := (CReal.ofRat (px : Rat), CReal.ofRat (py : Rat), CReal.ofRat (pz : Rat))
     let sg := vkabSurfEvalSign s px py pz inw
     (sg = -1 → vkabSurfHalfSet3 s inw p ∧ vkabSurfEvalReal s p ≠ 0) ∧
     (sg = 0 → vkabSurfEvalReal s p = 0) ∧
     (sg = 1 → ¬ vkabSurfHalfSet3 s inw p)) ∧
    (let pC : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
     let cls := vkabClassifyPointCsg sol pt
     (cls = vkabClassInside → vkabSolidSet3 sol pC) ∧
     (cls = vkabClassOutside → ¬ vkabSolidSet3 sol pC) ∧
     (cls = vkabClassInside ∨ cls = vkabClassOutside ∨ cls = vkabClassOnBoundary)) ∧
    (∀ u v : CReal,
      vkSsiImplicitReal sa (vkSsiChartPtReal sa u v) = (0 : CReal) ∧
      (vkSsiProjectEvalReal sa sb u v = (0 : CReal) ↔
        vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal))) ∧
    (let prod := qcsgProduceCells fOp fCells
     let Af := qcsgSelectedCellsSet3 fCells fReg (fun c => c.inA = 1)
     let Bf := qcsgSelectedCellsSet3 fCells fReg (fun c => c.inB = 1)
     let Kf := qcsgSelectedCellsSet3 prod fReg (fun c => c.kept = 1)
     SetEq3 (Regularize Kf) (RegOp (qcsgBoolOpOfNat fOp) Af Bf)) ∧
    (∃ res : AtotalPipelineResult,
      atotalRunPipeline base cells adjs sheets branches sectors op = some res ∧
      SetEq3 (atotalKeptSolidSet3 base res.cells3 cellRegion) (RegOp (atotalOpOfNat op) A B)) := by
  have hAt := analyticTotal_conditional_totality_set3 hop hCadWf hSem hSheets hBrWf hSecVal
    hSecDist hSortedRings hVertStars hCapF hCapT
  obtain ⟨res, hRun, hSet, _⟩ := hAt.2
  exact ⟨vkab_surf_eval_sign_exact_set3 s px py pz inw hinw,
    vkab_classify_point_csg_sound hSol pt,
    fun u v => ⟨vkSsi_chart_on_surface sa hsa u v, vkSsi_implicit_curve_exact sa sb hsa hsb u v⟩,
    (qcsg_produce_bool_3cells_set3_exact hFIn hFDisj).2,
    ⟨res, hRun, hSet⟩⟩

/-- **Flagship Watertight Cellular Topology (Bundle: `V3 + T2a + T2b + V4a`)**:
Compositionally bundles:
1. Stage V4a `VkabShellWatertight` exact degree-2 opposite-sense twin involution on every closed
   shell, no-slit linear edges, and AIC 514 `WR5` outer/void shell orientation
   (`vkab_shell_watertight_twin_involution`);
2. Track T2b `2k`-sheet non-manifold pinch twin involution (`∀ brTwins ∈ pinchTwins,
   AtotalPinchTwinsValid brTwins`);
3. Stage V3 2D UV trim `Dcel2DAllOk` + planar Euler–Poincaré `V - E + F = 1 + C`
   (`vkSsi_arrange_uv_dcel_all_ok`);
4. Track T2b `d >= 3` triple-surface vertex-star link balance (`atotal_triple_vertex_star_balanced`,
   even surviving degree & `in_deg = out_deg` per surviving sheet);
5. Track T2a Fast-Path cellular pairing watertightness (`qcsg_cellular_pairing_watertight`:
   `2 * pairs.length = qcsgSliceBndCount`, kept shared cells, fixed-point-free twin involution). -/
public theorem vkab_boolean_watertight
    {sh : VkabShellModel} {pinchTwins : List (List AtotalPinchTwinModel)}
    (hCell : VkabWatertightCellular sh pinchTwins)
    {d : VkSsiArrangedDcel} (hd : VkSsiConstructedOk d)
    {cells : List AtotalCadCell3Model} {sheets : List AtotalSheetModel}
    {nBr vIdx : Nat} {vt : AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    (hStar : AtotalOneVertStarOk cells sheets nBr vt incids vIdx)
    {fBr fSf fNc fNf : Nat} {fSlice : List QcsgSectorModel}
    {fCells : List QcsgCellModel} {fPatches : List QcsgFacePatchModel}
    (hFRing : QcsgDecomposeRingInputOk fBr fSf fNc fNf fSlice fCells fPatches) :
    (sh.hes.length = sh.edges.length * 2 ∧
     (∀ (h : Nat) (hh : h < sh.hes.length),
       let he := sh.hes[h]'hh
       let tw := sh.hes.getD he.twin default
       he.twin < sh.hes.length ∧ he.twin ≠ h ∧
       tw.twin = h ∧ tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId) ∧
     (∀ (e : Nat) (he : e < sh.edges.length),
       (sh.edges[e]'he).curveKind = vkabCurveLine →
       (sh.edges[e]'he).vStart ≠ (sh.edges[e]'he).vEnd) ∧
     (∀ (sol : Nat) (hsol : sol < sh.solids.length),
       let s := sh.solids[sol]'hsol
       (sh.shells.getD s.shellStart default).isVoid = 0 ∧
       ∀ k, 1 ≤ k → k < s.shellCnt → (sh.shells.getD (s.shellStart + k) default).isVoid = 1)) ∧
    (∀ brTwins ∈ pinchTwins, AtotalPinchTwinsValid brTwins) ∧
    (Dcel2DAllOk d.eu d.hes d.cycles d.stars d.faces d.op ∧
     planarEulerHolds d.eu.nVerts (d.eu.nHe / 2) d.eu.nFaces d.eu.nComponents) ∧
    (let survFn (j : Nat) : Bool :=
       let inc := incids.getD (vt.incFirst + j) default
       let s := sheets.getD inc.sheetId default
       (cells.getD s.cellBelow default).keep3d != (cells.getD s.cellAbove default).keep3d
     let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
     let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
     ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
     ∀ sid : Nat,
       ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
         decide (dirFn j = 1))).length =
       ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
         decide (dirFn j = 0))).length) ∧
    (let pairs := qcsgPairBoundarySectors fBr fSf fSlice fCells
     2 * pairs.length = qcsgSliceBndCount fSlice fCells ∧
     (∀ pr ∈ pairs, pr.branchId = fBr ∧
       fSf ≤ pr.secA ∧ pr.secA < fSf + fSlice.length ∧
       fSf ≤ pr.secB ∧ pr.secB < fSf + fSlice.length ∧
       pr.secA ≠ pr.secB ∧ pr.sharedCell < fNc ∧ qcsgCellKept fCells pr.sharedCell = 1) ∧
     (∀ idx j, qcsgTwinLookup pairs idx = some j →
       j ≠ idx ∧ qcsgTwinLookup pairs j = some idx)) := by
  have hDcel := vkSsi_arrange_uv_dcel_all_ok d hd
  exact ⟨vkab_shell_watertight_twin_involution hCell.1, hCell.2,
    ⟨hDcel.1, hDcel.2.1⟩, atotal_triple_vertex_star_balanced hStar,
    qcsg_cellular_pairing_watertight hFRing⟩

/-- **Flagship Conditional Geometric Totality (Bundle: `T2a + T2b + V4a + V4b`)**:
Compositionally bundles:
1. Stage V4a exact Fast-Path vs Total CAD Escalation dispatch (`vkabEscalationMask = 0 ↔
   transverse jet < 2 ∧ no tangent ∧ no cusp ∧ no coincident ∧ no triple-surface vertex`);
2. Stage V4a anti-stub return-code completeness for watertight shell validation
   (`rcWt = BREP_OK ↔ VkabShellWatertight sh`);
3. Stage V4b anti-stub return-code completeness for `StepExportV3` serialization
   (`rcExp = 1#64 ↔ StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧ len ≤ cap`);
4. Track T2a Fast-Path totality (`qcsg_produce_total_of_wf`);
5. Track T2b Total Collins CAD Escalation totality (`analyticTotal_conditional_totality_set3`:
   `AtotalPipelineAllOk` and `∃ res, atotalRunPipeline = some res ∧ SetEq3`). -/
public theorem vkab_boolean_total_conditional
    {brs : List VkabSsiBranchInModel} {vts : List VkabVertInModel}
    {sh : VkabShellModel} {caps : VkabShellCaps} {rcWt : BitVec 64}
    (hWtRng : rcWt = BitVec.ofNat 64 vkabOk ∨ rcWt = BitVec.ofNat 64 vkabErrCapacity ∨
      rcWt = BitVec.ofNat 64 vkabErrCertFail)
    (hWtIff : rcWt = BitVec.ofNat 64 vkabOk ↔ VkabShellWatertight sh ∧ VkabShellCapsFit sh.hdr caps)
    (hWtFit : VkabShellCapsFit sh.hdr caps)
    {sc : StepV3SceneModel} {cap : Nat} {rcExp : BitVec 64}
    (hExpRng : rcExp = 1#64 ∨ rcExp = 5#64 ∨ rcExp = 6#64)
    (hExpOk : rcExp = 1#64 → StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ cap)
    (hExpCap : rcExp = 5#64 → stepV3MaxCap < cap ∨
      (StepV3SceneValid sc ∧ cap < (stepV3ExportBytes sc).length))
    (hExpFail : rcExp = 6#64 → cap ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc)
    {fCells : List QcsgCellModel} {fPatches : List QcsgFacePatchModel}
    {fSlice : List QcsgSectorModel} {fOp fBr fSf fNs fNc fNf : Nat}
    (hFCells : QcsgCellsInputOk fCells fOp)
    (hFPatches : QcsgFacePatchesInputOk (qcsgProduceCells fOp fCells) fPatches fNs)
    (hFRing : QcsgDecomposeRingInputOk fBr fSf fNc fNf fSlice (qcsgProduceCells fOp fCells)
      (fPatches.map (qcsgUpdateFacePatch (qcsgProduceCells fOp fCells))))
    {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {A B K : Set3} {cellRegion : Nat → Set3} {opCad capF capT : Nat}
    (hopCad : opCad ≤ 2) (hCadWf : AtotalCadWf base cells adjs)
    (hSem : AtotalCad3DSemantic base cells A B K cellRegion)
    (hSheets : AtotalSheetsWf (atotalRegularizeBool3D base cells adjs opCad) sheets)
    (hBrWf : AtotalBranchesWf branches sectors.length verts.length)
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ sectors', atotalSortAllBranchesAux sectors branches = some sectors' →
      AtotalAllBranchRingsWf (atotalRegularizeBool3D base cells adjs opCad) branches sectors')
    (hVertStars : AtotalVertStarsOk (atotalRegularizeBool3D base cells adjs opCad)
      sheets branches.length verts incids)
    (hCapF : sheets.length ≤ capF ∧ capF ≤ atotalMaxSheets)
    (hCapT : sectors.length ≤ capT ∧ capT ≤ atotalMaxSectors) :
    (vkabEscalationMask brs vts = 0 ↔
      (∀ b ∈ brs, b.maxJetOrd < 2 ∧ (b.flags &&& vkabBrTangent) = 0 ∧
        (b.flags &&& vkabBrCusp) = 0 ∧ (b.flags &&& vkabBrCoincident) = 0) ∧
      (∀ v ∈ vts, v.surfValence < 3)) ∧
    (rcWt = BitVec.ofNat 64 vkabOk ↔ VkabShellWatertight sh) ∧
    (rcExp = 1#64 ↔ StepV3SceneValid sc ∧ cap ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ cap) ∧
    (QcsgCellsProducedOk (qcsgProduceCells fOp fCells) fOp ∧
     (qcsgExtractOutFaces (qcsgProduceCells fOp fCells) fPatches).length ≤ fPatches.length ∧
     qcsgSliceBndCount fSlice (qcsgProduceCells fOp fCells) % 2 = 0) ∧
    (AtotalPipelineAllOk base cells adjs sheets branches sectors verts incids
       opCad atotalCtxActive capF capT ∧
     ∃ res : AtotalPipelineResult,
       atotalRunPipeline base cells adjs sheets branches sectors opCad = some res ∧
       SetEq3 (atotalKeptSolidSet3 base res.cells3 cellRegion)
         (RegOp (atotalOpOfNat opCad) A B)) := by
  have hQ := qcsg_produce_total_of_wf (sa := default) (sb := default) hFCells hFPatches hFRing
  have hAt := analyticTotal_conditional_totality_set3 hopCad hCadWf hSem hSheets hBrWf hSecVal
    hSecDist hSortedRings hVertStars hCapF hCapT
  obtain ⟨res, hRun, hSet, _⟩ := hAt.2
  exact ⟨vkab_escalation_mask_zero_iff brs vts,
    (vkab_check_shell_watertight_complete hWtRng hWtIff hWtFit).1,
    (brep_stepv3_export_complete hExpRng hExpOk hExpCap hExpFail).1,
    ⟨hQ.2.1, hQ.2.2.1, hQ.2.2.2.2⟩,
    ⟨hAt.1, res, hRun, hSet⟩⟩

/-- **Flagship Persistent `TopoName` Uniqueness & `DIFF`/`WR5` Orientation Parity Theorem**:
Every emitted `TopoName` entry preserves `(srcSolid, srcFace, patchId)`, computes exact orientation
parity `orientBit = (src.orientBit ^^^ diffFlip) ^^^ isVoid` in `{0, 1}`, and maintains global
pairwise uniqueness of `(srcSolid, srcFace, patchId)` across all surviving boundary faces! -/
public theorem vkab_boolean_toponame_sound {op : Nat}
    {srcs : List VkabTopoNameModel} {isVoids : List Nat}
    (hLin : VkabLineageValid srcs isVoids) :
    let out := vkabEmitTopoNames op srcs isVoids
    out.length = srcs.length ∧
    (∀ (i : Nat) (hi : i < out.length),
      let s := srcs[i]'(by simpa [out, vkabEmitTopoNames] using hi)
      let o := out[i]'hi
      o.srcSolid = s.srcSolid ∧ o.srcFace = s.srcFace ∧ o.patchId = s.patchId ∧
      o.orientBit ≤ 1 ∧
      o.orientBit = ((s.orientBit ^^^ (if op = 2 ∧ s.srcSolid = 1 then 1 else 0)) ^^^
        isVoids.getD i 0)) ∧
    (∀ (i j : Nat) (hi : i < out.length) (hj : j < out.length),
      i ≠ j →
      ¬ ((out[i]'hi).srcSolid = (out[j]'hj).srcSolid ∧
         (out[i]'hi).srcFace = (out[j]'hj).srcFace ∧
         (out[i]'hi).patchId = (out[j]'hj).patchId)) :=
  vkab_toponame_emit_parity_and_unique hLin

/-! ## 4. Grand Unified End-to-End Theorem (`V2 + V3 + T2a + T2b + V4a + V4b`) -/

/-- **Grand Unified End-to-End Compositional Theorem (`vkernel_total_analytic_boolean_soundness`)**:
Compositionally bundles all six verified layers (`V2 → V3 → T2a/T2b → V4a → V4b`, with explicit
`V4a → V4b` packing bridge `vkab_pack_to_stepv3_scene_valid`) into one theorem certifying:
1. Closed whole-module `ModuleOk` for BOTH Stage V4a `NativeBRepVKernelAnalyticBool` (`26` C0 fns)
   AND Stage V4b `NativeBRepStepExportV3` (`33` C0 fns);
2. Stage V2 exact algebraic real-root comparison (`vkAlg_algreal_cmp_exact`) &
   Stage V3 exact cleared bivariate SSI implicit curve exactness across all `25` ordered analytic
   surface pairs (`vkSsi_implicit_curve_exact`);
3. Exact Stage V4a CSG DAG point-in-solid `Set3` soundness (`vkab_classify_point_csg_sound`),
   exact Track T2b Total Collins CAD Escalation Requicha `Set3` regularization
   (`analyticTotal_conditional_totality_set3`), and exact Stage V4a Fast-Path coincident/internal
   wall cancellation (`vkab_fast_wall_cancellation`);
4. Exact Stage V4a watertight cellular topology (`vkab_shell_watertight_twin_involution`: degree-2
   opposite-sense twin involution, no-slit linear edges, AIC 514 `WR5` outer/void cavity shells;
   plus `∀ brTwins ∈ pinchTwins, AtotalPinchTwinsValid brTwins`), persistent `TopoName` global
   uniqueness (`vkab_boolean_toponame_sound`), AND valid Stage V4b AP214 Ed.3 / AP242 curved &
   hollow STEP v3 scene/WR5 validity (`StepV3SceneValid` + `StepV3Wr5Valid`, with `CReal` cone
   `< cPi / 2` bound in `vkab_boolean_step_valid_cpi`). -/
public theorem vkernel_total_analytic_boolean_soundness
    {pA pB g : List Int} {loA hiA loB hiB : VkAlgRat} {α β : CReal}
    (hA : vkAlgIsoBracket pA loA hiA α) (hB : vkAlgIsoBracket pB loB hiB β)
    (hgA : vkAlgPoly1DividesReal g pA) (hgB : vkAlgPoly1DividesReal g pB)
    (hgCov : ∀ r : CReal, vkAlgEvalPoly1Real pA r = 0 → vkAlgEvalPoly1Real pB r = 0 →
      vkAlgEvalPoly1Real g r = 0)
    {sa sb : VkSsiSurfModel} (hsa : VkSsiSurfValid sa) (hsb : VkSsiSurfValid sb)
    {sol : VkabSolidDescModel} (hSol : VkabSolidDescValid sol) (pt : VkabPt3Model)
    (fastCells : List QcsgCellModel) (fastPatch : VkabPatchInModel)
    {base : List AtotalBaseCell2DModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {A B K : Set3} {cellRegion : Nat → Set3} {opCad capF capT : Nat}
    (hopCad : opCad ≤ 2) (hCadWf : AtotalCadWf base cells adjs)
    (hSem : AtotalCad3DSemantic base cells A B K cellRegion)
    (hSheets : AtotalSheetsWf (atotalRegularizeBool3D base cells adjs opCad) sheets)
    (hBrWf : AtotalBranchesWf branches sectors.length verts.length)
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ sectors', atotalSortAllBranchesAux sectors branches = some sectors' →
      AtotalAllBranchRingsWf (atotalRegularizeBool3D base cells adjs opCad) branches sectors')
    (hVertStars : AtotalVertStarsOk (atotalRegularizeBool3D base cells adjs opCad)
      sheets branches.length verts incids)
    (hCapF : sheets.length ≤ capF ∧ capF ≤ atotalMaxSheets)
    (hCapT : sectors.length ≤ capT ∧ capT ≤ atotalMaxSectors)
    {sh : VkabShellModel} {pinchTwins : List (List AtotalPinchTwinModel)} {stepFlags : Nat}
    (hCell : VkabWatertightCellular sh pinchTwins) (hFl : stepFlags ≤ stepV3MaxFlags)
    (hGeom : VkabShellStepGeomReady sh stepFlags)
    {opTopo : Nat} {srcs : List VkabTopoNameModel} {isVoids : List Nat}
    (hLin : VkabLineageValid srcs isVoids) :
    ModuleOk brepVKernelAnalyticBoolEnv brepVKernelAnalyticBoolMod ∧
    ModuleOk brepStepExportV3Env brepStepExportV3Mod ∧
    ((vkAlgRatToReal hiA < vkAlgRatToReal loB → α < β) ∧
     (vkAlgRatToReal hiB < vkAlgRatToReal loA → β < α) ∧
     ((∃ r : CReal, vkAlgRatToReal loA ≤ r ∧ r ≤ vkAlgRatToReal hiA ∧
       vkAlgRatToReal loB ≤ r ∧ r ≤ vkAlgRatToReal hiB ∧
       vkAlgEvalPoly1Real g r = (0 : CReal)) ↔ α = β)) ∧
    (∀ u v : CReal,
      vkSsiProjectEvalReal sa sb u v = (0 : CReal) ↔
        vkSsiImplicitReal sb (vkSsiChartPtReal sa u v) = (0 : CReal)) ∧
    (let pC : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
     let cls := vkabClassifyPointCsg sol pt
     (cls = vkabClassInside → vkabSolidSet3 sol pC) ∧
     (cls = vkabClassOutside → ¬ vkabSolidSet3 sol pC) ∧
     (cls = vkabClassInside ∨ cls = vkabClassOutside ∨ cls = vkabClassOnBoundary)) ∧
    (∃ res : AtotalPipelineResult,
      atotalRunPipeline base cells adjs sheets branches sectors opCad = some res ∧
      SetEq3 (atotalKeptSolidSet3 base res.cells3 cellRegion) (RegOp (atotalOpOfNat opCad) A B)) ∧
    (let q := vkabFastUpdatePatch fastCells fastPatch
     let kp := (fastCells.getD fastPatch.cellPos default).kept
     let kn := (fastCells.getD fastPatch.cellNeg default).kept
     (kp = kn → q.onBoundary = 0 ∧ q.outOrient = 0) ∧
     (fastPatch.coincSense ≠ 0 ∧ fastPatch.coincOwner = 1 → q.onBoundary = 0 ∧ q.outOrient = 0) ∧
     (kp ≠ kn ∧ ¬ (fastPatch.coincSense ≠ 0 ∧ fastPatch.coincOwner = 1) →
       q.onBoundary = 1 ∧ (q.outOrient = 1 ∨ q.outOrient = -1))) ∧
    (sh.hes.length = sh.edges.length * 2 ∧
     (∀ (h : Nat) (hh : h < sh.hes.length),
       let he := sh.hes[h]'hh
       let tw := sh.hes.getD he.twin default
       he.twin < sh.hes.length ∧ he.twin ≠ h ∧
       tw.twin = h ∧ tw.sense = 1 - he.sense ∧ tw.shellId = he.shellId) ∧
     (∀ (e : Nat) (he : e < sh.edges.length),
       (sh.edges[e]'he).curveKind = vkabCurveLine →
       (sh.edges[e]'he).vStart ≠ (sh.edges[e]'he).vEnd) ∧
     (∀ (solI : Nat) (hsol : solI < sh.solids.length),
       let s := sh.solids[solI]'hsol
       (sh.shells.getD s.shellStart default).isVoid = 0 ∧
       ∀ k, 1 ≤ k → k < s.shellCnt → (sh.shells.getD (s.shellStart + k) default).isVoid = 1)) ∧
    (∀ brTwins ∈ pinchTwins, AtotalPinchTwinsValid brTwins) ∧
    StepV3SceneValid (vkabShellToStepV3Scene sh stepFlags) ∧
    StepV3Wr5Valid (vkabShellToStepV3Scene sh stepFlags)
      (stepV3CanonicalSolidEnv (vkabShellToStepV3Scene sh stepFlags)) ∧
    (∀ (i j : Nat) (hi : i < (vkabEmitTopoNames opTopo srcs isVoids).length)
       (hj : j < (vkabEmitTopoNames opTopo srcs isVoids).length),
      i ≠ j →
      ¬ (((vkabEmitTopoNames opTopo srcs isVoids)[i]'hi).srcSolid =
          ((vkabEmitTopoNames opTopo srcs isVoids)[j]'hj).srcSolid ∧
         ((vkabEmitTopoNames opTopo srcs isVoids)[i]'hi).srcFace =
          ((vkabEmitTopoNames opTopo srcs isVoids)[j]'hj).srcFace ∧
         ((vkabEmitTopoNames opTopo srcs isVoids)[i]'hi).patchId =
          ((vkabEmitTopoNames opTopo srcs isVoids)[j]'hj).patchId)) := by
  have hAt := analyticTotal_conditional_totality_set3 hopCad hCadWf hSem hSheets hBrWf hSecVal
    hSecDist hSortedRings hVertStars hCapF hCapT
  obtain ⟨res, hRun, hSet, _⟩ := hAt.2
  have hStep := vkab_boolean_step_valid hCell.1 hFl hGeom
  have hTopo := vkab_boolean_toponame_sound (op := opTopo) hLin
  exact ⟨brepVKernelAnalyticBoolMod_ok, brepStepExportV3Mod_ok,
    vkAlg_algreal_cmp_exact hA hB hgA hgB hgCov,
    vkSsi_implicit_curve_exact sa sb hsa hsb,
    vkab_classify_point_csg_sound hSol pt,
    ⟨res, hRun, hSet⟩,
    vkab_fast_wall_cancellation fastCells fastPatch,
    vkab_shell_watertight_twin_involution hCell.1,
    hCell.2,
    hStep.1, hStep.2.2.2.1, hTopo.2.2⟩

/-! ## 5. 100% `#assert_std3` Compile-Time Axiom Guards -/

#assert_std3 vkabVec3ToStepV3
#assert_std3 vkabFrameToStepV3
#assert_std3 vkabVertToStepV3
#assert_std3 vkabCtrlPtToStepV3
#assert_std3 vkabKnotToStepV3
#assert_std3 vkabPt2ToStepV3
#assert_std3 vkabPcurveToStepV3
#assert_std3 vkabEdgeToStepV3
#assert_std3 vkabHeToStepV3
#assert_std3 vkabLoopToStepV3
#assert_std3 vkabFaceToStepV3
#assert_std3 vkabShellRecToStepV3
#assert_std3 vkabSolidToStepV3
#assert_std3 vkabShellToStepV3Scene
#assert_std3 VkabShellStepGeomReady
#assert_std3 vkab_pack_to_stepv3_scene_valid
#assert_std3 vkab_boolean_step_valid
#assert_std3 vkab_boolean_step_valid_cpi
#assert_std3 vkab_packed_desc_implies_stepV3SceneLiveAt
#assert_std3 vkab_shared_witness_pack_to_stepv3_export
#assert_std3 vkab_boolean_set3_sound
#assert_std3 vkab_boolean_watertight
#assert_std3 vkab_boolean_total_conditional
#assert_std3 vkab_boolean_toponame_sound
#assert_std3 vkernel_total_analytic_boolean_soundness

end LeanQbe.T.Examples.BRep.Proofs
