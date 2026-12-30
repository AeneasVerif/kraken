/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdWp
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdMath
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witness for `NativeBRepFreeformProd`
  (`BRep/Proofs/FreeformProdCallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `4` exported symbols of
   `brepFreeformProdUnit` proving **`ValidInput ∧ SufficientBuffers → rc = 1#64 ∧ ExactOutput ∧
   CReal³ MathTheorem`** (NO `rc = 1#64` hypothesis!):
   * `ffpExtrudeBezier2D_nativeSpec` (`ffp_extrudeSegPatch_valid`, convex-hull AABB containment,
     watertight closed-loop `u`-seams in `CReal³`)
   * `ffpLoftRuledAndCubic_nativeSpec` (`ffp_loftPatch_valid`, convex-hull AABB containment,
     watertight closed-loop `u`-seams & `v`-seams in `CReal³`)
   * `ffpPipeSweepFrames_nativeSpec` (`ffp_pipePatch_valid`, `ffp_pipe_nonfoldback_creal`,
     watertight shared-ring seams in `CReal³`)
   * `ffpEvalBezierSurfBox_nativeSpec` (`ffp_evalPatchPt_eq_real`, exact corner interpolation,
     `ffp_bernstein_partition_and_convex_hull` `S(u,v) ∈ AABB(control_net)` in `CReal³`)
2. Concrete bilinear rational Bézier patch evaluation witness (`witFfpPatch`, `witFfpEvalIn`)
   with `912`-byte flat arena payload `witFfpEvalPayload` for dual-arch `ByteSteps` execution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Spec

private theorem ffp_specs_nodup : (brepFreeformProdSpecs.map SpecEntry.name).Nodup := by
  have h1 : brepFreeformProdSpecs.map SpecEntry.name = brepFreeformProdMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepFreeformProdSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepFreeformProdMod_ok.nodup).1

private theorem ffp_env_has {e : SpecEntry} (hmem : e ∈ brepFreeformProdSpecs)
    (hnoex : e.noExit = false) : brepFreeformProdEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self ffp_specs_nodup).has_of_noExit_false hmem hnoex

private theorem ffp_fn_wp {f : Fn} (hf : f ∈ brepFreeformProdMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepFreeformProdEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepFreeformProdEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepFreeformProdMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def ffpArgs2 : List NativeArg := [.ptr 0, .ptr 1]
def ffpArgs3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]

/-! ## 1. Total-Correctness `nativeSpec` Bridges (All `4` Exports) -/

/-- **[EXPORT 1 Total Correctness]** Valid closed 2D cubic Bézier loop + valid workplane +
sufficient patch buffer → `rc = 1#64`, exact produced degree-(3,1) NURBS patches in memory,
exact `CReal³` convex-hull AABB containment for every patch, and watertight closed-loop seams! -/
theorem ffpExtrudeBezier2D_nativeSpec
    {inpPtr outPtr wpPtr segsPtr dstPtr : BitVec 64}
    {wp : FfpFrame} {segs : List FfpBezier2DSeg} {h : Int}
    {cap cnt0 pad0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hValid : FfpExtrudeValid wp segs h) (hCap : segs.length ≤ cap)
    (hMem : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m)
    (hRo : ∀ mR, R mR →
      FfpExtrudeInRoAt inpPtr wpPtr segsPtr segs.length h mR ∧
      FfpFrameRoAt wpPtr wp mR ∧ FfpBezier2DSegRoArrayAt segsPtr segs mR) :
    brepFreeformProdUnit.nativeSpec "brep_ffp_extrude_bezier2d" ffpArgs2
      (inpPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let ps := ffpExtrudePatches wp h segs
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
         FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m' ∧
        (∀ i (_hi : i < segs.length),
          let p := ffpExtrudeSegPatch wp h (segs.getD i default) i
          FfpPatchValid p ∧
          ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
            FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) ∧
        ∀ i (_hi : i < segs.length),
          let nxt := if i + 1 < segs.length then i + 1 else 0
          let p1 := ffpExtrudeSegPatch wp h (segs.getD i default) i
          let p2 := ffpExtrudeSegPatch wp h (segs.getD nxt default) nxt
          ffpBoundaryU1 p1 = ffpBoundaryU0 p2 ∧
          ∀ v : CReal, (0 : CReal) ≤ v → v ≤ 1 →
            ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v)
      (fun _ _ _ _ => False) := by
  have hHas : brepFreeformProdEnv.Has "brep_ffp_extrude_bezier2d" brepFfpExtrudeBezier2DSpec :=
    ffp_env_has (e := ⟨"brep_ffp_extrude_bezier2d", [i64, i64], [i64],
      brepFfpExtrudeBezier2DSpec, false⟩) (by simp [brepFreeformProdSpecs]) rfl
  have hMemFn : brep_ffp_extrude_bezier2d ∈ brepFreeformProdMod.fns := by
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  refine ⟨brep_ffp_extrude_bezier2d.body, hMemFn, ?_⟩
  exact ffp_fn_wp hMemFn (hHas (inpPtr, outPtr, ()) m _ _
    ⟨wpPtr, segsPtr, dstPtr, wp, segs, h, cap, cnt0, pad0, R, hMem, hRo,
      fun rc m' _ hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hValid, hCap⟩
        have hSeams := ffp_loft_pipe_seams_watertight.1 wp segs h hValid
        refine ⟨hRc1, hGood hRc1, fun i hi => ?_,
          fun i hi => ⟨(hSeams i hi).1, fun v _ _ => (hSeams i hi).2 v⟩⟩
        have hMemS : segs.getD i default ∈ segs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        have hPv := ffp_extrudeSegPatch_valid hValid.1
          ⟨hValid.2.2.2.1, hValid.2.2.2.2.1⟩ (hValid.2.2.2.2.2.1 _ hMemS) i
        exact ⟨hPv.1, hPv.2.2⟩⟩)

/-- **[EXPORT 2 Total Correctness]** Valid loft stations (`mode = 0` ruled or `mode = 1` cubic
Catmull-Rom) + sufficient buffer → `rc = 1#64`, exact produced NURBS patches in memory, exact
`CReal³` convex-hull AABB containment, and watertight `u`- and `v`-seams! -/
theorem ffpLoftRuledAndCubic_nativeSpec
    {inpPtr outPtr stPtr dstPtr : BitVec 64}
    {stations : List FfpRatPt3} {mSt nPts du mode pad cap cnt0 pad0 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : stations.length = mSt * nPts)
    (hValid : FfpLoftValid stations mSt nPts du mode)
    (hCap : (mSt - 1) * ffpLoopSegCount nPts du ≤ cap)
    (hMem : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m)
    (hRo : ∀ mR, R mR →
      FfpLoftInRoAt inpPtr stPtr mSt nPts du mode pad mR ∧
      FfpRatPt3RoArrayAt stPtr stations mR) :
    brepFreeformProdUnit.nativeSpec "brep_ffp_loft_ruled_and_cubic" ffpArgs2
      (inpPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let ps := ffpLoftPatches stations mSt nPts du mode
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
         FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m' ∧
        let nSegs := ffpLoopSegCount nPts du
        (∀ k sIdx, k + 1 < mSt → sIdx < nSegs →
          let p := ffpLoftPatch stations mSt nPts du mode k sIdx
          FfpPatchValid p ∧
          ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
            FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) ∧
        (∀ k sIdx, k + 1 < mSt → sIdx < nSegs →
          let nxt := if sIdx + 1 < nSegs then sIdx + 1 else 0
          let p1 := ffpLoftPatch stations mSt nPts du mode k sIdx
          let p2 := ffpLoftPatch stations mSt nPts du mode k nxt
          ffpBoundaryU1 p1 = ffpBoundaryU0 p2 ∧
          ∀ v : CReal, (0 : CReal) ≤ v → v ≤ 1 →
            ffpEvalSurfReal p1 1 v = ffpEvalSurfReal p2 0 v) ∧
        (∀ k sIdx, k + 2 < mSt → sIdx < nSegs →
          let p1 := ffpLoftPatch stations mSt nPts du mode k sIdx
          let p2 := ffpLoftPatch stations mSt nPts du mode (k + 1) sIdx
          ffpBoundaryV1 p1 = ffpBoundaryV0 p2))
      (fun _ _ _ _ => False) := by
  have hHas : brepFreeformProdEnv.Has "brep_ffp_loft_ruled_and_cubic"
      brepFfpLoftRuledAndCubicSpec :=
    ffp_env_has (e := ⟨"brep_ffp_loft_ruled_and_cubic", [i64, i64], [i64],
      brepFfpLoftRuledAndCubicSpec, false⟩) (by simp [brepFreeformProdSpecs]) rfl
  have hMemFn : brep_ffp_loft_ruled_and_cubic ∈ brepFreeformProdMod.fns := by
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  refine ⟨brep_ffp_loft_ruled_and_cubic.body, hMemFn, ?_⟩
  exact ffp_fn_wp hMemFn (hHas (inpPtr, outPtr, ()) m _ _
    ⟨stPtr, dstPtr, stations, mSt, nPts, du, mode, pad, cap, cnt0, pad0, R,
      hLen, hMem, hRo, fun rc m' _ hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hValid, hCap⟩
        have hSeams := ffp_loft_pipe_seams_watertight.2.1 stations mSt nPts du mode hValid
        refine ⟨hRc1, hGood hRc1, fun k sIdx hk hs => ?_,
          fun k sIdx hk hs => ⟨(hSeams.1 k sIdx hk hs).1,
            fun v _ _ => (hSeams.1 k sIdx hk hs).2 v⟩,
          fun k sIdx hk hs => (hSeams.2 k sIdx hk hs).1⟩
        have hPv := ffp_loftPatch_valid hValid hk hs
        exact ⟨hPv.1, hPv.2.2⟩⟩)

/-- **[EXPORT 3 Total Correctness]** Valid orthonormal parallel-transport pipe frames + non-foldback
profile + sufficient buffer → `rc = 1#64`, exact swept tube NURBS patches in memory, exact
`CReal` non-foldback clearance `((u² + v²) * κ² < 1)`, convex-hull AABB containment, and watertight
shared-ring seams! -/
theorem ffpPipeSweepFrames_nativeSpec
    {inpPtr outPtr frPtr prPtr dstPtr : BitVec 64}
    {frames : List FfpFrame} {profile : List FfpRatPt2}
    {du curvDen mode pad cap cnt0 pad0 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hValid : FfpPipeValid frames profile du curvDen mode)
    (hCap : (frames.length - 1) * ffpLoopSegCount profile.length du ≤ cap)
    (hMem : (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) m)
    (hRo : ∀ mR, R mR →
      FfpPipeInRoAt inpPtr frPtr prPtr frames.length profile.length du curvDen mode pad mR ∧
      FfpFrameRoArrayAt frPtr frames mR ∧ FfpRatPt2RoArrayAt prPtr profile mR) :
    brepFreeformProdUnit.nativeSpec "brep_ffp_pipe_sweep_frames" ffpArgs2
      (inpPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let ps := ffpPipePatches frames profile du mode
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆
         FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) m' ∧
        (∀ fr ∈ frames, ∀ pr ∈ profile,
          let u := CReal.ofRat (pr.wu : Rat) / CReal.ofRat (pr.w : Rat)
          let v := CReal.ofRat (pr.wv : Rat) / CReal.ofRat (pr.w : Rat)
          let k := CReal.ofRat (fr.curvNum : Rat) / CReal.ofRat (curvDen : Rat)
          (u * u + v * v) * (k * k) < (1 : CReal)) ∧
        let nSegs := ffpLoopSegCount profile.length du
        (∀ k sIdx, k + 1 < frames.length → sIdx < nSegs →
          let p := ffpLoftPatch (ffpPipeStations frames profile) frames.length profile.length
            du mode k sIdx
          FfpPatchValid p ∧
          ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
            FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) ∧
        (∀ k sIdx, k + 2 < frames.length → sIdx < nSegs →
          let p1 := ffpLoftPatch (ffpPipeStations frames profile) frames.length profile.length
            du mode k sIdx
          let p2 := ffpLoftPatch (ffpPipeStations frames profile) frames.length profile.length
            du mode (k + 1) sIdx
          ffpBoundaryV1 p1 = ffpBoundaryV0 p2))
      (fun _ _ _ _ => False) := by
  have hHas : brepFreeformProdEnv.Has "brep_ffp_pipe_sweep_frames"
      brepFfpPipeSweepFramesSpec :=
    ffp_env_has (e := ⟨"brep_ffp_pipe_sweep_frames", [i64, i64], [i64],
      brepFfpPipeSweepFramesSpec, false⟩) (by simp [brepFreeformProdSpecs]) rfl
  have hMemFn : brep_ffp_pipe_sweep_frames ∈ brepFreeformProdMod.fns := by
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  refine ⟨brep_ffp_pipe_sweep_frames.body, hMemFn, ?_⟩
  exact ffp_fn_wp hMemFn (hHas (inpPtr, outPtr, ()) m _ _
    ⟨frPtr, prPtr, dstPtr, frames, profile, du, curvDen, mode, pad, cap, cnt0, pad0, R,
      hMem, hRo, fun rc m' _ hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hValid, hCap⟩
        have hSeams := ffp_loft_pipe_seams_watertight.2.2 frames profile du curvDen mode hValid
        refine ⟨hRc1, hGood hRc1, ffp_pipe_nonfoldback_creal hValid, fun k sIdx hk hs => ?_,
          fun k sIdx hk hs => (hSeams.2 k sIdx hk hs).1⟩
        have hPv := ffp_pipePatch_valid hValid hk hs
        exact ⟨hPv.1, hPv.2.2⟩⟩)

/-- **[EXPORT 4 Total Correctness]** Valid rational Bézier patch + rational parameter `(pu/qu,
pv/qv) ∈ [0,1]²` → `rc = 1#64`, exact evaluated point & tight convex-hull AABB in memory, exact
`CReal³` evaluation equality `ffpRatPt3ToReal (ffpEvalPatchPt ...) = ffpEvalSurfReal pt u v`, AND
`∀ u v ∈ [0,1], S(u,v) ∈ AABB(control_net)`! -/
theorem ffpEvalBezierSurfBox_nativeSpec
    {pPtr inpPtr outPtr : BitVec 64} {pt : FfpPatch} {inp : FfpEvalInModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : FfpEvalOk pt inp)
    (hMem : (FfpEvalOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → FfpPatchRoAt pPtr pt mR ∧ FfpEvalInRoAt inpPtr inp mR) :
    brepFreeformProdUnit.nativeSpec "brep_ffp_eval_bezier_surf_box" ffpArgs3
      (pPtr, inpPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let outM : FfpEvalOutModel :=
          { pt := ffpEvalPatchPt pt inp.pu inp.qu inp.pv inp.qv
            computedAabb := ffpComputePatchAabb pt }
        (FfpEvalOutAt outPtr outM ⋆ R) m' ∧
        ffpRatPt3ToReal outM.pt =
          ffpEvalSurfReal pt
            (CReal.ofRat (inp.pu : Rat) / CReal.ofRat (inp.qu : Rat))
            (CReal.ofRat (inp.pv : Rat) / CReal.ofRat (inp.qv : Rat)) ∧
        ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          FfpPtInBoxReal outM.computedAabb (ffpEvalSurfReal pt u v))
      (fun _ _ _ _ => False) := by
  have hHas : brepFreeformProdEnv.Has "brep_ffp_eval_bezier_surf_box"
      brepFfpEvalBezierSurfBoxSpec :=
    ffp_env_has (e := ⟨"brep_ffp_eval_bezier_surf_box", [i64, i64, i64], [i64],
      brepFfpEvalBezierSurfBoxSpec, false⟩) (by simp [brepFreeformProdSpecs]) rfl
  have hMemFn : brep_ffp_eval_bezier_surf_box ∈ brepFreeformProdMod.fns := by
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  refine ⟨brep_ffp_eval_bezier_surf_box.body, hMemFn, ?_⟩
  exact ffp_fn_wp hMemFn (hHas (pPtr, inpPtr, outPtr, ()) m _ _
    ⟨pt, inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      have hEnc := ffp_computePatchAabb_encloses hOk.1
      refine ⟨hRc1, hGood hRc1,
        ffp_evalPatchPt_eq_real hOk.1 hOk.2.1 hOk.2.2.2.1 hOk.2.2.2.2.1 hOk.2.2.2.2.2.2.1,
        fun u v hu0 hu1 hv0 hv1 =>
          (ffp_bernstein_partition_and_convex_hull hOk.1 hEnc.1 hEnc.2.2 u v hu0 hu1 hv0 hv1).2⟩⟩)

/-! ## 2. Concrete Non-Vacuity Arena Payload (`912` bytes) for `eval_bezier_surf_box` -/

/-- Concrete bilinear unit square patch (`degU = 1, degV = 1`, `ctrl` in `[0,10] × [0,10] × {0}`).
-/
def witFfpCtrl : List FfpRatPt3 :=
  [ { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 10, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 },
    { wx := 10, wy := 0, wz := 0, w := 1 },  { wx := 10, wy := 10, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 },
    { wx := 0, wy := 0, wz := 0, w := 1 },   { wx := 0, wy := 0, wz := 0, w := 1 } ]

def witFfpPatch : FfpPatch :=
  { degU := 1, degV := 1, patchId := 0, nKnotsU := 4, nKnotsV := 4
    seamFlags := 0, pad0 := 0, pad1 := 0
    aabb := { xmin := 0, xmax := 10, ymin := 0, ymax := 10, zmin := 0, zmax := 0
              scaleDen := 1, pad := 0 }
    knotsU := ffpClampedKnots 1, knotsV := ffpClampedKnots 1, ctrl := witFfpCtrl }

def witFfpEvalIn : FfpEvalInModel :=
  { pu := 1, qu := 2, pv := 1, qv := 2, checkAabb := 1, pad := 0 }

theorem witFfpEvalOk : FfpEvalOk witFfpPatch witFfpEvalIn := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun i j hi hj => ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun _ => ⟨by unfold FfpBoxValid ffpInPosBound ffpInBound ffpPatchCoordBound ffpPatchWeightMax
                 decide,
      fun i j hi hj => ?_⟩⟩
  · change i ≤ 1 at hi; change j ≤ 1 at hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [witFfpPatch, witFfpCtrl, ffpCtrlAt, FfpPatchPtValid, ffpInBound, ffpInPosBound,
        ffpPatchCoordBound, ffpPatchWeightMax]
  · change i ≤ 1 at hi; change j ≤ 1 at hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [witFfpPatch, witFfpCtrl, ffpCtrlAt, FfpPtInBox]

abbrev ffpLe64 (x : BitVec 64) : List UInt8 := Int.toBytes 8 x.toInt

def ffpPatchBytes (p : FfpPatch) : List UInt8 :=
  ([ BitVec.ofNat 64 p.degU, BitVec.ofNat 64 p.degV, BitVec.ofNat 64 p.patchId
   , BitVec.ofNat 64 p.nKnotsU, BitVec.ofNat 64 p.nKnotsV
   , BitVec.ofNat 64 p.seamFlags, BitVec.ofNat 64 p.pad0, BitVec.ofNat 64 p.pad1
   , BitVec.ofInt 64 p.aabb.xmin, BitVec.ofInt 64 p.aabb.xmax
   , BitVec.ofInt 64 p.aabb.ymin, BitVec.ofInt 64 p.aabb.ymax
   , BitVec.ofInt 64 p.aabb.zmin, BitVec.ofInt 64 p.aabb.zmax
   , BitVec.ofInt 64 p.aabb.scaleDen, BitVec.ofInt 64 p.aabb.pad ] ++
   p.knotsU.map (BitVec.ofNat 64) ++ p.knotsV.map (BitVec.ofNat 64) ++
   p.ctrl.flatMap (fun c =>
     [BitVec.ofInt 64 c.wx, BitVec.ofInt 64 c.wy, BitVec.ofInt 64 c.wz,
       BitVec.ofInt 64 c.w])).flatMap
    ffpLe64

def witFfpEvalInBytes : List UInt8 :=
  ffpLe64 1#64 ++ ffpLe64 2#64 ++ ffpLe64 1#64 ++ ffpLe64 2#64 ++ ffpLe64 1#64 ++ ffpLe64 0#64

/-- `912`-byte flat arena: `patch` (`0..767`), `inp` (`768..815`), `out` (`816..911`). -/
def witFfpEvalPayload : List UInt8 :=
  ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes ++ List.replicate 96 0

private theorem ffp_flatMap_le64_length (ws : List (BitVec 64)) :
    (ws.flatMap ffpLe64).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons, List.length_append,
      show (ffpLe64 w).length = 8 from Int.toBytes_length 8 w.toInt, ih, List.length_cons]
    omega

theorem witFfpEvalPayload_length : witFfpEvalPayload.length = 912 := by
  unfold witFfpEvalPayload ffpPatchBytes witFfpEvalInBytes
  rw [List.length_append, List.length_append, ffp_flatMap_le64_length, List.length_replicate]
  have hL1 : ([ BitVec.ofNat 64 witFfpPatch.degU, BitVec.ofNat 64 witFfpPatch.degV
   , BitVec.ofNat 64 witFfpPatch.patchId, BitVec.ofNat 64 witFfpPatch.nKnotsU
   , BitVec.ofNat 64 witFfpPatch.nKnotsV, BitVec.ofNat 64 witFfpPatch.seamFlags
   , BitVec.ofNat 64 witFfpPatch.pad0, BitVec.ofNat 64 witFfpPatch.pad1
   , BitVec.ofInt 64 witFfpPatch.aabb.xmin, BitVec.ofInt 64 witFfpPatch.aabb.xmax
   , BitVec.ofInt 64 witFfpPatch.aabb.ymin, BitVec.ofInt 64 witFfpPatch.aabb.ymax
   , BitVec.ofInt 64 witFfpPatch.aabb.zmin, BitVec.ofInt 64 witFfpPatch.aabb.zmax
   , BitVec.ofInt 64 witFfpPatch.aabb.scaleDen, BitVec.ofInt 64 witFfpPatch.aabb.pad ] ++
   witFfpPatch.knotsU.map (BitVec.ofNat 64) ++ witFfpPatch.knotsV.map (BitVec.ofNat 64) ++
   witFfpPatch.ctrl.flatMap (fun c =>
     [BitVec.ofInt 64 c.wx, BitVec.ofInt 64 c.wy, BitVec.ofInt 64 c.wz,
       BitVec.ofInt 64 c.w])).length = 96 := by
    decide
  have hL2 : (ffpLe64 1#64 ++ ffpLe64 2#64 ++ ffpLe64 1#64 ++ ffpLe64 2#64 ++
      ffpLe64 1#64 ++ ffpLe64 0#64).length = 48 := by
    simp [ffpLe64, Int.toBytes_length]
  rw [hL1, hL2]

private theorem ffp_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem ffp_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem ffp_rep0_to_array64 (p : BitVec 64) (n : Nat) (hfit : 8 * n ≤ 2 ^ 64) :
    array64 p (List.replicate n (0#64 : BitVec 64)) ((List.replicate (8 * n) 0).At p) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, array64]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | succ k ih =>
    have h8 : List.replicate (8 * (k + 1)) (0 : UInt8) =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0 := by
      have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
      rw [h0, ← ffp_rep_add]; congr 1; omega
    rw [h8]
    have hsp := ffp_at_append (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * k) 0) p (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsp
    simp only [List.replicate_succ, array64]
    exact sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by omega)) hsp

private theorem ffp_rep0_to_evalOutSlot (p : BitVec 64) :
    FfpEvalOutSlot p ((List.replicate 96 0).At p) := by
  have hSp : List.replicate 96 (0 : UInt8) = List.replicate 32 0 ++ List.replicate 64 0 := by
    rw [← ffp_rep_add]
  rw [hSp]
  have hA := ffp_at_append (List.replicate 32 0) (List.replicate 64 0) p (by decide)
  rw [List.length_replicate] at hA
  have h1 : FfpRatPt3Slot p ((List.replicate 32 0).At p) :=
    ⟨List.replicate 4 0#64, List.length_replicate, ffp_rep0_to_array64 p 4 (by decide)⟩
  have h2 : FfpBox3Slot (p + 32#64) ((List.replicate 64 0).At (p + 32#64)) :=
    ⟨List.replicate 8 0#64, List.length_replicate, ffp_rep0_to_array64 (p + 32#64) 8 (by decide)⟩
  exact sep_mono (fun _ he => he ▸ h1) (sep_mono_r (fun _ he => he ▸ h2) hA)

private theorem ffp_loadVal64_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 64) (hFit : bs.length < 2 ^ 63) (hOff : off + 8 ≤ bs.length)
    (hSl : (bs.drop off).take 8 = Int.toBytes 8 v.toInt) :
    loadVal (bs.At base) i64 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := ffp_at_append (bs.take off)
    ((bs.drop off).take 8 ++ bs.drop (off + 8)) base (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := ffp_at_append ((bs.drop off).take 8) (bs.drop (off + 8))
    (base + BitVec.ofNat 64 off) (by simp; omega)
  rw [hSl] at hB
  have hCell : (cell64 (base + BitVec.ofNat 64 off) v ⋆
      (Eq ((bs.take off).At base) ⋆
       Eq ((bs.drop (off + 8)).At (base + BitVec.ofNat 64 off +
         BitVec.ofNat 64 (Int.toBytes 8 v.toInt).length))))
      ((bs.take off ++ (Int.toBytes 8 v.toInt ++ bs.drop (off + 8))).At base) := by
    have h1 : (Eq ((bs.take off).At base) ⋆
        (cell64 (base + BitVec.ofNat 64 off) v ⋆
         Eq ((bs.drop (off + 8)).At (base + BitVec.ofNat 64 off +
           BitVec.ofNat 64 (Int.toBytes 8 v.toInt).length))))
        ((bs.take off ++ (Int.toBytes 8 v.toInt ++ bs.drop (off + 8))).At base) := by
      rw [← hSl]; exact sep_mono_r (fun _ he => he ▸ (hSl ▸ hB)) hA
    fperm h1
  rw [hSplit, hSl]; exact loadVal_cell64 hCell

private theorem ffp_flatMap_le64_to_array64 (p : BitVec 64) (ws : List (BitVec 64))
    (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws ((ws.flatMap ffpLe64).At p) := by
  induction ws generalizing p with
  | nil =>
    simp only [List.flatMap_nil, array64]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | cons w rest ih =>
    rw [List.flatMap_cons]
    have hsp := ffp_at_append (ffpLe64 w) (rest.flatMap ffpLe64) p
      (by rw [show (ffpLe64 w).length = 8 from Int.toBytes_length 8 w.toInt,
            ffp_flatMap_le64_length]; simp at hfit; omega)
    rw [show (ffpLe64 w).length = 8 from Int.toBytes_length 8 w.toInt] at hsp
    simp only [array64]
    exact sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by simp at hfit; omega)) hsp

private theorem ffp_array64_loadVal (p : BitVec 64) (ws : List (BitVec 64)) {m : Mem 64}
    (hm : array64 p ws m) (i : Nat) (hi : i < ws.length) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  induction ws generalizing p m i with
  | nil => cases hi
  | cons w rest ih =>
    simp only [array64] at hm
    cases i with
    | zero => simpa using loadVal_cell64 hm
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      obtain ⟨m2, m1, hu, hdj, h2, h1⟩ :=
        sep_iff.mp (by fperm hm : (array64 (p + 8#64) rest ⋆ cell64 p w) m)
      have hEq : (Eq m2 ⋆ cell64 p w) m := sep_iff.mpr ⟨m2, m1, hu, hdj, rfl, h1⟩
      have hAddr : p + BitVec.ofNat 64 (8 * (k + 1)) = p + 8#64 + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [hAddr]
      exact loadVal_frame hEq (ih (p + 8#64) h2 k hk)

private theorem ffp_evalPayload_ro_in (base : BitVec 64) :
    let mRo := (ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base
    FfpPatchRoAt base witFfpPatch mRo ∧
    FfpEvalInRoAt (base + 768#64) witFfpEvalIn mRo := by
  let allWs : List (BitVec 64) :=
    [ BitVec.ofNat 64 witFfpPatch.degU, BitVec.ofNat 64 witFfpPatch.degV
    , BitVec.ofNat 64 witFfpPatch.patchId, BitVec.ofNat 64 witFfpPatch.nKnotsU
    , BitVec.ofNat 64 witFfpPatch.nKnotsV, BitVec.ofNat 64 witFfpPatch.seamFlags
    , BitVec.ofNat 64 witFfpPatch.pad0, BitVec.ofNat 64 witFfpPatch.pad1
    , BitVec.ofInt 64 witFfpPatch.aabb.xmin, BitVec.ofInt 64 witFfpPatch.aabb.xmax
    , BitVec.ofInt 64 witFfpPatch.aabb.ymin, BitVec.ofInt 64 witFfpPatch.aabb.ymax
    , BitVec.ofInt 64 witFfpPatch.aabb.zmin, BitVec.ofInt 64 witFfpPatch.aabb.zmax
    , BitVec.ofInt 64 witFfpPatch.aabb.scaleDen, BitVec.ofInt 64 witFfpPatch.aabb.pad ] ++
    witFfpPatch.knotsU.map (BitVec.ofNat 64) ++ witFfpPatch.knotsV.map (BitVec.ofNat 64) ++
    witFfpPatch.ctrl.flatMap (fun c =>
      [BitVec.ofInt 64 c.wx, BitVec.ofInt 64 c.wy, BitVec.ofInt 64 c.wz, BitVec.ofInt 64 c.w]) ++
    [1#64, 2#64, 1#64, 2#64, 1#64, 0#64]
  have hAllLen : allWs.length = 102 := by decide
  have hBytesEq : ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes = allWs.flatMap ffpLe64 := by
    simp only [ffpPatchBytes, witFfpEvalInBytes, allWs, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
  have hArr : array64 base allWs ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) := by
    rw [hBytesEq]; exact ffp_flatMap_le64_to_array64 base allWs (by rw [hAllLen]; decide)
  have hAt : ∀ (idx : Nat) (hi : idx < allWs.length),
      loadVal ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) i64
        (base + BitVec.ofNat 64 (8 * idx)) = some (allWs[idx]'hi) :=
    ffp_array64_loadVal base allWs hArr
  have hAtOff : ∀ (bIdx offIdx : Nat) (hi : bIdx + offIdx < allWs.length),
      loadVal ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) i64
        (base + BitVec.ofNat 64 (8 * bIdx) + BitVec.ofNat 64 (8 * offIdx)) =
        some (allWs[bIdx + offIdx]'hi) := by
    intro bIdx offIdx hi
    have hA : base + BitVec.ofNat 64 (8 * bIdx) + BitVec.ofNat 64 (8 * offIdx) =
        base + BitVec.ofNat 64 (8 * (bIdx + offIdx)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hA]; exact hAt (bIdx + offIdx) hi
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide,
      by simpa [allWs, witFfpPatch] using hAt 0 (by omega),
      by simpa [allWs, witFfpPatch] using hAt 1 (by omega),
      ⟨⟨by unfold ffpInI64; decide, by unfold ffpInI64; decide,
        by unfold ffpInI64; decide, by unfold ffpInI64; decide,
        by unfold ffpInI64; decide, by unfold ffpInI64; decide,
        by unfold ffpInI64; decide, by unfold ffpInI64; decide⟩,
       by simpa [allWs, witFfpPatch] using hAt 8 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 1 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 2 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 3 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 4 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 5 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 6 (by omega),
       by simpa [allWs, witFfpPatch] using hAtOff 8 7 (by omega)⟩,
      ⟨by decide, fun k hk => ?_⟩⟩
    have hk16 : k < 16 := by simp [witFfpPatch, witFfpCtrl] at hk; exact hk
    have hGet : witFfpPatch.ctrl[k]'hk = witFfpPatch.ctrl.getD k default := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hGet]
    have hAddr0 : ∀ j : Nat, j < 16 →
        base + 256#64 + BitVec.ofNat 64 (32 * j) = base + BitVec.ofNat 64 (8 * (32 + 4 * j)) := by
      intro j hj; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hAddrD : ∀ (j d : Nat), j < 16 → d < 4 →
        base + 256#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * d) =
        base + BitVec.ofNat 64 (8 * (32 + 4 * j + d)) := by
      intro j d hj hd; rw [hAddr0 j hj, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hAtD : ∀ (idx : Nat), idx < allWs.length →
        loadVal ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) i64
          (base + BitVec.ofNat 64 (8 * idx)) = some (allWs.getD idx 0#64) := fun idx hi => by
      have hG : allWs[idx]'hi = allWs.getD idx 0#64 := by simp [List.getD_eq_getElem?_getD, hi]
      rw [← hG]; exact hAt idx hi
    have hCheck : ∀ (j : Nat), j < 16 →
        let c := witFfpPatch.ctrl.getD j default
        FfpRatPt3InI64 c ∧
        allWs.getD (32 + 4 * j) 0#64 = BitVec.ofInt 64 c.wx ∧
        allWs.getD (32 + 4 * j + 1) 0#64 = BitVec.ofInt 64 c.wy ∧
        allWs.getD (32 + 4 * j + 2) 0#64 = BitVec.ofInt 64 c.wz ∧
        allWs.getD (32 + 4 * j + 3) 0#64 = BitVec.ofInt 64 c.w := by
      intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
          j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by unfold ffpInI64; decide, by unfold ffpInI64; decide,
                by unfold ffpInI64; decide, by unfold ffpInI64; decide⟩,
          by decide, by decide, by decide, by decide⟩
    have hc := hCheck k hk16
    dsimp only at hc
    exact ⟨hc.1,
      by rw [hAddr0 k hk16, ← hc.2.1]; exact hAtD (32 + 4 * k) (by rw [hAllLen]; omega),
      by rw [hAddrD k 1 hk16 (by decide), ← hc.2.2.1]; exact hAtD (32 + 4 * k +
        1) (by rw [hAllLen]; omega),
      by rw [hAddrD k 2 hk16 (by decide), ← hc.2.2.2.1]; exact hAtD (32 + 4 * k +
        2) (by rw [hAllLen]; omega),
      by rw [hAddrD k 3 hk16 (by decide), ← hc.2.2.2.2]; exact hAtD (32 + 4 * k +
        3) (by rw [hAllLen]; omega)⟩
  · have hAtOffD : ∀ (bIdx offIdx : Nat), bIdx + offIdx < allWs.length →
        loadVal ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) i64
          (base + BitVec.ofNat 64 (8 * bIdx) + BitVec.ofNat 64 (8 * offIdx)) =
          some (allWs.getD (bIdx + offIdx) 0#64) := fun bIdx offIdx hi => by
      have hG : allWs[bIdx + offIdx]'hi = allWs.getD (bIdx + offIdx) 0#64 := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [← hG]; exact hAtOff bIdx offIdx hi
    have h96 : allWs.getD 96 0#64 = 1#64 := by decide
    have h97 : allWs.getD 97 0#64 = 2#64 := by decide
    have h98 : allWs.getD 98 0#64 = 1#64 := by decide
    have h99 : allWs.getD 99 0#64 = 2#64 := by decide
    have h100 : allWs.getD 100 0#64 = 1#64 := by decide
    have h101 : allWs.getD 101 0#64 = 0#64 := by decide
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by have hG : allWs[96]'(by rw [hAllLen]; omega) = allWs.getD 96 0#64 := by
           simp [List.getD_eq_getElem?_getD, hAllLen]
         rw [show BitVec.ofNat 64 witFfpEvalIn.pu = allWs[96]'(by rw [hAllLen]; omega) from
           hG.symm ▸ h96.symm]
         exact hAt 96 (by rw [hAllLen]; omega),
      by rw [show BitVec.ofNat 64 witFfpEvalIn.qu = allWs.getD (96 + 1) 0#64 from h97.symm]
         exact hAtOffD 96 1 (by rw [hAllLen]; omega),
      by rw [show BitVec.ofNat 64 witFfpEvalIn.pv = allWs.getD (96 + 2) 0#64 from h98.symm]
         exact hAtOffD 96 2 (by rw [hAllLen]; omega),
      by rw [show BitVec.ofNat 64 witFfpEvalIn.qv = allWs.getD (96 + 3) 0#64 from h99.symm]
         exact hAtOffD 96 3 (by rw [hAllLen]; omega),
      by rw [show BitVec.ofNat 64 witFfpEvalIn.checkAabb = allWs.getD (96 + 4) 0#64 from h100.symm]
         exact hAtOffD 96 4 (by rw [hAllLen]; omega),
      by rw [show BitVec.ofNat 64 witFfpEvalIn.pad = allWs.getD (96 + 5) 0#64 from h101.symm]
         exact hAtOffD 96 5 (by rw [hAllLen]; omega)⟩

/-- Splits `witFfpEvalPayload.At base` into `(FfpEvalOutSlot (base + 816) ⋆ R)` with RO inputs. -/
theorem witFfpEvalPayload_split (base : BitVec 64) :
    let R : Mem 64 → Prop := Eq ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base)
    (FfpEvalOutSlot (base + 816#64) ⋆ R) (witFfpEvalPayload.At base) ∧
    (∀ mR, R mR → FfpPatchRoAt base witFfpPatch mR ∧
      FfpEvalInRoAt (base + 768#64) witFfpEvalIn mR) := by
  have hLen1 : (ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).length = 816 := by
    have hTot := witFfpEvalPayload_length
    unfold witFfpEvalPayload at hTot
    rw [List.length_append, List.length_replicate] at hTot; omega
  have hApp : witFfpEvalPayload =
      (ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes) ++ List.replicate 96 0 := rfl
  have hSep := ffp_at_append (ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes)
    (List.replicate 96 0) base (by rw [hLen1, List.length_replicate]; decide)
  rw [hLen1] at hSep
  have hS1 : (Eq ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At base) ⋆
      FfpEvalOutSlot (base + 816#64)) (witFfpEvalPayload.At base) := by
    rw [hApp]; exact sep_mono_r (fun _ he => he ▸ ffp_rep0_to_evalOutSlot (base + 816#64)) hSep
  exact ⟨by fperm hS1, fun _ hr => hr ▸ ffp_evalPayload_ro_in base⟩

end

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 ffpArgs2
#assert_std3 ffpArgs3
#assert_std3 ffpExtrudeBezier2D_nativeSpec
#assert_std3 ffpLoftRuledAndCubic_nativeSpec
#assert_std3 ffpPipeSweepFrames_nativeSpec
#assert_std3 ffpEvalBezierSurfBox_nativeSpec
#assert_std3 witFfpCtrl
#assert_std3 witFfpPatch
#assert_std3 witFfpEvalIn
#assert_std3 witFfpEvalOk
#assert_std3 ffpPatchBytes
#assert_std3 witFfpEvalInBytes
#assert_std3 witFfpEvalPayload
#assert_std3 witFfpEvalPayload_length
#assert_std3 witFfpEvalPayload_split

end LeanQbe.T.Examples.BRep.Proofs
