/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiUnit
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchMath
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchPruneMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiKrawczykIvMath
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiKrawczykMath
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
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witness
  (`BRep/Proofs/NurbsSsiCallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `7` exported symbols of
   `brepNurbsSsiUnit` proving **`ValidInput → rc = 1#64 ∧ ExactOutput ∧ CReal³ MathTheorem`**
   (NO `rc = 1#64` hypothesis!):
   * `nurbsSsiEvalRatCurve_nativeSpec` (**Export 1**: exact Cox-de Boor `CReal³` + `w > 0`)
   * `nurbsSsiKnotInsertCurve_nativeSpec` (**Export 2**: exact Böhm invariance `CReal³`)
   * `nurbsSsiSubdividePatchUv_nativeSpec` (**Export 3**: exact de Casteljau + convex-hull AABB)
   * `nurbsSsiRevolveCurvePatch_nativeSpec` (**Export 4**: exact 4-quadrant circle + seams)
   * `nurbsSsiAnalyticHullPrune_nativeSpec` (**Export 5**: zero-false-pruning `Plane`..`Sphere`)
   * `nurbsSsiPatchPairPruneAndCone_nativeSpec` (**Export 6**: disjointness & transversality)
   * `nurbsSsiRayPatchKrawczykCert_nativeSpec` (**Export 7**: AABB exclusion + unique transverse
     root)
2. Concrete non-vacuous rational NURBS × Cylinder witness (`witNsCyl` × `witNsPatch`, `664`-byte
   flat arena payload `witNsPrunePayload`) for dual-arch `Amd64` & `Arm64` `ByteSteps` witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem ns_specs_nodup : (nurbsSsiSpecs.map SpecEntry.name).Nodup := by
  have h1 : nurbsSsiSpecs.map SpecEntry.name = brepNurbsSsiMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepNurbsSsiSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepNurbsSsiMod_ok.nodup).1

private theorem ns_env_has {e : SpecEntry} (hmem : e ∈ nurbsSsiSpecs) (hnoex : e.noExit = false) :
    brepNurbsSsiEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self ns_specs_nodup).has_of_noExit_false hmem hnoex

private theorem ns_fn_wp {f : Fn} (hf : f ∈ brepNurbsSsiMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepNurbsSsiEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepNurbsSsiEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepNurbsSsiMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def nsArgs3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]
def nsArgs4 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3]
def nsArgs5 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3, .ptr 4]
def nsArgsCurveEval : List NativeArg := [.ptr 0, .imm 0, .imm 0, .ptr 3]
def nsArgsSubdiv : List NativeArg := [.ptr 0, .imm 0, .ptr 2, .ptr 3, .ptr 4]
def nsArgsRevolve : List NativeArg := [.ptr 0, .ptr 1, .imm 0, .ptr 3]

/-! ## 1. Unconditional Total-Correctness `nativeSpec` Bridges (All `7` Exports) -/

/-- **[EXPORT 1 Total Correctness]** Valid clamped rational B-spline curve + rational `t ∈ [0, 1]`
→ `rc = 1#64`, exact homogeneous `(X, Y, Z, W)` & tangent in memory, `W > 0`, and exact
Cox-de Boor equality in `CReal³`! -/
theorem nurbsSsiEvalRatCurve_nativeSpec {cPtr outPtr : BitVec 64} {c : NurbsSsiCurveModel}
    {tNum tDen : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hCNe : cPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hValid : NurbsSsiCurveValid c 16 65536 2048)
    (htD1 : 1 ≤ tDen) (htD10 : tDen ≤ 10) (htN0 : 0 ≤ tNum) (htNLe : tNum ≤ tDen)
    (hMem : (NurbsSsiEvalOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_eval_rat_curve" nsArgsCurveEval
      (cPtr, BitVec.ofInt 64 tNum, BitVec.ofInt 64 tDen, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := nurbsSsiEvalCurve c tNum tDen
        (NurbsSsiEvalOutAt outPtr o ⋆ R) m' ∧
        0 < o.w ∧
        (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
         nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
         nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
        nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_eval_rat_curve" nurbsSsiEvalRatCurveSpec :=
    ns_env_has (e := ⟨"brep_nurbs_eval_rat_curve", [i64, i64, i64, i64], [i64],
      nurbsSsiEvalRatCurveSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_eval_rat_curve ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_eval_rat_curve.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (cPtr, BitVec.ofInt 64 tNum, BitVec.ofInt 64 tDen, outPtr, ()) m _ _
    (Or.inr ⟨c, tNum, tDen, R, hCNe, hOutNe,
      by unfold NurbsSsiInI64; omega, by unfold NurbsSsiInI64; omega,
      rfl, rfl, hMem, hRo, fun rc m' hIff _ hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hValid, htD1, htD10, htN0, htNLe⟩
        have hMath := nurbs_eval_rat_curve_exact hValid htD1 htD10 htN0 htNLe
        exact ⟨hRc1, hGood hRc1, hMath.1, hMath.2⟩⟩))

/-- **[EXPORT 2 Total Correctness]** Valid clamped rational B-spline curve + interior `t* ∈ (0, 1)`
→ `rc = 1#64`, exact Böhm-inserted curve in memory, positive weights, AND exact geometric
invariance `eval(inserted, t) = eval(orig, t)` for ALL `t ∈ [0, 1]` in `CReal³`! -/
theorem nurbsSsiKnotInsertCurve_nativeSpec {inPtr outPtr : BitVec 64} {c : NurbsSsiCurveModel}
    {tNum tDen : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hValid : NurbsSsiCurveValid c 15 4096 256)
    (htD1 : 1 ≤ tDen) (htD8 : tDen ≤ 8) (htN0 : 0 < tNum) (htNLt : tNum < tDen)
    (hMem : (NurbsSsiCurveSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_knot_insert_curve" nsArgsCurveEval
      (inPtr, BitVec.ofInt 64 tNum, BitVec.ofInt 64 tDen, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let cNew := nurbsSsiKnotInsert c tNum tDen
        (NurbsSsiCurveWrittenAt outPtr cNew ⋆ R) m' ∧
        (∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 →
          nurbsSsiCurveEvalCReal cNew t = nurbsSsiCurveEvalCReal c t))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_knot_insert_curve" nurbsSsiKnotInsertCurveSpec :=
    ns_env_has (e := ⟨"brep_nurbs_knot_insert_curve", [i64, i64, i64, i64], [i64],
      nurbsSsiKnotInsertCurveSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_knot_insert_curve ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_knot_insert_curve.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (inPtr, BitVec.ofInt 64 tNum, BitVec.ofInt 64 tDen, outPtr, ()) m _ _
    (Or.inr ⟨c, tNum, tDen, R, hInNe, hOutNe,
      by unfold NurbsSsiInI64; omega, by unfold NurbsSsiInI64; omega,
      rfl, rfl, hMem, hRo, fun rc m' hIff _ hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hValid, htD1, htD8, htN0, htNLt⟩
        exact ⟨hRc1, hGood hRc1, fun t ht0 ht1 =>
          nurbs_knot_insert_eval_eq hValid htD1 htD8 htN0 htNLt t ht0 ht1⟩⟩))

/-- **[EXPORT 3 Total Correctness]** Valid rational Bézier patch + `splitDir ≤ 1` → `rc = 1#64`,
exact midpoint-subdivided halves + tight convex-hull AABBs in memory, AND exact `CReal³`
reproduction + AABB enclosure! -/
theorem nurbsSsiSubdividePatchUv_nativeSpec {inPtr loPtr hiPtr boxPtr : BitVec 64}
    {pm : NurbsSsiPatchModel} {splitDir : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hInNe : inPtr ≠ 0#64) (hLoNe : loPtr ≠ 0#64) (hHiNe : hiPtr ≠ 0#64) (hBoxNe : boxPtr ≠ 0#64)
    (hDir : splitDir ≤ 1) (hValid : NurbsSsiPatchValid pm 1048576 65536)
    (hMem : ((NurbsSsiPatchSlot loPtr ⋆ NurbsSsiPatchSlot hiPtr ⋆
      NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64)) ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiPatchRoAt inPtr pm mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_subdivide_patch_uv" nsArgsSubdiv
      (inPtr, BitVec.ofNat 64 splitDir, loPtr, hiPtr, boxPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let loP := nurbsSsiSubdivideHalf pm splitDir false
        let hiP := nurbsSsiSubdivideHalf pm splitDir true
        ((NurbsSsiPatchWrittenAt loPtr loP ⋆ NurbsSsiPatchWrittenAt hiPtr hiP ⋆
          NurbsSsiBox3At boxPtr (nurbsSsiPatchAABB loP) ⋆
          NurbsSsiBox3At (boxPtr + 64#64) (nurbsSsiPatchAABB hiP)) ⋆ R) m' ∧
        (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          nurbsSsiPatchEvalCReal loP u v =
            (if splitDir = 0 then nurbsSsiPatchEvalCReal pm (u / 2) v
             else nurbsSsiPatchEvalCReal pm u (v / 2)) ∧
          nurbsSsiPatchEvalCReal hiP u v =
            (if splitDir = 0 then nurbsSsiPatchEvalCReal pm ((1 + u) / 2) v
             else nurbsSsiPatchEvalCReal pm u ((1 + v) / 2)) ∧
          InBox3 (nurbsSsiPatchEvalCReal loP u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB loP)) ∧
          InBox3 (nurbsSsiPatchEvalCReal hiP u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB hiP))))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_subdivide_patch_uv" nurbsSsiSubdividePatchUvSpec :=
    ns_env_has (e := ⟨"brep_nurbs_subdivide_patch_uv", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiSubdividePatchUvSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_subdivide_patch_uv ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_subdivide_patch_uv.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (inPtr, BitVec.ofNat 64 splitDir, loPtr, hiPtr, boxPtr, ()) m _ _
    (Or.inr ⟨pm, splitDir, R, hInNe, hLoNe, hHiNe, hBoxNe, by omega, rfl, hMem, hRo,
      fun rc m' hIff _ hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hDir, hValid⟩
        have hMath := nurbs_subdivide_patch_exact_and_hull hValid hDir
        exact ⟨hRc1, hGood hRc1, hMath.2.2⟩⟩))

/-- **[EXPORT 4 Total Correctness]** Valid orthonormal frame + 2D profile → `rc = 1#64`, exact
4-quadrant rational NURBS revolution patches in memory, exact radial distance `r(v)²` from axis,
and identical watertight seam sharing across all 4 quadrants in `CReal³`! -/
theorem nurbsSsiRevolveCurvePatch_nativeSpec {fPtr profPtr outPtr : BitVec 64}
    {frame : VkabSurfModel} {prof : List NurbsSsiCtrlPtModel} {degV : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hFNe : fPtr ≠ 0#64) (hPNe : profPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hFr : NurbsSsiFrameValid frame 1024 16384) (hPr : NurbsSsiProfileValid prof degV)
    (hMem : (NurbsSsiSlotArray 528 NurbsSsiPatchSlot outPtr 4 ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiSurfRoAt fPtr frame mR ∧ NurbsSsiProfileRoAt profPtr prof degV mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_revolve_curve_patch" nsArgsRevolve
      (fPtr, profPtr, BitVec.ofNat 64 degV, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        ((NurbsSsiPatchWrittenAt outPtr (nurbsSsiRevolveQuad frame prof degV 0) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 528#64) (nurbsSsiRevolveQuad frame prof degV 1) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 1056#64) (nurbsSsiRevolveQuad frame prof degV 2) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 1584#64)
            (nurbsSsiRevolveQuad frame prof degV 3)) ⋆ R) m' ∧
        (∀ q, q < 4 → ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          let Q := nurbsSsiRevolveQuad frame prof degV q
          let (r, _) := nurbsSsiProfileEvalCReal prof degV v
          nurbsSsiAxisRadialDistSq frame (nurbsSsiPatchEvalCReal Q u v) = r * r) ∧
        (∀ q, q < 4 → ∀ v : CReal, (0 : CReal) ≤ v → v ≤ 1 →
          nurbsSsiPatchEvalCReal (nurbsSsiRevolveQuad frame prof degV q) 1 v =
          nurbsSsiPatchEvalCReal (nurbsSsiRevolveQuad frame prof degV ((q + 1) % 4)) 0 v))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_revolve_curve_patch" nurbsSsiRevolveCurvePatchSpec :=
    ns_env_has (e := ⟨"brep_nurbs_revolve_curve_patch", [i64, i64, i64, i64], [i64],
      nurbsSsiRevolveCurvePatchSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_revolve_curve_patch ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_revolve_curve_patch.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (fPtr, profPtr, BitVec.ofNat 64 degV, outPtr, ()) m _ _
    (Or.inr ⟨frame, prof, degV, R, hFNe, hPNe, hOutNe, by have := hPr.2.1; omega, rfl, hMem,
      fun mR hmR => ⟨(hRo mR hmR).1, fun _ => (hRo mR hmR).2⟩,
      fun rc m' hIff _ hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hFr, hPr⟩
        have hMath := nurbs_revolve_patch_exact_circle hFr hPr
        exact ⟨hRc1, hGood hRc1,
          fun q hq u v hu0 hu1 hv0 hv1 => (hMath.2.1 q hq u v hu0 hu1 hv0 hv1).1,
          hMath.2.2⟩⟩))

/-- **[EXPORT 5 Total Correctness]** Valid analytic surface (`Plane`..`Sphere`) + valid patch →
`rc = 1#64`, exact classification code in memory, and zero-false-pruning soundness in `CReal³`! -/
theorem nurbsSsiAnalyticHullPrune_nativeSpec {sPtr pPtr outPtr : BitVec 64}
    {s : VkabSurfModel} {pm : NurbsSsiPatchModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hSNe : sPtr ≠ 0#64) (hPNe : pPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hS : NurbsSsiAnalyticSurfValid s) (hP : NurbsSsiPatchValid pm 4096 64)
    (hMem : (NurbsSsiWord64Slots outPtr 1 ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiSurfRoAt sPtr s mR ∧ NurbsSsiPatchRoAt pPtr pm mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_analytic_hull_prune" nsArgs3
      (sPtr, pPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (cell64 outPtr (BitVec.ofInt 64 (nurbsSsiAnalyticPrune s pm)) ⋆ R) m' ∧
        ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          (nurbsSsiAnalyticPrune s pm = nurbsSsiPrunePos →
            (0 : CReal) < nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal pm u v)) ∧
          (nurbsSsiAnalyticPrune s pm = nurbsSsiPruneNeg →
            nurbsSsiSurfEvalCReal s (nurbsSsiPatchEvalCReal pm u v) < (0 : CReal)))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_analytic_hull_prune" nurbsSsiAnalyticHullPruneSpec :=
    ns_env_has (e := ⟨"brep_nurbs_analytic_hull_prune", [i64, i64, i64], [i64],
      nurbsSsiAnalyticHullPruneSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_analytic_hull_prune ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_analytic_hull_prune.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (sPtr, pPtr, outPtr, ()) m _ _
    (Or.inr ⟨s, pm, R, hSNe, hPNe, hOutNe, hMem, hRo, fun rc m' hIff _ hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr ⟨hS, hP⟩
      exact ⟨hRc1, hGood hRc1, fun u v hu0 hu1 hv0 hv1 =>
        nurbs_analytic_hull_prune_sound hS hP hu0 hu1 hv0 hv1⟩⟩))

/-- **[EXPORT 6 Total Correctness]** Two valid rational Bézier patches → `rc = 1#64`, exact pair
status & axis in memory, AND `DISJOINT` → disjoint everywhere in `CReal³`, `TRANSVERSE` →
non-parallel normals (`N₁ × N₂ ≠ 0`) everywhere in `CReal³`! -/
theorem nurbsSsiPatchPairPruneAndCone_nativeSpec {p1Ptr p2Ptr outPtr : BitVec 64}
    {p1 p2 : NurbsSsiPatchModel} {R : Mem 64 → Prop} {m : Mem 64}
    (h1Ne : p1Ptr ≠ 0#64) (h2Ne : p2Ptr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (h1 : NurbsSsiPatchValid p1 4096 64) (h2 : NurbsSsiPatchValid p2 4096 64)
    (hMem : (NurbsSsiPairOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiPatchRoAt p1Ptr p1 mR ∧ NurbsSsiPatchRoAt p2Ptr p2 mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_patch_pair_prune_and_cone" nsArgs3
      (p1Ptr, p2Ptr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := nurbsSsiPatchPairGate p1 p2
        (NurbsSsiPairOutAt outPtr o ⋆ R) m' ∧
        (o.status = nurbsSsiPairDisjoint →
          ∀ u1 v1 u2 v2 : CReal, (0 : CReal) ≤ u1 → u1 ≤ 1 → (0 : CReal) ≤ v1 → v1 ≤ 1 →
            (0 : CReal) ≤ u2 → u2 ≤ 1 → (0 : CReal) ≤ v2 → v2 ≤ 1 →
            nurbsSsiPatchEvalCReal p1 u1 v1 ≠ nurbsSsiPatchEvalCReal p2 u2 v2) ∧
        (o.status = nurbsSsiPairTransverse →
          ∀ u1 v1 u2 v2 : CReal, (0 : CReal) ≤ u1 → u1 ≤ 1 → (0 : CReal) ≤ v1 → v1 ≤ 1 →
            (0 : CReal) ≤ u2 → u2 ≤ 1 → (0 : CReal) ≤ v2 → v2 ≤ 1 →
            let n1 := nurbsSsiPatchNormalCReal p1 u1 v1
            let n2 := nurbsSsiPatchNormalCReal p2 u2 v2
            (n1.2.1 * n2.2.2 - n1.2.2 * n2.2.1,
             n1.2.2 * n2.1 - n1.1 * n2.2.2,
             n1.1 * n2.2.1 - n1.2.1 * n2.1) ≠ (0, 0, 0)))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_patch_pair_prune_and_cone"
      nurbsSsiPatchPairPruneAndConeSpec :=
    ns_env_has (e := ⟨"brep_nurbs_patch_pair_prune_and_cone", [i64, i64, i64], [i64],
      nurbsSsiPatchPairPruneAndConeSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_patch_pair_prune_and_cone ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_patch_pair_prune_and_cone.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (p1Ptr, p2Ptr, outPtr, ()) m _ _
    (Or.inr ⟨p1, p2, R, h1Ne, h2Ne, hOutNe, hMem, hRo, fun rc m' hIff _ hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr ⟨h1, h2⟩
      exact ⟨hRc1, hGood hRc1,
        fun hd u1 v1 u2 v2 a b c d e f g h =>
          nurbs_patch_pair_disjoint_sound h1 h2 hd a b c d e f g h,
        fun ht u1 v1 u2 v2 a b c d e f g h =>
          nurbs_patch_pair_transverse_sound h1 h2 ht a b c d e f g h⟩⟩))

/-- **[EXPORT 7 Total Correctness]** Valid ray, patch, box, and Krawczyk hint → `rc = 1#64`,
exact certification output in memory, `NO_HIT` → provably misses patch everywhere for `t > 0`,
and `UNIQUE_HIT` → provably **UNIQUE** transverse ray–patch intersection `(u*, v*, t*) ∈ box`! -/
theorem nurbsSsiRayPatchKrawczykCert_nativeSpec {rPtr pPtr bPtr hPtr outPtr : BitVec 64}
    {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hRNe : rPtr ≠ 0#64) (hPNe : pPtr ≠ 0#64) (hBNe : bPtr ≠ 0#64)
    (hHNe : hPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hP : NurbsSsiPatchValid pm 256 16) (hIn : NurbsSsiRayInputsValid ray box hint)
    (hMem : (NurbsSsiRayOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → NurbsSsiRayRoAt rPtr ray mR ∧ NurbsSsiPatchRoAt pPtr pm mR ∧
      NurbsSsiRayBoxRoAt bPtr box mR ∧ NurbsSsiHintRoAt hPtr hint mR) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_ray_patch_krawczyk_cert" nsArgs5
      (rPtr, pPtr, bPtr, hPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := nurbsSsiRayKrawczyk ray pm box hint
        (NurbsSsiRayOutAt outPtr o ⋆ R) m' ∧
        (o.status = nurbsSsiRayNoHit →
          ∀ u v t : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 → (0 : CReal) < t →
            nurbsSsiPatchEvalCReal pm u v ≠ nurbsSsiRayEvalCReal ray t) ∧
        (o.status = nurbsSsiRayUniqueHit →
          ∃ u v t : CReal,
            NurbsSsiInRayBoxCReal box u v t ∧ (0 : CReal) < t ∧
            nurbsSsiPatchEvalCReal pm u v = nurbsSsiRayEvalCReal ray t ∧
            nurbsSsiRayJacDetCReal ray pm u v t ≠ 0 ∧
            ∀ u' v' t' : CReal,
              NurbsSsiInRayBoxCReal box u' v' t' →
              nurbsSsiPatchEvalCReal pm u' v' = nurbsSsiRayEvalCReal ray t' →
              u' = u ∧ v' = v ∧ t' = t))
      (fun _ _ _ _ => False) := by
  have hHas : brepNurbsSsiEnv.Has "brep_nurbs_ray_patch_krawczyk_cert"
      nurbsSsiRayPatchKrawczykCertSpec :=
    ns_env_has (e := ⟨"brep_nurbs_ray_patch_krawczyk_cert", [i64, i64, i64, i64, i64], [i64],
      nurbsSsiRayPatchKrawczykCertSpec, false⟩) (by simp [nurbsSsiSpecs]) rfl
  have hMemFn : brep_nurbs_ray_patch_krawczyk_cert ∈ brepNurbsSsiMod.fns := by
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  refine ⟨brep_nurbs_ray_patch_krawczyk_cert.body, hMemFn, ?_⟩
  exact ns_fn_wp hMemFn (hHas (rPtr, pPtr, bPtr, hPtr, outPtr, ()) m _ _
    (Or.inr ⟨ray, pm, box, hint, R, hRNe, hPNe, hBNe, hHNe, hOutNe, hMem, hRo,
      fun rc m' hIff _ hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr ⟨hP, hIn⟩
        refine ⟨hRc1, hGood hRc1, fun hnh u v t hu0 hu1 hv0 hv1 ht0 => ?_,
          fun huh => nurbs_ray_krawczyk_unique_root hP hIn huh⟩
        have hmiss : nurbsSsiRayMissesAabb ray pm = true := by
          by_cases hm : nurbsSsiRayMissesAabb ray pm = true
          · exact hm
          · exfalso
            unfold nurbsSsiRayKrawczyk at hnh
            simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte] at hnh
            have hStNe : ∀ {c : Prop} [Decidable c] {a b : NurbsSsiRayOutModel},
                a.status ≠ nurbsSsiRayNoHit → b.status ≠ nurbsSsiRayNoHit →
                (if c then a else b).status ≠ nurbsSsiRayNoHit := by
              intro c _ a b ha hb; by_cases hc : c <;> simp [hc, ha, hb]
            split at hnh
            · simp [nurbsSsiRayIndet, nurbsSsiRayNoHit] at hnh
            · exact hStNe (by dsimp only; decide) (by dsimp only; decide) hnh
        exact nurbs_ray_aabb_no_hit_sound hP (by have := hIn.1; omega) hmiss hu0 hu1 hv0 hv1 ht0⟩))

/-! ## 2. Concrete Non-Vacuous Rational NURBS × Cylinder Witness (`664`B Arena) -/

/-- Concrete Cylinder `x² + y² = 10²` (`scale = 1`, `r1 = 10`). -/
def witNsCyl : VkabSurfModel :=
  { surfId := 1, kind := vkabSurfCylinder, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
    r1 := 10, r2 := 0 }

/-- Concrete rational bilinear patch strictly outside `witNsCyl`
(`x ∈ [12, 16]`, weights `1, 1, 1, 2`). -/
def witNsPatch : NurbsSsiPatchModel :=
  { degU := 1, degV := 1
    ctrl :=
      [ ⟨12, 0, 0, 1⟩, ⟨12, 4, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩
      , ⟨16, 0, 0, 1⟩, ⟨32, 8, 2, 2⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩
      , ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩
      , ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩ ] }

theorem witNsCyl_valid : NurbsSsiAnalyticSurfValid witNsCyl := by
  unfold NurbsSsiAnalyticSurfValid NurbsSsiFrameValid witNsCyl nurbsSsiInSym
    vkabSurfCylinder vkabSurfSphere vkabSurfCone
  decide

theorem witNsPatch_valid : NurbsSsiPatchValid witNsPatch 4096 64 := by
  unfold NurbsSsiPatchValid witNsPatch
  refine ⟨rfl, by decide, by decide, by decide, by decide, fun i j hi hj => ?_⟩
  dsimp only at hi hj
  have hiC : i = 0 ∨ i = 1 := by omega
  have hjC : j = 0 ∨ j = 1 := by omega
  rcases hiC with rfl | rfl <;> rcases hjC with rfl | rfl <;>
    (unfold nurbsSsiCtrlAt nurbsSsiInSym; decide)

theorem witNsPrune_eq_pos : nurbsSsiAnalyticPrune witNsCyl witNsPatch = nurbsSsiPrunePos := by
  unfold nurbsSsiAnalyticPrune; dsimp only; decide

def nsEncI32 (n : Nat) : List UInt8 := Int.toBytes 4 (BitVec.ofNat 32 n).toInt
def nsEncU64 (n : Nat) : List UInt8 := Int.toBytes 8 (BitVec.ofNat 64 n).toInt
def nsEncI64 (z : Int) : List UInt8 := Int.toBytes 8 (BitVec.ofInt 64 z).toInt

def witNsCylBytes : List UInt8 :=
  nsEncI32 1 ++ nsEncI32 1 ++ nsEncU64 1 ++
  nsEncI64 0 ++ nsEncI64 0 ++ nsEncI64 0 ++
  nsEncI64 1 ++ nsEncI64 0 ++ nsEncI64 0 ++
  nsEncI64 0 ++ nsEncI64 1 ++ nsEncI64 0 ++
  nsEncI64 0 ++ nsEncI64 0 ++ nsEncI64 1 ++
  nsEncI64 10 ++ nsEncI64 0

def witNsCtrlBytes (pt : NurbsSsiCtrlPtModel) : List UInt8 :=
  nsEncI64 pt.wx ++ nsEncI64 pt.wy ++ nsEncI64 pt.wz ++ nsEncI64 pt.w

def witNsPatchBytes : List UInt8 :=
  nsEncU64 1 ++ nsEncU64 1 ++ (witNsPatch.ctrl.flatMap witNsCtrlBytes)

/-- Complete `664`-byte flat arena (`128`B `witNsCyl` + `528`B `witNsPatch` + `8`B `out_class`). -/
def witNsPrunePayload : List UInt8 :=
  witNsCylBytes ++ witNsPatchBytes ++ List.replicate 8 0

theorem witNsCylBytes_length : witNsCylBytes.length = 128 := by
  simp [witNsCylBytes, nsEncI32, nsEncU64, nsEncI64, Int.toBytes_length]

theorem witNsCtrlBytes_length (pt : NurbsSsiCtrlPtModel) : (witNsCtrlBytes pt).length = 32 := by
  simp [witNsCtrlBytes, nsEncI64, Int.toBytes_length]

theorem witNsPatchBytes_length : witNsPatchBytes.length = 528 := by
  simp [witNsPatchBytes, witNsPatch, witNsCtrlBytes_length, nsEncU64, Int.toBytes_length]

theorem witNsPrunePayload_length : witNsPrunePayload.length = 664 := by
  simp [witNsPrunePayload, witNsCylBytes_length, witNsPatchBytes_length]

private theorem ns_drop_append_ge {α : Type} (l1 l2 : List α) (n : Nat) (h : l1.length ≤ n) :
    (l1 ++ l2).drop n = l2.drop (n - l1.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem ns_flatMap_ctrl_drop (xs : List NurbsSsiCtrlPtModel) (i : Nat)
    (hi : i < xs.length) :
    (xs.flatMap witNsCtrlBytes).drop (32 * i) =
      witNsCtrlBytes (nurbsSsiCtrlAt xs i) ++ (xs.drop (i + 1)).flatMap witNsCtrlBytes := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp [List.flatMap_cons, nurbsSsiCtrlAt]
    | succ k =>
      have hk : k < tl.length := by simp at hi; omega
      have hlen : (witNsCtrlBytes hd).length = 32 := witNsCtrlBytes_length hd
      rw [List.flatMap_cons, ns_drop_append_ge _ _ _ (by omega), hlen,
        show 32 * (k + 1) - 32 = 32 * k by omega, ih k hk]
      simp [nurbsSsiCtrlAt]

private theorem ns_ctrl_slice_eq (pt : NurbsSsiCtrlPtModel) (rest : List UInt8) :
    ((witNsCtrlBytes pt ++ rest).drop 0).take 8 = Int.toBytes 8 (BitVec.ofInt 64 pt.wx).toInt ∧
    ((witNsCtrlBytes pt ++ rest).drop 8).take 8 = Int.toBytes 8 (BitVec.ofInt 64 pt.wy).toInt ∧
    ((witNsCtrlBytes pt ++ rest).drop 16).take 8 = Int.toBytes 8 (BitVec.ofInt 64 pt.wz).toInt ∧
    ((witNsCtrlBytes pt ++ rest).drop 24).take 8 = Int.toBytes 8 (BitVec.ofInt 64 pt.w).toInt := by
  have h1 : (nsEncI64 pt.wx).length = 8 := by simp [nsEncI64, Int.toBytes_length]
  have h2 : (nsEncI64 pt.wy).length = 8 := by simp [nsEncI64, Int.toBytes_length]
  have h3 : (nsEncI64 pt.wz).length = 8 := by simp [nsEncI64, Int.toBytes_length]
  have h4 : (nsEncI64 pt.w).length = 8 := by simp [nsEncI64, Int.toBytes_length]
  simp only [witNsCtrlBytes, List.append_assoc, List.drop_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl
  · rw [ns_drop_append_ge _ _ _ (by omega), h1, show 8 - 8 = 0 by decide, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl
  · rw [ns_drop_append_ge _ _ _ (by omega), h1, show 16 - 8 = 8 by decide,
      ns_drop_append_ge _ _ _ (by omega), h2, show 8 - 8 = 0 by decide, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl
  · rw [ns_drop_append_ge _ _ _ (by omega), h1, show 24 - 8 = 16 by decide,
      ns_drop_append_ge _ _ _ (by omega), h2, show 16 - 8 = 8 by decide,
      ns_drop_append_ge _ _ _ (by omega), h3, show 8 - 8 = 0 by decide, List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl

private theorem ns_at_append (l1 l2 : List UInt8) (a : BitVec 64)
    (hfit : l1.length + l2.length ≤ 2 ^ 64) :
    (Eq (l1.At a) ⋆ Eq (l2.At (a + BitVec.ofNat 64 l1.length))) ((l1 ++ l2).At a) := by
  have h0 : Eq ((l1 ++ l2).At a) ((l1 ++ l2).At a) := rfl
  exact (Mem.At_append_sep l1 l2 a hfit) ▸ h0

private theorem ns_loadVal64_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 64) (hFit : bs.length < 2 ^ 63) (hOff : off + 8 ≤ bs.length)
    (hSl : (bs.drop off).take 8 = Int.toBytes 8 v.toInt) :
    loadVal (bs.At base) i64 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := ns_at_append (bs.take off) ((bs.drop off).take 8 ++ bs.drop (off + 8)) base
    (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := ns_at_append ((bs.drop off).take 8) (bs.drop (off + 8))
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

private theorem ns_loadVal32_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 32) (hFit : bs.length < 2 ^ 63) (hOff : off + 4 ≤ bs.length)
    (hSl : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal (bs.At base) i32 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 4 ++ bs.drop (off + 4)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 4 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := ns_at_append (bs.take off) ((bs.drop off).take 4 ++ bs.drop (off + 4)) base
    (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := ns_at_append ((bs.drop off).take 4) (bs.drop (off + 4))
    (base + BitVec.ofNat 64 off) (by simp; omega)
  rw [hSl] at hB
  have hCell : (cell (t := i32) (base + BitVec.ofNat 64 off) v ⋆
      (Eq ((bs.take off).At base) ⋆
       Eq ((bs.drop (off + 4)).At (base + BitVec.ofNat 64 off +
         BitVec.ofNat 64 (Int.toBytes 4 v.toInt).length))))
      ((bs.take off ++ (Int.toBytes 4 v.toInt ++ bs.drop (off + 4))).At base) := by
    have h1 : (Eq ((bs.take off).At base) ⋆
        (cell (t := i32) (base + BitVec.ofNat 64 off) v ⋆
         Eq ((bs.drop (off + 4)).At (base + BitVec.ofNat 64 off +
           BitVec.ofNat 64 (Int.toBytes 4 v.toInt).length))))
        ((bs.take off ++ (Int.toBytes 4 v.toInt ++ bs.drop (off + 4))).At base) := by
      rw [← hSl]; exact sep_mono_r (fun _ he => he ▸ (hSl ▸ hB)) hA
    fperm h1
  rw [hSplit, hSl]; exact loadVal_cell (by decide) hCell

/-- Concrete `nativeSpec` instantiation for Export 5 (`brep_nurbs_analytic_hull_prune`) on
`witNsCyl` × `witNsPatch` at `base ∈ {0x20010, 0x20000}` (for both Amd64 & Arm64 `ByteSteps`). -/
theorem witNsPrune_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepNurbsSsiUnit.nativeSpec "brep_nurbs_analytic_hull_prune" nsArgs3
      (base, base + 128#64, base + 656#64, ()) (witNsPrunePayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (cell64 (base + 656#64) (BitVec.ofInt 64 nurbsSsiPrunePos) ⋆
          Eq ((witNsCylBytes ++ witNsPatchBytes).At base)) m' ∧
        ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          (0 : CReal) < nurbsSsiSurfEvalCReal witNsCyl (nurbsSsiPatchEvalCReal witNsPatch u v))
      (fun _ _ _ _ => False) := by
  let ro := witNsCylBytes ++ witNsPatchBytes
  have hRoLen : ro.length = 656 := by simp [ro, witNsCylBytes_length, witNsPatchBytes_length]
  have hNe : base ≠ 0#64 ∧ base + 128#64 ≠ 0#64 ∧ base + 656#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  have hSplit : (NurbsSsiWord64Slots (base + 656#64) 1 ⋆ Eq (ro.At base))
      (witNsPrunePayload.At base) := by
    have hsp := ns_at_append ro (List.replicate 8 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have hSlot :
        NurbsSsiWord64Slots (base + 656#64) 1 ((List.replicate 8 0).At (base + 656#64)) := by
      simp only [NurbsSsiWord64Slots, sep_emp]
      exact ⟨0#64, by
        change cell64 (base + 656#64) 0#64
          ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At (base + 656#64))
        rfl⟩
    have h1 : (Eq (ro.At base) ⋆ NurbsSsiWord64Slots (base + 656#64) 1)
        ((ro ++ List.replicate 8 0).At base) := sep_mono_r (fun _ he => he ▸ hSlot) hsp
    have hEqP : witNsPrunePayload = ro ++ List.replicate 8 0 := rfl
    rw [hEqP]; fperm h1
  have hL64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ 656 →
      (ro.drop off).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs =>
    ns_loadVal64_at_slice ro base off v (by rw [hRoLen]; omega) (by rw [hRoLen]; exact ho) hs
  have hL32 : ∀ (off : Nat) (v : BitVec 32), off + 4 ≤ 656 →
      (ro.drop off).take 4 = Int.toBytes 4 v.toInt →
      loadVal (ro.At base) i32 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs =>
    ns_loadVal32_at_slice ro base off v (by rw [hRoLen]; omega) (by rw [hRoLen]; exact ho) hs
  have hI64 : ∀ z : Int, -100 ≤ z → z ≤ 100 → NurbsSsiInI64 z := fun _ _ _ => by
    unfold NurbsSsiInI64; omega
  have hRoAt : NurbsSsiSurfRoAt base witNsCyl (ro.At base) ∧
      NurbsSsiPatchRoAt (base + 128#64) witNsPatch (ro.At base) := by
    constructor
    · refine ⟨by decide, by decide, by decide,
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [witNsCyl] using hL32 0 1#32 (by decide) (by decide)
      · exact hL32 4 1#32 (by decide) (by decide)
      · exact hL64 8 1#64 (by decide) (by decide)
      · exact hL64 16 0#64 (by decide) (by decide)
      · exact hL64 24 0#64 (by decide) (by decide)
      · exact hL64 32 0#64 (by decide) (by decide)
      · exact hL64 40 1#64 (by decide) (by decide)
      · exact hL64 48 0#64 (by decide) (by decide)
      · exact hL64 56 0#64 (by decide) (by decide)
      · exact hL64 64 0#64 (by decide) (by decide)
      · exact hL64 72 1#64 (by decide) (by decide)
      · exact hL64 80 0#64 (by decide) (by decide)
      · exact hL64 88 0#64 (by decide) (by decide)
      · exact hL64 96 0#64 (by decide) (by decide)
      · exact hL64 104 1#64 (by decide) (by decide)
      · exact hL64 112 (BitVec.ofInt 64 10) (by decide) (by decide)
      · exact hL64 120 0#64 (by decide) (by decide)
    · refine ⟨by decide, by decide, by decide, ?_, ?_, fun idx hidx => ?_⟩
      · exact hL64 128 1#64 (by decide) (by decide)
      · rw [show base + 128#64 + 8#64 = base + BitVec.ofNat 64 136 by rw [BitVec.add_assoc]; rfl]
        exact hL64 136 1#64 (by decide) (by decide)
      · have hPt (i : Nat) (hi : i < 16) :
            NurbsSsiCtrlPtRoAt (base + 128#64 + BitVec.ofNat 64 (16 + 32 * i))
              (nurbsSsiCtrlAt witNsPatch.ctrl i) (ro.At base) := by
          have hA (k : Nat) : base + 128#64 + BitVec.ofNat 64 (16 + 32 * i) + BitVec.ofNat 64 k =
              base + BitVec.ofNat 64 (144 + 32 * i + k) := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp; omega
          have hA0 : base + 128#64 + BitVec.ofNat 64 (16 + 32 * i) =
              base + BitVec.ofNat 64 (144 + 32 * i) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
          have hDrop : ro.drop (144 + 32 * i) =
              witNsCtrlBytes (nurbsSsiCtrlAt witNsPatch.ctrl i) ++
                (witNsPatch.ctrl.drop (i + 1)).flatMap witNsCtrlBytes := by
            dsimp only [ro]
            rw [ns_drop_append_ge _ _ _ (by rw [witNsCylBytes_length]; omega),
              witNsCylBytes_length, show 144 + 32 * i - 128 = 16 + 32 * i by omega]
            unfold witNsPatchBytes
            have h16 : (nsEncU64 1 ++ nsEncU64 1).length = 16 := by
              simp [nsEncU64, Int.toBytes_length]
            rw [ns_drop_append_ge _ _ _ (by omega), h16,
              show 16 + 32 * i - 16 = 32 * i by omega]
            exact ns_flatMap_ctrl_drop witNsPatch.ctrl i (by simp [witNsPatch]; omega)
          have hSl := ns_ctrl_slice_eq (nurbsSsiCtrlAt witNsPatch.ctrl i)
            ((witNsPatch.ctrl.drop (i + 1)).flatMap witNsCtrlBytes)
          have hSub (k : Nat) : ro.drop (144 + 32 * i + k) = (ro.drop (144 + 32 * i)).drop k := by
            rw [List.drop_drop]
          have hIn : NurbsSsiInI64 (nurbsSsiCtrlAt witNsPatch.ctrl i).wx ∧
              NurbsSsiInI64 (nurbsSsiCtrlAt witNsPatch.ctrl i).wy ∧
              NurbsSsiInI64 (nurbsSsiCtrlAt witNsPatch.ctrl i).wz ∧
              NurbsSsiInI64 (nurbsSsiCtrlAt witNsPatch.ctrl i).w := by
            have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
            rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (unfold NurbsSsiInI64 nurbsSsiCtrlAt witNsPatch; decide)
          refine ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2, ?_, ?_, ?_, ?_⟩
          · rw [hA0]; exact hL64 (144 + 32 * i) _ (by omega)
              (by rw [hDrop]; simpa using hSl.1)
          · rw [hA 8]; exact hL64 (144 + 32 * i + 8) _ (by omega)
              (by rw [hSub 8, hDrop]; exact hSl.2.1)
          · rw [hA 16]; exact hL64 (144 + 32 * i + 16) _ (by omega)
              (by rw [hSub 16, hDrop]; exact hSl.2.2.1)
          · rw [hA 24]; exact hL64 (144 + 32 * i + 24) _ (by omega)
              (by rw [hSub 24, hDrop]; exact hSl.2.2.2)
        exact hPt idx hidx
  have hSpec := nurbsSsiAnalyticHullPrune_nativeSpec hNe.1 hNe.2.1 hNe.2.2
    witNsCyl_valid witNsPatch_valid hSplit (fun _ heq => heq ▸ hRoAt)
  rcases hSpec with ⟨body, hMemFn, hWp⟩
  refine ⟨body, hMemFn,
    wp_mono (fun (rc, ()) m' ⟨h1, h2, h3⟩ => ?_) (fun _ _ _ _ h => h) _ _ hWp⟩
  rw [witNsPrune_eq_pos] at h2
  exact ⟨h1, h2, fun u v hu0 hu1 hv0 hv1 => (h3 u v hu0 hu1 hv0 hv1).1 witNsPrune_eq_pos⟩

end

#assert_std3 nurbsSsiEvalRatCurve_nativeSpec
#assert_std3 nurbsSsiKnotInsertCurve_nativeSpec
#assert_std3 nurbsSsiSubdividePatchUv_nativeSpec
#assert_std3 nurbsSsiRevolveCurvePatch_nativeSpec
#assert_std3 nurbsSsiAnalyticHullPrune_nativeSpec
#assert_std3 nurbsSsiPatchPairPruneAndCone_nativeSpec
#assert_std3 nurbsSsiRayPatchKrawczykCert_nativeSpec
#assert_std3 witNsCyl_valid
#assert_std3 witNsPatch_valid
#assert_std3 witNsPrune_eq_pos
#assert_std3 witNsPrune_nativeSpec_ok
#assert_std3 witNsCylBytes_length
#assert_std3 witNsCtrlBytes_length
#assert_std3 witNsPatchBytes_length
#assert_std3 witNsPrunePayload_length
end LeanQbe.T.Examples.BRep.Proofs
