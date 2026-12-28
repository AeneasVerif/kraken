/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepUnit
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepMath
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
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witnesses (`NativeBRepHelixSweep`)
  (`BRep/Proofs/HelixSweepCallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `5` exported symbols of
   `brepHelixSweepUnit` proving **`ValidInput → rc = 1#64 ∧ ExactOutput ∧ CReal³ MathTheorem`**
   (NO `rc = 1#64` hypothesis!):
   * `hxsCheckHelixParams_nativeSpec` (certified clearances `r_inner > 0`, `pitch_clearance > 0`)
   * `hxsGenHelixQuarterArc_nativeSpec` (`hxs_quarter_arc_on_cylinder_and_mono`: exact cylinder +
     strictly monotonic `z` + convex-hull AABB + exact `C⁰`/`C¹` quarter-turn seams)
   * `hxsSweepThreadPatch_nativeSpec` (`hxs_thread_patch_disjoint_turns`: exact radial profile +
     axial advance + convex-hull AABB + strict turn separation + exact `C⁰` seam)
   * `hxsTwistExtrudePatch_nativeSpec` (`hxs_twist_extrude_preserves_radius_and_caps`: exact
     radial preservation + exact bottom/top caps + strict axial monotonicity + watertight seams)
   * `hxsEvalHelixAabbAndSeams_nativeSpec` (`hxs_multi_turn_seams_watertight`: exact `C⁰` seams +
     strict axial ordering + strict turn separation + global 3D AABB enclosure)
2. Two concrete non-vacuity flat-arena witnesses for dual-arch `ByteSteps` execution:
   * Witness 1 (`witHxsM8ThreadPayload`, `720 B`): ISO metric M8 V-thread flank (`R = 4000`,
     `P = 1250`, `n_quarters = 8`, linear V-thread flank) via `brep_hxs_sweep_thread_patch`
   * Witness 2 (`witHxsGearTwistPayload`, `448 B`): Helical gear tooth flank (`H = 1000`,
     rational `SO(2)` twist `1/4`, segment `(2000,0) → (2400,200)`) via
     `brep_hxs_twist_extrude_patch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Spec

private theorem hxs_specs_nodup : (hxsSpecs.map SpecEntry.name).Nodup := by
  have h1 : hxsSpecs.map SpecEntry.name = brepHelixSweepMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepHelixSweepSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepHelixSweepMod_ok.nodup).1

private theorem hxs_env_has {e : SpecEntry} (hmem : e ∈ hxsSpecs) (hnoex : e.noExit = false) :
    brepHelixSweepEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self hxs_specs_nodup).has_of_noExit_false hmem hnoex

private theorem hxs_fn_wp {f : Fn} (hf : f ∈ brepHelixSweepMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepHelixSweepEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepHelixSweepEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepHelixSweepMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def hxsArgs2 : List NativeArg := [.ptr 0, .ptr 1]
def hxsArgs3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]
def hxsArgs4 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3]

/-! ## 1. Total-Correctness `nativeSpec` Bridges (All `5` Exports) -/

/-- **[EXPORT 1 Total Correctness]** Valid helix spec → `rc = 1#64`, exact `HxsCertAt` in memory,
strict positive inner radius & pitch clearance. -/
theorem hxsCheckHelixParams_nativeSpec {sPtr outPtr : BitVec 64} {s : HxsSpecModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64) (hOk : HxsSpecValid s)
    (hMem : (HxsWord64Slots outPtr 4 ⋆ R) m)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr s mR) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_check_helix_params" hxsArgs2
      (sPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let c := hxsCertOfSpec s
        (HxsCertAt outPtr c ⋆ R) m' ∧
        0 < c.rInner ∧ c.rInner ≤ c.rOuter ∧ 0 < c.pitchClearance ∧ 0 < c.totalAxial4)
      (fun _ _ _ _ => False) := by
  have hHas : brepHelixSweepEnv.Has "brep_hxs_check_helix_params" hxsCheckHelixParamsSpec :=
    hxs_env_has (e := ⟨"brep_hxs_check_helix_params", [i64, i64], [i64],
      hxsCheckHelixParamsSpec, false⟩) (by simp [hxsSpecs]) rfl
  have hMemFn : brep_hxs_check_helix_params ∈ brepHelixSweepMod.fns := by
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  refine ⟨brep_hxs_check_helix_params.body, hMemFn, ?_⟩
  exact hxs_fn_wp hMemFn (hHas (sPtr, outPtr, ()) m _ _
    (Or.inr ⟨s, R, hSNe, hONe, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      rcases hOk with ⟨_, hr1, _, hp1, _, hnq1, _, _, hrmin1, _, hrmax1, _, hrg, _, _, hzp⟩
      have hProd : 0 < s.nQuarters * s.pitch := Int.mul_pos (by omega) (by omega)
      exact ⟨hRc1, hGood hRc1, by dsimp [hxsCertOfSpec]; omega,
        by dsimp [hxsCertOfSpec]; omega, by dsimp [hxsCertOfSpec]; omega, hProd⟩⟩))

/-- **[EXPORT 2 Total Correctness]** Valid helix spec & `q < n_quarters` → `rc = 1#64`, exact
`HxsQuarterArcAt` in memory, exact cylinder membership, strictly monotonic `z`, convex-hull AABB,
and exact `C⁰` & `C¹` quarter-turn seam continuity in `CReal³`! -/
theorem hxsGenHelixQuarterArc_nativeSpec {sPtr qBv outPtr : BitVec 64} {s : HxsSpecModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64) (hOk : HxsSpecValid s)
    (hqLt : (qBv.toNat : Int) < s.nQuarters)
    (hMem : (HxsWord64Slots outPtr 26 ⋆ R) m)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr s mR) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_gen_helix_quarter_arc" hxsArgs3
      (sPtr, qBv, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let arc := hxsGenQuarterArc s qBv.toNat
        (HxsQuarterArcAt outPtr arc ⋆ R) m' ∧
        (∀ t : CReal, hxsUnit01 t →
          (0 : CReal) < hxsEvalCubicDenom arc.pts t ∧
          hxsDistAxisSq s.frame (hxsEvalCubicReal arc.pts t) =
            hxsOfInt s.radius * hxsOfInt s.radius ∧
          hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t) =
            ((hxsOfInt (qBv.toNat : Int) + t) * hxsOfInt s.pitch) / (4 : CReal) ∧
          HxsInBox3Real (hxsEvalCubicReal arc.pts t) arc.aabb) ∧
        (∀ t1 t2 : CReal, t1 < t2 →
          hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t1) <
          hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t2)) ∧
        hxsEvalCubicReal arc.pts 1 = hxsEvalCubicReal (hxsGenQuarterArc s (qBv.toNat + 1)).pts 0 ∧
        hxsCubicDeriv1Real arc.pts = hxsCubicDeriv0Real (hxsGenQuarterArc s (qBv.toNat + 1)).pts)
      (fun _ _ _ _ => False) := by
  have hHas : brepHelixSweepEnv.Has "brep_hxs_gen_helix_quarter_arc" hxsGenHelixQuarterArcSpec :=
    hxs_env_has (e := ⟨"brep_hxs_gen_helix_quarter_arc", [i64, i64, i64], [i64],
      hxsGenHelixQuarterArcSpec, false⟩) (by simp [hxsSpecs]) rfl
  have hMemFn : brep_hxs_gen_helix_quarter_arc ∈ brepHelixSweepMod.fns := by
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  refine ⟨brep_hxs_gen_helix_quarter_arc.body, hMemFn, ?_⟩
  exact hxs_fn_wp hMemFn (hHas (sPtr, qBv, outPtr, ()) m _ _
    (Or.inr ⟨s, R, hSNe, hONe, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr ⟨hOk, hqLt⟩
      have hMath := hxs_quarter_arc_on_cylinder_and_mono hOk qBv.toNat
      exact ⟨hRc1, hGood hRc1, hMath.1, hMath.2.1, hMath.2.2.1, hMath.2.2.2⟩⟩))

/-- **[EXPORT 3 Total Correctness]** Valid helix spec, `q < n_quarters`, & valid profile →
`rc = 1#64`, exact `HxsThreadPatchAt` in memory, exact radial profile & axial advance, convex-hull
AABB, strict turn-to-turn separation in `CReal³`, and exact `C⁰` quarter-turn seam! -/
theorem hxsSweepThreadPatch_nativeSpec {sPtr qBv prPtr outPtr : BitVec 64}
    {s : HxsSpecModel} {pr : HxsProfileModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hSNe : sPtr ≠ 0#64) (hPNe : prPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hOk : HxsSpecValid s) (hqLt : (qBv.toNat : Int) < s.nQuarters) (hPr : HxsProfileValid s pr)
    (hMem : (HxsWord64Slots outPtr 60 ⋆ R) m)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr s mR ∧ HxsProfileRoAt prPtr pr mR) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_sweep_thread_patch" hxsArgs4
      (sPtr, qBv, prPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let tp := hxsSweepThreadPatch s qBv.toNat pr
        let tpNext := hxsSweepThreadPatch s (qBv.toNat + 1) pr
        let tpTurn := hxsSweepThreadPatch s (qBv.toNat + 4) pr
        (HxsThreadPatchAt outPtr tp ⋆ R) m' ∧
        (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
          (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v ∧
          hxsDistAxisSq s.frame (hxsEvalThreadPatchReal tp.pts u v) =
            hxsEvalProfileRReal pr v * hxsEvalProfileRReal pr v ∧
          hxsAxialCoord s.frame (hxsEvalThreadPatchReal tp.pts u v) =
            hxsEvalProfileZReal pr v +
              ((hxsOfInt (qBv.toNat : Int) + u) * hxsOfInt s.pitch) / (4 : CReal) ∧
          HxsInBox3Real (hxsEvalThreadPatchReal tp.pts u v) tp.aabb) ∧
        (∀ u v1 v2 : CReal, hxsUnit01 u → hxsUnit01 v1 → hxsUnit01 v2 →
          hxsAxialCoord s.frame (hxsEvalThreadPatchReal tp.pts u v1) <
          hxsAxialCoord s.frame (hxsEvalThreadPatchReal tpTurn.pts u v2)) ∧
        HxsSeamEq tp tpNext ∧
        (∀ v : CReal, hxsUnit01 v →
          hxsEvalThreadPatchReal tp.pts 1 v = hxsEvalThreadPatchReal tpNext.pts 0 v))
      (fun _ _ _ _ => False) := by
  have hHas : brepHelixSweepEnv.Has "brep_hxs_sweep_thread_patch" hxsSweepThreadPatchSpec :=
    hxs_env_has (e := ⟨"brep_hxs_sweep_thread_patch", [i64, i64, i64, i64], [i64],
      hxsSweepThreadPatchSpec, false⟩) (by simp [hxsSpecs]) rfl
  have hMemFn : brep_hxs_sweep_thread_patch ∈ brepHelixSweepMod.fns := by
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  refine ⟨brep_hxs_sweep_thread_patch.body, hMemFn, ?_⟩
  exact hxs_fn_wp hMemFn (hHas (sPtr, qBv, prPtr, outPtr, ()) m _ _
    (Or.inr ⟨s, pr, R, hSNe, hPNe, hONe, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr ⟨hOk, hqLt, hPr⟩
      have hMath := hxs_thread_patch_disjoint_turns hOk hPr hqLt
      exact ⟨hRc1, hGood hRc1, hMath.1, hMath.2.1, hMath.2.2.1, hMath.2.2.2⟩⟩))

/-- **[EXPORT 4 Total Correctness]** Valid twist spec & 2D segment → `rc = 1#64`, exact
`HxsTwistPatchAt` in memory, exact radial preservation, exact bottom/top caps, strict axial
monotonicity, convex-hull AABB, and watertight profile seams in `CReal³`! -/
theorem hxsTwistExtrudePatch_nativeSpec {tPtr gPtr outPtr : BitVec 64}
    {t : HxsTwistSpecModel} {g : HxsSeg2Model} {R : Mem 64 → Prop} {m : Mem 64}
    (hTNe : tPtr ≠ 0#64) (hGNe : gPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hTw : HxsTwistSpecValid t) (hG : HxsSeg2Valid g)
    (hMem : (HxsWord64Slots outPtr 34 ⋆ R) m)
    (hRo : ∀ mR, R mR → HxsTwistSpecRoAt tPtr t mR ∧ HxsSeg2RoAt gPtr g mR) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_twist_extrude_patch" hxsArgs3
      (tPtr, gPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let tp := hxsTwistExtrudePatch t g
        (HxsTwistPatchAt outPtr tp ⋆ R) m' ∧
        (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
          (0 : CReal) < hxsEvalTwistPatchDenom tp.pts u v ∧
          hxsDistAxisSq t.frame (hxsEvalTwistPatchReal tp.pts u v) =
            hxsSeg2XReal g v * hxsSeg2XReal g v + hxsSeg2YReal g v * hxsSeg2YReal g v ∧
          HxsInBox3Real (hxsEvalTwistPatchReal tp.pts u v) tp.aabb) ∧
        (∀ v : CReal,
          hxsEvalTwistPatchReal tp.pts 0 v =
            hxsWorldPt t.frame (hxsSeg2XReal g v) (hxsSeg2YReal g v) (hxsOfInt t.zBase) ∧
          hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts 1 v) =
            hxsOfInt (t.zBase + t.height)) ∧
        (∀ u1 u2 v : CReal, hxsUnit01 u1 → hxsUnit01 u2 → u1 < u2 →
          hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u1 v) <
          hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u2 v)) ∧
        (∀ g2 : HxsSeg2Model, g.x1 = g2.x0 → g.y1 = g2.y0 → ∀ u : CReal,
          hxsEvalTwistPatchReal tp.pts u 1 =
          hxsEvalTwistPatchReal (hxsTwistExtrudePatch t g2).pts u 0))
      (fun _ _ _ _ => False) := by
  have hHas : brepHelixSweepEnv.Has "brep_hxs_twist_extrude_patch" hxsTwistExtrudePatchSpec :=
    hxs_env_has (e := ⟨"brep_hxs_twist_extrude_patch", [i64, i64, i64], [i64],
      hxsTwistExtrudePatchSpec, false⟩) (by simp [hxsSpecs]) rfl
  have hMemFn : brep_hxs_twist_extrude_patch ∈ brepHelixSweepMod.fns := by
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  refine ⟨brep_hxs_twist_extrude_patch.body, hMemFn, ?_⟩
  exact hxs_fn_wp hMemFn (hHas (tPtr, gPtr, outPtr, ()) m _ _
    (Or.inr ⟨t, g, R, hTNe, hGNe, hONe, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr ⟨hTw, hG⟩
      have hMath := hxs_twist_extrude_preserves_radius_and_caps hTw g
      exact ⟨hRc1, hGood hRc1, hMath.1, hMath.2.1, hMath.2.2.1, hMath.2.2.2⟩⟩))

/-- **[EXPORT 5 Total Correctness]** Valid multi-turn patch assembly → `rc = 1#64`, exact
`HxsAssemblyCertAt` in memory, exact `C⁰` seams across every consecutive pair, strict axial
ordering, strict turn-to-turn separation, and global 3D AABB enclosure in `CReal³`! -/
theorem hxsEvalHelixAabbAndSeams_nativeSpec {psPtr nBv outPtr : BitVec 64}
    {ps : List HxsThreadPatchModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hPNe : psPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hLen1 : 1 ≤ ps.length) (hLen128 : ps.length ≤ 128)
    (hnEq : nBv = BitVec.ofNat 64 ps.length) (hAsm : HxsAssemblyValid ps)
    (hMem : (HxsWord64Slots outPtr 10 ⋆ R) m)
    (hRo : ∀ mR, R mR → HxsPatchArrayRoAt psPtr ps mR) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_eval_helix_aabb_and_seams" hxsArgs3
      (psPtr, nBv, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let cert := hxsEvalAssemblyCert ps
        (HxsAssemblyCertAt outPtr cert ⋆ R) m' ∧
        (∀ (q : Nat) (hq : q + 1 < ps.length),
          (ps[q]'(by omega)).zStart48 < (ps[q + 1]'hq).zStart48 ∧
          ∀ v : CReal,
            hxsEvalThreadPatchReal (ps[q]'(by omega)).pts 1 v =
            hxsEvalThreadPatchReal (ps[q + 1]'hq).pts 0 v) ∧
        (∀ (q : Nat) (hq : q + 4 < ps.length),
          (ps[q]'(by omega)).zMax48 < (ps[q + 4]'hq).zMin48) ∧
        (∀ (q : Nat) (hq : q < ps.length) (u v : CReal), hxsUnit01 u → hxsUnit01 v →
          HxsInBox3Real (hxsEvalThreadPatchReal (ps[q]'hq).pts u v) cert.globalAabb))
      (fun _ _ _ _ => False) := by
  have hHas : brepHelixSweepEnv.Has "brep_hxs_eval_helix_aabb_and_seams"
      hxsEvalHelixAabbAndSeamsSpec :=
    hxs_env_has (e := ⟨"brep_hxs_eval_helix_aabb_and_seams", [i64, i64, i64], [i64],
      hxsEvalHelixAabbAndSeamsSpec, false⟩) (by simp [hxsSpecs]) rfl
  have hMemFn : brep_hxs_eval_helix_aabb_and_seams ∈ brepHelixSweepMod.fns := by
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  refine ⟨brep_hxs_eval_helix_aabb_and_seams.body, hMemFn, ?_⟩
  exact hxs_fn_wp hMemFn (hHas (psPtr, nBv, outPtr, ()) m _ _
    (Or.inr ⟨ps, R, hPNe, hONe, hLen1, hLen128, hnEq, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hAsm
      have hMath := hxs_multi_turn_seams_watertight hAsm
      exact ⟨hRc1, hGood hRc1, hMath.1, hMath.2.1, hMath.2.2⟩⟩))

/-! ## 2. Concrete Non-Vacuity Arena Payloads (ISO M8 Thread & Helical Gear Twist) -/

/-- Canonical unit orthonormal right-handed frame (`O = (0,0,0)`, `s = 1`). -/
def witHxsUnitFrame : HxsFrameModel :=
  { ox := 0, oy := 0, oz := 0
    ux := 1, uy := 0, uz := 0
    vx := 0, vy := 1, vz := 0
    wx := 0, wy := 0, wz := 1
    frameScale := 1 }

/-- Witness 1 Spec: ISO metric M8×1.25 right-handed bolt (micrometers: `R = 4000`, `P = 1250`,
2 full turns = `8` quarters, `r_min_overhang = 680`, `zh = 1080 < 1250`). -/
def witHxsM8Spec : HxsSpecModel :=
  { frame := witHxsUnitFrame
    radius := 4000
    pitch := 1250
    nQuarters := 8
    handedness := 1
    profileRMin := 680
    profileRMax := 0
    profileZHeight := 1080 }

/-- Witness 1 Profile: linear ISO V-thread flank `(3320, 0) → (4000, 540)`. -/
def witHxsM8Prof : HxsProfileModel :=
  { profileKind := 0
    wr0 := 3320, wz0 := 0, wp0 := 1
    wr1 := 0, wz1 := 0, wp1 := 0
    wr2 := 4000, wz2 := 540, wp2 := 1 }

theorem witHxsM8Spec_valid : HxsSpecValid witHxsM8Spec := by
  simp [HxsSpecValid, HxsFrameValid, hxsInCoordBound, hxsInAxisBound,
    witHxsM8Spec, witHxsUnitFrame]

theorem witHxsM8Prof_valid : HxsProfileValid witHxsM8Spec witHxsM8Prof := by
  left
  simp [HxsProfPtValid, HxsWpValid, witHxsM8Spec, witHxsM8Prof]

/-- Witness 2 Spec: Helical gear tooth flank (`z_base = 0`, `H = 1000`, rational `SO(2)` twist
`1/4` → `tan(β/2) = 1/4`, `β ≈ 28.07°`). -/
def witHxsGearTwistSpec : HxsTwistSpecModel :=
  { frame := witHxsUnitFrame
    zBase := 0
    height := 1000
    twistNum := 1
    twistDen := 4 }

/-- Witness 2 Segment: Helical gear involute-flank chord `(2000, 0) → (2400, 200)`. -/
def witHxsGearSeg : HxsSeg2Model :=
  { x0 := 2000, y0 := 0, x1 := 2400, y1 := 200 }

theorem witHxsGearTwistSpec_valid : HxsTwistSpecValid witHxsGearTwistSpec := by
  simp [HxsTwistSpecValid, HxsFrameValid, hxsInCoordBound, hxsInAxisBound,
    witHxsGearTwistSpec, witHxsUnitFrame]

theorem witHxsGearSeg_valid : HxsSeg2Valid witHxsGearSeg := by
  simp [HxsSeg2Valid, hxsInCoordBound, witHxsGearSeg]

abbrev hxsLe64 (x : BitVec 64) : List UInt8 := Int.toBytes 8 x.toInt

/-- `104`-byte little-endian `BrepHxsFrame` encoding of `witHxsUnitFrame`. -/
def witHxsUnitFrameBytes : List UInt8 :=
  hxsLe64 0#64 ++ hxsLe64 0#64 ++ hxsLe64 0#64 ++
  hxsLe64 1#64 ++ hxsLe64 0#64 ++ hxsLe64 0#64 ++
  hxsLe64 0#64 ++ hxsLe64 1#64 ++ hxsLe64 0#64 ++
  hxsLe64 0#64 ++ hxsLe64 0#64 ++ hxsLe64 1#64 ++
  hxsLe64 1#64

/-- `160`-byte little-endian `BrepHxsSpec` encoding of `witHxsM8Spec`. -/
def witHxsM8SpecBytes : List UInt8 :=
  witHxsUnitFrameBytes ++
  hxsLe64 4000#64 ++ hxsLe64 1250#64 ++ hxsLe64 8#64 ++ hxsLe64 1#64 ++
  hxsLe64 680#64 ++ hxsLe64 0#64 ++ hxsLe64 1080#64

/-- `80`-byte little-endian `BrepHxsProfile` encoding of `witHxsM8Prof`. -/
def witHxsM8ProfBytes : List UInt8 :=
  hxsLe64 0#64 ++
  hxsLe64 3320#64 ++ hxsLe64 0#64 ++ hxsLe64 1#64 ++
  hxsLe64 0#64 ++ hxsLe64 0#64 ++ hxsLe64 0#64 ++
  hxsLe64 4000#64 ++ hxsLe64 540#64 ++ hxsLe64 1#64

/-- `720`-byte arena payload for Witness 1: `spec` (`0..159`), `prof` (`160..239`),
`out_patch` (`240..719`). -/
def witHxsM8ThreadPayload : List UInt8 :=
  witHxsM8SpecBytes ++ witHxsM8ProfBytes ++ List.replicate 480 0

/-- `144`-byte little-endian `BrepHxsTwistSpec` encoding of `witHxsGearTwistSpec`. -/
def witHxsGearTwistSpecBytes : List UInt8 :=
  witHxsUnitFrameBytes ++
  hxsLe64 0#64 ++ hxsLe64 1000#64 ++ hxsLe64 1#64 ++ hxsLe64 4#64 ++ hxsLe64 0#64

/-- `32`-byte little-endian `BrepHxsSeg2` encoding of `witHxsGearSeg`. -/
def witHxsGearSegBytes : List UInt8 :=
  hxsLe64 2000#64 ++ hxsLe64 0#64 ++ hxsLe64 2400#64 ++ hxsLe64 200#64

/-- `448`-byte arena payload for Witness 2: `spec` (`0..143`), `seg` (`144..175`),
`out_patch` (`176..447`). -/
def witHxsGearTwistPayload : List UInt8 :=
  witHxsGearTwistSpecBytes ++ witHxsGearSegBytes ++ List.replicate 272 0

theorem witHxsUnitFrameBytes_length : witHxsUnitFrameBytes.length = 104 := by
  simp [witHxsUnitFrameBytes]

theorem witHxsM8SpecBytes_length : witHxsM8SpecBytes.length = 160 := by
  simp [witHxsM8SpecBytes, witHxsUnitFrameBytes_length]

theorem witHxsM8ProfBytes_length : witHxsM8ProfBytes.length = 80 := by
  simp [witHxsM8ProfBytes]

theorem witHxsM8ThreadPayload_length : witHxsM8ThreadPayload.length = 720 := by
  simp only [witHxsM8ThreadPayload, List.length_append, List.length_replicate,
    witHxsM8SpecBytes_length, witHxsM8ProfBytes_length]

theorem witHxsGearTwistSpecBytes_length : witHxsGearTwistSpecBytes.length = 144 := by
  simp [witHxsGearTwistSpecBytes, witHxsUnitFrameBytes_length]

theorem witHxsGearSegBytes_length : witHxsGearSegBytes.length = 32 := by
  simp [witHxsGearSegBytes]

theorem witHxsGearTwistPayload_length : witHxsGearTwistPayload.length = 448 := by
  simp only [witHxsGearTwistPayload, List.length_append, List.length_replicate,
    witHxsGearTwistSpecBytes_length, witHxsGearSegBytes_length]

private theorem hxs_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem hxs_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem hxs_rep0_to_word64Slots (p : BitVec 64) (n : Nat) (hfit : 8 * n ≤ 2 ^ 64) :
    HxsWord64Slots p n ((List.replicate (8 * n) 0).At p) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, HxsWord64Slots]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | succ k ih =>
    have h8 : List.replicate (8 * (k + 1)) (0 : UInt8) =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0 := by
      have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
      rw [h0, ← hxs_rep_add]; congr 1; omega
    rw [h8]
    have hsp := hxs_at_append (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * k) 0) p (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsp
    have hCell : (cell64 p 0#64 ⋆ HxsWord64Slots (p + 8#64) k)
        ((Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0).At p) :=
      sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by omega)) hsp
    exact sep_mono (fun _ hc => ⟨0#64, hc⟩) hCell

private theorem hxs_loadVal64_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 64) (hFit : bs.length < 2 ^ 63) (hOff : off + 8 ≤ bs.length)
    (hSl : (bs.drop off).take 8 = Int.toBytes 8 v.toInt) :
    loadVal (bs.At base) i64 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := hxs_at_append (bs.take off)
    ((bs.drop off).take 8 ++ bs.drop (off + 8)) base (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := hxs_at_append ((bs.drop off).take 8) (bs.drop (off + 8))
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

/-- Concrete `nativeSpec` instantiation for Witness 1: ISO M8 V-thread flank sweep at `q = 0`
at `base ∈ {0x20010, 0x20000}` (used directly by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witHxsM8Thread_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_sweep_thread_patch" hxsArgs4
      (base, 0#64, base + 160#64, base + 240#64, ()) (witHxsM8ThreadPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let tp := hxsSweepThreadPatch witHxsM8Spec 0 witHxsM8Prof
        let tpNext := hxsSweepThreadPatch witHxsM8Spec 1 witHxsM8Prof
        let tpTurn := hxsSweepThreadPatch witHxsM8Spec 4 witHxsM8Prof
        (HxsThreadPatchAt (base + 240#64) tp ⋆
          Eq ((witHxsM8SpecBytes ++ witHxsM8ProfBytes).At base)) m' ∧
        (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
          (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v ∧
          hxsDistAxisSq witHxsM8Spec.frame (hxsEvalThreadPatchReal tp.pts u v) =
            hxsEvalProfileRReal witHxsM8Prof v * hxsEvalProfileRReal witHxsM8Prof v ∧
          hxsAxialCoord witHxsM8Spec.frame (hxsEvalThreadPatchReal tp.pts u v) =
            hxsEvalProfileZReal witHxsM8Prof v +
              ((hxsOfInt 0 + u) * hxsOfInt witHxsM8Spec.pitch) / (4 : CReal) ∧
          HxsInBox3Real (hxsEvalThreadPatchReal tp.pts u v) tp.aabb) ∧
        (∀ u v1 v2 : CReal, hxsUnit01 u → hxsUnit01 v1 → hxsUnit01 v2 →
          hxsAxialCoord witHxsM8Spec.frame (hxsEvalThreadPatchReal tp.pts u v1) <
          hxsAxialCoord witHxsM8Spec.frame (hxsEvalThreadPatchReal tpTurn.pts u v2)) ∧
        HxsSeamEq tp tpNext ∧
        (∀ v : CReal, hxsUnit01 v →
          hxsEvalThreadPatchReal tp.pts 1 v = hxsEvalThreadPatchReal tpNext.pts 0 v))
      (fun _ _ _ _ => False) := by
  let ro := witHxsM8SpecBytes ++ witHxsM8ProfBytes
  have hRoLen : ro.length = 240 := by
    simp [ro, witHxsM8SpecBytes_length, witHxsM8ProfBytes_length]
  have hNe : base ≠ 0#64 ∧ base + 160#64 ≠ 0#64 ∧ base + 240#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  have hSplit : (HxsWord64Slots (base + 240#64) 60 ⋆ Eq (ro.At base))
      (witHxsM8ThreadPayload.At base) := by
    have hsp := hxs_at_append ro (List.replicate 480 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have h1 : (Eq (ro.At base) ⋆ HxsWord64Slots (base + 240#64) 60)
        ((ro ++ List.replicate 480 0).At base) :=
      sep_mono_r (fun _ he => he ▸ hxs_rep0_to_word64Slots (base + 240#64) 60 (by decide)) hsp
    have hEqP : witHxsM8ThreadPayload = ro ++ List.replicate 480 0 := rfl
    rw [hEqP]; fperm h1
  have hL64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ 240 →
      (ro.drop off).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs =>
    hxs_loadVal64_at_slice ro base off v (by rw [hRoLen]; omega) (by rw [hRoLen]; exact ho) hs
  have hL64p : ∀ (off : Nat) (v : BitVec 64), 160 + off + 8 ≤ 240 →
      (ro.drop (160 + off)).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + 160#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 160#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (160 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hL64 (160 + off) v ho hs
  have hI64 : ∀ z : Int, -10000 ≤ z → z ≤ 10000 → hxsInI64 z := fun _ _ _ => by
    unfold hxsInI64; omega
  have hRoAt : HxsSpecRoAt base witHxsM8Spec (ro.At base) ∧
      HxsProfileRoAt (base + 160#64) witHxsM8Prof (ro.At base) := by
    constructor
    · refine ⟨⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [witHxsM8Spec, witHxsUnitFrame] using hL64 0 0#64 (by decide) (by decide)
      · exact hL64 8 0#64 (by decide) (by decide)
      · exact hL64 16 0#64 (by decide) (by decide)
      · exact hL64 24 1#64 (by decide) (by decide)
      · exact hL64 32 0#64 (by decide) (by decide)
      · exact hL64 40 0#64 (by decide) (by decide)
      · exact hL64 48 0#64 (by decide) (by decide)
      · exact hL64 56 1#64 (by decide) (by decide)
      · exact hL64 64 0#64 (by decide) (by decide)
      · exact hL64 72 0#64 (by decide) (by decide)
      · exact hL64 80 0#64 (by decide) (by decide)
      · exact hL64 88 1#64 (by decide) (by decide)
      · exact hL64 96 1#64 (by decide) (by decide)
      · exact hL64 104 4000#64 (by decide) (by decide)
      · exact hL64 112 1250#64 (by decide) (by decide)
      · exact hL64 120 8#64 (by decide) (by decide)
      · exact hL64 128 1#64 (by decide) (by decide)
      · exact hL64 136 680#64 (by decide) (by decide)
      · exact hL64 144 0#64 (by decide) (by decide)
      · exact hL64 152 1080#64 (by decide) (by decide)
    · refine ⟨by decide, hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [witHxsM8Prof] using hL64p 0 0#64 (by decide) (by decide)
      · exact hL64p 8 3320#64 (by decide) (by decide)
      · exact hL64p 16 0#64 (by decide) (by decide)
      · exact hL64p 24 1#64 (by decide) (by decide)
      · exact hL64p 32 0#64 (by decide) (by decide)
      · exact hL64p 40 0#64 (by decide) (by decide)
      · exact hL64p 48 0#64 (by decide) (by decide)
      · exact hL64p 56 4000#64 (by decide) (by decide)
      · exact hL64p 64 540#64 (by decide) (by decide)
      · exact hL64p 72 1#64 (by decide) (by decide)
  exact hxsSweepThreadPatch_nativeSpec hNe.1 hNe.2.1 hNe.2.2 witHxsM8Spec_valid
    (by decide) witHxsM8Prof_valid hSplit fun _ heq => heq ▸ hRoAt

/-- Concrete `nativeSpec` instantiation for Witness 2: Helical gear tooth flank twist extrusion
at `base ∈ {0x20010, 0x20000}` (used directly by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witHxsGearTwist_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepHelixSweepUnit.nativeSpec "brep_hxs_twist_extrude_patch" hxsArgs3
      (base, base + 144#64, base + 176#64, ()) (witHxsGearTwistPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let tp := hxsTwistExtrudePatch witHxsGearTwistSpec witHxsGearSeg
        (HxsTwistPatchAt (base + 176#64) tp ⋆
          Eq ((witHxsGearTwistSpecBytes ++ witHxsGearSegBytes).At base)) m' ∧
        (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
          (0 : CReal) < hxsEvalTwistPatchDenom tp.pts u v ∧
          hxsDistAxisSq witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts u v) =
            hxsSeg2XReal witHxsGearSeg v * hxsSeg2XReal witHxsGearSeg v +
            hxsSeg2YReal witHxsGearSeg v * hxsSeg2YReal witHxsGearSeg v ∧
          HxsInBox3Real (hxsEvalTwistPatchReal tp.pts u v) tp.aabb) ∧
        (∀ v : CReal,
          hxsEvalTwistPatchReal tp.pts 0 v =
            hxsWorldPt witHxsGearTwistSpec.frame
              (hxsSeg2XReal witHxsGearSeg v) (hxsSeg2YReal witHxsGearSeg v)
              (hxsOfInt witHxsGearTwistSpec.zBase) ∧
          hxsAxialCoord witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts 1 v) =
            hxsOfInt (witHxsGearTwistSpec.zBase + witHxsGearTwistSpec.height)) ∧
        (∀ u1 u2 v : CReal, hxsUnit01 u1 → hxsUnit01 u2 → u1 < u2 →
          hxsAxialCoord witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts u1 v) <
          hxsAxialCoord witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts u2 v)) ∧
        (∀ g2 : HxsSeg2Model, witHxsGearSeg.x1 = g2.x0 → witHxsGearSeg.y1 = g2.y0 → ∀ u : CReal,
          hxsEvalTwistPatchReal tp.pts u 1 =
          hxsEvalTwistPatchReal (hxsTwistExtrudePatch witHxsGearTwistSpec g2).pts u 0))
      (fun _ _ _ _ => False) := by
  let ro := witHxsGearTwistSpecBytes ++ witHxsGearSegBytes
  have hRoLen : ro.length = 176 := by
    simp [ro, witHxsGearTwistSpecBytes_length, witHxsGearSegBytes_length]
  have hNe : base ≠ 0#64 ∧ base + 144#64 ≠ 0#64 ∧ base + 176#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  have hSplit : (HxsWord64Slots (base + 176#64) 34 ⋆ Eq (ro.At base))
      (witHxsGearTwistPayload.At base) := by
    have hsp := hxs_at_append ro (List.replicate 272 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have h1 : (Eq (ro.At base) ⋆ HxsWord64Slots (base + 176#64) 34)
        ((ro ++ List.replicate 272 0).At base) :=
      sep_mono_r (fun _ he => he ▸ hxs_rep0_to_word64Slots (base + 176#64) 34 (by decide)) hsp
    have hEqP : witHxsGearTwistPayload = ro ++ List.replicate 272 0 := rfl
    rw [hEqP]; fperm h1
  have hL64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ 176 →
      (ro.drop off).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs =>
    hxs_loadVal64_at_slice ro base off v (by rw [hRoLen]; omega) (by rw [hRoLen]; exact ho) hs
  have hL64g : ∀ (off : Nat) (v : BitVec 64), 144 + off + 8 ≤ 176 →
      (ro.drop (144 + off)).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + 144#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 144#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (144 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hL64 (144 + off) v ho hs
  have hI64 : ∀ z : Int, -10000 ≤ z → z ≤ 10000 → hxsInI64 z := fun _ _ _ => by
    unfold hxsInI64; omega
  have hRoAt : HxsTwistSpecRoAt base witHxsGearTwistSpec (ro.At base) ∧
      HxsSeg2RoAt (base + 144#64) witHxsGearSeg (ro.At base) := by
    constructor
    · refine ⟨⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        ?_, ?_, ?_, ?_⟩
      · simpa [witHxsGearTwistSpec, witHxsUnitFrame] using hL64 0 0#64 (by decide) (by decide)
      · exact hL64 8 0#64 (by decide) (by decide)
      · exact hL64 16 0#64 (by decide) (by decide)
      · exact hL64 24 1#64 (by decide) (by decide)
      · exact hL64 32 0#64 (by decide) (by decide)
      · exact hL64 40 0#64 (by decide) (by decide)
      · exact hL64 48 0#64 (by decide) (by decide)
      · exact hL64 56 1#64 (by decide) (by decide)
      · exact hL64 64 0#64 (by decide) (by decide)
      · exact hL64 72 0#64 (by decide) (by decide)
      · exact hL64 80 0#64 (by decide) (by decide)
      · exact hL64 88 1#64 (by decide) (by decide)
      · exact hL64 96 1#64 (by decide) (by decide)
      · exact hL64 104 0#64 (by decide) (by decide)
      · exact hL64 112 1000#64 (by decide) (by decide)
      · exact hL64 120 1#64 (by decide) (by decide)
      · exact hL64 128 4#64 (by decide) (by decide)
    · refine ⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide), ?_, ?_, ?_, ?_⟩
      · simpa [witHxsGearSeg] using hL64g 0 2000#64 (by decide) (by decide)
      · exact hL64g 8 0#64 (by decide) (by decide)
      · exact hL64g 16 2400#64 (by decide) (by decide)
      · exact hL64g 24 200#64 (by decide) (by decide)
  exact hxsTwistExtrudePatch_nativeSpec hNe.1 hNe.2.1 hNe.2.2 witHxsGearTwistSpec_valid
    witHxsGearSeg_valid hSplit fun _ heq => heq ▸ hRoAt

end

#assert_std3 hxsCheckHelixParams_nativeSpec
#assert_std3 hxsGenHelixQuarterArc_nativeSpec
#assert_std3 hxsSweepThreadPatch_nativeSpec
#assert_std3 hxsTwistExtrudePatch_nativeSpec
#assert_std3 hxsEvalHelixAabbAndSeams_nativeSpec
#assert_std3 witHxsM8Spec_valid
#assert_std3 witHxsM8Prof_valid
#assert_std3 witHxsGearTwistSpec_valid
#assert_std3 witHxsGearSeg_valid
#assert_std3 witHxsUnitFrameBytes_length
#assert_std3 witHxsM8SpecBytes_length
#assert_std3 witHxsM8ProfBytes_length
#assert_std3 witHxsM8ThreadPayload_length
#assert_std3 witHxsGearTwistSpecBytes_length
#assert_std3 witHxsGearSegBytes_length
#assert_std3 witHxsGearTwistPayload_length
#assert_std3 witHxsM8Thread_nativeSpec_ok
#assert_std3 witHxsGearTwist_nativeSpec_ok

end LeanQbe.T.Examples.BRep.Proofs
