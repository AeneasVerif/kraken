/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletV2Math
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
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witnesses for Track B V2
  (`BRep/Proofs/VKernelFilletV2CallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `5` new Track B V2 exports of
   `brepVKernelFilletUnit` proving **`ValidInput ∧ SufficientBuffers → rc = 1#64 ∧ ExactOutput ∧
   CReal³ ExactGeom/G1Tangency`** (NO `rc = 1#64` hypothesis!):
   * `vkFilletChamferDihedral_nativeSpec` (`vkfillet_chamfer_dihedral_exact`)
   * `vkFilletCountersink_nativeSpec` (`vkfillet_countersink_cone_exact`)
   * `vkFilletDihedralCyl_nativeSpec` (`vkfillet_dihedral_cyl_g1_tangent`)
   * `vkFilletPlaneCylTorusV2_nativeSpec` (`vkfillet_plane_cyl_torus_g1_tangent`)
   * `vkFilletCornerSphereGeneral_nativeSpec` (`vkfillet_corner_sphere_g1_tangent`)
2. Two concrete non-vacuous curved arena payloads for dual-arch `ByteSteps` execution:
   * `witVkfV2CountersinkPayload` (`432` B): tilted 3D frame (`s = 3`) inner circular-hole conical
     countersink (`cyl_out = -1, r_cyl = 16, d_ax = 5, d_rad = 3`).
   * `witVkfV2TorusPayload` (`416` B): tilted 3D frame (`s = 3`) outer circular-boss non-spindle
     toroidal rolling-ball fillet (`cyl_out = 1, r_cyl = 24, r = 4, R_maj = 20`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Spec

private theorem vkf2_specs_nodup : (vkFilletAllSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkFilletAllSpecs.map SpecEntry.name = brepVKernelFilletMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelFilletSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelFilletMod_ok.nodup).1

private theorem vkf2_env_has {e : SpecEntry} (hmem : e ∈ vkFilletAllSpecs)
    (hnoex : e.noExit = false) : brepVKernelFilletEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkf2_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkf2_fn_wp {f : Fn} (hf : f ∈ brepVKernelFilletMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelFilletEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelFilletEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelFilletMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def vkf2Args2 : List NativeArg := [.ptr 0, .ptr 1]
def vkf2Args3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]

/-! ## 1. Unconditional Total-Correctness `nativeSpec` Bridges (All `5` V2 Exports) -/

/-- **[V2 EXPORT 13 Total Correctness]** Valid dihedral chamfer input + 192B output slot →
`rc = 1#64`, exact `VkFilletDihedralChamferOutAt` in memory, and `vkfillet_chamfer_dihedral_exact`
for all `t : CReal`! -/
theorem vkFilletChamferDihedral_nativeSpec {inPtr outPtr : BitVec 64}
    {inp : VkFilletDihedralChamferInModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkFilletDihedralChamferInValid inp)
    (hMem : (VkFilletDihedralChamferOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkFilletDihedralChamferInRoAt inPtr inp mR) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_chamfer_dihedral_plane" vkf2Args2
      (inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputeDihedralChamfer inp
        (VkFilletDihedralChamferOutAt outPtr o ⋆ R) m' ∧
        ∀ t : CReal,
          let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
          let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
          let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
          let nb := vkFilletPt3OfInt o.nbx o.nby o.nbz
          let L1 := vkFilletChamferTrim1LineReal o t
          let L2 := vkFilletChamferTrim2LineReal o t
          let dBevel := vkFilletRealOfInt o.dBevelNum / vkFilletRealOfInt o.dBevelDen
          pt3Dot n1 (pt3Sub L1 p0) = 0 ∧ pt3Dot nb L1 = dBevel ∧
          pt3Dot n2 (pt3Sub L2 p0) = 0 ∧ pt3Dot nb L2 = dBevel ∧
          (0 : CReal) < vkFilletRealOfInt inp.convex * (pt3Dot nb p0 - dBevel))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelFilletEnv.Has "brep_vkfillet_chamfer_dihedral_plane"
      vkFilletChamferDihedralPlaneSpec :=
    vkf2_env_has (e := ⟨"brep_vkfillet_chamfer_dihedral_plane", [i64, i64], [i64],
      vkFilletChamferDihedralPlaneSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) rfl
  have hMemFn : brep_vkfillet_chamfer_dihedral_plane ∈ brepVKernelFilletMod.fns := by
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  refine ⟨brep_vkfillet_chamfer_dihedral_plane.body, hMemFn, ?_⟩
  exact vkf2_fn_wp hMemFn (hHas (inPtr, outPtr, ()) m _ _
    ⟨inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      refine ⟨hRc1, hGood hRc1, fun t => ?_⟩
      have hM := vkfillet_chamfer_dihedral_exact hOk t
      exact ⟨hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩)

/-- **[V2 EXPORT 14 Total Correctness]** Valid orthonormal frame + countersink input + 240B output
slot → `rc = 1#64`, exact `VkFilletCountersinkOutAt` in memory, and
`vkfillet_countersink_cone_exact` (`F_cone(p) = 0` on BOTH trim circles in `CReal³`!). -/
theorem vkFilletCountersink_nativeSpec {frPtr inPtr outPtr : BitVec 64}
    {fr : VkFilletFrameModel} {inp : VkFilletCountersinkInModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkFilletCountersinkValid fr inp)
    (hMem : (VkFilletCountersinkOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkFilletFrameRoAt frPtr fr mR ∧ VkFilletCountersinkInRoAt inPtr inp mR) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_chamfer_cyl_countersink" vkf2Args3
      (frPtr, inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputeCountersink fr inp
        (VkFilletCountersinkOutAt outPtr o ⋆ R) m' ∧
        (0 : CReal) < vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen ∧
        vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen <
          vkFilletRealOfInt o.zHiNum / vkFilletRealOfInt o.zDen ∧
        (∀ p : Pt3Real, VkFilletCountersinkOnPlaneCircle fr o p →
          vkFilletCountersinkConePolyReal fr o p = 0) ∧
        (∀ p : Pt3Real, VkFilletCountersinkOnCylCircle fr o p →
          vkFilletCountersinkConePolyReal fr o p = 0))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelFilletEnv.Has "brep_vkfillet_chamfer_cyl_countersink"
      vkFilletChamferCylCountersinkSpec :=
    vkf2_env_has (e := ⟨"brep_vkfillet_chamfer_cyl_countersink", [i64, i64, i64], [i64],
      vkFilletChamferCylCountersinkSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) rfl
  have hMemFn : brep_vkfillet_chamfer_cyl_countersink ∈ brepVKernelFilletMod.fns := by
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  refine ⟨brep_vkfillet_chamfer_cyl_countersink.body, hMemFn, ?_⟩
  exact vkf2_fn_wp hMemFn (hHas (frPtr, inPtr, outPtr, ()) m _ _
    ⟨fr, inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      have hM := vkfillet_countersink_cone_exact hOk
      exact ⟨hRc1, hGood hRc1, hM.1, hM.2.1, fun p hp => (hM.2.2.2.1 p hp).1,
        fun p hp => (hM.2.2.2.2 p hp).1⟩⟩)

/-- **[V2 EXPORT 15 Total Correctness]** Valid dihedral cylinder fillet input + 192B output slot →
`rc = 1#64`, exact `VkFilletDihedralCylOutAt` in memory, and `vkfillet_dihedral_cyl_g1_tangent`
along both trim lines in `CReal³`! -/
theorem vkFilletDihedralCyl_nativeSpec {inPtr outPtr : BitVec 64}
    {inp : VkFilletDihedralCylInModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkFilletDihedralCylInValid inp)
    (hMem : (VkFilletDihedralCylOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkFilletDihedralCylInRoAt inPtr inp mR) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_blend_dihedral_cyl" vkf2Args2
      (inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputeDihedralCyl inp
        (VkFilletDihedralCylOutAt outPtr o ⋆ R) m' ∧
        ∀ t : CReal,
          let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
          let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
          let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
          let C := vkFilletDihedralCylSpineReal o t
          let L1 := vkFilletDihedralCylL1Real o t
          let L2 := vkFilletDihedralCylL2Real o t
          let rSq := vkFilletRealOfInt o.rSq
          let cvx := vkFilletRealOfInt inp.convex
          let r := vkFilletRealOfInt inp.radius
          pt3Dot n1 (pt3Sub L1 p0) = 0 ∧ pt3Dot n2 (pt3Sub L2 p0) = 0 ∧
          distSq L1 C = rSq ∧ distSq L2 C = rSq ∧
          pt3Scale cvx (pt3Sub L1 C) = pt3Scale (r / vkFilletRealOfInt inp.s1) n1 ∧
          pt3Scale cvx (pt3Sub L2 C) = pt3Scale (r / vkFilletRealOfInt inp.s2) n2)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelFilletEnv.Has "brep_vkfillet_blend_dihedral_cyl"
      vkFilletBlendDihedralCylSpec :=
    vkf2_env_has (e := ⟨"brep_vkfillet_blend_dihedral_cyl", [i64, i64], [i64],
      vkFilletBlendDihedralCylSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) rfl
  have hMemFn : brep_vkfillet_blend_dihedral_cyl ∈ brepVKernelFilletMod.fns := by
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  refine ⟨brep_vkfillet_blend_dihedral_cyl.body, hMemFn, ?_⟩
  exact vkf2_fn_wp hMemFn (hHas (inPtr, outPtr, ()) m _ _
    ⟨inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      refine ⟨hRc1, hGood hRc1, fun t => ?_⟩
      have hM := vkfillet_dihedral_cyl_g1_tangent hOk t
      exact ⟨hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩)

/-- **[V2 EXPORT 16 Total Correctness]** Valid orthonormal frame + plane–cylinder torus input +
224B output slot → `rc = 1#64`, exact `VkFilletPlaneCylTorusOutAt` in memory, and
`vkfillet_plane_cyl_torus_g1_tangent` (`TOROIDAL_SURFACE` `G^1` tangency on BOTH rings!). -/
theorem vkFilletPlaneCylTorusV2_nativeSpec {frPtr inPtr outPtr : BitVec 64}
    {fr : VkFilletFrameModel} {inp : VkFilletPlaneCylTorusInModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkFilletPlaneCylTorusValid fr inp)
    (hMem : (VkFilletPlaneCylTorusOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkFilletFrameRoAt frPtr fr mR ∧
      VkFilletPlaneCylTorusInRoAt inPtr inp mR) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_blend_plane_cyl_torus" vkf2Args3
      (frPtr, inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputePlaneCylTorusV2 fr inp
        let Rm := vkFilletRealOfInt o.rMaj
        let rm := vkFilletRealOfInt o.rMin
        let cvx := vkFilletRealOfInt inp.convex
        let wH := vkFilletFrameWHatReal fr
        let uH := vkFilletFrameUHatReal fr
        let vH := vkFilletFrameVHatReal fr
        let ctor := vkFilletRatPt3Real o.ctorXNum o.ctorYNum o.ctorZNum o.ctorDen
        (VkFilletPlaneCylTorusOutAt outPtr o ⋆ R) m' ∧
        (0 : CReal) < rm ∧ rm < Rm ∧
        (∀ p : Pt3Real, VkFilletTorusV2OnPlaneRing fr o p →
          vkFilletTorusV2PolyReal fr o p = 0 ∧
          pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
            pt3Scale ((8 : CReal) * rm * (Rm * Rm))
              (pt3Scale (vkFilletRealOfInt o.planeSgn) wH)) ∧
        (∀ p : Pt3Real, VkFilletTorusV2OnCylRing fr o p →
          vkFilletTorusV2PolyReal fr o p = 0 ∧
          pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
            pt3Scale ((8 : CReal) * rm * Rm)
              (pt3Scale (vkFilletRealOfInt o.cylOut)
                (pt3Add (pt3Scale (pt3Dot (pt3Sub p ctor) uH) uH)
                  (pt3Scale (pt3Dot (pt3Sub p ctor) vH) vH)))))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelFilletEnv.Has "brep_vkfillet_blend_plane_cyl_torus"
      vkFilletBlendPlaneCylTorusSpec :=
    vkf2_env_has (e := ⟨"brep_vkfillet_blend_plane_cyl_torus", [i64, i64, i64], [i64],
      vkFilletBlendPlaneCylTorusSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) rfl
  have hMemFn : brep_vkfillet_blend_plane_cyl_torus ∈ brepVKernelFilletMod.fns := by
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  refine ⟨brep_vkfillet_blend_plane_cyl_torus.body, hMemFn, ?_⟩
  exact vkf2_fn_wp hMemFn (hHas (frPtr, inPtr, outPtr, ()) m _ _
    ⟨fr, inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      have hM := vkfillet_plane_cyl_torus_g1_tangent hOk
      exact ⟨hRc1, hGood hRc1, hM.1, hM.2.1,
        fun p hp => ⟨(hM.2.2.1 p hp).1, (hM.2.2.1 p hp).2.2.2⟩,
        fun p hp => ⟨(hM.2.2.2 p hp).1, (hM.2.2.2 p hp).2.2.2⟩⟩⟩)

/-- **[V2 EXPORT 17 Total Correctness]** Valid 3-plane corner sphere input + 192B output slot →
`rc = 1#64`, exact `VkFilletCornerSphereOutAt` in memory, and `vkfillet_corner_sphere_g1_tangent`
(exact `G^1` tangency to all 3 planes AND all 3 adjacent dihedral cylindrical blends!). -/
theorem vkFilletCornerSphereGeneral_nativeSpec {inPtr outPtr : BitVec 64}
    {inp : VkFilletCornerSphereInModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOk : VkFilletCornerSphereInValid inp)
    (hMem : (VkFilletCornerSphereOutSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkFilletCornerSphereInRoAt inPtr inp mR) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_blend_corner_sphere_general" vkf2Args2
      (inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputeCornerSphereGeneral inp
        let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
        let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
        let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
        let n3 := vkFilletPt3OfInt inp.n3x inp.n3y inp.n3z
        let C := vkFilletCornerSphereCenterReal o
        let P1 := vkFilletCornerSphereContactReal o 1
        let P2 := vkFilletCornerSphereContactReal o 2
        let P3 := vkFilletCornerSphereContactReal o 3
        let rSq := vkFilletRealOfInt o.rSq
        let cvx := vkFilletRealOfInt inp.convex
        let r := vkFilletRealOfInt inp.radius
        (VkFilletCornerSphereOutAt outPtr o ⋆ R) m' ∧
        pt3Dot n1 (pt3Sub P1 p0) = 0 ∧ distSq P1 C = rSq ∧
        pt3Scale cvx (pt3Sub P1 C) = pt3Scale (r / vkFilletRealOfInt inp.s1) n1 ∧
        pt3Dot n2 (pt3Sub P2 p0) = 0 ∧ distSq P2 C = rSq ∧
        pt3Scale cvx (pt3Sub P2 C) = pt3Scale (r / vkFilletRealOfInt inp.s2) n2 ∧
        pt3Dot n3 (pt3Sub P3 p0) = 0 ∧ distSq P3 C = rSq ∧
        pt3Scale cvx (pt3Sub P3 C) = pt3Scale (r / vkFilletRealOfInt inp.s3) n3)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelFilletEnv.Has "brep_vkfillet_blend_corner_sphere_general"
      vkFilletBlendCornerSphereGeneralSpec :=
    vkf2_env_has (e := ⟨"brep_vkfillet_blend_corner_sphere_general", [i64, i64], [i64],
      vkFilletBlendCornerSphereGeneralSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) rfl
  have hMemFn : brep_vkfillet_blend_corner_sphere_general ∈ brepVKernelFilletMod.fns := by
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  refine ⟨brep_vkfillet_blend_corner_sphere_general.body, hMemFn, ?_⟩
  exact vkf2_fn_wp hMemFn (hHas (inPtr, outPtr, ()) m _ _
    ⟨inp, R, hMem, hRo, fun rc m' _ hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      have hM := vkfillet_corner_sphere_g1_tangent hOk
      exact ⟨hRc1, hGood hRc1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1,
        hM.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩)

/-! ## 2. Concrete Curved Countersink & Toroidal Fillet Non-Vacuity Arena Payloads -/

/-- Concrete tilted right-handed 3D orthonormal frame (`s = 3`, `det = 27`). -/
def witVkfV2Frame : VkFilletFrameModel :=
  { frameScale := 3
    ux := 2, uy := 1, uz := 2
    vx := 1, vy := 2, vz := -2
    wx := -2, wy := 2, wz := 1 }

/-- Concrete inner circular-hole conical countersink (`r_cyl = 16, cyl_out = -1, d_ax = 5`). -/
def witVkfV2CountersinkIn : VkFilletCountersinkInModel :=
  { ccx := 3, ccy := 6, ccz := -9, rCyl := 16, cylOut := -1
    cpx := -3, cpy := 12, cpz := 6, wpx := -2, wpy := 2, wpz := 1
    dAx := 5, dRad := 3, surfId := 7 }

/-- Concrete outer circular-boss non-spindle toroidal fillet (`r_cyl = 24, r = 4, R_maj = 20`). -/
def witVkfV2TorusIn : VkFilletPlaneCylTorusInModel :=
  { ccx := 6, ccy := -3, ccz := 9, rCyl := 24, cylOut := 1
    cpx := -6, cpy := 9, cpz := 3, wpx := -2, wpy := 2, wpz := 1
    radius := 4, convex := 1, pad0 := 0 }

theorem witVkfV2Countersink_valid :
    VkFilletCountersinkValid witVkfV2Frame witVkfV2CountersinkIn := by
  simp [VkFilletCountersinkValid, VkFilletFrameModel.Valid, vkFilletPlaneSgnOfDot,
    vkFilletV2InCoord, vkFilletV2CoordBound, vkFilletNormBound, vkFilletV2ValidRadius,
    vkFilletValidSign, witVkfV2Frame, witVkfV2CountersinkIn]

theorem witVkfV2Torus_valid : VkFilletPlaneCylTorusValid witVkfV2Frame witVkfV2TorusIn := by
  simp [VkFilletPlaneCylTorusValid, VkFilletFrameModel.Valid, vkFilletPlaneSgnOfDot,
    vkFilletV2InCoord, vkFilletV2CoordBound, vkFilletNormBound, vkFilletV2ValidRadius,
    vkFilletValidSign, vkFilletV2RMajMax, witVkfV2Frame, witVkfV2TorusIn]

abbrev vkf2Le64 (x : BitVec 64) : List UInt8 := Int.toBytes 8 x.toInt

/-- `80`-byte little-endian `BrepVkFilletFrame` encoding of `witVkfV2Frame`. -/
def witVkfV2FrameBytes : List UInt8 :=
  vkf2Le64 3#64 ++
  vkf2Le64 (BitVec.ofInt 64 2) ++ vkf2Le64 (BitVec.ofInt 64 1) ++ vkf2Le64 (BitVec.ofInt 64 2) ++
  vkf2Le64 (BitVec.ofInt 64 1) ++ vkf2Le64 (BitVec.ofInt 64 2) ++
  vkf2Le64 (BitVec.ofInt 64 (-2)) ++
  vkf2Le64 (BitVec.ofInt 64 (-2)) ++ vkf2Le64 (BitVec.ofInt 64 2) ++ vkf2Le64 (BitVec.ofInt 64 1)

/-- `112`-byte little-endian `BrepVkFilletCountersinkIn` encoding of `witVkfV2CountersinkIn`. -/
def witVkfV2CountersinkInBytes : List UInt8 :=
  vkf2Le64 (BitVec.ofInt 64 3) ++ vkf2Le64 (BitVec.ofInt 64 6) ++ vkf2Le64 (BitVec.ofInt 64 (-9)) ++
  vkf2Le64 (BitVec.ofInt 64 16) ++ vkf2Le64 (BitVec.ofInt 64 (-1)) ++
  vkf2Le64 (BitVec.ofInt 64 (-3)) ++ vkf2Le64 (BitVec.ofInt 64 12) ++
  vkf2Le64 (BitVec.ofInt 64 6) ++
  vkf2Le64 (BitVec.ofInt 64 (-2)) ++ vkf2Le64 (BitVec.ofInt 64 2) ++ vkf2Le64 (BitVec.ofInt 64 1) ++
  vkf2Le64 (BitVec.ofInt 64 5) ++ vkf2Le64 (BitVec.ofInt 64 3) ++ vkf2Le64 7#64

/-- `112`-byte little-endian `BrepVkFilletPlaneCylTorusIn` encoding of `witVkfV2TorusIn`. -/
def witVkfV2TorusInBytes : List UInt8 :=
  vkf2Le64 (BitVec.ofInt 64 6) ++ vkf2Le64 (BitVec.ofInt 64 (-3)) ++ vkf2Le64 (BitVec.ofInt 64 9) ++
  vkf2Le64 (BitVec.ofInt 64 24) ++ vkf2Le64 (BitVec.ofInt 64 1) ++
  vkf2Le64 (BitVec.ofInt 64 (-6)) ++ vkf2Le64 (BitVec.ofInt 64 9) ++ vkf2Le64 (BitVec.ofInt 64 3) ++
  vkf2Le64 (BitVec.ofInt 64 (-2)) ++ vkf2Le64 (BitVec.ofInt 64 2) ++ vkf2Le64 (BitVec.ofInt 64 1) ++
  vkf2Le64 (BitVec.ofInt 64 4) ++ vkf2Le64 (BitVec.ofInt 64 1) ++ vkf2Le64 0#64

/-- `432`-byte flat arena payload for `brep_vkfillet_chamfer_cyl_countersink` witness. -/
def witVkfV2CountersinkPayload : List UInt8 :=
  witVkfV2FrameBytes ++ witVkfV2CountersinkInBytes ++ List.replicate 240 0

/-- `416`-byte flat arena payload for `brep_vkfillet_blend_plane_cyl_torus` witness. -/
def witVkfV2TorusPayload : List UInt8 :=
  witVkfV2FrameBytes ++ witVkfV2TorusInBytes ++ List.replicate 224 0

theorem witVkfV2FrameBytes_length : witVkfV2FrameBytes.length = 80 := by
  simp only [witVkfV2FrameBytes, vkf2Le64, List.length_append, Int.toBytes_length]
theorem witVkfV2CountersinkInBytes_length : witVkfV2CountersinkInBytes.length = 112 := by
  simp only [witVkfV2CountersinkInBytes, vkf2Le64, List.length_append, Int.toBytes_length]
theorem witVkfV2TorusInBytes_length : witVkfV2TorusInBytes.length = 112 := by
  simp only [witVkfV2TorusInBytes, vkf2Le64, List.length_append, Int.toBytes_length]
theorem witVkfV2CountersinkPayload_length : witVkfV2CountersinkPayload.length = 432 := by
  simp only [witVkfV2CountersinkPayload, List.length_append, List.length_replicate,
    witVkfV2FrameBytes_length, witVkfV2CountersinkInBytes_length]
theorem witVkfV2TorusPayload_length : witVkfV2TorusPayload.length = 416 := by
  simp only [witVkfV2TorusPayload, List.length_append, List.length_replicate,
    witVkfV2FrameBytes_length, witVkfV2TorusInBytes_length]

private theorem vkf2_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem vkf2_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem vkf2_rep0_to_array64 (p : BitVec 64) (n : Nat) (hfit : 8 * n ≤ 2 ^ 64) :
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
      rw [h0, ← vkf2_rep_add]; congr 1; omega
    rw [h8, List.replicate_succ]; simp only [array64]
    have hsp := vkf2_at_append (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * k) 0) p (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsp
    exact sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by omega)) hsp

private theorem vkf2_loadVal64_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 64) (hFit : bs.length < 2 ^ 63) (hOff : off + 8 ≤ bs.length)
    (hSl : (bs.drop off).take 8 = Int.toBytes 8 v.toInt) :
    loadVal (bs.At base) i64 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := vkf2_at_append (bs.take off)
    ((bs.drop off).take 8 ++ bs.drop (off + 8)) base (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := vkf2_at_append ((bs.drop off).take 8) (bs.drop (off + 8))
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

private theorem witVkfV2Frame_roAt (ro : List UInt8) (base : BitVec 64)
    (hLen : ro.length = 192) (hPre : ro.take 80 = witVkfV2FrameBytes) :
    VkFilletFrameRoAt base witVkfV2Frame (ro.At base) := by
  have hL64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ 80 →
      (witVkfV2FrameBytes.drop off).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs => by
    have hEq : (ro.drop off).take 8 = (witVkfV2FrameBytes.drop off).take 8 := by
      rw [← hPre, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    exact vkf2_loadVal64_at_slice ro base off v (by omega) (by omega) (hEq.trans hs)
  have hI64 : ∀ z : Int, -100 ≤ z → z ≤ 100 → vkFilletInI64Range z := fun _ _ _ => by
    unfold vkFilletInI64Range; omega
  refine ⟨by decide, hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
    hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
    hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
    hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
    hI64 _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [witVkfV2Frame] using hL64 0 3#64 (by decide) (by decide)
  · exact hL64 8 (BitVec.ofInt 64 2) (by decide) (by decide)
  · exact hL64 16 (BitVec.ofInt 64 1) (by decide) (by decide)
  · exact hL64 24 (BitVec.ofInt 64 2) (by decide) (by decide)
  · exact hL64 32 (BitVec.ofInt 64 1) (by decide) (by decide)
  · exact hL64 40 (BitVec.ofInt 64 2) (by decide) (by decide)
  · exact hL64 48 (BitVec.ofInt 64 (-2)) (by decide) (by decide)
  · exact hL64 56 (BitVec.ofInt 64 (-2)) (by decide) (by decide)
  · exact hL64 64 (BitVec.ofInt 64 2) (by decide) (by decide)
  · exact hL64 72 (BitVec.ofInt 64 1) (by decide) (by decide)

/-- Concrete `nativeSpec` instantiation for `brep_vkfillet_chamfer_cyl_countersink` witness
at any `base : BitVec 64` (used by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witVkfV2Countersink_nativeSpec_ok (base : BitVec 64) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_chamfer_cyl_countersink" vkf2Args3
      (base, base + 80#64, base + 192#64, ()) (witVkfV2CountersinkPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputeCountersink witVkfV2Frame witVkfV2CountersinkIn
        (VkFilletCountersinkOutAt (base + 192#64) o ⋆
          Eq ((witVkfV2FrameBytes ++ witVkfV2CountersinkInBytes).At base)) m' ∧
        (0 : CReal) < vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen ∧
        vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen <
          vkFilletRealOfInt o.zHiNum / vkFilletRealOfInt o.zDen ∧
        (∀ p : Pt3Real, VkFilletCountersinkOnPlaneCircle witVkfV2Frame o p →
          vkFilletCountersinkConePolyReal witVkfV2Frame o p = 0) ∧
        (∀ p : Pt3Real, VkFilletCountersinkOnCylCircle witVkfV2Frame o p →
          vkFilletCountersinkConePolyReal witVkfV2Frame o p = 0))
      (fun _ _ _ _ => False) := by
  let ro := witVkfV2FrameBytes ++ witVkfV2CountersinkInBytes
  have hRoLen : ro.length = 192 := by
    simp [ro, witVkfV2FrameBytes_length, witVkfV2CountersinkInBytes_length]
  have hSplit : (VkFilletCountersinkOutSlot (base + 192#64) ⋆ Eq (ro.At base))
      (witVkfV2CountersinkPayload.At base) := by
    have hsp := vkf2_at_append ro (List.replicate 240 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have hSlot : VkFilletCountersinkOutSlot (base + 192#64)
        ((List.replicate 240 0).At (base + 192#64)) :=
      ⟨List.replicate 30 0#64, List.length_replicate,
        vkf2_rep0_to_array64 (base + 192#64) 30 (by decide)⟩
    have h1 : (Eq (ro.At base) ⋆ VkFilletCountersinkOutSlot (base + 192#64))
        ((ro ++ List.replicate 240 0).At base) := sep_mono_r (fun _ he => he ▸ hSlot) hsp
    have hEqP : witVkfV2CountersinkPayload = ro ++ List.replicate 240 0 := rfl
    rw [hEqP]; fperm h1
  have hL64a : ∀ (off : Nat) (v : BitVec 64), 80 + off + 8 ≤ 192 →
      (ro.drop (80 + off)).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + 80#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 80#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact vkf2_loadVal64_at_slice ro base (80 + off) v (by rw [hRoLen]; omega)
        (by rw [hRoLen]; exact ho) hs
  have hI64 : ∀ z : Int, -100 ≤ z → z ≤ 100 → vkFilletInI64Range z := fun _ _ _ => by
    unfold vkFilletInI64Range; omega
  have hRoAt : VkFilletFrameRoAt base witVkfV2Frame (ro.At base) ∧
      VkFilletCountersinkInRoAt (base + 80#64) witVkfV2CountersinkIn (ro.At base) := by
    refine ⟨witVkfV2Frame_roAt ro base hRoLen
        (by simp [ro, List.take_left', witVkfV2FrameBytes_length]),
      ⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), by decide,
       ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [witVkfV2CountersinkIn] using hL64a 0 (BitVec.ofInt 64 3) (by decide) (by decide)
    · exact hL64a 8 (BitVec.ofInt 64 6) (by decide) (by decide)
    · exact hL64a 16 (BitVec.ofInt 64 (-9)) (by decide) (by decide)
    · exact hL64a 24 (BitVec.ofInt 64 16) (by decide) (by decide)
    · exact hL64a 32 (BitVec.ofInt 64 (-1)) (by decide) (by decide)
    · exact hL64a 40 (BitVec.ofInt 64 (-3)) (by decide) (by decide)
    · exact hL64a 48 (BitVec.ofInt 64 12) (by decide) (by decide)
    · exact hL64a 56 (BitVec.ofInt 64 6) (by decide) (by decide)
    · exact hL64a 64 (BitVec.ofInt 64 (-2)) (by decide) (by decide)
    · exact hL64a 72 (BitVec.ofInt 64 2) (by decide) (by decide)
    · exact hL64a 80 (BitVec.ofInt 64 1) (by decide) (by decide)
    · exact hL64a 88 (BitVec.ofInt 64 5) (by decide) (by decide)
    · exact hL64a 96 (BitVec.ofInt 64 3) (by decide) (by decide)
    · exact hL64a 104 7#64 (by decide) (by decide)
  exact vkFilletCountersink_nativeSpec witVkfV2Countersink_valid hSplit
    fun _ heq => heq ▸ hRoAt

/-- Concrete `nativeSpec` instantiation for `brep_vkfillet_blend_plane_cyl_torus` witness
at any `base : BitVec 64` (used by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witVkfV2Torus_nativeSpec_ok (base : BitVec 64) :
    brepVKernelFilletUnit.nativeSpec "brep_vkfillet_blend_plane_cyl_torus" vkf2Args3
      (base, base + 80#64, base + 192#64, ()) (witVkfV2TorusPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let o := vkFilletComputePlaneCylTorusV2 witVkfV2Frame witVkfV2TorusIn
        let Rm := vkFilletRealOfInt o.rMaj
        let rm := vkFilletRealOfInt o.rMin
        let cvx := vkFilletRealOfInt witVkfV2TorusIn.convex
        let wH := vkFilletFrameWHatReal witVkfV2Frame
        let uH := vkFilletFrameUHatReal witVkfV2Frame
        let vH := vkFilletFrameVHatReal witVkfV2Frame
        let ctor := vkFilletRatPt3Real o.ctorXNum o.ctorYNum o.ctorZNum o.ctorDen
        (VkFilletPlaneCylTorusOutAt (base + 192#64) o ⋆
          Eq ((witVkfV2FrameBytes ++ witVkfV2TorusInBytes).At base)) m' ∧
        (0 : CReal) < rm ∧ rm < Rm ∧
        (∀ p : Pt3Real, VkFilletTorusV2OnPlaneRing witVkfV2Frame o p →
          vkFilletTorusV2PolyReal witVkfV2Frame o p = 0 ∧
          pt3Scale cvx (vkFilletTorusV2GradReal witVkfV2Frame o p) =
            pt3Scale ((8 : CReal) * rm * (Rm * Rm))
              (pt3Scale (vkFilletRealOfInt o.planeSgn) wH)) ∧
        (∀ p : Pt3Real, VkFilletTorusV2OnCylRing witVkfV2Frame o p →
          vkFilletTorusV2PolyReal witVkfV2Frame o p = 0 ∧
          pt3Scale cvx (vkFilletTorusV2GradReal witVkfV2Frame o p) =
            pt3Scale ((8 : CReal) * rm * Rm)
              (pt3Scale (vkFilletRealOfInt o.cylOut)
                (pt3Add (pt3Scale (pt3Dot (pt3Sub p ctor) uH) uH)
                  (pt3Scale (pt3Dot (pt3Sub p ctor) vH) vH)))))
      (fun _ _ _ _ => False) := by
  let ro := witVkfV2FrameBytes ++ witVkfV2TorusInBytes
  have hRoLen : ro.length = 192 := by
    simp [ro, witVkfV2FrameBytes_length, witVkfV2TorusInBytes_length]
  have hSplit : (VkFilletPlaneCylTorusOutSlot (base + 192#64) ⋆ Eq (ro.At base))
      (witVkfV2TorusPayload.At base) := by
    have hsp := vkf2_at_append ro (List.replicate 224 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have hSlot : VkFilletPlaneCylTorusOutSlot (base + 192#64)
        ((List.replicate 224 0).At (base + 192#64)) :=
      ⟨List.replicate 28 0#64, List.length_replicate,
        vkf2_rep0_to_array64 (base + 192#64) 28 (by decide)⟩
    have h1 : (Eq (ro.At base) ⋆ VkFilletPlaneCylTorusOutSlot (base + 192#64))
        ((ro ++ List.replicate 224 0).At base) := sep_mono_r (fun _ he => he ▸ hSlot) hsp
    have hEqP : witVkfV2TorusPayload = ro ++ List.replicate 224 0 := rfl
    rw [hEqP]; fperm h1
  have hL64a : ∀ (off : Nat) (v : BitVec 64), 80 + off + 8 ≤ 192 →
      (ro.drop (80 + off)).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + 80#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 80#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact vkf2_loadVal64_at_slice ro base (80 + off) v (by rw [hRoLen]; omega)
        (by rw [hRoLen]; exact ho) hs
  have hI64 : ∀ z : Int, -100 ≤ z → z ≤ 100 → vkFilletInI64Range z := fun _ _ _ => by
    unfold vkFilletInI64Range; omega
  have hRoAt : VkFilletFrameRoAt base witVkfV2Frame (ro.At base) ∧
      VkFilletPlaneCylTorusInRoAt (base + 80#64) witVkfV2TorusIn (ro.At base) := by
    refine ⟨witVkfV2Frame_roAt ro base hRoLen
        (by simp [ro, List.take_left', witVkfV2FrameBytes_length]),
      ⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
       hI64 _ (by decide) (by decide),
       ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [witVkfV2TorusIn] using hL64a 0 (BitVec.ofInt 64 6) (by decide) (by decide)
    · exact hL64a 8 (BitVec.ofInt 64 (-3)) (by decide) (by decide)
    · exact hL64a 16 (BitVec.ofInt 64 9) (by decide) (by decide)
    · exact hL64a 24 (BitVec.ofInt 64 24) (by decide) (by decide)
    · exact hL64a 32 (BitVec.ofInt 64 1) (by decide) (by decide)
    · exact hL64a 40 (BitVec.ofInt 64 (-6)) (by decide) (by decide)
    · exact hL64a 48 (BitVec.ofInt 64 9) (by decide) (by decide)
    · exact hL64a 56 (BitVec.ofInt 64 3) (by decide) (by decide)
    · exact hL64a 64 (BitVec.ofInt 64 (-2)) (by decide) (by decide)
    · exact hL64a 72 (BitVec.ofInt 64 2) (by decide) (by decide)
    · exact hL64a 80 (BitVec.ofInt 64 1) (by decide) (by decide)
    · exact hL64a 88 (BitVec.ofInt 64 4) (by decide) (by decide)
    · exact hL64a 96 (BitVec.ofInt 64 1) (by decide) (by decide)
  exact vkFilletPlaneCylTorusV2_nativeSpec witVkfV2Torus_valid hSplit
    fun _ heq => heq ▸ hRoAt

end

#assert_std3 vkFilletChamferDihedral_nativeSpec
#assert_std3 vkFilletCountersink_nativeSpec
#assert_std3 vkFilletDihedralCyl_nativeSpec
#assert_std3 vkFilletPlaneCylTorusV2_nativeSpec
#assert_std3 vkFilletCornerSphereGeneral_nativeSpec
#assert_std3 witVkfV2FrameBytes_length
#assert_std3 witVkfV2CountersinkInBytes_length
#assert_std3 witVkfV2TorusInBytes_length
#assert_std3 witVkfV2CountersinkPayload_length
#assert_std3 witVkfV2TorusPayload_length
#assert_std3 witVkfV2Countersink_valid
#assert_std3 witVkfV2Torus_valid
#assert_std3 witVkfV2Countersink_nativeSpec_ok
#assert_std3 witVkfV2Torus_nativeSpec_ok

end LeanQbe.T.Examples.BRep.Proofs
