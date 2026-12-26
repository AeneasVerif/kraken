/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformUnit
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformPromoteMath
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
# Total-Correctness `nativeSpec` Bridges & Concrete Non-Vacuity Witness for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformCallSpecs.lean`)

Arch-independent (`0` Amd64/Arm64 imports), `<= std3`, `0 sorry`, `100% #assert_std3`:
1. Unconditional total-correctness `nativeSpec` bridges for ALL `6` exported symbols of
   `brepVKernelAnalyticXformUnit` proving **`ValidInput ∧ SufficientBuffers → rc = 1#64 ∧
   ExactOutput ∧ MathTheorem`** (NO `rc = 1#64` hypothesis!):
   * `vkaxCheckRigidMat_nativeSpec` (`det = ±s³` + Euclidean isometry `distSq`)
   * `vkaxXformSurf_nativeSpec` (`CReal³` equivariance across all 5 surface kinds & `det = ±1`)
   * `vkaxXformCsg_nativeSpec` (`CReal³` CSG `SetEq3` equivariance)
   * `vkaxXformShell_nativeSpec` (`VkabShellWatertight` + `VkabShellConesOk` preservation)
   * `vkaxPromotePolyToCsg_nativeSpec` (Requicha `SetEq3` equivalence `(flatToBspTree _).toSet3`)
   * `vkaxPromotePolyShell_nativeSpec` (`VkabShellLoopsOk` + `VkabShellConesOk` + watertight)
2. Concrete curved-Cylinder rigid-transform witness (`witVkAxMat` Pythagorean 3-4-5 `s = 5`
   rotation + translation `(7, -11, 13)` applied to `witVkAxCyl` Cylinder `r1 = 4`) with
   `384`-byte flat arena payload `witVkAxXformSurfPayload` for dual-arch `ByteSteps` execution.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FC
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec

private theorem vkax_specs_nodup : (vkaxSpecs.map SpecEntry.name).Nodup := by
  have h1 : vkaxSpecs.map SpecEntry.name = brepVKernelAnalyticXformMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) brepVKernelAnalyticXformSpecs_sigs
    simpa [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  rw [h1]; exact (List.nodup_append.mp brepVKernelAnalyticXformMod_ok.nodup).1

private theorem vkax_env_has {e : SpecEntry} (hmem : e ∈ vkaxSpecs) (hnoex : e.noExit = false) :
    brepVKernelAnalyticXformEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self vkax_specs_nodup).has_of_noExit_false hmem hnoex

private theorem vkax_fn_wp {f : Fn} (hf : f ∈ brepVKernelAnalyticXformMod.fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : brepVKernelAnalyticXformEnv f.name f.as f.rs xs m Q X) :
    Func.wp brepVKernelAnalyticXformEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (brepVKernelAnalyticXformMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

@[expose] public section

def vkaxArgs2 : List NativeArg := [.ptr 0, .ptr 1]
def vkaxArgs3 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2]
def vkaxArgs5 : List NativeArg := [.ptr 0, .ptr 1, .ptr 2, .ptr 3, .ptr 4]

/-! ## 1. Total-Correctness `nativeSpec` Bridges (All `6` Exports) -/

/-- **[EXPORT 1 Total Correctness]** Valid rigid/mirror matrix → `rc = 1#64`, exact `det_sign`
in memory, and exact `CReal³` Euclidean isometry. -/
theorem vkaxCheckRigidMat_nativeSpec {matPtr outPtr : BitVec 64} {mat : VkaxMat3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hMatNe : matPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64) (hOk : VkaxRigidMatOk mat)
    (hMem : (VkaxWord64Slots outPtr 1 ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_check_rigid_mat" vkaxArgs2
      (matPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (cell64 outPtr (BitVec.ofInt 64 (vkaxMatDetSign mat)) ⋆ R) m' ∧
        (vkaxMatDetSign mat = 1 ∨ vkaxMatDetSign mat = -1) ∧
        ∀ p q : Pt3,
          distSq (vkaxApplyRigidReal mat p) (vkaxApplyRigidReal mat q) = distSq p q)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_check_rigid_mat" vkaxCheckRigidMatSpec :=
    vkax_env_has (e := ⟨"brep_vkax_check_rigid_mat", [i64, i64], [i64],
      vkaxCheckRigidMatSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_check_rigid_mat ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_check_rigid_mat.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (matPtr, outPtr, ()) m _ _
    (Or.inr ⟨mat, R, hMatNe, hOutNe,
      by simp only [VkaxWord64Slots, sep_emp] at hMem; exact hMem,
      hRo, fun rc m' hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr hOk
        exact ⟨hRc1, hGood hRc1, (vkax_rigid_mat_det_sign hOk).1,
          fun p q => vkax_applyRigidReal_isometry hOk p q⟩⟩))

/-- **[EXPORT 2 Total Correctness]** Valid rigid/mirror matrix + valid analytic surface →
`rc = 1#64`, exact transformed `VkaxSurfAt outPtr (vkaxXformSurf mat s)` in memory, and exact
`CReal³` half-space equivariance across ALL 5 surface kinds (`Plane`..`Torus`) and `det = ±1`! -/
theorem vkaxXformSurf_nativeSpec {matPtr inPtr outPtr : BitVec 64}
    {mat : VkaxMat3Model} {s : VkabSurfModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hMatNe : matPtr ≠ 0#64) (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxXformSurfOk mat s)
    (hMem : (VkaxSurfSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSurfRoAt inPtr s mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_xform_surf" vkaxArgs3
      (matPtr, inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (VkaxSurfAt outPtr (vkaxXformSurf mat s) ⋆ R) m' ∧
        VkabSurfValid (vkaxXformSurf mat s) ∧
        ∀ (inward : Nat) (p : Pt3),
          vkabSurfHalfSet3 (vkaxXformSurf mat s) inward (vkaxApplyRigidReal mat p) ↔
            vkabSurfHalfSet3 s inward p)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_xform_surf" vkaxXformSurfSpec :=
    vkax_env_has (e := ⟨"brep_vkax_xform_surf", [i64, i64, i64], [i64],
      vkaxXformSurfSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_xform_surf ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_xform_surf.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (matPtr, inPtr, outPtr, ()) m _ _
    (Or.inr ⟨mat, s, R, hMatNe, hInNe, hOutNe, hMem, hRo, fun rc m' hIff hGood _ => by
      have hRc1 : rc = 1#64 := hIff.mpr hOk
      exact ⟨hRc1, hGood hRc1, vkax_xform_surf_valid hOk,
        fun inw p => (vkax_xform_surf_set3_equivariant hOk inw p).2.2⟩⟩))

/-- **[EXPORT 3 Total Correctness]** Valid rigid/mirror matrix + valid CSG DAG + sufficient
buffers → `rc = 1#64`, exact transformed CSG DAG in memory, and exact `CReal³` `SetEq3`
equivariance `vkabSolidSet3 (vkaxXformCsg mat sol) (T p) ↔ vkabSolidSet3 sol p`! -/
theorem vkaxXformCsg_nativeSpec {matPtr inPtr outPtr sPtr nPtr solPtr : BitVec 64}
    {mat : VkaxMat3Model} {sol : VkabSolidDescModel} {sCap nCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hMatNe : matPtr ≠ 0#64) (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxXformCsgOk mat sol sCap nCap)
    (hMem : (VkaxCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSolidDescRoAt inPtr sol mR ∧
        VkaxCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_xform_csg" vkaxArgs3
      (matPtr, inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let outSol := vkaxXformCsg mat sol
        (VkaxCsgOutWritten sPtr nPtr solPtr outSol sCap nCap ⋆ R) m' ∧
        VkabSolidDescValid outSol ∧
        ∀ p : Pt3,
          vkabSolidSet3 outSol (vkaxApplyRigidReal mat p) ↔ vkabSolidSet3 sol p)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_xform_csg" vkaxXformCsgSpec :=
    vkax_env_has (e := ⟨"brep_vkax_xform_csg", [i64, i64, i64], [i64],
      vkaxXformCsgSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_xform_csg ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_xform_csg.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (matPtr, inPtr, outPtr, ()) m _ _
    (Or.inr ⟨mat, sol, sPtr, nPtr, solPtr, sCap, nCap, R, hMatNe, hInNe, hOutNe,
      hMem, hRo, fun rc m' hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr hOk
        exact ⟨hRc1, hGood hRc1, vkax_xform_csg_valid hOk,
          fun p => vkax_xform_csg_set3_equivariant hOk p⟩⟩))

/-- **[EXPORT 4 Total Correctness]** Valid rigid/mirror matrix + watertight `VkabShellModel` +
sufficient buffers → `rc = 1#64`, exact transformed shell in memory, AND preserved
`VkabShellWatertight` + `VkabShellConesOk` (including `det = -1` loop reversal)! -/
theorem vkaxXformShell_nativeSpec
    {matPtr inHPtr inBPtr outBPtr outHPtr : BitVec 64}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inC outC : VkaxShellCaps} {R : Mem 64 → Prop} {m : Mem 64}
    (hMatNe : matPtr ≠ 0#64) (hIHNe : inHPtr ≠ 0#64) (hIBNe : inBPtr ≠ 0#64)
    (hOBNe : outBPtr ≠ 0#64) (hOHNe : outHPtr ≠ 0#64)
    (hCpNe : sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64)
    (hKNe : sh.knots.length > 0 → outP.knots ≠ 0#64)
    (hPpNe : sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64)
    (hPcNe : sh.pcurves.length > 0 → outP.pcurves ≠ 0#64)
    (hOk : VkaxXformShellOk mat sh inC outC)
    (hWt : VkabShellWatertight sh) (hCones : VkabShellConesOk sh sh.hdr.flags)
    (hMem : ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
        VkaxWord64Slots outHPtr 14) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt inHPtr sh.hdr mR ∧
        VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_xform_shell" vkaxArgs5
      (matPtr, inHPtr, inBPtr, outBPtr, outHPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let outSh := vkaxXformShell mat sh
        ((VkaxShellGeomWritten outP outSh outC ⋆ VkaxShellTopoWritten outP outSh outC ⋆
          VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) m' ∧
        VkabShellWatertight outSh ∧ VkabShellConesOk outSh outSh.hdr.flags)
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_xform_shell" vkaxXformShellSpec :=
    vkax_env_has (e := ⟨"brep_vkax_xform_shell", [i64, i64, i64, i64, i64], [i64],
      vkaxXformShellSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_xform_shell ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_xform_shell.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (matPtr, inHPtr, inBPtr, outBPtr, outHPtr, ()) m _ _
    (Or.inr ⟨mat, sh, inP, outP, inC, outC, R, hMatNe, hIHNe, hIBNe, hOBNe, hOHNe,
      hCpNe, hKNe, hPpNe, hPcNe, hMem, hRo, fun rc m' hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr hOk
        have hPres := vkax_xform_shell_preserves_watertight_and_cones hWt hOk
        exact ⟨hRc1, hGood hRc1, hPres.1, hPres.2 sh.hdr.flags hCones⟩⟩))

/-- **[EXPORT 5 Total Correctness]** Valid `Bsp3D` tree + promotable planes + sufficient buffers →
`rc = 1#64`, exact promoted `VkabSolidDesc` CSG DAG in memory, AND exact Requicha `SetEq3`
equivalence `SetEq3 (flatToBspTree bspNodes).toSet3 (vkabSolidSet3 ...)`! -/
theorem vkaxPromotePolyToCsg_nativeSpec
    {inPtr outPtr sPtr nPtr solPtr : BitVec 64}
    {verts : List VkPolyVertModel} {bspNodes : List Bsp3DNodeModel}
    {gridDen sCap nCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap)
    (hMem : (VkaxCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxPromoteCsgInRoAt inPtr verts bspNodes gridDen mR ∧
        VkaxCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_promote_poly_to_csg" vkaxArgs2
      (inPtr, outPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let outSol := vkaxPromotePolyToCsg verts bspNodes
        (VkaxCsgOutWritten sPtr nPtr solPtr outSol sCap nCap ⋆ R) m' ∧
        SetEq3 (flatToBspTree bspNodes).toSet3 (vkabSolidSet3 outSol))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_promote_poly_to_csg"
      vkaxPromotePolyToCsgSpec :=
    vkax_env_has (e := ⟨"brep_vkax_promote_poly_to_csg", [i64, i64], [i64],
      vkaxPromotePolyToCsgSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_promote_poly_to_csg ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_promote_poly_to_csg.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (inPtr, outPtr, ()) m _ _
    (Or.inr ⟨verts, bspNodes, gridDen, sPtr, nPtr, solPtr, sCap, nCap, R, hInNe, hOutNe,
      hMem, hRo, fun rc m' hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr hOk
        exact ⟨hRc1, hGood hRc1, vkax_promote_poly_to_csg_set3_eq hOk⟩⟩))

/-- **[EXPORT 6 Total Correctness]** Valid watertight planar `VkPolyShell` + sufficient buffers →
`rc = 1#64`, exact promoted `VkabShellModel` in memory, verified `VkabShellLoopsOk`,
`VkabShellConesOk`, positive `LINE` edge `param0S > 0`, and `VkabShellWatertight` whenever all
promoted plane frames satisfy `VkabSurfValid` (i.e., Pythagorean face normals; non-Pythagorean
planes yield exact orthogonal unnormalized frames matching `Bsp3D` `SetEq3`)! -/
theorem vkaxPromotePolyShell_nativeSpec
    {inPtr outBPtr outHPtr scrPtr : BitVec 64}
    {sh : VkPolyShellModel} {scrCap : Nat} {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hInNe : inPtr ≠ 0#64) (hOBNe : outBPtr ≠ 0#64) (hOHNe : outHPtr ≠ 0#64)
    (hOk : VkaxPromoteShellOk sh scrCap outC)
    (hMem : ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
        VkaxShellBufsDescRoAt outBPtr outP outC mR) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_promote_poly_shell" vkaxArgs3
      (inPtr, outBPtr, outHPtr, ()) m
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        let outSh := vkaxPromotePolyShell sh
        ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomWritten outP outSh outC ⋆
          VkaxShellTopoWritten outP outSh outC ⋆ VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) m' ∧
        VkabShellLoopsOk outSh ∧ VkabShellConesOk outSh outSh.hdr.flags ∧
        ((∀ s ∈ outSh.surfs, VkabSurfValid s) → VkabShellWatertight outSh))
      (fun _ _ _ _ => False) := by
  have hHas : brepVKernelAnalyticXformEnv.Has "brep_vkax_promote_poly_shell"
      vkaxPromotePolyShellSpec :=
    vkax_env_has (e := ⟨"brep_vkax_promote_poly_shell", [i64, i64, i64], [i64],
      vkaxPromotePolyShellSpec, false⟩) (by simp [vkaxSpecs]) rfl
  have hMemFn : brep_vkax_promote_poly_shell ∈ brepVKernelAnalyticXformMod.fns := by
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  refine ⟨brep_vkax_promote_poly_shell.body, hMemFn, ?_⟩
  exact vkax_fn_wp hMemFn (hHas (inPtr, outBPtr, outHPtr, ()) m _ _
    (Or.inr ⟨sh, scrPtr, scrCap, outP, outC, R, hInNe, hOBNe, hOHNe, hMem, hRo,
      fun rc m' hIff hGood _ => by
        have hRc1 : rc = 1#64 := hIff.mpr hOk
        have hWt := vkax_promote_poly_shell_watertight_and_cones hOk
        exact ⟨hRc1, hGood hRc1, hWt.1, hWt.2.1 _, hWt.2.2.2⟩⟩))

/-! ## 2. Concrete Curved-Cylinder Non-Vacuity Arena Payload (`384` bytes) -/

/-- Concrete Pythagorean 3-4-5 rigid rotation (`s = 5`, `det = +125`) + translation `(7,-11,13)`. -/
def witVkAxMat : VkaxMat3Model :=
  { m00 := 3, m01 := -4, m02 := 0
    m10 := 4, m11 := 3,  m12 := 0
    m20 := 0, m21 := 0,  m22 := 5
    s := 5, tx := 7, ty := -11, tz := 13, detSign := 1 }

/-- Concrete curved analytic Cylinder (`orig = (10, -5, 15)`, `r1 = 4`, unit frame). -/
def witVkAxCyl : VkabSurfModel :=
  { surfId := 1, kind := vkabSurfCylinder, frameScale := 1
    cx := 10, cy := -5, cz := 15
    ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
    r1 := 4, r2 := 0 }

theorem witVkAxCyl_xformOk : VkaxXformSurfOk witVkAxMat witVkAxCyl := by
  simp [VkaxXformSurfOk, VkaxRigidMatOk, VkabSurfValid, vkaxXformSurf, vkaxXformSurfGcd,
    vkaxMatDet, vkaxMatDetSign, vkaxMatMulVec, vkaxSDivPos, vkaxInMatEntry, vkaxMatEntryBound,
    vkaxMatScaleMax, vkabInCoord, vkabInFrame, vkabCoordBound, vkabFrameScaleMax,
    vkabFrameScaleMaxI, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere,
    vkabSurfTorus, witVkAxMat, witVkAxCyl]

abbrev vkaxLe64 (x : BitVec 64) : List UInt8 := Int.toBytes 8 x.toInt
abbrev vkaxLe32 (x : BitVec 32) : List UInt8 := Int.toBytes 4 x.toInt

/-- `128`-byte little-endian `BrepVkaxMat3` encoding of `witVkAxMat`. -/
def witVkAxMatBytes : List UInt8 :=
  vkaxLe64 (BitVec.ofInt 64 3) ++ vkaxLe64 (BitVec.ofInt 64 (-4)) ++
  vkaxLe64 (BitVec.ofInt 64 0) ++ vkaxLe64 (BitVec.ofInt 64 4) ++
  vkaxLe64 (BitVec.ofInt 64 3) ++ vkaxLe64 (BitVec.ofInt 64 0) ++
  vkaxLe64 (BitVec.ofInt 64 0) ++ vkaxLe64 (BitVec.ofInt 64 0) ++
  vkaxLe64 (BitVec.ofInt 64 5) ++ vkaxLe64 (BitVec.ofInt 64 5) ++
  vkaxLe64 (BitVec.ofInt 64 7) ++ vkaxLe64 (BitVec.ofInt 64 (-11)) ++
  vkaxLe64 (BitVec.ofInt 64 13) ++ vkaxLe64 (BitVec.ofInt 64 1) ++
  vkaxLe64 0#64 ++ vkaxLe64 0#64

/-- `128`-byte little-endian `BrepVkabSurf` encoding of `witVkAxCyl`. -/
def witVkAxCylBytes : List UInt8 :=
  vkaxLe32 1#32 ++ vkaxLe32 1#32 ++ vkaxLe64 1#64 ++
  vkaxLe64 (BitVec.ofInt 64 10) ++ vkaxLe64 (BitVec.ofInt 64 (-5)) ++
  vkaxLe64 (BitVec.ofInt 64 15) ++
  vkaxLe64 1#64 ++ vkaxLe64 0#64 ++ vkaxLe64 0#64 ++
  vkaxLe64 0#64 ++ vkaxLe64 1#64 ++ vkaxLe64 0#64 ++
  vkaxLe64 0#64 ++ vkaxLe64 0#64 ++ vkaxLe64 1#64 ++
  vkaxLe64 4#64 ++ vkaxLe64 0#64

/-- `384`-byte arena payload: `mat` (`0..127`), `in_s` (`128..255`), `out_s` (`256..383`). -/
def witVkAxXformSurfPayload : List UInt8 :=
  witVkAxMatBytes ++ witVkAxCylBytes ++ List.replicate 128 0

theorem witVkAxMatBytes_length : witVkAxMatBytes.length = 128 := by
  simp [witVkAxMatBytes]

theorem witVkAxCylBytes_length : witVkAxCylBytes.length = 128 := by
  simp [witVkAxCylBytes]

theorem witVkAxXformSurfPayload_length : witVkAxXformSurfPayload.length = 384 := by
  simp [witVkAxXformSurfPayload, witVkAxMatBytes_length, witVkAxCylBytes_length]

private theorem vkax_at_append (a b : List UInt8) (base : BitVec 64)
    (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 a.length))) ((a ++ b).At base) := by
  have h0 : Eq ((a ++ b).At base) ((a ++ b).At base) := rfl
  exact (Mem.At_append_sep a b base hfit) ▸ h0

private theorem vkax_rep_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem vkax_rep0_to_word64Slots (p : BitVec 64) (n : Nat) (hfit : 8 * n ≤ 2 ^ 64) :
    VkaxWord64Slots p n ((List.replicate (8 * n) 0).At p) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, VkaxWord64Slots]
    change emp (([] : List UInt8).At p)
    rw [eq_nil_At p]
  | succ k ih =>
    have h8 : List.replicate (8 * (k + 1)) (0 : UInt8) =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0 := by
      have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
      rw [h0, ← vkax_rep_add]; congr 1; omega
    rw [h8]
    have hsp := vkax_at_append (Int.toBytes 8 (0#64 : BitVec 64).toInt)
      (List.replicate (8 * k) 0) p (by rw [Int.toBytes_length, List.length_replicate]; omega)
    rw [Int.toBytes_length] at hsp
    have hCell : (cell64 p 0#64 ⋆ VkaxWord64Slots (p + 8#64) k)
        ((Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate (8 * k) 0).At p) :=
      sep_mono_r (fun _ he => he ▸ ih (p + 8#64) (by omega)) hsp
    exact sep_mono (fun _ hc => ⟨0#64, hc⟩) hCell

private theorem vkax_rep0_to_surfSlot (p : BitVec 64) :
    VkaxSurfSlot p ((List.replicate 128 0).At p) := by
  have h4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 0 := by decide
  have h0 : List.replicate 128 (0 : UInt8) =
      Int.toBytes 4 (0#32 : BitVec 32).toInt ++
      (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate (8 * 15) 0) := by
    rw [h4, ← vkax_rep_add, ← vkax_rep_add]
  rw [h0]
  have h1 := vkax_at_append (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate (8 * 15) 0) p
    (by simp [Int.toBytes_length])
  rw [Int.toBytes_length] at h1
  have h2 := vkax_at_append (Int.toBytes 4 (0#32 : BitVec 32).toInt)
    (List.replicate (8 * 15) 0) (p + 4#64) (by simp [Int.toBytes_length])
  rw [Int.toBytes_length, show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl] at h2
  have hRest : ((fun mx => ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆
      VkaxWord64Slots (p + 8#64) 15) _ :=
    sep_mono_r (fun _ he => he ▸ vkax_rep0_to_word64Slots (p + 8#64) 15 (by decide))
      (sep_mono (fun _ hc => ⟨0#32, hc⟩) h2)
  have hAll : ((fun mx => ∃ w, cell (t := i32) p w mx) ⋆
      ((fun mx => ∃ w, cell (t := i32) (p + 4#64) w mx) ⋆
        VkaxWord64Slots (p + 8#64) 15)) _ :=
    sep_mono_r (fun _ he => he ▸ hRest) (sep_mono (fun _ hc => ⟨0#32, hc⟩) h1)
  unfold VkaxSurfSlot; fperm hAll

private theorem vkax_loadVal64_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 64) (hFit : bs.length < 2 ^ 63) (hOff : off + 8 ≤ bs.length)
    (hSl : (bs.drop off).take 8 = Int.toBytes 8 v.toInt) :
    loadVal (bs.At base) i64 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := vkax_at_append (bs.take off)
    ((bs.drop off).take 8 ++ bs.drop (off + 8)) base (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := vkax_at_append ((bs.drop off).take 8) (bs.drop (off + 8))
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

private theorem vkax_loadVal32_at_slice (bs : List UInt8) (base : BitVec 64) (off : Nat)
    (v : BitVec 32) (hFit : bs.length < 2 ^ 63) (hOff : off + 4 ≤ bs.length)
    (hSl : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal (bs.At base) i32 (base + BitVec.ofNat 64 off) = some v := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take 4 ++ bs.drop (off + 4)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop 4 (bs.drop off)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  have hA := vkax_at_append (bs.take off)
    ((bs.drop off).take 4 ++ bs.drop (off + 4)) base (by simp; omega)
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [hTakeLen] at hA
  have hB := vkax_at_append ((bs.drop off).take 4) (bs.drop (off + 4))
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

/-- Concrete `nativeSpec` instantiation for `brep_vkax_xform_surf` on `witVkAxMat` × `witVkAxCyl`
at `base ∈ {0x20010, 0x20000}` (used directly by both Amd64 & Arm64 `ByteSteps` witnesses!). -/
theorem witVkAxXformSurf_nativeSpec_ok (base : BitVec 64)
    (hBase : base = 0x20010#64 ∨ base = 0x20000#64) :
    brepVKernelAnalyticXformUnit.nativeSpec "brep_vkax_xform_surf" vkaxArgs3
      (base, base + 128#64, base + 256#64, ()) (witVkAxXformSurfPayload.At base)
      (fun (rc, ()) m' =>
        rc = 1#64 ∧
        (VkaxSurfAt (base + 256#64) (vkaxXformSurf witVkAxMat witVkAxCyl) ⋆
          Eq ((witVkAxMatBytes ++ witVkAxCylBytes).At base)) m' ∧
        VkabSurfValid (vkaxXformSurf witVkAxMat witVkAxCyl) ∧
        ∀ (inward : Nat) (p : Pt3),
          vkabSurfHalfSet3 (vkaxXformSurf witVkAxMat witVkAxCyl) inward
            (vkaxApplyRigidReal witVkAxMat p) ↔ vkabSurfHalfSet3 witVkAxCyl inward p)
      (fun _ _ _ _ => False) := by
  let ro := witVkAxMatBytes ++ witVkAxCylBytes
  have hRoLen : ro.length = 256 := by
    simp [ro, witVkAxMatBytes_length, witVkAxCylBytes_length]
  have hNe : base ≠ 0#64 ∧ base + 128#64 ≠ 0#64 ∧ base + 256#64 ≠ 0#64 := by
    rcases hBase with rfl | rfl <;> decide
  have hSplit : (VkaxSurfSlot (base + 256#64) ⋆ Eq (ro.At base))
      (witVkAxXformSurfPayload.At base) := by
    have hsp := vkax_at_append ro (List.replicate 128 0) base
      (by rw [hRoLen, List.length_replicate]; decide)
    rw [hRoLen] at hsp
    have h1 : (Eq (ro.At base) ⋆ VkaxSurfSlot (base + 256#64))
        ((ro ++ List.replicate 128 0).At base) :=
      sep_mono_r (fun _ he => he ▸ vkax_rep0_to_surfSlot (base + 256#64)) hsp
    have hEqP : witVkAxXformSurfPayload = ro ++ List.replicate 128 0 := rfl
    rw [hEqP]; fperm h1
  have hL64 : ∀ (off : Nat) (v : BitVec 64), off + 8 ≤ 256 →
      (ro.drop off).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + BitVec.ofNat 64 off) = some v := fun off v ho hs =>
    vkax_loadVal64_at_slice ro base off v (by rw [hRoLen]; omega) (by rw [hRoLen]; exact ho) hs
  have hL64a : ∀ (off : Nat) (v : BitVec 64), 128 + off + 8 ≤ 256 →
      (ro.drop (128 + off)).take 8 = Int.toBytes 8 v.toInt →
      loadVal (ro.At base) i64 (base + 128#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 128#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (128 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hL64 (128 + off) v ho hs
  have hL32a : ∀ (off : Nat) (v : BitVec 32), 128 + off + 4 ≤ 256 →
      (ro.drop (128 + off)).take 4 = Int.toBytes 4 v.toInt →
      loadVal (ro.At base) i32 (base + 128#64 + BitVec.ofNat 64 off) = some v :=
    fun off v ho hs => by
      rw [show base + 128#64 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (128 + off) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact vkax_loadVal32_at_slice ro base (128 + off) v (by rw [hRoLen]; omega)
        (by rw [hRoLen]; exact ho) hs
  have hI64 : ∀ z : Int, -100 ≤ z → z ≤ 100 → vkabInI64 z := fun _ _ _ => by
    unfold vkabInI64; omega
  have hRoAt : VkaxMat3RoAt base witVkAxMat (ro.At base) ∧
      VkaxSurfRoAt (base + 128#64) witVkAxCyl (ro.At base) := by
    constructor
    · refine ⟨hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), hI64 _ (by decide) (by decide),
        hI64 _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [witVkAxMat] using hL64 0 (BitVec.ofInt 64 3) (by decide) (by decide)
      · exact hL64 8 (BitVec.ofInt 64 (-4)) (by decide) (by decide)
      · exact hL64 16 (BitVec.ofInt 64 0) (by decide) (by decide)
      · exact hL64 24 (BitVec.ofInt 64 4) (by decide) (by decide)
      · exact hL64 32 (BitVec.ofInt 64 3) (by decide) (by decide)
      · exact hL64 40 (BitVec.ofInt 64 0) (by decide) (by decide)
      · exact hL64 48 (BitVec.ofInt 64 0) (by decide) (by decide)
      · exact hL64 56 (BitVec.ofInt 64 0) (by decide) (by decide)
      · exact hL64 64 (BitVec.ofInt 64 5) (by decide) (by decide)
      · exact hL64 72 (BitVec.ofInt 64 5) (by decide) (by decide)
      · exact hL64 80 (BitVec.ofInt 64 7) (by decide) (by decide)
      · exact hL64 88 (BitVec.ofInt 64 (-11)) (by decide) (by decide)
      · exact hL64 96 (BitVec.ofInt 64 13) (by decide) (by decide)
    · refine ⟨by unfold VkaxSurfInRange witVkAxCyl vkabSurfCylinder vkabInI64; decide,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [witVkAxCyl] using hL32a 0 1#32 (by decide) (by decide)
      · exact hL32a 4 1#32 (by decide) (by decide)
      · exact hL64a 8 1#64 (by decide) (by decide)
      · exact hL64a 16 (BitVec.ofInt 64 10) (by decide) (by decide)
      · exact hL64a 24 (BitVec.ofInt 64 (-5)) (by decide) (by decide)
      · exact hL64a 32 (BitVec.ofInt 64 15) (by decide) (by decide)
      · exact hL64a 40 1#64 (by decide) (by decide)
      · exact hL64a 48 0#64 (by decide) (by decide)
      · exact hL64a 56 0#64 (by decide) (by decide)
      · exact hL64a 64 0#64 (by decide) (by decide)
      · exact hL64a 72 1#64 (by decide) (by decide)
      · exact hL64a 80 0#64 (by decide) (by decide)
      · exact hL64a 88 0#64 (by decide) (by decide)
      · exact hL64a 96 0#64 (by decide) (by decide)
      · exact hL64a 104 1#64 (by decide) (by decide)
      · exact hL64a 112 4#64 (by decide) (by decide)
      · exact hL64a 120 0#64 (by decide) (by decide)
  exact vkaxXformSurf_nativeSpec hNe.1 hNe.2.1 hNe.2.2 witVkAxCyl_xformOk hSplit
    fun _ heq => heq ▸ hRoAt

end

#assert_std3 vkaxCheckRigidMat_nativeSpec
#assert_std3 vkaxXformSurf_nativeSpec
#assert_std3 vkaxXformCsg_nativeSpec
#assert_std3 vkaxXformShell_nativeSpec
#assert_std3 vkaxPromotePolyToCsg_nativeSpec
#assert_std3 vkaxPromotePolyShell_nativeSpec
#assert_std3 witVkAxCyl_xformOk
#assert_std3 witVkAxMatBytes_length
#assert_std3 witVkAxCylBytes_length
#assert_std3 witVkAxXformSurfPayload_length
#assert_std3 witVkAxXformSurf_nativeSpec_ok

end LeanQbe.T.Examples.BRep.Proofs
