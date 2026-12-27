/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportPointAxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportAx2Wp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSurfWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportEdgeCurveWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneLoopFaceWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Face & Shell Extractors (`StepImportSceneFaceShellWp.lean`)

Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) for:
* `25`: `brep_stepimp_extract_face` (`ADVANCED_FACE` → surface + bounds → `EDGE_LOOP`)
* `26`: `brep_stepimp_extract_shell` (`CLOSED_SHELL` / `OPEN_SHELL` → `ADVANCED_FACE`s)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Face & Shell Scene Framing Helpers -/

private def SceneRestFE (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) : Mem 64 → Prop :=
  cell64 outPtr ptrs.vertsPtr ⋆
  cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
  cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
  cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
  cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
  cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
  cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
  cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
  cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
  cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
  cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
  cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
  cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
  StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
  StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
  StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
  StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms

private theorem si_scene_fe_pop {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLt : st.faces.length < caps.capFaces)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m) :
    let fBase := ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)
    (region (fBase + 24#64) 104 ⋆
     (region fBase 24 ⋆
      cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
      StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
      StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
      region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
        ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
      SceneRestFE outPtr ptrs caps st ⋆ R)) m := by
  obtain ⟨mS, mR, hu, hd, ⟨_, hSep⟩, hmR⟩ := sep_iff.mp hm
  have hAll : (StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
      (cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩
    have hD : SceneRestFE outPtr ptrs caps st =
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
         cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
       StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
       StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
       StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
       StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) := rfl
    rw [hD]; exact sep_cast (by sep_perm!) h1
  obtain ⟨mF, mRest, huF, hdF, hmF, hmRest⟩ := sep_iff.mp hAll
  have hPop := recArray_pop_slot (by decide) hLt hmF
  rw [si_region128_split_face] at hPop
  have hComb := sep_iff.mpr ⟨mF, mRest, huF, hdF, hPop, hmRest⟩
  exact sep_cast (by sep_perm!) hComb

private theorem si_scene_fe_push {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st st' : StepImpSceneOutModel} {fc : StepImpFaceModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hPres : st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
             st'.solids = st.solids ∧ st'.xforms = st.xforms)
    (hm : (StepImpFaceAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) fc ⋆
           StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
             ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
           cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
           StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
           cell64 (outPtr + 64#64) (BitVec.ofNat 64 (st.faces.length + 1)) ⋆
           SceneRestFE outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutAt outPtr ptrs caps { st' with faces := st'.faces ++ [fc] } ⋆ R) m := by
  have hRestEq : SceneRestFE outPtr ptrs caps st =
      SceneRestFE outPtr ptrs caps { st' with faces := st'.faces ++ [fc] } := by
    unfold SceneRestFE; rw [hPres.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2]
  rw [hRestEq] at hm
  obtain ⟨mF, mRest, huF, hdF, hmF, hmRest⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm :
      ((StepImpFaceAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) fc ⋆
        (StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
         region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
           ((caps.capFaces - (st.faces.length + 1)) * 128))) ⋆
       (cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 (st.faces.length + 1)) ⋆
        SceneRestFE outPtr ptrs caps { st' with faces := st'.faces ++ [fc] } ⋆ R)) m)
  have hArr := recArray_push_slot hLt hCapF hPtrF hWrapF hmF
  rw [← hPres.2.1] at hArr
  have hFLen : ({ st' with faces := st'.faces ++ [fc] }).faces.length = st.faces.length + 1 := by
    simp [hPres.2.1]
  have hComb := sep_iff.mpr ⟨mF, mRest, huF, hdF, hArr, hmRest⟩
  have hD : SceneRestFE outPtr ptrs caps { st' with faces := st'.faces ++ [fc] } =
    (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 st'.verts.length) ⋆
     cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
       cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
     cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
     cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
     cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
     cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
     cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
       cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
     cell64 (outPtr + 136#64) (BitVec.ofNat 64 st'.xforms.length) ⋆
     StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st'.verts caps.capVerts ⋆
     StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st'.shells caps.capShells ⋆
     StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st'.solids caps.capSolids ⋆
     StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st'.xforms caps.capXforms) := rfl
  rw [hD, ← hFLen] at hComb
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hComb :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr +
          16#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).verts.length) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr +
          40#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).edges.length) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr +
          64#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).faces.length) ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        cell64 (outPtr +
          88#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).shells.length) ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
          cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        cell64 (outPtr +
          112#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).solids.length) ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
          cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        cell64 (outPtr +
          136#64) (BitVec.ofNat 64 ({ st' with faces := st'.faces ++ [fc] }).xforms.length) ⋆
        StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr ({ st' with faces := st'.faces ++
          [fc] }).verts caps.capVerts ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr ({ st' with faces := st'.faces ++
          [fc] }).edges caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr ({ st' with faces := st'.faces ++
          [fc] }).faces caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr ({ st' with faces := st'.faces ++
          [fc] }).shells caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr ({ st' with faces := st'.faces ++
          [fc] }).solids caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr ({ st' with faces := st'.faces ++
          [fc] }).xforms caps.capXforms) ⋆ R) m)
  exact sep_iff.mpr ⟨mS, mR, hu, hd, ⟨hOutNe, hmS⟩, hmR⟩

private theorem si_scene_fe_abort_raw_clean {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hm : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
           StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
             ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
           cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           stepImpSlot64 (outPtr + 40#64) ⋆
           region ptrs.edgesPtr (caps.capEdges * 160) ⋆
           cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
           SceneRestFE outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  have hD : SceneRestFE outPtr ptrs caps st =
    (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
     cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
       cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
     cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
     cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
     cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
     cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
     cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
       cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
     cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
     StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
     StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
     StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
     StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) := rfl
  rw [hD] at hm
  -- Group into right-nested weakening chain for all 10 weakened conjuncts
  have hFlat :
      ((StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
        ((region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
          region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104) ⋆
         region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
           ((caps.capFaces - (st.faces.length + 1)) * 128))) ⋆
       (StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
       (StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
       (StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
       (StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms ⋆
       (cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
       (cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       (cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
       (cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
       (cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
       (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        stepImpSlot64 (outPtr + 40#64) ⋆ region ptrs.edgesPtr (caps.capEdges * 160) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
          cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
          cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        R))))))))))) m := sep_cast (by sep_perm!) hm
  obtain ⟨mF, r0, hu0, hd0, hmF, hr0⟩ := sep_iff.mp hFlat
  obtain ⟨mVt, r1, hu1, hd1, hmVt, hr1⟩ := sep_iff.mp hr0
  obtain ⟨mSh, r2, hu2, hd2, hmSh, hr2⟩ := sep_iff.mp hr1
  obtain ⟨mSo, r3, hu3, hd3, hmSo, hr3⟩ := sep_iff.mp hr2
  obtain ⟨mXf, r4, hu4, hd4, hmXf, hr4⟩ := sep_iff.mp hr3
  obtain ⟨mNv, r5, hu5, hd5, hmNv, hr5⟩ := sep_iff.mp hr4
  obtain ⟨mNf, r6, hu6, hd6, hmNf, hr6⟩ := sep_iff.mp hr5
  obtain ⟨mNs, r7, hu7, hd7, hmNs, hr7⟩ := sep_iff.mp hr6
  obtain ⟨mNl, r8, hu8, hd8, hmNl, hr8⟩ := sep_iff.mp hr7
  obtain ⟨mNx, r9, hu9, hd9, hmNx, hr9⟩ := sep_iff.mp hr8
  rw [← si_region128_split_face] at hmF
  have hRem : (caps.capFaces - st.faces.length) * 128 =
      128 + (caps.capFaces - (st.faces.length + 1)) * 128 := by
    have : caps.capFaces - st.faces.length = 1 + (caps.capFaces - (st.faces.length + 1)) := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hOff : ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 128#64 =
      ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; rw [Nat.add_mul, Nat.one_mul]
  have hReg : region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128))
      ((caps.capFaces - st.faces.length) * 128) =
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 128 ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128)) := by
    rw [hRem, region_split (by unfold stepImpMaxOut at hCapF; omega), hOff]
  have hmFArr : StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces mF :=
    ⟨Nat.le_of_lt hLt, hCapF, hPtrF, hWrapF, by rwa [hReg]⟩
  have hFReg := recArray_to_region (fun _ _ _ => face_to_region128) (by decide) hmFArr
  have hVReg := recArray_to_region (fun _ _ _ => vert_to_region32) (by decide) hmVt
  have hShReg := recArray_to_region (fun _ _ _ => shell_to_region24) (by decide) hmSh
  have hSoReg := recArray_to_region (fun _ _ _ => solid_to_region16) (by decide) hmSo
  have hXfReg := recArray_to_region (fun _ _ _ => xform_to_region160) (by decide) hmXf
  have hWeak : (region ptrs.facesPtr (caps.capFaces * 128) ⋆
      (region ptrs.vertsPtr (caps.capVerts * 32) ⋆
      (region ptrs.shellsPtr (caps.capShells * 24) ⋆
      (region ptrs.solidsPtr (caps.capSolids * 16) ⋆
      (region ptrs.xformsPtr (caps.capXforms * 160) ⋆
      (stepImpSlot64 (outPtr + 16#64) ⋆
      (stepImpSlot64 (outPtr + 64#64) ⋆
      (stepImpSlot64 (outPtr + 88#64) ⋆
      (stepImpSlot64 (outPtr + 112#64) ⋆
      (stepImpSlot64 (outPtr + 136#64) ⋆
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       stepImpSlot64 (outPtr + 40#64) ⋆ region ptrs.edgesPtr (caps.capEdges * 160) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
         cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       R))))))))))) m :=
    sep_iff.mpr ⟨mF, r0, hu0, hd0, hFReg,
      sep_iff.mpr ⟨mVt, r1, hu1, hd1, hVReg,
        sep_iff.mpr ⟨mSh, r2, hu2, hd2, hShReg,
          sep_iff.mpr ⟨mSo, r3, hu3, hd3, hSoReg,
            sep_iff.mpr ⟨mXf, r4, hu4, hd4, hXfReg,
              sep_iff.mpr ⟨mNv, r5, hu5, hd5, ⟨_, hmNv⟩,
                sep_iff.mpr ⟨mNf, r6, hu6, hd6, ⟨_, hmNf⟩,
                  sep_iff.mpr ⟨mNs, r7, hu7, hd7, ⟨_, hmNs⟩,
                    sep_iff.mpr ⟨mNl, r8, hu8, hd8, ⟨_, hmNl⟩,
                      sep_iff.mpr ⟨mNx, r9, hu9, hd9, ⟨_, hmNx⟩, hr9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hWeak :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        stepImpSlot64 (outPtr + 16#64) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        stepImpSlot64 (outPtr + 40#64) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        stepImpSlot64 (outPtr + 64#64) ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
          cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        stepImpSlot64 (outPtr + 88#64) ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
          cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        stepImpSlot64 (outPtr + 112#64) ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
          cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        stepImpSlot64 (outPtr + 136#64) ⋆
        region ptrs.vertsPtr (caps.capVerts * 32) ⋆
        region ptrs.edgesPtr (caps.capEdges * 160) ⋆
        region ptrs.facesPtr (caps.capFaces * 128) ⋆
        region ptrs.shellsPtr (caps.capShells * 24) ⋆
        region ptrs.solidsPtr (caps.capSolids * 16) ⋆
        region ptrs.xformsPtr (caps.capXforms * 160)) ⋆ R) m)
  exact sep_iff.mpr ⟨mS, mR, hu, hd,
    ⟨hOutNe, ⟨hmVt.2.1, hCapE, hCapF, hmSh.2.1, hmSo.2.1, hmXf.2.1⟩,
     hmVt.2.2.1, hPtrE, hPtrF, hmSh.2.2.1, hmSo.2.2.1, hmXf.2.2.1,
     hmVt.2.2.2.1, hWrapE, hWrapF, hmSh.2.2.2.1, hmSo.2.2.2.1, hmXf.2.2.2.1, hmS⟩, hmR⟩

private theorem si_scene_fe_abort_surf {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st stL : StepImpSceneOutModel} {surf : StepImpSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hm : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
           StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
           StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
             ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
           cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
           StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
           cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
           SceneRestFE outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  obtain ⟨mS, r1, hu1, hd1, hmS, hr1⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm :
      (StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       (cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
       (StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
       (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
        StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
        region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
          ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
        SceneRestFE outPtr ptrs caps st ⋆ R)))) m)
  obtain ⟨mN, r2, hu2, hd2, hmN, hr2⟩ := sep_iff.mp hr1
  obtain ⟨mE, r3, hu3, hd3, hmE, hr3⟩ := sep_iff.mp hr2
  have hW : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
      (stepImpSlot64 (outPtr + 40#64) ⋆
      (region ptrs.edgesPtr (caps.capEdges * 160) ⋆
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R)))) m :=
    sep_iff.mpr ⟨mS, r1, hu1, hd1, surf_to_region104 hmS,
      sep_iff.mpr ⟨mN, r2, hu2, hd2, ⟨_, hmN⟩,
        sep_iff.mpr ⟨mE, r3, hu3, hd3,
          recArray_to_region (fun _ _ _ => edge_to_region160) (by decide) hmE, hr3⟩⟩⟩
  exact si_scene_fe_abort_raw_clean hOutNe hLt hCapE hPtrE hWrapE hCapF hPtrF hWrapF
    (sep_cast (by sep_perm!) hW)

private theorem si_scene_fe_abort_surf_raw_edges {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {surf : StepImpSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hm : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
           StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
           StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
             ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
           cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           stepImpSlot64 (outPtr + 40#64) ⋆
           region ptrs.edgesPtr (caps.capEdges * 160) ⋆
           cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
           SceneRestFE outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  obtain ⟨mS, r1, hu1, hd1, hmS, hr1⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm :
      (StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
        StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
        region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
          ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        stepImpSlot64 (outPtr + 40#64) ⋆
        region ptrs.edgesPtr (caps.capEdges * 160) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
        SceneRestFE outPtr ptrs caps st ⋆ R)) m)
  have hW : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       stepImpSlot64 (outPtr + 40#64) ⋆
       region ptrs.edgesPtr (caps.capEdges * 160) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R)) m :=
    sep_iff.mpr ⟨mS, r1, hu1, hd1, surf_to_region104 hmS, hr1⟩
  exact si_scene_fe_abort_raw_clean hOutNe hLt hCapE hPtrE hWrapE hCapF hPtrF hWrapF
    (sep_cast (by sep_perm!) hW)

private theorem si_scene_fe_abort_reg_surf {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hm : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
           (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
            cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
            cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
            StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
            region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
              ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
            SceneRestFE outPtr ptrs caps st ⋆ R)) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  obtain ⟨mN, r1, hu1, hd1, hmN, hr1⟩ := sep_iff.mp (sep_cast (by sep_perm!) hm :
    (cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
     (StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R))) m)
  obtain ⟨mE, r2, hu2, hd2, hmE, hr2⟩ := sep_iff.mp hr1
  have hW : (stepImpSlot64 (outPtr + 40#64) ⋆ (region ptrs.edgesPtr (caps.capEdges * 160) ⋆
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) 104 ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R))) m :=
    sep_iff.mpr ⟨mN, r1, hu1, hd1, ⟨_, hmN⟩, sep_iff.mpr ⟨mE, r2, hu2, hd2,
      recArray_to_region (fun _ _ _ => edge_to_region160) (by decide) hmE, hr2⟩⟩
  exact si_scene_fe_abort_raw_clean hOutNe hLt hCapE hPtrE hWrapE hCapF hPtrF hWrapF
    (sep_cast (by sep_perm!) hW)

/-! ## 2. Function 25 (`brep_stepimp_extract_face_wp`) -/

private noncomputable def siParseFaceHdr (raw : List UInt8) (poff : Nat) :
    Option (Nat × Nat × Nat) := do
  let p0 ← stepImpSkipOpenName raw poff
  if p0 ≥ raw.length || stepImpByteAt raw p0 != 40 then none
  let bndEnd ← stepImpSkipParens raw p0
  let p1 ← stepImpSkipWs raw bndEnd
  let p2 ← stepImpMatchChunk raw p1 44 1
  let (surfId, p3) ← stepImpParseRef raw p2
  let p4 ← stepImpSkipWs raw p3
  let p5 ← stepImpMatchChunk raw p4 44 1
  let (ss, p6) ← stepImpParseBool raw p5
  let p7 ← stepImpSkipWs raw p6
  let _ ← stepImpMatchChunk raw p7 41 1
  some (p0, surfId, ss)

/-- Helper parsing `ADVANCED_FACE` header `('',(#bounds...),#surf,.T./.F.)`. -/
private theorem wp_face_header {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr : BitVec 64} {raw : List UInt8} {poff : Nat} {m : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 : Ty.bool = i64.mask}
    {kCont : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hSkipParens : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hMax : raw.length ≤ stepImpMaxLen) (hPoLe : poff ≤ raw.length)
    (hBufM : StepImpBufAt bufPtr raw m)
    (hNone : siParseFaceHdr raw poff = none → Q (6, ()) m)
    (hSome : ∀ p0 surfId ss rfSurfBv biBv,
      siParseFaceHdr raw poff = some (p0, surfId, ss) →
      p0 < raw.length →
      (rfSurfBv &&& 0xFFFFFFFF#64).toNat = surfId →
      ((biBv >>> 1#64) &&& 1#64).toNat = ss →
      wp Γ Q X (kCont (BitVec.ofNat 64 p0, ()) (rfSurfBv, ()) (biBv, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var (BitVec.ofNat 64 poff),
          ()) fun p0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var p0.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
          (Arg.var p0.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr, Arg.var p0.1,
            ())) fun pb =>
          Expr.load i8 (Arg.var pb.1) fun b =>
          Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b, ())) fun bz =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h3)
            (Arg.var bz.1, Arg.imm 40, ())) fun c3 =>
          Expr.jnz (Arg.var c3.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_parens"
              (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p0.1, ()) fun be =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
              (Arg.var be.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
            Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var be.1, ()) fun p1 =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p1.1, Arg.imm 44,
                  Arg.imm 1, ()) fun p2 =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p2.1, ()) fun rfS =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
                (Arg.var rfS.1, Arg.imm 0, ())) fun c5 =>
              Expr.jnz (Arg.var c5.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var rfS.1, Arg.imm 32,
                  ())) fun sHi =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var sHi.1,
                    ()) fun p4 =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p4.1, Arg.imm 44,
                    Arg.imm 1, ()) fun p5 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_bool"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p5.1, ()) fun bi =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                  (Arg.var bi.1, Arg.imm 0, ())) fun c6 =>
                Expr.jnz (Arg.var c6.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var bi.1, Arg.imm 2,
                    ())) fun bHi =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var bHi.1,
                      ()) fun p7 =>
                  Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                    [i64]) "brep_stepimp_match_chunk"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p7.1, Arg.imm 41,
                      Arg.imm 1, ()) fun p8 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
                    (Arg.var p8.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c7 =>
                  Expr.jnz (Arg.var c7.1) (Expr.ret (Arg.imm 6,
                    ())) (kCont p0 rfS bi)))))))) m := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hPoNat : (BitVec.ofNat 64 poff).toNat = poff := si_bv64_ofNat_toNat (by omega)
  have hPoNe := si_bv64_ofNat_ne_err hPoLe hMax
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := BitVec.ofNat 64 poff)
    (Or.inr (by rw [hPoNat]; exact hPoLe))
  rw [ite_eq_right hPoNe, hPoNat]
  cases h0 : stepImpSkipOpenName raw poff with
  | none =>
    dsimp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    unfold siParseFaceHdr; simp [h0]
  | some p0 =>
    dsimp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds hPoLe h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hGe : p0 ≥ raw.length := by
          have hc : raw.length % 2 ^ 64 ≤ p0 % 2 ^ 64 := by assumption
          unfold stepImpMaxLen at hMax; omega
        unfold siParseFaceHdr; simp [h0, hGe]
      · ftactic =>
        have hLt : p0 < raw.length := by
          have hc : ¬ raw.length % 2 ^ 64 ≤ p0 % 2 ^ 64 := by assumption
          unfold stepImpMaxLen at hMax; omega
        refine ⟨(raw[p0]'hLt).toBitVec, hBufM.2 p0 hLt, ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNe40 : stepImpByteAt raw p0 ≠ 40 := by
              intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 40)
              apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
            unfold siParseFaceHdr; simp [h0, show ¬ (p0 ≥ raw.length) by omega, hNe40]
          · ftactic =>
            have h40 : stepImpByteAt raw p0 = 40 := by
              have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 40)
              rw [si_bv64_byte_load] at h; exact h
            apply wp_call_stepimp_skip_parens hSkipParens hLenEq hBufM (posBv := BitVec.ofNat 64 p0)
            rw [h0nat]
            cases hSp : stepImpSkipParens raw p0 with
            | none =>
              dsimp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siParseFaceHdr; simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp]
            | some bndEnd =>
              dsimp only [stepImpOptOffBv]
              have hSpb := stepImpSkipParens_bounds hSp
              have hSpNe := si_bv64_ofNat_ne_err hSpb.2 hMax
              have hSpNat := si_bv64_ofNat_toNat (n := bndEnd) (by omega)
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := BitVec.ofNat 64 bndEnd)
                (Or.inr (by rw [hSpNat]; exact hSpb.2))
              rw [ite_eq_right hSpNe, hSpNat]
              cases hW1 : stepImpSkipWs raw bndEnd with
              | none =>
                dsimp only [stepImpOptOffBv]
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
                rw [ite_eq_left rfl]
                apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv :=
                  stepImpErr) (Or.inl rfl)
                rw [ite_eq_left rfl]
                sym => fsteps_nogrp; ftactic =>
                unfold siParseFaceHdr; simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1]
              | some p1 =>
                dsimp only [stepImpOptOffBv]
                have h1b := si_skipWs_bounds hSpb.2 hW1
                have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
                have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := BitVec.ofNat 64 p1)
                rw [ite_eq_right h1ne, h1nat]; dsimp only [Arg.val]
                rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat =
                  1 from rfl]
                cases hM2 : stepImpMatchChunk raw p1 44 1 with
                | none =>
                  dsimp only [stepImpOptOffBv]
                  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv :=
                    stepImpErr) (Or.inl rfl)
                  rw [ite_eq_left rfl]
                  sym => fsteps_nogrp; ftactic =>
                  unfold siParseFaceHdr
                  simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2]
                | some p2 =>
                  dsimp only [stepImpOptOffBv]
                  have h2b := si_matchChunk_bounds hM2
                  have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
                  have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
                  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv :=
                    BitVec.ofNat 64 p2)
                    (Or.inr (by rw [h2nat]; exact h2b.2))
                  rw [ite_eq_right h2ne, h2nat]
                  cases hRfS : stepImpParseRef raw p2 with
                  | none =>
                    dsimp only [stepImpOptRefBv]
                    sym => fsteps_nogrp; ftactic =>
                    unfold siParseFaceHdr
                    simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS]
                  | some prS =>
                    rcases prS with ⟨surfId, p3⟩
                    dsimp only [stepImpOptRefBv]
                    have h3b := si_parseRef_bounds h2b.2 hRfS
                    have hRsNe := si_optRef_ne_zero (en := p3) h3b.1 h3b.2.1
                    have hSLo := si_bv64_pack32_lo (en := p3) h3b.2.1
                    have hSHi := si_bv64_pack32_shr (en := p3) (id := surfId)
                      (by unfold stepImpMaxLen at hMax; omega) h3b.2.1
                    have hSh32 : (32 : BitVec 64) = 32#64 := rfl
                    sym => fsteps_nogrp; ftactic =>
                    have hP3Ne := si_bv64_ne_err
                      (p := ((BitVec.ofNat 64 p3 <<< (32 : Nat)) ||| BitVec.ofNat 64 surfId) >>>
                        (32 : BitVec 64))
                      (by rw [hSh32, hSHi]; exact h3b.2.2.2) hMax
                    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
                      (posBv := ((BitVec.ofNat 64 p3 <<< (32 : Nat)) ||| BitVec.ofNat 64 surfId) >>>
                        (32 : BitVec 64))
                      (Or.inr (by rw [hSh32, hSHi]; exact h3b.2.2.2))
                    rw [ite_eq_right hP3Ne, hSh32, hSHi]
                    cases hW4 : stepImpSkipWs raw p3 with
                    | none =>
                      dsimp only [stepImpOptOffBv]
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
                      rw [ite_eq_left rfl]
                      apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM (posBv :=
                        stepImpErr) (Or.inl rfl)
                      rw [ite_eq_left rfl]
                      sym => fsteps_nogrp; ftactic =>
                      unfold siParseFaceHdr
                      simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS, hW4]
                    | some p4 =>
                      dsimp only [stepImpOptOffBv]
                      have h4b := si_skipWs_bounds h3b.2.2.2 hW4
                      have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
                      have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv :=
                        BitVec.ofNat 64 p4)
                      rw [ite_eq_right h4ne, h4nat]; dsimp only [Arg.val]
                      rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat =
                        1 from rfl]
                      cases hM5 : stepImpMatchChunk raw p4 44 1 with
                      | none =>
                        dsimp only [stepImpOptOffBv]
                        apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM (posBv :=
                          stepImpErr) (Or.inl rfl)
                        rw [ite_eq_left rfl]
                        sym => fsteps_nogrp; ftactic =>
                        unfold siParseFaceHdr
                        simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS, hW4,
                          hM5]
                      | some p5 =>
                        dsimp only [stepImpOptOffBv]
                        have h5b := si_matchChunk_bounds hM5
                        have h5ne := si_bv64_ofNat_ne_err h5b.2 hMax
                        have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
                        apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM (posBv :=
                          BitVec.ofNat 64 p5)
                          (Or.inr (by rw [h5nat]; exact h5b.2))
                        rw [ite_eq_right h5ne, h5nat]
                        cases hBi : stepImpParseBool raw p5 with
                        | none =>
                          dsimp only [stepImpOptBoolBv]
                          sym => fsteps_nogrp; ftactic =>
                          unfold siParseFaceHdr
                          simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS,
                            hW4, hM5, hBi]
                        | some prB =>
                          rcases prB with ⟨ss, p6⟩
                          dsimp only [stepImpOptBoolBv]
                          have hBb := si_parseBool_bounds h5b.2 hBi
                          have hBiNe := si_optBool_ne_zero (en := p6) hBb.1
                          have hBShr : (((BitVec.ofNat 64 p6 <<< (2 : Nat)) |||
                              (if ss = 1 then 3#64 else 1#64)) >>> 2#64).toNat = p6 := by
                            by_cases hss : ss = 1
                            · simp only [hss, ↓reduceIte]
                              exact si_bv64_pack2_shr (en := p6) (b := 3)
                                (by unfold stepImpMaxLen at hMax; omega) (by decide)
                            · simp only [hss, ↓reduceIte]
                              exact si_bv64_pack2_shr (en := p6) (b := 1)
                                (by unfold stepImpMaxLen at hMax; omega) (by decide)
                          have hBSs := si_bv64_pack2_bit1 (en := p6) (b := ss)
                            (by unfold stepImpMaxLen at hMax; omega) hBb.1
                          have hSh2 : (2 : BitVec 64) = 2#64 := rfl
                          sym => fsteps_nogrp; ftactic =>
                          have hP6Ne := si_bv64_ne_err
                            (p := ((BitVec.ofNat 64 p6 <<< (2 : Nat)) |||
                              (if ss = 1 then 3#64 else 1#64)) >>> (2 : BitVec 64))
                            (by rw [hSh2, hBShr]; exact hBb.2.2) hMax
                          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
                            (posBv := ((BitVec.ofNat 64 p6 <<< (2 : Nat)) |||
                              (if ss = 1 then 3#64 else 1#64)) >>> (2 : BitVec 64))
                            (Or.inr (by rw [hSh2, hBShr]; exact hBb.2.2))
                          rw [ite_eq_right hP6Ne, hSh2, hBShr]
                          cases hW7 : stepImpSkipWs raw p6 with
                          | none =>
                            dsimp only [stepImpOptOffBv]
                            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv :=
                              stepImpErr)
                            rw [ite_eq_left rfl]; dsimp only [stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            unfold siParseFaceHdr
                            simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS,
                              hW4, hM5, hBi, hW7]
                          | some p7 =>
                            dsimp only [stepImpOptOffBv]
                            have h7b := si_skipWs_bounds hBb.2.2 hW7
                            have h7ne := si_bv64_ofNat_ne_err h7b.2 hMax
                            have h7nat := si_bv64_ofNat_toNat (n := p7) (by omega)
                            apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv :=
                              BitVec.ofNat 64 p7)
                            rw [ite_eq_right h7ne, h7nat]; dsimp only [Arg.val]
                            rw [show (41 : BitVec 64).toNat = 41 from rfl,
                              show (1 : BitVec 64).toNat = 1 from rfl]
                            cases hM8 : stepImpMatchChunk raw p7 41 1 with
                            | none =>
                              dsimp only [stepImpOptOffBv, stepImpErr]
                              sym => fsteps_nogrp; ftactic =>
                              unfold siParseFaceHdr
                              simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2, hRfS,
                                hW4, hM5, hBi, hW7, hM8]
                            | some p8 =>
                              dsimp only [stepImpOptOffBv]
                              have h8b := si_matchChunk_bounds hM8
                              have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                              sym => fsteps_nogrp; ftactic =>
                              exact hSome p0 surfId ss _ _
                                (by unfold siParseFaceHdr
                                    simp [h0, show ¬ (p0 ≥ raw.length) by omega, h40, hSp, hW1, hM2,
                                      hRfS, hW4, hM5, hBi, hW7, hM8])
                                hLt hSLo hBSs

/-- Helper committing the 6 `u32` header fields of `faces[nf]` + `out->n_faces = nf + 1` +
  `ret 1`. -/
private theorem wp_face_commit {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr afBv shBv biBv nbBv : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st st' : StepImpSceneOutModel} {surf : StepImpSurfModel}
    {ss : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.faces.length < caps.capFaces)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hEdLe : st.edges.length ≤ st'.edges.length)
    (hEdLeCap : st'.edges.length ≤ caps.capEdges)
    (hPres : st'.verts = st.verts ∧ st'.faces = st.faces ∧ st'.shells = st.shells ∧
             st'.solids = st.solids ∧ st'.xforms = st.xforms)
    (hSs : ((biBv >>> 1#64) &&& 1#64).toNat = ss)
    (hm : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
           StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
           StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
           region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
             ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
           cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
           cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
           cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
           StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
           cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
           SceneRestFE outPtr ptrs caps st ⋆ R) m)
    (hPost : ∀ m',
      (StepImpSceneOutAt outPtr ptrs caps
        { st' with faces := st'.faces ++
            [{ entityId := afBv.toNat, shellIdx := shBv.toNat, sameSense := ss,
               nBounds := nbBv.toNat, nEdges := st'.edges.length - st.edges.length,
               edgeStart := st.edges.length, surf := surf }] } ⋆ R) m' →
      Q (1, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
        (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr, Arg.var m0.1,
        ())) fun b0 =>
      Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var afBv, ())) fun tAf =>
      Expr.store (t := i32) (Arg.var tAf.1) (Arg.var b0.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
          (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr, Arg.var m1.1,
          ())) fun b1 =>
        Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var shBv, ())) fun tSh =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b1.1, Arg.imm 4,
          ())) fun p4 =>
        Expr.store (t := i32) (Arg.var tSh.1) (Arg.var p4.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
            (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr,
            Arg.var m2.1, ())) fun b2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var biBv, Arg.imm 1,
            ())) fun bi1 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64) (Arg.var bi1.1, Arg.imm 1,
            ())) fun bi2 =>
          Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var bi2.1, ())) fun tSs =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b2.1, Arg.imm 8,
            ())) fun p8 =>
          Expr.store (t := i32) (Arg.var tSs.1) (Arg.var p8.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
              (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m3 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr,
              Arg.var m3.1, ())) fun b3 =>
            Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var nbBv, ())) fun tNb =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b3.1, Arg.imm 12,
              ())) fun p12 =>
            Expr.store (t := i32) (Arg.var tNb.1) (Arg.var p12.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m4 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr,
                Arg.var m4.1, ())) fun b4 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 40,
                ())) fun pe =>
              Expr.load i64 (Arg.var pe.1) fun neNow =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
                (Arg.var neNow, Arg.var (BitVec.ofNat 64 st.edges.length), ())) fun neDiff =>
              Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var neDiff.1,
                ())) fun tNe =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b4.1, Arg.imm 16,
                ())) fun p16 =>
              Expr.store (t := i32) (Arg.var tNe.1) (Arg.var p16.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                  (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 128, ())) fun m5 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ptrs.facesPtr,
                  Arg.var m5.1, ())) fun b5 =>
                Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                  (Arg.var (BitVec.ofNat 64 st.edges.length), ())) fun tEs =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b5.1, Arg.imm 20,
                  ())) fun p20 =>
                Expr.store (t := i32) (Arg.var tEs.1) (Arg.var p20.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var (BitVec.ofNat 64 st.faces.length), Arg.imm 1, ())) fun nf1 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 64,
                    ())) fun p64 =>
                  Expr.store (t := i64) (Arg.var nf1.1) (Arg.var p64.1)
                    (Expr.ret (Arg.imm 1, ()))))))))) m := by
  have hOutLt64 := si_maxOut_lt
  have hSlot := si_slot_ptr_ok hLt hPtrF hWrapF (by decide)
  dsimp only at hSlot
  have hMulEq : ptrs.facesPtr + BitVec.ofNat 64 st.faces.length * (128 : BitVec 64) =
      ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) := hSlot.2.2.2
  rcases si_region24_to_6u32
    (sep_cast (by sep_perm!) hm :
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       (StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
        StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
        region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
          ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
        SceneRestFE outPtr ptrs caps st ⋆ R)) m) with ⟨u0, u1, u2, u3, u4, u5, hmC⟩
  clear hm
  have hmC' : (cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) u0 ⋆
      cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 4#64) u1 ⋆
      cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 8#64) u2 ⋆
      cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 12#64) u3 ⋆
      cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 16#64) u4 ⋆
      cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 20#64) u5 ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
      (StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R)) m := sep_cast (by sep_perm!) hmC
  clear hmC
  rw [← hMulEq] at hmC'
  sym => fsteps_nogrp; ftactic =>
  rename_i mS hmS
  rw [hMulEq] at hmS
  have hTrAf : BitVec.setWidth 32 afBv = BitVec.ofNat 32 afBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSh : BitVec.setWidth 32 shBv = BitVec.ofNat 32 shBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSs : BitVec.setWidth 32 ((biBv >>> (1 : Nat)) &&& 1#64) = BitVec.ofNat 32 ss := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, show (biBv >>> (1 : Nat)) = (biBv >>> 1#64) from rfl, hSs,
      BitVec.toNat_ofNat]
  have hTrNb : BitVec.setWidth 32 nbBv = BitVec.ofNat 32 nbBv.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrNe : BitVec.setWidth 32 (BitVec.ofNat 64 st'.edges.length -
    BitVec.ofNat 64 st.edges.length) =
      BitVec.ofNat 32 (st'.edges.length - st.edges.length) := by
    have hSub : BitVec.ofNat 64 st'.edges.length - BitVec.ofNat 64 st.edges.length =
        BitVec.ofNat 64 (st'.edges.length - st.edges.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold stepImpMaxOut at hCapE; omega
    rw [hSub, si_bv64_trunc32_u32]
  have hTrEs : BitVec.setWidth 32 (BitVec.ofNat 64 st.edges.length) =
      BitVec.ofNat 32 st.edges.length := si_bv64_trunc32_u32 _
  have hAddNf : BitVec.ofNat 64 st.faces.length + 1#64 = BitVec.ofNat 64 (st.faces.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold stepImpMaxOut at hCapF; omega
  rw [hTrAf, hTrSh, hTrSs, hTrNb, hTrNe, hTrEs, hAddNf] at hmS
  have hFaceDef : StepImpFaceAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128))
      { entityId := afBv.toNat, shellIdx := shBv.toNat, sameSense := ss,
        nBounds := nbBv.toNat, nEdges := st'.edges.length - st.edges.length,
        edgeStart := st.edges.length, surf := surf } =
      (cell (t := i32) (ptrs.facesPtr +
        BitVec.ofNat 64 (st.faces.length * 128)) (BitVec.ofNat 32 afBv.toNat) ⋆
       cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
         4#64) (BitVec.ofNat 32 shBv.toNat) ⋆
       cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
         8#64) (BitVec.ofNat 32 ss) ⋆
       cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
         12#64) (BitVec.ofNat 32 nbBv.toNat) ⋆
       cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 16#64)
         (BitVec.ofNat 32 (st'.edges.length - st.edges.length)) ⋆
       cell (t := i32) (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 20#64)
         (BitVec.ofNat 32 st.edges.length) ⋆
       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf) := rfl
  apply si_scene_fe_push hOutNe hLt hCapF hPtrF hWrapF hPres
  rw [hFaceDef]; exact sep_cast (by sep_perm!) hmS

private theorem si_face_hdr_none {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {afId shIdx afI : Nat} {st : StepImpSceneOutModel}
    (hAfI : stepImpFindEntity ents afId = some afI) (hAfLt : afI < ents.length)
    (hEqK : (ents[afI]'hAfLt).kind = stepImpKAdvancedFace)
    (hLtF : st.faces.length < caps.capFaces)
    (hHdrN : siParseFaceHdr raw (ents[afI]'hAfLt).payloadOff = none) :
    stepImpExtractFacePure raw ents caps afId shIdx st = .errSyntax := by
  unfold stepImpExtractFacePure
  simp only [hAfI, si_ent_getD hAfLt, hEqK, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, show ¬ (st.faces.length ≥ caps.capFaces) by omega]
  unfold siParseFaceHdr at hHdrN
  cases h0 : stepImpSkipOpenName raw (ents[afI]'hAfLt).payloadOff with
  | none => simp
  | some p0 =>
    simp only [h0, bind, Option.bind] at hHdrN ⊢
    by_cases hB : (decide (p0 ≥ raw.length) || (stepImpByteAt raw p0 != 40)) = true
    · simp [hB]
    · simp only [Bool.eq_false_iff.mpr hB, Bool.false_eq_true, ↓reduceIte] at hHdrN ⊢
      cases h1 : stepImpSkipParens raw p0 with
      | none => simp
      | some be =>
        simp only [h1] at hHdrN ⊢
        cases h2 : stepImpSkipWs raw be with
        | none => simp
        | some p1 =>
          simp only [h2] at hHdrN ⊢
          cases h3 : stepImpMatchChunk raw p1 44 1 with
          | none => simp
          | some p2 =>
            simp only [h3] at hHdrN ⊢
            cases h4 : stepImpParseRef raw p2 with
            | none => simp
            | some prS =>
              simp only [h4] at hHdrN ⊢
              cases h5 : stepImpSkipWs raw prS.2 with
              | none => simp
              | some p4 =>
                simp only [h5] at hHdrN ⊢
                cases h6 : stepImpMatchChunk raw p4 44 1 with
                | none => simp
                | some p5 =>
                  simp only [h6] at hHdrN ⊢
                  cases h7 : stepImpParseBool raw p5 with
                  | none => simp
                  | some prB =>
                    simp only [h7] at hHdrN ⊢
                    cases h8 : stepImpSkipWs raw prB.2 with
                    | none => simp
                    | some p7 =>
                      simp only [h8] at hHdrN ⊢
                      cases h9 : stepImpMatchChunk raw p7 41 1 with
                      | none => simp
                      | some _ => simp [h9] at hHdrN

private theorem si_face_hdr_some {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {afId shIdx afI p0 surfId ss : Nat} {st : StepImpSceneOutModel}
    (hAfI : stepImpFindEntity ents afId = some afI) (hAfLt : afI < ents.length)
    (hEqK : (ents[afI]'hAfLt).kind = stepImpKAdvancedFace)
    (hLtF : st.faces.length < caps.capFaces)
    (hHdrS : siParseFaceHdr raw (ents[afI]'hAfLt).payloadOff = some (p0, surfId, ss)) :
    stepImpExtractFacePure raw ents caps afId shIdx st =
      (match stepImpParseSurfPure raw ents surfId with
       | none => .errSyntax
       | some surf =>
         match stepImpExtractBoundsFuel raw ents caps (raw.length - (p0 + 1) + 1) (p0 + 1) 0 st with
         | .errCap => .errCap
         | .errSyntax => .errSyntax
         | .ok (nBnds, st') =>
           .ok { st' with faces := st'.faces ++
             [{ entityId := afId, shellIdx := shIdx, sameSense := ss,
                nBounds := nBnds, nEdges := st'.edges.length - st.edges.length,
                edgeStart := st.edges.length, surf := surf }] }) := by
  unfold stepImpExtractFacePure
  simp only [hAfI, si_ent_getD hAfLt, hEqK, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, show ¬ (st.faces.length ≥ caps.capFaces) by omega]
  unfold siParseFaceHdr at hHdrS
  cases h0 : stepImpSkipOpenName raw (ents[afI]'hAfLt).payloadOff with
  | none => simp [h0] at hHdrS
  | some q0 =>
    simp only [h0, bind, Option.bind] at hHdrS ⊢
    by_cases hB : (decide (q0 ≥ raw.length) || (stepImpByteAt raw q0 != 40)) = true
    · simp [hB] at hHdrS
    · simp only [Bool.eq_false_iff.mpr hB, Bool.false_eq_true, ↓reduceIte] at hHdrS ⊢
      cases h1 : stepImpSkipParens raw q0 with
      | none => simp [h1] at hHdrS
      | some be =>
        simp only [h1] at hHdrS ⊢
        cases h2 : stepImpSkipWs raw be with
        | none => simp [h2] at hHdrS
        | some p1 =>
          simp only [h2] at hHdrS ⊢
          cases h3 : stepImpMatchChunk raw p1 44 1 with
          | none => simp [h3] at hHdrS
          | some p2 =>
            simp only [h3] at hHdrS ⊢
            cases h4 : stepImpParseRef raw p2 with
            | none => simp [h4] at hHdrS
            | some prS =>
              simp only [h4] at hHdrS ⊢
              cases h5 : stepImpSkipWs raw prS.2 with
              | none => simp [h5] at hHdrS
              | some p4 =>
                simp only [h5] at hHdrS ⊢
                cases h6 : stepImpMatchChunk raw p4 44 1 with
                | none => simp [h6] at hHdrS
                | some p5 =>
                  simp only [h6] at hHdrS ⊢
                  cases h7 : stepImpParseBool raw p5 with
                  | none => simp [h7] at hHdrS
                  | some prB =>
                    simp only [h7] at hHdrS ⊢
                    cases h8 : stepImpSkipWs raw prB.2 with
                    | none => simp [h8] at hHdrS
                    | some p7 =>
                      simp only [h8] at hHdrS ⊢
                      cases h9 : stepImpMatchChunk raw p7 41 1 with
                      | none => simp [h9] at hHdrS
                      | some _ =>
                        simp only [h9] at hHdrS ⊢
                        cases hHdrS
                        cases stepImpParseSurfPure raw ents prS.1 <;> rfl

/-- Helper for the `EDGE_LOOP` dispatch + `skip_ws` + `','`/`')'` step of `extract_face`. -/
private theorem wp_face_bnd_step {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {J : Cont [i64, i64, i64]}
    {idxPtr bufPtr entsPtr outPtr rfBBv nb1Bv dn : BitVec 64}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {st stL : StepImpSceneOutModel} {surf : StepImpSurfModel}
    {lpI pAftB : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {h1 h2 h3 h4 h5 h6 : Ty.bool = i64.mask}
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hLoopEdges : Γ.Has "brep_stepimp_extract_loop_edges" brepStepimpExtractLoopEdgesSpec)
    (hOutNe : outPtr ≠ 0#64) (hMax : raw.length ≤ stepImpMaxLen)
    (hLtF : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hPres : stL.verts = st.verts ∧ stL.faces = st.faces ∧ stL.shells = st.shells ∧
             stL.solids = st.solids ∧ stL.xforms = st.xforms ∧
             st.edges.length ≤ stL.edges.length ∧ stL.edges.length ≤ caps.capEdges)
    (hLpLt : lpI < ents.length) (hBHi : (rfBBv >>> 32#64).toNat = pAftB)
    (hPaLe : pAftB ≤ raw.length)
    (hml : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
            StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
            StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
            region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
              ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
            cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
            cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
            SceneRestFE outPtr ptrs caps st ⋆ R) ml)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hElCap : (ents[lpI]'hLpLt).kind = stepImpKEdgeLoop →
      stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (5, ()) m')
    (hElSyn : (ents[lpI]'hLpLt).kind = stepImpKEdgeLoop →
      stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL = .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hWsFail : ∀ st1,
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      (match stepImpSkipWs raw pAftB with
       | none => True
       | some pNext => pNext ≥ raw.length ∨
           (stepImpByteAt raw pNext ≠ 44 ∧ stepImpByteAt raw pNext ≠ 41)) →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hNextComma : ∀ st1 pNext m',
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
      st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
      st.edges.length ≤ st1.edges.length ∧ st1.edges.length ≤ caps.capEdges →
      stepImpSkipWs raw pAftB = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 44 →
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R) m' →
      J (nb1Bv, BitVec.ofNat 64 pNext + 1#64, dn, ()) m')
    (hNextClose : ∀ st1 pNext m',
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
      st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
      st.edges.length ≤ st1.edges.length ∧ st1.edges.length ≤ caps.capEdges →
      stepImpSkipWs raw pAftB = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 41 →
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R) m' →
      J (nb1Bv, BitVec.ofNat 64 pNext, 1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var rfBBv, Arg.imm 32,
            ())) fun pA =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var pA.1, ()) fun pW =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
            (Arg.var pW.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cW1 =>
          Expr.jnz (Arg.var cW1.1) (Expr.ret (Arg.imm 6, ()))
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
              (Arg.var pW.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun cW2 =>
            Expr.jnz (Arg.var cW2.1) (Expr.ret (Arg.imm 6, ()))
              (Expr.group (sig := [[i64, i64]])
                (fun _ => Blocks.cons (fun pr =>
                  Expr.jump J (Arg.var nb1Bv, Arg.var pr.1, Arg.var pr.2.1, ())) Blocks.nil)
                fun Js =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr, Arg.var pW.1,
                  ())) fun pa =>
                Expr.load i8 (Arg.var pa.1) fun b1 =>
                Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b1, ())) fun b1z =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                  (Arg.var b1z.1, Arg.imm 44, ())) fun c44 =>
                Expr.jnz (Arg.var c44.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var pW.1, Arg.imm 1,
                    ())) fun pW1 =>
                   Expr.jump Js.1 (Arg.var pW1.1, Arg.var dn, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr,
                    Arg.var pW.1, ())) fun pb =>
                   Expr.load i8 (Arg.var pb.1) fun b2 =>
                   Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b2, ())) fun b2z =>
                   Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                     (Arg.var b2z.1, Arg.imm 41, ())) fun c41 =>
                   Expr.jnz (Arg.var c41.1) (Expr.jump Js.1 (Arg.var pW.1, Arg.imm 1, ()))
                     (Expr.ret (Arg.imm 6, ())))))) Blocks.nil)
        fun Jl =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
          (Arg.var (BitVec.ofNat 64 lpI), Arg.imm 16, ())) fun lm =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var entsPtr, Arg.var lm.1,
          ())) fun le =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var le.1, Arg.imm 4,
          ())) fun lk =>
        Expr.load i32 (Arg.var lk.1) fun lkLd =>
        Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.eq i32 Ty.bool h5)
          (Arg.var lkLd, Arg.imm 14, ())) fun cEl =>
        Expr.jnz (Arg.var cEl.1)
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_extract_loop_edges"
            (Arg.var idxPtr, Arg.var (BitVec.ofNat 64 lpI), Arg.var outPtr, ()) fun rc =>
           Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h6)
             (Arg.var rc.1, Arg.imm 1, ())) fun cRc =>
           Expr.jnz (Arg.var cRc.1) (Expr.ret (Arg.var rc.1, ())) (Expr.jump Jl.1 ()))
          (Expr.jump Jl.1 ())) ml := by
  have hIdxL := stepImpIdxRo_props (sep_cast (by sep_perm!) hml :
    ((region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
      StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
      StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
      region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
        ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
      cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
      StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
      SceneRestFE outPtr ptrs caps st) ⋆ R) ml) hRo
  rcases hIdxL with ⟨_, _, _, _, hEntMax, _, _, _, _, _, hEntsL, _⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hLpNat : (BitVec.ofNat 64 lpI).toNat = lpI := si_bv64_ofNat_toNat (by omega)
  have hLpFld := si_ent_load_field hEntsL hLpLt
  have hLpInfo := hEntsL.2 lpI hLpLt
  let stLpRes : StepImpRes StepImpSceneOutModel :=
    if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
      stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
    else .ok stL
  apply wp_join_group (ts := [])
    (P := fun () m2 =>
      ∃ st1, stLpRes = .ok st1 ∧
        st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
        st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
        st.edges.length ≤ st1.edges.length ∧ st1.edges.length ≤ caps.capEdges ∧
        (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
         StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
         StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
         region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
           ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
         cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
         cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
         StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
         cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
         SceneRestFE outPtr ptrs caps st ⋆ R) m2)
  · rintro _ ⟨⟩ m2 ⟨st1, hLpOk, hV1, hFa1, hSh1, hSo1, hXf1, hEd1Ge, hEd1Le, hm2⟩
    have hBuf2 := (stepImpIdxRo_props (sep_cast (by sep_perm!) hm2 :
      ((region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
        StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
        StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
        region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
          ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
        SceneRestFE outPtr ptrs caps st) ⋆ R) m2) hRo).2.2.2.2.2.2.2.2.2.1
    have hSh32 : (32 : BitVec 64) = 32#64 := rfl
    have hPaNe := si_bv64_ne_err (p := rfBBv >>> (32 : BitVec 64))
      (by rw [hSh32, hBHi]; exact hPaLe) hMax
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
      (posBv := rfBBv >>> (32 : BitVec 64))
      (Or.inr (by rw [hSh32, hBHi]; exact hPaLe))
    rw [ite_eq_right hPaNe, hSh32, hBHi]
    cases hWn : stepImpSkipWs raw pAftB with
    | none =>
      dsimp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      exact hWsFail st1 hLpOk (by rw [hWn]; trivial) m2
        (si_scene_fe_abort_surf hOutNe hLtF hCapE hPtrE hWrapE hCapF hPtrF hWrapF hm2)
    | some pNext =>
      dsimp only [stepImpOptOffBv]
      have hWnb := si_skipWs_bounds hPaLe hWn
      have hWnNe := si_bv64_ofNat_ne_err hWnb.2 hMax
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hGeL : pNext ≥ raw.length := by
            have hc : raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
            unfold stepImpMaxLen at hMax; omega
          exact hWsFail st1 hLpOk (by rw [hWn]; exact Or.inl hGeL) m2
            (si_scene_fe_abort_surf hOutNe hLtF hCapE hPtrE hWrapE hCapF hPtrF hWrapF hm2)
        · ftactic =>
          have hLtL : pNext < raw.length := by
            have hc : ¬ raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by assumption
            unfold stepImpMaxLen at hMax; omega
          apply wp_join_group (ts := [i64, i64])
            (P := fun (bp', dn', ()) mJ => J (nb1Bv, bp', dn', ()) mJ)
          · rintro _ ⟨bp', dn', ⟨⟩⟩ mJ hJ; exact hJ
          · intro Jc hJc
            have hLdByte := hBuf2.2 pNext hLtL
            sym => fsteps_nogrp; ftactic =>
            refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                have h44 : stepImpByteAt raw pNext = 44 := by
                  have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 44)
                  rw [si_bv64_byte_load] at h; exact h
                exact hNextComma st1 pNext m2 hLpOk ⟨hV1, hFa1, hSh1, hSo1, hXf1, hEd1Ge, hEd1Le⟩
                  hWn hLtL h44 hm2
              · ftactic =>
                have hNe44 : stepImpByteAt raw pNext ≠ 44 := by
                  intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 44)
                  apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
                refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have h41 : stepImpByteAt raw pNext = 41 := by
                      have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 41)
                      rw [si_bv64_byte_load] at h; exact h
                    exact hNextClose st1 pNext m2 hLpOk ⟨hV1, hFa1, hSh1, hSo1, hXf1, hEd1Ge,
                      hEd1Le⟩
                      hWn hLtL h41 hm2
                  · ftactic =>
                    have hNe41 : stepImpByteAt raw pNext ≠ 41 := by
                      intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 41)
                      apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load, h]; rfl
                    exact hWsFail st1 hLpOk (by rw [hWn]; exact Or.inr ⟨hNe44, hNe41⟩) m2
                      (si_scene_fe_abort_surf hOutNe hLtF hCapE hPtrE hWrapE hCapF hPtrF hWrapF hm2)
  · intro Jl hJl
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro32 hLpFld.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hIsEl : (ents[lpI]'hLpLt).kind = stepImpKEdgeLoop := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = 14)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLpInfo.2.1] at h; exact h
        have hStLpDef : stLpRes =
          stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL := by
          simp [stLpRes, hIsEl]
        have hmEdges : (cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
            (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
             StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
             StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
             region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
               ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
             cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
             SceneRestFE outPtr ptrs caps st ⋆ R)) ml := sep_cast (by sep_perm!) hml
        have hRoEl : ∀ mR',
            (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
             StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
             StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
             region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
               ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
             cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
             SceneRestFE outPtr ptrs caps st ⋆ R) mR' →
            StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR' :=
          fun mR' hR' => si_ro_lift_idx
            (P := region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                  StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                    24#64) surf ⋆
                  StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                  region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                    ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                  cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                  SceneRestFE outPtr ptrs caps st)
            hRo mR' (sep_cast (by sep_perm!) hR')
        apply wp_call_stepimp_extract_loop_edges hLoopEdges
          (lpBv := BitVec.ofNat 64 lpI) (by rw [hLpNat]; exact hLpLt)
          hmEdges hRoEl
        · intro st1 hElOk m2 hm2
          rw [hLpNat, si_ent_getD hLpLt] at hElOk
          have hP1 := si_loopEdgesPure_pres hElOk
          have hEd1Cap : st1.edges.length ≤ caps.capEdges := by
            obtain ⟨_, _, _, _, hA, _⟩ := sep_iff.mp
              (sep_cast (by sep_perm!) hm2 :
                (StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆ _) m2)
            exact hA.1
          dsimp only [stepImpOkRc]
          sym => fsteps_nogrp; ftactic =>
          exact ⟨st1, by rw [hStLpDef]; exact hElOk,
            hP1.1.trans hPres.1, hP1.2.1.trans hPres.2.1, hP1.2.2.1.trans hPres.2.2.1,
            hP1.2.2.2.1.trans hPres.2.2.2.1, hP1.2.2.2.2.1.trans hPres.2.2.2.2.1,
            Nat.le_trans hPres.2.2.2.2.2.1 hP1.2.2.2.2.2, hEd1Cap, sep_cast (by sep_perm!) hm2⟩
        · intro hElC m2 hm2
          rw [hLpNat, si_ent_getD hLpLt] at hElC
          dsimp only [stepImpErrCapRc]
          sym => fsteps_nogrp; ftactic =>
          exact hElCap hIsEl hElC m2
            (si_scene_fe_abort_surf_raw_edges hOutNe hLtF hCapE hPtrE hWrapE
            hCapF hPtrF hWrapF (sep_cast (by sep_perm!) hm2))
        · intro hElS m2 hm2
          rw [hLpNat, si_ent_getD hLpLt] at hElS
          dsimp only [stepImpErrSyntaxRc]
          sym => fsteps_nogrp; ftactic =>
          exact hElSyn hIsEl hElS m2
            (si_scene_fe_abort_surf_raw_edges hOutNe hLtF hCapE hPtrE hWrapE
            hCapF hPtrF hWrapF (sep_cast (by sep_perm!) hm2))
      · ftactic =>
        have hNeEl : (ents[lpI]'hLpLt).kind ≠ stepImpKEdgeLoop := by
          intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 14); rw [h]; rfl
        have hStOk : stLpRes = .ok stL := by simp [stLpRes, beq_eq_false_iff_ne.mpr hNeEl]
        exact ⟨stL, hStOk, hPres.1, hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1,
          hPres.2.2.2.2.2.1, hPres.2.2.2.2.2.2, hml⟩

/-- Helper parsing `FACE_BOUND`/`FACE_OUTER_BOUND` loop ref + dispatching to `wp_face_bnd_step`. -/
private theorem wp_face_parse_bound {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {J : Cont [i64, i64, i64]}
    {idxPtr bufPtr entsPtr outPtr rfBBv nb1Bv dn : BitVec 64}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {st stL : StepImpSceneOutModel} {surf : StepImpSurfModel}
    {biE pAftB : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {h0 h0b h1 h2 h3 h4 h5 h6 : Ty.bool = i64.mask}
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hLoopEdges : Γ.Has "brep_stepimp_extract_loop_edges" brepStepimpExtractLoopEdgesSpec)
    (hOutNe : outPtr ≠ 0#64) (hMax : raw.length ≤ stepImpMaxLen)
    (hLtF : st.faces.length < caps.capFaces)
    (hCapE : caps.capEdges ≤ stepImpMaxOut) (hPtrE : caps.capEdges > 0 → ptrs.edgesPtr ≠ 0#64)
    (hWrapE : ptrs.edgesPtr.toNat + caps.capEdges * 160 < 2 ^ 64)
    (hCapF : caps.capFaces ≤ stepImpMaxOut) (hPtrF : caps.capFaces > 0 → ptrs.facesPtr ≠ 0#64)
    (hWrapF : ptrs.facesPtr.toNat + caps.capFaces * 128 < 2 ^ 64)
    (hPres : stL.verts = st.verts ∧ stL.faces = st.faces ∧ stL.shells = st.shells ∧
             stL.solids = st.solids ∧ stL.xforms = st.xforms ∧
             st.edges.length ≤ stL.edges.length ∧ stL.edges.length ≤ caps.capEdges)
    (hBiLt : biE < ents.length) (hBHi : (rfBBv >>> 32#64).toNat = pAftB)
    (hPaLe : pAftB ≤ raw.length)
    (hml : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
            StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
            StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
            region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
              ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
            cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
            cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
            StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
            cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
            SceneRestFE outPtr ptrs caps st ⋆ R) ml)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hRefFail : (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
      none →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hFindFail : ∀ lpId lpEn,
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = none →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hElCap : ∀ lpId lpEn lpI (hLpLt : lpI < ents.length),
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = some lpI →
      (ents[lpI]'hLpLt).kind = stepImpKEdgeLoop →
      stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (5, ()) m')
    (hElSyn : ∀ lpId lpEn lpI (hLpLt : lpI < ents.length),
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = some lpI →
      (ents[lpI]'hLpLt).kind = stepImpKEdgeLoop →
      stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL = .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hWsFail : ∀ lpId lpEn lpI (hLpLt : lpI < ents.length) st1,
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = some lpI →
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      (match stepImpSkipWs raw pAftB with
       | none => True
       | some pNext => pNext ≥ raw.length ∨
           (stepImpByteAt raw pNext ≠ 44 ∧ stepImpByteAt raw pNext ≠ 41)) →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' → Q (6, ()) m')
    (hNextComma : ∀ lpId lpEn lpI (hLpLt : lpI < ents.length) st1 pNext m',
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = some lpI →
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
      st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
      st.edges.length ≤ st1.edges.length ∧ st1.edges.length ≤ caps.capEdges →
      stepImpSkipWs raw pAftB = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 44 →
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R) m' →
      J (nb1Bv, BitVec.ofNat 64 pNext + 1#64, dn, ()) m')
    (hNextClose : ∀ lpId lpEn lpI (hLpLt : lpI < ents.length) st1 pNext m',
      (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) =
        some (lpId, lpEn) →
      stepImpFindEntity ents lpId = some lpI →
      (if (ents[lpI]'hLpLt).kind == stepImpKEdgeLoop then
         stepImpExtractLoopEdgesPure raw ents caps (ents[lpI]'hLpLt) stL
       else .ok stL) = .ok st1 →
      st1.verts = st.verts ∧ st1.faces = st.faces ∧ st1.shells = st.shells ∧
      st1.solids = st.solids ∧ st1.xforms = st.xforms ∧
      st.edges.length ≤ st1.edges.length ∧ st1.edges.length ≤ caps.capEdges →
      stepImpSkipWs raw pAftB = some pNext → pNext < raw.length →
      stepImpByteAt raw pNext = 41 →
      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st1.edges.length) ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st1.edges caps.capEdges ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
       SceneRestFE outPtr ptrs caps st ⋆ R) m' →
      J (nb1Bv, BitVec.ofNat 64 pNext, 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
        (Arg.var (BitVec.ofNat 64 biE), Arg.imm 16, ())) fun bm =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var entsPtr, Arg.var bm.1,
        ())) fun be =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var be.1, Arg.imm 8, ())) fun bp =>
      Expr.load i32 (Arg.var bp.1) fun bLd =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var bLd, ())) fun bZ =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var bZ.1, ()) fun fb =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var fb.1, ()) fun rfLp =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h0)
        (Arg.var rfLp.1, Arg.imm 0, ())) fun cR =>
      Expr.jnz (Arg.var cR.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
          (Arg.var rfLp.1, Arg.imm 0xFFFFFFFF#64, ())) fun lpIdBv =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_find_entity"
          (Arg.var entsPtr, Arg.var (BitVec.ofNat 64 ents.length), Arg.var lpIdBv.1, ()) fun lpI =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h0b)
          (Arg.var lpI.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cL =>
        Expr.jnz (Arg.var cL.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var rfBBv, Arg.imm 32,
                ())) fun pA =>
              Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var pA.1, ()) fun pW =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
                (Arg.var pW.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cW1 =>
              Expr.jnz (Arg.var cW1.1) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
                  (Arg.var pW.1, Arg.var (BitVec.ofNat 64 raw.length), ())) fun cW2 =>
                Expr.jnz (Arg.var cW2.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.group (sig := [[i64, i64]])
                    (fun _ => Blocks.cons (fun pr =>
                      Expr.jump J (Arg.var nb1Bv, Arg.var pr.1, Arg.var pr.2.1, ())) Blocks.nil)
                    fun Js =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr,
                      Arg.var pW.1, ())) fun pa =>
                    Expr.load i8 (Arg.var pa.1) fun b1 =>
                    Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b1, ())) fun b1z =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                      (Arg.var b1z.1, Arg.imm 44, ())) fun c44 =>
                    Expr.jnz (Arg.var c44.1)
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var pW.1,
                        Arg.imm 1, ())) fun pW1 =>
                       Expr.jump Js.1 (Arg.var pW1.1, Arg.var dn, ()))
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var bufPtr,
                        Arg.var pW.1, ())) fun pb =>
                       Expr.load i8 (Arg.var pb.1) fun b2 =>
                       Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var b2,
                         ())) fun b2z =>
                       Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                         (Arg.var b2z.1, Arg.imm 41, ())) fun c41 =>
                       Expr.jnz (Arg.var c41.1) (Expr.jump Js.1 (Arg.var pW.1, Arg.imm 1, ()))
                         (Expr.ret (Arg.imm 6, ())))))) Blocks.nil)
            fun Jl =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var lpI.1, Arg.imm 16,
              ())) fun lm =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var entsPtr, Arg.var lm.1,
              ())) fun le =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var le.1, Arg.imm 4,
              ())) fun lk =>
            Expr.load i32 (Arg.var lk.1) fun lkLd =>
            Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.eq i32 Ty.bool h5)
              (Arg.var lkLd, Arg.imm 14, ())) fun cEl =>
            Expr.jnz (Arg.var cEl.1)
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_extract_loop_edges"
                (Arg.var idxPtr, Arg.var lpI.1, Arg.var outPtr, ()) fun rc =>
               Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h6)
                 (Arg.var rc.1, Arg.imm 1, ())) fun cRc =>
               Expr.jnz (Arg.var cRc.1) (Expr.ret (Arg.var rc.1, ())) (Expr.jump Jl.1 ()))
              (Expr.jump Jl.1 ())))) ml := by
  have hIdxL := stepImpIdxRo_props (sep_cast (by sep_perm!) hml :
    ((region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
      StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64) surf ⋆
      StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
      region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
        ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
      cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
      cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
      StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
      SceneRestFE outPtr ptrs caps st) ⋆ R) ml) hRo
  rcases hIdxL with ⟨_, _, _, _, hEntMax, _, _, _, _, hBufL, hEntsL, hSl⟩
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  have hBiFld := si_ent_load_field hEntsL hBiLt
  have hBiInfo := hEntsL.2 biE hBiLt
  have hBiSl := hSl biE hBiLt
  sym => fstep; fstep; fstep; ftactic =>
  apply wp_load_ro32 hBiFld.2.2.1
  have hBiPoNat : (BitVec.setWidth 64
      (BitVec.ofNat 32 (ents[biE]'hBiLt).payloadOff)).toNat =
      (ents[biE]'hBiLt).payloadOff := by
    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBiInfo.2.2.1]
  have hBiPoNe := si_bv64_ne_err (by rw [hBiPoNat]; omega) hMax
  sym => fstep; ftactic =>
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufL
    (posBv := BitVec.setWidth 64 (BitVec.ofNat 32 (ents[biE]'hBiLt).payloadOff))
    (Or.inr (by rw [hBiPoNat]; omega))
  rw [ite_eq_right hBiPoNe, hBiPoNat]
  have hFbB : ∀ p, stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff = some p → p ≤ raw.length :=
    fun _ h => (si_skipOpenName_bounds (by omega) h).2
  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufL
    (posBv := stepImpOptOffBv (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff))
    (by cases h : stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff with
        | none => left; rfl
        | some q =>
          right; dsimp only [stepImpOptOffBv]
          rw [si_bv64_ofNat_toNat (by have := hFbB q h; omega)]; exact hFbB q h)
  have hLpStep :
      (if stepImpOptOffBv (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff) =
        stepImpErr then 0#64
       else stepImpOptRefBv (stepImpParseRef raw
         (stepImpOptOffBv (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff)).toNat)) =
      stepImpOptRefBv (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>=
        stepImpParseRef raw) := by
    cases h : stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff with
    | none => simp [stepImpOptOffBv, stepImpOptRefBv]
    | some q =>
      have hq := hFbB q h
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  rw [hLpStep]
  cases hRfLp : (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>= stepImpParseRef raw) with
  | none =>
    dsimp only [stepImpOptRefBv]
    sym => fsteps_nogrp; ftactic =>
    exact hRefFail hRfLp ml
      (si_scene_fe_abort_surf hOutNe hLtF hCapE hPtrE hWrapE hCapF hPtrF hWrapF hml)
  | some prLp =>
    rcases prLp with ⟨lpId, lpEn⟩
    dsimp only [stepImpOptRefBv]
    have hLpb : 1 ≤ lpId ∧ lpId < 2 ^ 32 := by
      cases hS : stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff with
      | none => simp [hS] at hRfLp
      | some q =>
        simp only [hS] at hRfLp
        have hb := si_parseRef_bounds (hFbB q hS) hRfLp; exact ⟨hb.1, hb.2.1⟩
    have hLpRNe := si_optRef_ne_zero (en := lpEn) hLpb.1 hLpb.2
    have hLpLo := si_bv64_pack32_lo (en := lpEn) hLpb.2
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_stepimp_find_entity hFind hNEq hEntsL
    dsimp only [Arg.val]; rw [hLpLo]
    cases hLpI : stepImpFindEntity ents lpId with
    | none =>
      dsimp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      exact hFindFail lpId lpEn hRfLp hLpI ml
        (si_scene_fe_abort_surf hOutNe hLtF hCapE hPtrE hWrapE hCapF hPtrF hWrapF hml)
    | some lpI =>
      dsimp only [stepImpOptOffBv]
      have hLpLt := si_findEntity_lt hLpI
      have hLpIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hLpLt)
        (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
      sym => fsteps_nogrp; ftactic =>
      exact wp_face_bnd_step hSkipWs hLoopEdges hOutNe hMax hLtF hCapE hPtrE hWrapE
        hCapF hPtrF hWrapF hPres hLpLt hBHi hPaLe hml hRo
        (hElCap lpId lpEn lpI hLpLt hRfLp hLpI)
        (hElSyn lpId lpEn lpI hLpLt hRfLp hLpI)
        (fun st1 => hWsFail lpId lpEn lpI hLpLt st1 hRfLp hLpI)
        (fun st1 pNext m' => hNextComma lpId lpEn lpI hLpLt st1 pNext m' hRfLp hLpI)
        (fun st1 pNext m' => hNextClose lpId lpEn lpI hLpLt st1 pNext m' hRfLp hLpI)

/-- 25. `brep_stepimp_extract_face_wp` -/
public theorem brep_stepimp_extract_face_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hSkipParens : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hSurf : Γ.Has "brep_stepimp_parse_surface" brepStepimpParseSurfaceSpec)
    (hLoopEdges : Γ.Has "brep_stepimp_extract_loop_edges" brepStepimpExtractLoopEdgesSpec) :
    ∀ xs m Q X, brepStepimpExtractFaceSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_face.body xs m Q X := by
  dsimp [brep_stepimp_extract_face]
  rintro ⟨idxPtr, afBv, shBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_face_body
  have hIdxP := stepImpIdxRo_props hm hRo
  rcases hIdxP with ⟨_, _, _, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hSc := si_scene_load_props hm
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  apply wp_load_ro64 hL0
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL8
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL16
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hL24
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepimp_find_entity hFind hNEq hEntsM
  dsimp only [Arg.val]
  cases hAfI : stepImpFindEntity ents afBv.toNat with
  | none =>
    dsimp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    unfold stepImpExtractFacePure at hPost; simp only [hAfI] at hPost
    exact hPost m (si_scene_to_raw_frame hm)
  | some afI =>
    dsimp only [stepImpOptOffBv]
    have hAfLt := si_findEntity_lt hAfI
    have hAfNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hAfLt)
      (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
    have hAfFld := si_ent_load_field hEntsM hAfLt
    have hAfInfo := hEntsM.2 afI hAfLt
    have hAfSl := hSl afI hAfLt
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_ro32 hAfFld.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNeK : (ents[afI]'hAfLt).kind ≠ stepImpKAdvancedFace := by
          intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = _); rw [h]; rfl
        unfold stepImpExtractFacePure at hPost
        simp only [hAfI, si_ent_getD hAfLt, bne_iff_ne, eq_true hNeK, ↓reduceIte] at hPost
        exact hPost m (si_scene_to_raw_frame hm)
      · ftactic =>
        have hEqK : (ents[afI]'hAfLt).kind = stepImpKAdvancedFace := by
          have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = _)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAfInfo.2.1] at h; exact h
        apply wp_load_ro64 hSc.lNFaces
        sym => fsteps_nogrp; ftactic =>
        apply wp_load_ro64 hSc.lCapFaces
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hGe : st.faces.length ≥ caps.capFaces := by
              have hc : caps.capFaces % 2 ^ 64 ≤ st.faces.length % 2 ^ 64 := by assumption
              have hC := hSc.hCapFaces; have hL := hSc.hFacesLe; unfold stepImpMaxOut at hC; omega
            unfold stepImpExtractFacePure at hPost
            simp only [hAfI, si_ent_getD hAfLt, hEqK, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, hGe] at hPost
            exact hPost m (si_scene_to_raw_frame hm)
          · ftactic =>
            have hLtF : st.faces.length < caps.capFaces := by
              have hc : ¬ caps.capFaces % 2 ^ 64 ≤ st.faces.length % 2 ^ 64 := by assumption
              have hC := hSc.hCapFaces; have hL := hSc.hFacesLe; unfold stepImpMaxOut at hC; omega
            apply wp_load_ro32 hAfFld.2.2.1
            have hAfPoEq : BitVec.setWidth 64
                (BitVec.ofNat 32 (ents[afI]'hAfLt).payloadOff) =
                BitVec.ofNat 64 (ents[afI]'hAfLt).payloadOff := by
              apply BitVec.eq_of_toNat_eq
              rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hAfInfo.2.2.1, Nat.mod_eq_of_lt (by omega)]
            sym => fsteps_nogrp; ftactic =>
            rw [hAfPoEq]; dsimp only
            apply wp_face_header hSkipName hSkipParens hSkipWs hMatch hParseRef hParseBool
              hMax (by omega) hBufM
            · intro hHdrN
              rw [si_face_hdr_none hAfI hAfLt hEqK hLtF hHdrN] at hPost
              exact hPost m (si_scene_to_raw_frame hm)
            · intro p0 surfId ss rfSurfBv biBv hHdrS hp0Lt hSLo hBSs
              dsimp only
              rw [si_face_hdr_some hAfI hAfLt hEqK hLtF hHdrS] at hPost
              apply wp_load_ro64 hSc.lFacesPtr
              sym => fsteps_nogrp; ftactic =>
              have hSlot := si_slot_ptr_ok hLtF hSc.hFacesPtr hSc.hFacesWrap (by decide)
              dsimp only at hSlot
              have hSurfPtrNe : ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                24#64 ≠ 0#64 :=
                si_ptr_add_ne_zero (by decide) (by omega)
              have hSurfWrap : (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                24#64).toNat + 104 < 2 ^ 64 := by
                rw [BitVec.toNat_add, hSlot.2.1, si_bv64_ofNat_toNat (by decide),
                  Nat.mod_eq_of_lt (by omega)]
                omega
              have hmPop := si_scene_fe_pop hLtF hm
              dsimp only at hmPop
              have hRoPop : ∀ mR',
                  (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                   cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                   cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                   cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
                   StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
                   cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                   StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                   region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                     ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                   SceneRestFE outPtr ptrs caps st ⋆ R) mR' →
                  StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR' :=
                fun mR' hR' => si_ro_lift_idx
                  (P := region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
                        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
                        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                        StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                        region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                          ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                        SceneRestFE outPtr ptrs caps st)
                  hRo mR' (sep_cast (by sep_perm!) hR')
              have hSlotSurfEq : ptrs.facesPtr +
                BitVec.ofNat 64 st.faces.length * (128 : BitVec 64) + 24#64 =
                  ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64 := by
                rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hSlot.2.2.2]
              apply wp_call_stepimp_parse_surface hSurf hSurfPtrNe hSurfWrap
                (eidBv := rfSurfBv &&& 0xFFFFFFFF#64)
                (outPtr := ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) + 24#64)
                hmPop hRoPop rfl rfl (by dsimp only [Arg.val]; exact hSlotSurfEq)
              · intro hSurfN m1 hm1
                rw [hSLo] at hSurfN
                dsimp only [stepImpErrSyntaxRc]
                sym => fsteps_nogrp; ftactic =>
                rw [hSurfN] at hPost
                exact hPost m1
                  (si_scene_fe_abort_reg_surf hSc.hOutNe hLtF hSc.hCapEdges hSc.hEdgesPtr
                  hSc.hEdgesWrap hSc.hCapFaces hSc.hFacesPtr hSc.hFacesWrap hm1)
              · intro surf hSurfS m1 hm1
                rw [hSLo] at hSurfS; rw [hSurfS] at hPost
                dsimp only [stepImpOkRc]
                have hm1' : (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                    StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                      24#64) surf ⋆
                    StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                    region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                      ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                    cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                    cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
                    StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
                    cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                    SceneRestFE outPtr ptrs caps st ⋆ R) m1 := sep_cast (by sep_perm!) hm1
                clear hm1
                have hp0Nat := si_bv64_ofNat_toNat (n := p0) (by omega)
                have hp01Nat : (BitVec.ofNat 64 p0 + (1 : BitVec 64)).toNat = p0 + 1 := by
                  rw [BitVec.toNat_add, hp0Nat]; simp; omega
                sym => fsteps_nogrp; ftactic =>
                floop_inv
                  (inv := fun (nb, bp, dn, ()) ml =>
                    ∃ (stL : StepImpSceneOutModel) (fuel : Nat),
                      (region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                       StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                         24#64) surf ⋆
                       StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                       region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                         ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                       cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
                       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
                       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                       SceneRestFE outPtr ptrs caps st ⋆ R) ml ∧
                      stL.verts = st.verts ∧ stL.faces = st.faces ∧ stL.shells = st.shells ∧
                      stL.solids = st.solids ∧ stL.xforms = st.xforms ∧
                      st.edges.length ≤ stL.edges.length ∧ stL.edges.length ≤ caps.capEdges ∧
                      bp.toNat ≤ raw.length ∧ nb.toNat ≤ bp.toNat ∧ (dn = 0 ∨ dn = 1) ∧
                      (dn = 0 → raw.length - bp.toNat + 1 ≤ fuel ∧
                        stepImpExtractBoundsFuel raw ents caps (raw.length - (p0 + 1) + 1) (p0 +
                          1) 0 st =
                          stepImpExtractBoundsFuel raw ents caps fuel bp.toNat nb.toNat stL) ∧
                      (dn = 1 →
                        stepImpExtractBoundsFuel raw ents caps (raw.length - (p0 + 1) + 1) (p0 +
                          1) 0 st =
                          .ok (nb.toNat, stL)))
                  (μ := fun (_, bp, dn, ()) => (raw.length - bp.toNat) * 2 +
                    (if dn = 0 then 1 else 0))
                · fjump
                  refine ⟨st, raw.length - (p0 + 1) + 1, hm1', rfl, rfl, rfl, rfl, rfl,
                    Nat.le_refl _, hSc.hEdgesLe, by rw [hp01Nat]; omega, by simp, Or.inl rfl,
                    fun _ => ⟨by rw [hp01Nat]; exact Nat.le_refl _, by rw [hp01Nat]; rfl⟩,
                    fun h => absurd h (by decide)⟩
                · rename_i ml hMeas stL fuel hml hV hFa hSh hSo hXf hEdGe hEdLe hBpLe hNbLe hDn hE0
                    hE1
                  have hIdxL := stepImpIdxRo_props (sep_cast (by sep_perm!) hml :
                    ((region (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128)) 24 ⋆
                      StepImpSurfAt (ptrs.facesPtr + BitVec.ofNat 64 (st.faces.length * 128) +
                        24#64) surf ⋆
                      StepImpRecList 128 StepImpFaceAt ptrs.facesPtr st.faces ⋆
                      region (ptrs.facesPtr + BitVec.ofNat 64 ((st.faces.length + 1) * 128))
                        ((caps.capFaces - (st.faces.length + 1)) * 128) ⋆
                      cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                      cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                      cell64 (outPtr + 40#64) (BitVec.ofNat 64 stL.edges.length) ⋆
                      StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr stL.edges caps.capEdges ⋆
                      cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                      SceneRestFE outPtr ptrs caps st) ⋆ R) ml) hRo
                  rcases hIdxL with ⟨_, _, _, _, _, _, _, _, _, hBufL, hEntsL, _⟩
                  sym =>
                    fstep; fstep
                    · ftactic =>
                      have hd0 : dn = 0 := by assumption
                      obtain ⟨hFuelGe, hResEq⟩ := hE0 hd0
                      cases fuel with
                      | zero => omega
                      | succ fuel' =>
                        have hBpNe := si_bv64_ne_err hBpLe hMax
                        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufL (posBv :=
                          bp) (Or.inr hBpLe)
                        rw [ite_eq_right hBpNe]
                        cases hRfB : stepImpParseRef raw bp.toNat with
                        | none =>
                          dsimp only [stepImpOptRefBv]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hResEq, stepImpExtractBoundsFuel.eq_2] at hPost
                          simp only [hRfB] at hPost
                          exact hPost ml (si_scene_fe_abort_surf hSc.hOutNe hLtF hSc.hCapEdges
                            hSc.hEdgesPtr hSc.hEdgesWrap hSc.hCapFaces hSc.hFacesPtr hSc.hFacesWrap
                              hml)
                        | some prB =>
                          rcases prB with ⟨bId, pAftB⟩
                          dsimp only [stepImpOptRefBv]
                          have hBb := si_parseRef_bounds hBpLe hRfB
                          have hBNe := si_optRef_ne_zero (en := pAftB) hBb.1 hBb.2.1
                          have hBLo := si_bv64_pack32_lo (en := pAftB) hBb.2.1
                          have hBHi := si_bv64_pack32_shr (en := pAftB) (id := bId)
                            (by unfold stepImpMaxLen at hMax; omega) hBb.2.1
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_stepimp_find_entity hFind hNEq hEntsL
                          dsimp only [Arg.val]
                          rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hBLo]
                          cases hBiE : stepImpFindEntity ents bId with
                          | none =>
                            dsimp only [stepImpOptOffBv, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hResEq, stepImpExtractBoundsFuel.eq_2] at hPost
                            simp only [hRfB, hBiE] at hPost
                            exact hPost ml (si_scene_fe_abort_surf hSc.hOutNe hLtF hSc.hCapEdges
                              hSc.hEdgesPtr hSc.hEdgesWrap hSc.hCapFaces hSc.hFacesPtr
                                hSc.hFacesWrap hml)
                          | some biE =>
                            dsimp only [stepImpOptOffBv]
                            have hBiLt := si_findEntity_lt hBiE
                            have hBiNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hBiLt)
                              (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                            have hBiFld := si_ent_load_field hEntsL hBiLt
                            have hBiInfo := hEntsL.2 biE hBiLt
                            have hBiSl := hSl biE hBiLt
                            sym => fsteps_nogrp; ftactic =>
                            -- `if (kind != 15 && kind != 16) return 6;` is an `Expr.group (sig :=
                            -- [[]])`
                            apply wp_join_group (ts := [])
                              (P := fun () mK => mK = ml ∧
                                ((ents[biE]'hBiLt).kind = stepImpKFaceOuterBound ∨
                                 (ents[biE]'hBiLt).kind = stepImpKFaceBound))
                            · rintro _ ⟨⟩ mK ⟨hmK, hKindOk⟩
                              rw [hmK]
                              have hKindF : ((ents[biE]'hBiLt).kind != stepImpKFaceOuterBound &&
                                  (ents[biE]'hBiLt).kind != stepImpKFaceBound) = false := by
                                rcases hKindOk with hk | hk <;> simp [hk]
                              have hNb1Nat : (nb + 1#64).toNat = nb.toNat + 1 := by
                                rw [BitVec.toNat_add]; simp; omega
                              have hAtBi :
                                  stepImpExtractBoundsFuel raw ents caps (raw.length - (p0 + 1) +
                                    1) (p0 + 1) 0 st =
                                  (match (stepImpSkipOpenName raw (ents[biE]'hBiLt).payloadOff >>=
                                    stepImpParseRef raw) with
                                   | none => .errSyntax
                                   | some (lpId, _) =>
                                     match stepImpFindEntity ents lpId with
                                     | none => .errSyntax
                                     | some lpI =>
                                       let lpE := ents.getD lpI default
                                       let stRes :=
                                         if lpE.kind == stepImpKEdgeLoop then
                                           stepImpExtractLoopEdgesPure raw ents caps lpE stL
                                         else .ok stL
                                       match stRes with
                                       | .errCap => .errCap
                                       | .errSyntax => .errSyntax
                                       | .ok st' =>
                                         match stepImpSkipWs raw pAftB with
                                         | none => .errSyntax
                                         | some pNext =>
                                           if pNext ≥ raw.length then .errSyntax
                                           else if stepImpByteAt raw pNext == 44 then
                                             stepImpExtractBoundsFuel raw ents caps fuel' (pNext +
                                               1) (nb.toNat + 1) st'
                                           else if stepImpByteAt raw pNext == 41 then .ok
                                             (nb.toNat + 1, st')
                                           else .errSyntax) := by
                                rw [hResEq, stepImpExtractBoundsFuel.eq_2]
                                dsimp only; rw [hRfB]; dsimp only; rw [hBiE]; dsimp only
                                rw [si_ent_getD hBiLt, hKindF]
                                simp only [Bool.false_eq_true, ↓reduceIte]; rfl
                              sym => fstep; ftactic =>
                              apply wp_face_parse_bound hFind hSkipName hParseRef hSkipWs hLoopEdges
                                hSc.hOutNe hMax hLtF hSc.hCapEdges hSc.hEdgesPtr hSc.hEdgesWrap
                                hSc.hCapFaces hSc.hFacesPtr hSc.hFacesWrap
                                ⟨hV, hFa, hSh, hSo, hXf, hEdGe, hEdLe⟩ hBiLt hBHi hBb.2.2.2 hml hRo
                              · intro hRfN m' hm'
                                rw [hAtBi, hRfN] at hPost; exact hPost m' hm'
                              · intro lpId lpEn hRfS hLpN m' hm'
                                rw [hAtBi, hRfS] at hPost; dsimp only at hPost
                                rw [hLpN] at hPost; exact hPost m' hm'
                              · intro lpId lpEn lpI hLpLt hRfS hLpS hIsEl hElC m' hm'
                                rw [hAtBi, hRfS] at hPost; dsimp only at hPost
                                rw [hLpS] at hPost; dsimp only at hPost
                                rw [si_ent_getD hLpLt] at hPost
                                simp only [hIsEl, beq_self_eq_true, ↓reduceIte, hElC] at hPost
                                exact hPost m' hm'
                              · intro lpId lpEn lpI hLpLt hRfS hLpS hIsEl hElS m' hm'
                                rw [hAtBi, hRfS] at hPost; dsimp only at hPost
                                rw [hLpS] at hPost; dsimp only at hPost
                                rw [si_ent_getD hLpLt] at hPost
                                simp only [hIsEl, beq_self_eq_true, ↓reduceIte, hElS] at hPost
                                exact hPost m' hm'
                              · intro lpId lpEn lpI hLpLt st1 hRfS hLpS hLpOk hBad m' hm'
                                rw [hAtBi, hRfS] at hPost; dsimp only at hPost
                                rw [hLpS] at hPost; dsimp only at hPost
                                rw [si_ent_getD hLpLt, hLpOk] at hPost; dsimp only at hPost
                                cases hW : stepImpSkipWs raw pAftB with
                                | none => rw [hW] at hPost; exact hPost m' hm'
                                | some pN =>
                                  rw [hW] at hBad; rw [hW] at hPost; dsimp only at hPost
                                  rcases hBad with hGeL | ⟨hN44, hN41⟩
                                  · simp only [hGeL, ↓reduceIte] at hPost; exact hPost m' hm'
                                  · simp only [beq_eq_false_iff_ne.mpr hN44,
                                      beq_eq_false_iff_ne.mpr hN41,
                                      Bool.false_eq_true, ↓reduceIte] at hPost
                                    by_cases hG : pN ≥ raw.length
                                    · simp only [hG, ↓reduceIte] at hPost; exact hPost m' hm'
                                    · simp only [hG, ↓reduceIte] at hPost; exact hPost m' hm'
                              · intro lpId lpEn lpI hLpLt st1 pNext m' hRfS hLpS hLpOk hP1 hWn hLtL
                                  h44 hm'
                                have hWnb := si_skipWs_bounds hBb.2.2.2 hWn
                                have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                                have hP1Nat : (BitVec.ofNat 64 pNext + 1#64).toNat = pNext + 1 := by
                                  rw [BitVec.toNat_add, hWnNat]; simp; omega
                                apply hMeas (nb + 1#64, BitVec.ofNat 64 pNext + 1#64, dn, ()) m'
                                · dsimp only; simp only [hd0, ↓reduceIte, hP1Nat]; omega
                                · exact ⟨st1, fuel', hm', hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1,
                                    hP1.2.2.2.2.1, hP1.2.2.2.2.2.1, hP1.2.2.2.2.2.2,
                                    by rw [hP1Nat]; omega, by rw [hNb1Nat, hP1Nat]; omega,
                                      Or.inl hd0,
                                    fun _ => ⟨by rw [hP1Nat]; omega, by
                                      rw [hAtBi, hRfS]; dsimp only; rw [hLpS]; dsimp only
                                      rw [si_ent_getD hLpLt, hLpOk]; dsimp only
                                      simp only [hWn, show ¬ (pNext ≥ raw.length) by omega,
                                        ↓reduceIte,
                                        h44, beq_self_eq_true, hP1Nat, hNb1Nat]⟩,
                                    fun h => absurd (hd0.symm.trans h) (by decide)⟩
                              · intro lpId lpEn lpI hLpLt st1 pNext m' hRfS hLpS hLpOk hP1 hWn hLtL
                                  h41 hm'
                                have hWnb := si_skipWs_bounds hBb.2.2.2 hWn
                                have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                                have h1Ne0 : (1#64 : BitVec 64) ≠ 0 := by decide
                                apply hMeas (nb + 1#64, BitVec.ofNat 64 pNext, 1#64, ()) m'
                                · dsimp only; simp only [hd0, h1Ne0, ↓reduceIte, hWnNat]; omega
                                · exact ⟨st1, fuel', hm', hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1,
                                    hP1.2.2.2.2.1, hP1.2.2.2.2.2.1, hP1.2.2.2.2.2.2,
                                    by rw [hWnNat]; omega, by rw [hNb1Nat, hWnNat]; omega,
                                      Or.inr rfl,
                                    fun h => absurd h h1Ne0, fun _ => by
                                      rw [hAtBi, hRfS]; dsimp only; rw [hLpS]; dsimp only
                                      rw [si_ent_getD hLpLt, hLpOk]; dsimp only
                                      simp only [hWn, show ¬ (pNext ≥ raw.length) by omega,
                                        ↓reduceIte,
                                        h41, show (41 == 44) = false by decide, Bool.false_eq_true,
                                        beq_self_eq_true, hNb1Nat]⟩
                            · intro Jk hJk
                              sym => fstep; fstep; fstep; ftactic =>
                              apply wp_load_ro32 hBiFld.2.1
                              sym =>
                                fstep; fstep
                                · ftactic =>
                                  have hNe15 : (ents[biE]'hBiLt).kind ≠ stepImpKFaceOuterBound := by
                                    intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 15)
                                    rw [h]; rfl
                                  sym => fstep; fstep; fstep; ftactic =>
                                  apply wp_load_ro32 hBiFld.2.1
                                  sym =>
                                    fstep; fstep
                                    · ftactic =>
                                      have hNe16 : (ents[biE]'hBiLt).kind ≠ stepImpKFaceBound := by
                                        intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 16)
                                        rw [h]; rfl
                                      have hBadK :
                                        ((ents[biE]'hBiLt).kind != stepImpKFaceOuterBound &&
                                          (ents[biE]'hBiLt).kind != stepImpKFaceBound) = true := by
                                        simp [hNe15, hNe16]
                                      rw [hResEq, stepImpExtractBoundsFuel.eq_2] at hPost
                                      dsimp only at hPost; rw [hRfB] at hPost; dsimp only at hPost
                                      rw [hBiE] at hPost; dsimp only at hPost
                                      rw [si_ent_getD hBiLt, hBadK] at hPost
                                      simp only [↓reduceIte] at hPost
                                      sym => fstep; ftactic =>
                                      exact hPost ml
                                        (si_scene_fe_abort_surf hSc.hOutNe hLtF hSc.hCapEdges
                                        hSc.hEdgesPtr hSc.hEdgesWrap hSc.hCapFaces hSc.hFacesPtr
                                          hSc.hFacesWrap hml)
                                    · ftactic =>
                                      have hEq16 : (ents[biE]'hBiLt).kind = stepImpKFaceBound := by
                                        have h := congrArg BitVec.toNat
                                          (by assumption : BitVec.ofNat 32 _ = 16)
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBiInfo.2.1] at h
                                        exact h
                                      exact hJk () ml ⟨rfl, Or.inr hEq16⟩
                                · ftactic =>
                                  have hEq15 : (ents[biE]'hBiLt).kind = stepImpKFaceOuterBound := by
                                    have h := congrArg BitVec.toNat
                                      (by assumption : BitVec.ofNat 32 _ = 15)
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBiInfo.2.1] at h
                                    exact h
                                  exact hJk () ml ⟨rfl, Or.inl hEq15⟩
                    · ftactic =>
                      -- Bounds loop exit (`dn = 1`) -> commit `faces[nf]`
                      have hd1 : dn = 1 := by
                        rcases hDn with h0 | h1
                        · exfalso; exact (by assumption : dn ≠ 0) h0
                        · exact h1
                      have hOk := hE1 hd1
                      rw [hOk] at hPost
                      exact wp_face_commit hSc.hOutNe hLtF hSc.hCapFaces hSc.hFacesPtr
                        hSc.hFacesWrap
                        hSc.hCapEdges hEdGe hEdLe ⟨hV, hFa, hSh, hSo, hXf⟩ hBSs hml hPost

public theorem wp_call_stepimp_extract_face {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aAf aSh aOut : Arg Val i64} {idxPtr afBv shBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_face" brepStepimpExtractFaceSpec)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aAf.val = afBv := by rfl)
    (h3 : aSh.val = shBv := by rfl) (h4 : aOut.val = outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractFacePure raw ents caps afBv.toNat shBv.toNat st = .ok st' →
      ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractFacePure raw ents caps afBv.toNat shBv.toNat st = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractFacePure raw ents caps afBv.toNat shBv.toNat st = .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_face" (aIdx, aAf, aSh, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractFacePure raw ents caps afBv.toNat shBv.toNat st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
      (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractFaceSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractFaceSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractFaceSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

#assert_std3 brep_stepimp_extract_face_wp
#assert_std3 wp_call_stepimp_extract_face

end LeanQbe.T.Examples.BRep.Proofs
