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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneFaceShellWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportSceneShellWp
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
# FrameCalc V2.10 Tier-1 WP Proofs — Vert / Solid / Xform (`StepImportSceneVertXformSolidWp.lean`)

Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) for:
* `27a`: `brep_stepimp_extract_vert` (`VERTEX_POINT` → `out->verts`)
* `27b`: `brep_stepimp_extract_solid` (`MANIFOLD_SOLID_BREP` / `BREP_WITH_VOIDS` → `out->solids`)
* `27c`: `brep_stepimp_extract_xform` (`ITEM_DEFINED_TRANSFORMATION` → `out->xforms`)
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

/-! ## 1. Function 27a (`brep_stepimp_extract_vert_wp`) -/

private def SceneRestVert (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) : Mem 64 → Prop :=
  cell64 outPtr ptrs.vertsPtr ⋆
  cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
  cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
  cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
  cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
  cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
  cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
  cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
  cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
  cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
  cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
  cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
  cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
  cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
  cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
  cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
  StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
  StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
  StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
  StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
  StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms

private theorem si_region8_to_2u32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) :
    ∃ u0 u1 : BitVec 32, (cell (t := i32) p u0 ⋆ cell (t := i32) (p + 4#64) u1 ⋆ R) m := by
  have hs := region_split (a := p) (n1 := 4) (n2 := 4) (by decide)
  rw [hs] at h
  obtain ⟨m0, mr0, hu0, hd0, h0, hr0⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) h : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ R)) m)
  obtain ⟨u0, hc0⟩ := region_to_cell_bits (b := 4) h0
  obtain ⟨m1, mr1, hu1, hd1, h1, hr1⟩ := sep_iff.mp hr0
  obtain ⟨u1, hc1⟩ := region_to_cell_bits (b := 4) h1
  have hR : (cell (t := i32) p u0 ⋆ (cell (t := i32) (p + 4#64) u1 ⋆ R)) m :=
    sep_iff.mpr ⟨m0, mr0, hu0, hd0, hc0, sep_iff.mpr ⟨m1, mr1, hu1, hd1, hc1, hr1⟩⟩
  exact ⟨u0, u1, sep_cast (by sep_perm!) hR⟩

private theorem si_region16_to_4u32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 16 ⋆ R) m) :
    ∃ u0 u1 u2 u3 : BitVec 32,
      (cell (t := i32) p u0 ⋆ cell (t := i32) (p + 4#64) u1 ⋆
       cell (t := i32) (p + 8#64) u2 ⋆ cell (t := i32) (p + 12#64) u3 ⋆ R) m := by
  rw [region16_split_4u32] at h
  obtain ⟨m0, r0, hu0, hd0, h0, hr0⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) h :
      (region p 4 ⋆ (region (p + 4#64) 4 ⋆ (region (p + 8#64) 4 ⋆ (region (p + 12#64) 4 ⋆ R)))) m)
  obtain ⟨u0, c0⟩ := region_to_cell_bits (b := 4) h0
  obtain ⟨m1, r1, hu1, hd1, h1, hr1⟩ := sep_iff.mp hr0
  obtain ⟨u1, c1⟩ := region_to_cell_bits (b := 4) h1
  obtain ⟨m2, r2, hu2, hd2, h2, hr2⟩ := sep_iff.mp hr1
  obtain ⟨u2, c2⟩ := region_to_cell_bits (b := 4) h2
  obtain ⟨m3, r3, hu3, hd3, h3, hr3⟩ := sep_iff.mp hr2
  obtain ⟨u3, c3⟩ := region_to_cell_bits (b := 4) h3
  have hR : (cell (t := i32) p u0 ⋆ (cell (t := i32) (p + 4#64) u1 ⋆
      (cell (t := i32) (p + 8#64) u2 ⋆ (cell (t := i32) (p + 12#64) u3 ⋆ R)))) m :=
    sep_iff.mpr ⟨m0, r0, hu0, hd0, c0, sep_iff.mpr ⟨m1, r1, hu1, hd1, c1,
      sep_iff.mpr ⟨m2, r2, hu2, hd2, c2, sep_iff.mpr ⟨m3, r3, hu3, hd3, c3, hr3⟩⟩⟩⟩
  exact ⟨u0, u1, u2, u3, sep_cast (by sep_perm!) hR⟩

private theorem si_scene_vert_rejoin_raw {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.verts.length < caps.capVerts)
    (hCapV : caps.capVerts ≤ stepImpMaxOut) (hPtrV : caps.capVerts > 0 → ptrs.vertsPtr ≠ 0#64)
    (hWrapV : ptrs.vertsPtr.toNat + caps.capVerts * 32 < 2 ^ 64)
    (hm : (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) + 8#64) 24 ⋆
           (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
            StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
            region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
              ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
            cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
            SceneRestVert outPtr ptrs caps st ⋆ R)) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  have hS32 : region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 32 =
      (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
       region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) + 8#64) 24) :=
    region_split (a := ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) (n1 := 8) (n2 :=
      24) (by decide)
  obtain ⟨mV, mRest, huV, hdV, hmV, hmRest⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm :
      ((StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
        ((region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
          region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) + 8#64) 24) ⋆
         region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
           ((caps.capVerts - (st.verts.length + 1)) * 32))) ⋆
       (cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
        SceneRestVert outPtr ptrs caps st ⋆ R)) m)
  rw [← hS32] at hmV
  have hRem : (caps.capVerts - st.verts.length) * 32 =
      32 + (caps.capVerts - (st.verts.length + 1)) * 32 := by
    have : caps.capVerts - st.verts.length = 1 + (caps.capVerts - (st.verts.length + 1)) := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hOff : ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) + 32#64 =
      ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; rw [Nat.add_mul, Nat.one_mul]
  have hReg : region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32))
      ((caps.capVerts - st.verts.length) * 32) =
      (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 32 ⋆
       region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
         ((caps.capVerts - (st.verts.length + 1)) * 32)) := by
    rw [hRem, region_split (by unfold stepImpMaxOut at hCapV; omega), hOff]
  have hmVArr : StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts mV :=
    ⟨Nat.le_of_lt hLt, hCapV, hPtrV, hWrapV, by rwa [hReg]⟩
  have hComb := sep_iff.mpr ⟨mV, mRest, huV, hdV, hmVArr, hmRest⟩
  have hD : SceneRestVert outPtr ptrs caps st =
    (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
     cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
     cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
       cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
     cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
     cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
     cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
     cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
     cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
     cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
       cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
     cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
     StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
     StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
     StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
     StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
     StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) := rfl
  rw [hD] at hComb
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hComb :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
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
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) ⋆ R) m)
  exact si_scene_to_raw_frame (sep_iff.mpr ⟨mS, mR, hu, hd, ⟨hOutNe, hmS⟩, hmR⟩)

/-- 27a. `brep_stepimp_extract_vert_wp` -/
public theorem brep_stepimp_extract_vert_wp (Γ : Env)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hPt3 : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec) :
    ∀ xs m Q X, brepStepimpExtractVertSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_vert.body xs m Q X := by
  dsimp [brep_stepimp_extract_vert]
  rintro ⟨idxPtr, eidBv, poffBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_vert_body
  have hIdxP := stepImpIdxRo_props hm hRo
  rcases hIdxP with ⟨_, hBufNe, _, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hSc := si_scene_load_props hm
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lNVerts
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lCapVerts
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hGe : st.verts.length ≥ caps.capVerts := by
        have hc : caps.capVerts % 2 ^ 64 ≤ st.verts.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapVerts; have hL := hSc.hVertsLe; unfold stepImpMaxOut at hC; omega
      unfold stepImpExtractVertPure at hPost; rw [ite_eq_left hGe] at hPost
      exact hPost m (si_scene_to_raw_frame hm)
    · ftactic =>
      have hLtV : st.verts.length < caps.capVerts := by
        have hc : ¬ caps.capVerts % 2 ^ 64 ≤ st.verts.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapVerts; have hL := hSc.hVertsLe; unfold stepImpMaxOut at hC; omega
      apply wp_load_ro64 hL0
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL8
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL16
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL24
      sym => fsteps_nogrp; ftactic =>
      have hPoNe := si_bv64_ne_err hPoLe hMax
      apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := poffBv) (Or.inr hPoLe)
      rw [ite_eq_right hPoNe]
      have hSB : ∀ p, stepImpSkipOpenName raw poffBv.toNat = some p → p ≤ raw.length :=
        fun _ h => (si_skipOpenName_bounds hPoLe h).2
      apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
        (posBv := stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat))
        (by cases h : stepImpSkipOpenName raw poffBv.toNat with
            | none => left; rfl
            | some q =>
              right; dsimp only [stepImpOptOffBv]
              rw [si_bv64_ofNat_toNat (by have := hSB q h; omega)]; exact hSB q h)
      have hRefStep :
          (if stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat) = stepImpErr then 0#64
           else stepImpOptRefBv
             (stepImpParseRef raw (stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat)).toNat)) =
          stepImpOptRefBv (stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw) := by
        cases h : stepImpSkipOpenName raw poffBv.toNat with
        | none => simp [stepImpOptOffBv, stepImpOptRefBv]
        | some q =>
          have hq := hSB q h
          rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
            si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
      rw [hRefStep]
      cases hRfCp : (stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw) with
      | none =>
        dsimp only [stepImpOptRefBv]
        sym => fsteps_nogrp; ftactic =>
        unfold stepImpExtractVertPure at hPost
        rw [ite_eq_right (by omega), hRfCp] at hPost
        exact hPost m (si_scene_to_raw_frame hm)
      | some prCp =>
        rcases prCp with ⟨cpId, cpEn⟩
        dsimp only [stepImpOptRefBv]
        have hCpb : 1 ≤ cpId ∧ cpId < 2 ^ 32 := by
          cases hS : stepImpSkipOpenName raw poffBv.toNat with
          | none => simp [hS] at hRfCp
          | some q =>
            simp only [hS] at hRfCp
            have hb := si_parseRef_bounds (hSB q hS) hRfCp; exact ⟨hb.1, hb.2.1⟩
        have hCpRNe := si_optRef_ne_zero (en := cpEn) hCpb.1 hCpb.2
        have hCpLo := si_bv64_pack32_lo (en := cpEn) hCpb.2
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepimp_find_entity hFind hNEq hEntsM
        dsimp only [Arg.val]; rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hCpLo]
        cases hCpI : stepImpFindEntity ents cpId with
        | none =>
          dsimp only [stepImpOptOffBv, stepImpErr]
          sym => fsteps_nogrp; ftactic =>
          unfold stepImpExtractVertPure at hPost; rw [ite_eq_right (by omega)] at hPost
          have hE : (do
              let (cpId, _) ← stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw
              let cpI ← stepImpFindEntity ents cpId
              let cpE := ents.getD cpI default
              if cpE.kind != stepImpKCartesianPoint then none
              let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
              some ({ entityId := eidBv.toNat, cpId := cpId, pt := pt } : StepImpVertModel)) =
                none := by
            rw [hRfCp]; dsimp only [bind, Option.bind]; rw [hCpI]
          rw [hE] at hPost; exact hPost m (si_scene_to_raw_frame hm)
        | some cpI =>
          dsimp only [stepImpOptOffBv]
          have hCpLt := si_findEntity_lt hCpI
          have hCpNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hCpLt)
            (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
          have hCpFld := si_ent_load_field hEntsM hCpLt
          have hCpInfo := hEntsM.2 cpI hCpLt
          have hCpSl := hSl cpI hCpLt
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_ro32 hCpFld.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNeK : (ents[cpI]'hCpLt).kind ≠ stepImpKCartesianPoint := by
                intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 2); rw [h]; rfl
              unfold stepImpExtractVertPure at hPost; rw [ite_eq_right (by omega)] at hPost
              have hE : (do
                  let (cpId, _) ← stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw
                  let cpI ← stepImpFindEntity ents cpId
                  let cpE := ents.getD cpI default
                  if cpE.kind != stepImpKCartesianPoint then none
                  let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
                  some ({ entityId := eidBv.toNat, cpId := cpId, pt := pt } : StepImpVertModel)) =
                    none := by
                rw [hRfCp]; dsimp only [bind, Option.bind]; rw [hCpI]; dsimp only
                rw [si_ent_getD hCpLt]; simp [hNeK]
              rw [hE] at hPost; exact hPost m (si_scene_to_raw_frame hm)
            · ftactic =>
              have hEqK : (ents[cpI]'hCpLt).kind = stepImpKCartesianPoint := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 _ = 2)
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCpInfo.2.1] at h; exact h
              have hAtPt : stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st =
                  (match stepImpParsePoint3Pure raw (ents[cpI]'hCpLt).payloadOff with
                   | none => .errSyntax
                   | some pt => .ok { st with verts := st.verts ++
                       [{ entityId := eidBv.toNat, cpId := cpId, pt := pt }] }) := by
                unfold stepImpExtractVertPure; rw [ite_eq_right (by omega)]
                have hM : (do
                    let (cpId, _) ← stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw
                    let cpI ← stepImpFindEntity ents cpId
                    let cpE := ents.getD cpI default
                    if cpE.kind != stepImpKCartesianPoint then none
                    let pt ← stepImpParsePoint3Pure raw cpE.payloadOff
                    some ({ entityId := eidBv.toNat, cpId := cpId, pt := pt } : StepImpVertModel)) =
                    (stepImpParsePoint3Pure raw (ents[cpI]'hCpLt).payloadOff >>= fun pt =>
                      some ({ entityId := eidBv.toNat, cpId := cpId, pt :=
                        pt } : StepImpVertModel)) := by
                  rw [hRfCp]; dsimp only [bind, Option.bind]; rw [hCpI]; dsimp only
                  rw [si_ent_getD hCpLt, hEqK]; simp
                rw [hM]; cases stepImpParsePoint3Pure raw (ents[cpI]'hCpLt).payloadOff <;> rfl
              rw [hAtPt] at hPost
              apply wp_load_ro64 hSc.lVertsPtr
              sym => fsteps_nogrp; ftactic =>
              apply wp_load_ro32 hCpFld.2.2.1
              have hCpoNat : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (ents[cpI]'hCpLt).payloadOff)).toNat =
                  (ents[cpI]'hCpLt).payloadOff := by
                rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCpInfo.2.2.1]
              have hSlot := si_slot_ptr_ok hLtV hSc.hVertsPtr hSc.hVertsWrap (by decide)
              dsimp only at hSlot
              have hPtNe : ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) + 8#64 ≠ 0#64 :=
                si_ptr_add_ne_zero (by decide) (by omega)
              -- Pop verts[nv] into region 8 + region 24
              obtain ⟨mS, mR, hu, hd, ⟨hOutNe, hSep⟩, hmR⟩ := sep_iff.mp hm
              have hAll : (StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
                  (cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                   SceneRestVert outPtr ptrs caps st ⋆ R)) m := by
                have h1 := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩
                have hD : SceneRestVert outPtr ptrs caps st =
                  (cell64 outPtr ptrs.vertsPtr ⋆
                    cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
                   cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                     cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                   cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
                   cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
                     cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
                   cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                   cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
                     cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
                   cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
                   cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
                     cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
                   cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
                   cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
                     cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
                   cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                   StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
                   StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
                   StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
                   StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
                   StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) :=
                     rfl
                rw [hD]; exact sep_cast (by sep_perm!) h1
              obtain ⟨mV, mRest, huV, hdV, hmV, hmRest⟩ := sep_iff.mp hAll
              have hPop := recArray_pop_slot (by decide) hLtV hmV
              rw [region_split (a := ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32))
                (n1 := 8) (n2 := 24) (by decide)] at hPop
              have hmPop : (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                8#64) 24 ⋆
                  (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
                   StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                   region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                     ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                   SceneRestVert outPtr ptrs caps st ⋆ R)) m :=
                sep_cast (by sep_perm!) (sep_iff.mpr ⟨mV, mRest, huV, hdV, hPop, hmRest⟩)
              have hRoPop : ∀ mR',
                  (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
                   StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                   region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                     ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                   SceneRestVert outPtr ptrs caps st ⋆ R) mR' →
                  StepImpBufAt bufPtr raw mR' :=
                fun mR' hR' => (stepImpIdxRo_props (sep_cast (by sep_perm!) hR' :
                  ((region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
                    StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                    region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                      ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
                    cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                    SceneRestVert outPtr ptrs caps st) ⋆ R) mR') hRo).2.2.2.2.2.2.2.2.2.1
              have hMulEq : ptrs.vertsPtr + BitVec.ofNat 64 st.verts.length * (32 : BitVec 64) =
                  ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) := hSlot.2.2.2
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_stepimp_parse_point3 hPt3 hBufNe hPtNe hLenEq hMax hmPop hRoPop
                rfl rfl rfl (by dsimp only [Arg.val]; rw [hMulEq]; rfl)
              · intro hPtN m1 hm1
                dsimp only [Arg.val] at hPtN; rw [hCpoNat] at hPtN
                dsimp only [stepImpErrSyntaxRc]
                sym => fsteps_nogrp; ftactic =>
                rw [hPtN] at hPost
                exact hPost m1 (si_scene_vert_rejoin_raw hOutNe hLtV hSc.hCapVerts hSc.hVertsPtr
                  hSc.hVertsWrap hm1)
              · intro pt hPtS m1 hm1
                dsimp only [Arg.val] at hPtS; rw [hCpoNat] at hPtS
                dsimp only [stepImpOkRc]
                rcases si_region8_to_2u32
                  (sep_cast (by sep_perm!) hm1 :
                    (region (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32)) 8 ⋆
                     (StepImpVec3At (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                       8#64) pt ⋆
                      StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                      region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                        ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
                      cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                      SceneRestVert outPtr ptrs caps st ⋆ R)) m1) with ⟨u0, u1, hmC⟩
                clear hm1 hm hAll hmPop
                have hmC' : (cell (t := i32) (ptrs.vertsPtr +
                  BitVec.ofNat 64 (st.verts.length * 32)) u0 ⋆
                    cell (t := i32) (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                      4#64) u1 ⋆
                    cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
                    (StepImpVec3At (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                      8#64) pt ⋆
                     StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                     region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                       ((caps.capVerts - (st.verts.length + 1)) * 32) ⋆
                     SceneRestVert outPtr ptrs caps st ⋆ R)) m1 := sep_cast (by sep_perm!) hmC
                clear hmC; rw [← hMulEq] at hmC'
                sym => fsteps_nogrp; ftactic =>
                rename_i m2 hm2
                rw [hMulEq] at hm2
                have hTrEid : BitVec.setWidth 32 eidBv = BitVec.ofNat 32 eidBv.toNat := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                have hTrCp : BitVec.setWidth 32
                    (((BitVec.ofNat 64 cpEn <<< (32 : Nat)) ||| BitVec.ofNat 64 cpId) &&&
                      0xFFFFFFFF#64) =
                    BitVec.ofNat 32 cpId := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hCpLo, BitVec.toNat_ofNat]
                have hAddNv : BitVec.ofNat 64 st.verts.length + 1#64 =
                  BitVec.ofNat 64 (st.verts.length + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                  have hC := hSc.hCapVerts; unfold stepImpMaxOut at hC; omega
                rw [hTrEid, hTrCp, hAddNv] at hm2
                let vNew : StepImpVertModel := { entityId := eidBv.toNat, cpId := cpId, pt := pt }
                have hVDef : StepImpVertAt (ptrs.vertsPtr +
                  BitVec.ofNat 64 (st.verts.length * 32)) vNew =
                    (cell (t := i32) (ptrs.vertsPtr +
                      BitVec.ofNat 64 (st.verts.length * 32)) (BitVec.ofNat 32 eidBv.toNat) ⋆
                     cell (t := i32) (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                       4#64) (BitVec.ofNat 32 cpId) ⋆
                     StepImpVec3At (ptrs.vertsPtr + BitVec.ofNat 64 (st.verts.length * 32) +
                       8#64) pt) := rfl
                obtain ⟨mP, mQ, huP, hdP, hmP, hmQ⟩ := sep_iff.mp
                  (by
                    have hm2b : ((StepImpVertAt (ptrs.vertsPtr +
                      BitVec.ofNat 64 (st.verts.length * 32)) vNew ⋆
                        (StepImpRecList 32 StepImpVertAt ptrs.vertsPtr st.verts ⋆
                         region (ptrs.vertsPtr + BitVec.ofNat 64 ((st.verts.length + 1) * 32))
                           ((caps.capVerts - (st.verts.length + 1)) * 32))) ⋆
                       (cell64 (outPtr + 16#64) (BitVec.ofNat 64 (st.verts.length + 1)) ⋆
                        SceneRestVert outPtr ptrs caps st ⋆ R)) m2 := by
                      rw [hVDef]; exact sep_cast (by sep_perm!) hm2
                    exact hm2b)
                have hArr := recArray_push_slot hLtV hSc.hCapVerts hSc.hVertsPtr hSc.hVertsWrap hmP
                have hComb := sep_iff.mpr ⟨mP, mQ, huP, hdP, hArr, hmQ⟩
                have hD : SceneRestVert outPtr ptrs caps st =
                  (cell64 outPtr ptrs.vertsPtr ⋆
                    cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
                   cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                     cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                   cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
                   cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
                     cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
                   cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
                   cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
                     cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
                   cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
                   cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
                     cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
                   cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
                   cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
                     cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
                   cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                   StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
                   StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
                   StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
                   StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
                   StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) :=
                     rfl
                have hVLen : ({ st with verts := st.verts ++ [vNew] }).verts.length =
                  st.verts.length + 1 := by simp
                rw [hD, ← hVLen] at hComb
                obtain ⟨mFin, mRF, huF, hdF, hmF, hmRF⟩ := sep_iff.mp
                  (sep_cast (by sep_perm!) hComb :
                    ((cell64 outPtr ptrs.vertsPtr ⋆
                      cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
                      cell64 (outPtr +
                        16#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).verts.length) ⋆
                      cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
                        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
                      cell64 (outPtr +
                        40#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).edges.length) ⋆
                      cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
                        cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
                      cell64 (outPtr +
                        64#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).faces.length) ⋆
                      cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
                        cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
                      cell64 (outPtr +
                        88#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).shells.length) ⋆
                      cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
                        cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
                      cell64 (outPtr +
                        112#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).solids.length) ⋆
                      cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
                        cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
                      cell64 (outPtr +
                        136#64) (BitVec.ofNat 64 ({ st with verts := st.verts ++
                          [vNew] }).xforms.length) ⋆
                      StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr ({ st with verts := st.verts ++
                        [vNew] }).verts caps.capVerts ⋆
                      StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr ({ st with verts :=
                        st.verts ++ [vNew] }).edges caps.capEdges ⋆
                      StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr ({ st with verts :=
                        st.verts ++ [vNew] }).faces caps.capFaces ⋆
                      StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr ({ st with verts :=
                        st.verts ++ [vNew] }).shells caps.capShells ⋆
                      StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr ({ st with verts :=
                        st.verts ++ [vNew] }).solids caps.capSolids ⋆
                      StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr ({ st with verts :=
                        st.verts ++ [vNew] }).xforms caps.capXforms) ⋆ R) m2)
                rw [hPtS] at hPost
                exact hPost m2 (sep_iff.mpr ⟨mFin, mRF, huF, hdF, ⟨hOutNe, hmF⟩, hmRF⟩)

public theorem wp_call_stepimp_extract_vert {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aPoff aOut : Arg Val i64} {idxPtr eidBv poffBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_vert" brepStepimpExtractVertSpec)
    (hPoLe : poffBv.toNat ≤ raw.length)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aPoff.val = poffBv := by rfl) (h4 : aOut.val = outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st = .ok st' →
      ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st = .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_vert" (aIdx, aEid, aPoff, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractVertPure raw ents caps eidBv.toNat poffBv.toNat st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
      (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractVertSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractVertSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractVertSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

/-! ## 2. Function 27c (`brep_stepimp_extract_xform_wp`) -/

private def SceneRestXform (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) : Mem 64 → Prop :=
  cell64 outPtr ptrs.vertsPtr ⋆
  cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
  cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
  cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
  cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
  cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
  cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
  cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
  cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
  cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
  cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
  cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
  cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
  cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
  cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
  StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
  StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
  StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
  StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
  StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids

private theorem si_region160_split_xform (p : BitVec 64) :
    region p 160 = (region p 16 ⋆ region (p + 16#64) 72 ⋆ region (p + 88#64) 72) := by
  have h1 := region_split (a := p) (n1 := 16) (n2 := 144) (by decide)
  have h2 := region_split (a := p + 16#64) (n1 := 72) (n2 := 72) (by decide)
  have ha : p + 16#64 + 72#64 = p + 88#64 := by bv_omega
  rw [ha] at h2; rw [h1, h2, sep_assoc]

private theorem si_scene_xform_rejoin_raw {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLt : st.xforms.length < caps.capXforms)
    (hCapX : caps.capXforms ≤ stepImpMaxOut) (hPtrX : caps.capXforms > 0 → ptrs.xformsPtr ≠ 0#64)
    (hWrapX : ptrs.xformsPtr.toNat + caps.capXforms * 160 < 2 ^ 64)
    (hm : (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
           region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64) 72 ⋆
           region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
           StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
           region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
             ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
           cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
           SceneRestXform outPtr ptrs caps st ⋆ R) m) :
    (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m := by
  obtain ⟨mX, mRest, huX, hdX, hmX, hmRest⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hm :
      ((StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
        ((region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
          region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64) 72 ⋆
          region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72) ⋆
         region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
           ((caps.capXforms - (st.xforms.length + 1)) * 160))) ⋆
       (cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
        SceneRestXform outPtr ptrs caps st ⋆ R)) m)
  rw [← si_region160_split_xform] at hmX
  have hRem : (caps.capXforms - st.xforms.length) * 160 =
      160 + (caps.capXforms - (st.xforms.length + 1)) * 160 := by
    have : caps.capXforms - st.xforms.length = 1 + (caps.capXforms - (st.xforms.length + 1)) := by
      omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hOff : ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 160#64 =
      ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; rw [Nat.add_mul, Nat.one_mul]
  have hReg : region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160))
      ((caps.capXforms - st.xforms.length) * 160) =
      (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 160 ⋆
       region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
         ((caps.capXforms - (st.xforms.length + 1)) * 160)) := by
    rw [hRem, region_split (by unfold stepImpMaxOut at hCapX; omega), hOff]
  have hmXArr : StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms mX :=
    ⟨Nat.le_of_lt hLt, hCapX, hPtrX, hWrapX, by rwa [hReg]⟩
  have hComb := sep_iff.mpr ⟨mX, mRest, huX, hdX, hmXArr, hmRest⟩
  have hD : SceneRestXform outPtr ptrs caps st =
    (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
     cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
     cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
       cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
     cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
     cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
       cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
     cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
     cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
       cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
     cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
     cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
     cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
     cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
       cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
     StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
     StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
     StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
     StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
     StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids) := rfl
  rw [hD] at hComb
  obtain ⟨mS, mR, hu, hd, hmS, hmR⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hComb :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
          cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
          cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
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
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms) ⋆ R) m)
  exact si_scene_to_raw_frame (sep_iff.mpr ⟨mS, mR, hu, hd, ⟨hOutNe, hmS⟩, hmR⟩)

private theorem si_opt_pos_ok {o : Option Nat} {n : Nat}
    (hB : ∀ p, o = some p → p ≤ n) (hMax : n ≤ stepImpMaxLen) :
    stepImpOptOffBv o = stepImpErr ∨ (stepImpOptOffBv o).toNat ≤ n := by
  have hLt64 := si_maxLen_lt
  cases h : o with
  | none => left; rfl
  | some q =>
    right; dsimp only [stepImpOptOffBv]
    rw [si_bv64_ofNat_toNat (by have := hB q h; omega)]; exact hB q h

private theorem si_opt_bind_bv {o : Option Nat} {n : Nat} {f : Nat → Option Nat}
    (hB : ∀ p, o = some p → p ≤ n) (hMax : n ≤ stepImpMaxLen) :
    (if stepImpOptOffBv o = stepImpErr then stepImpErr
      else stepImpOptOffBv (f (stepImpOptOffBv o).toNat)) = stepImpOptOffBv (o >>= f) := by
  have hLt64 := si_maxLen_lt
  cases h : o with
  | none => simp [stepImpOptOffBv]
  | some q =>
    have hq := hB q h
    rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
      si_bv64_ofNat_toNat (n := q) (by omega)]; rfl

private theorem si_opt_ref_bv {o : Option Nat} {n : Nat} {f : Nat → Option (Nat × Nat)}
    (hB : ∀ p, o = some p → p ≤ n) (hMax : n ≤ stepImpMaxLen) :
    (if stepImpOptOffBv o = stepImpErr then 0#64
      else stepImpOptRefBv (f (stepImpOptOffBv o).toNat)) = stepImpOptRefBv (o >>= f) := by
  have hLt64 := si_maxLen_lt
  cases h : o with
  | none => simp [stepImpOptOffBv, stepImpOptRefBv]
  | some q =>
    have hq := hB q h
    rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
      si_bv64_ofNat_toNat (n := q) (by omega)]; rfl

private theorem si_scene_xform_split {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hLtX : st.xforms.length < caps.capXforms)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m) :
    outPtr ≠ 0#64 ∧
    (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64) 72 ⋆
      (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
       region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
       StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
       region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
         ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
       cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
       SceneRestXform outPtr ptrs caps st ⋆ R)) m := by
  obtain ⟨mS, mR, hu, hd, ⟨hOutNe, hSep⟩, hmR⟩ := sep_iff.mp hm
  have hAll : (StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms ⋆
      (cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
       SceneRestXform outPtr ptrs caps st ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩
    unfold SceneRestXform; exact sep_cast (by sep_perm!) h1
  obtain ⟨mX, mRest, huX, hdX, hmX, hmRest⟩ := sep_iff.mp hAll
  have hPop := recArray_pop_slot (by decide) hLtX hmX
  rw [si_region160_split_xform] at hPop
  exact ⟨hOutNe, sep_cast (by sep_perm!) (sep_iff.mpr ⟨mX, mRest, huX, hdX, hPop, hmRest⟩)⟩

private theorem si_scene_xform_push {outPtr : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st : StepImpSceneOutModel} {xfNew : StepImpXformModel}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hOutNe : outPtr ≠ 0#64) (hLtX : st.xforms.length < caps.capXforms)
    (hCapX : caps.capXforms ≤ stepImpMaxOut)
    (hPtrX : caps.capXforms > 0 → ptrs.xformsPtr ≠ 0#64)
    (hWrapX : ptrs.xformsPtr.toNat + caps.capXforms * 160 < 2 ^ 64)
    (hm3 : (cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160))
        (BitVec.ofNat 32 xfNew.entityId) ⋆
      cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 4#64)
        (BitVec.ofNat 32 xfNew.fromId) ⋆
      cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 8#64)
        (BitVec.ofNat 32 xfNew.toId) ⋆
      cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 12#64) 0#32 ⋆
      cell64 (outPtr + 136#64) (BitVec.ofNat 64 (st.xforms.length + 1)) ⋆
      (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64)
        xfNew.fromAx2 ⋆
       StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64)
        xfNew.toAx2 ⋆
       StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
       region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
         ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
       SceneRestXform outPtr ptrs caps st ⋆ R)) m3) :
    (StepImpSceneOutAt outPtr ptrs caps { st with xforms := st.xforms ++ [xfNew] } ⋆ R) m3 := by
  have hXfDef : StepImpXformAt (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) xfNew =
      (cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160))
        (BitVec.ofNat 32 xfNew.entityId) ⋆
       cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 4#64)
        (BitVec.ofNat 32 xfNew.fromId) ⋆
       cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 8#64)
        (BitVec.ofNat 32 xfNew.toId) ⋆
       cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 12#64) 0#32 ⋆
       StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64)
        xfNew.fromAx2 ⋆
       StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64)
        xfNew.toAx2) := rfl
  obtain ⟨mP, mQ, huP, hdP, hmP, hmQ⟩ := sep_iff.mp
    (show ((StepImpXformAt (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) xfNew ⋆
        (StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
         region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
           ((caps.capXforms - (st.xforms.length + 1)) * 160))) ⋆
       (cell64 (outPtr + 136#64) (BitVec.ofNat 64 (st.xforms.length + 1)) ⋆
        SceneRestXform outPtr ptrs caps st ⋆ R)) m3 by
      rw [hXfDef]; exact sep_cast (by sep_perm!) hm3)
  have hArr := recArray_push_slot hLtX hCapX hPtrX hWrapX hmP
  have hComb := sep_iff.mpr ⟨mP, mQ, huP, hdP, hArr, hmQ⟩
  have hXLen : ({ st with xforms := st.xforms ++ [xfNew] }).xforms.length =
      st.xforms.length + 1 := by simp
  unfold SceneRestXform at hComb; rw [← hXLen] at hComb
  obtain ⟨mFin, mRF, huF, hdF, hmF, hmRF⟩ := sep_iff.mp
    (sep_cast (by sep_perm!) hComb :
      ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
        cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
        cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
        cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
        cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
        cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
        cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
        cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
        cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
        cell64 (outPtr + 88#64) (BitVec.ofNat 64 st.shells.length) ⋆
        cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
        cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
        cell64 (outPtr + 112#64) (BitVec.ofNat 64 st.solids.length) ⋆
        cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
        cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
        cell64 (outPtr + 136#64)
          (BitVec.ofNat 64 ({ st with xforms := st.xforms ++ [xfNew] }).xforms.length) ⋆
        StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
        StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
        StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
        StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
        StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st.solids caps.capSolids ⋆
        StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr (st.xforms ++ [xfNew]) caps.capXforms) ⋆
       R) m3)
  exact sep_iff.mpr ⟨mFin, mRF, huF, hdF, ⟨hOutNe, hmF⟩, hmRF⟩

/-- 27c. `brep_stepimp_extract_xform_wp` -/
public theorem brep_stepimp_extract_xform_wp (Γ : Env)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hSkipStr : Γ.Has "brep_stepimp_skip_str" brepStepimpSkipStrSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec) :
    ∀ xs m Q X, brepStepimpExtractXformSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_xform.body xs m Q X := by
  dsimp [brep_stepimp_extract_xform]
  rintro ⟨idxPtr, eidBv, poffBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_xform_body
  have hIdxP := stepImpIdxRo_props hm hRo
  rcases hIdxP with ⟨_, _, _, hMax, hEntMax, hL0, hL8, _, _, hBufM, _, _⟩
  have hSc := si_scene_load_props hm
  have hLt64 := si_maxLen_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lNXforms
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lCapXforms
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hGe : st.xforms.length ≥ caps.capXforms := by
        have hc : caps.capXforms % 2 ^ 64 ≤ st.xforms.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapXforms; have hL := hSc.hXformsLe; unfold stepImpMaxOut at hC; omega
      unfold stepImpExtractXformPure at hPost; rw [ite_eq_left hGe] at hPost
      exact hPost m (si_scene_to_raw_frame hm)
    · ftactic =>
      have hLtX : st.xforms.length < caps.capXforms := by
        have hc : ¬ caps.capXforms % 2 ^ 64 ≤ st.xforms.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapXforms; have hL := hSc.hXformsLe; unfold stepImpMaxOut at hC; omega
      apply wp_load_ro64 hL0
      sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL8
      sym => fsteps_nogrp; ftactic =>
      have hPoNe := si_bv64_ne_err hPoLe hMax
      have hSkipStrErr : stepImpSkipStr raw stepImpErr.toNat = none := by
        unfold stepImpSkipStr stepImpErr; simp only [BitVec.toNat_ofNat]
        have : ¬ (18446744073709551615 % 2 ^ 64 < raw.length) := by
          unfold stepImpMaxLen at hMax; omega
        simp [this]
      apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := poffBv) (Or.inr hPoLe)
      rw [ite_eq_right hPoNe]
      let o0 := stepImpSkipOpenName raw poffBv.toNat
      have hB0 : ∀ p, o0 = some p → p ≤ raw.length := fun _ h => (si_skipOpenName_bounds hPoLe h).2
      apply wp_call_stepimp_skip_str hSkipStr hLenEq hBufM (posBv := stepImpOptOffBv o0)
      have hS1 : stepImpOptOffBv (stepImpSkipStr raw (stepImpOptOffBv o0).toNat) =
          stepImpOptOffBv (o0 >>= stepImpSkipStr raw) := by
        cases h : o0 with
        | none => simp [stepImpOptOffBv, hSkipStrErr]
        | some q =>
          have hq := hB0 q h
          rw [stepImpOptOffBv, si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
      rw [hS1]
      let o1 := o0 >>= stepImpSkipStr raw
      have hB1 : ∀ p, o1 = some p → p ≤ raw.length := fun _ h => by
        cases h0' : o0 with
        | none => simp [o1, h0'] at h
        | some q => simp only [o1, h0'] at h; exact (si_skipStr_bounds h).2
      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := stepImpOptOffBv o1)
        (si_opt_pos_ok hB1 hMax)
      rw [si_opt_bind_bv hB1 hMax]
      let o2 := o1 >>= stepImpSkipWs raw
      have hB2 : ∀ p, o2 = some p → p ≤ raw.length := fun _ h => by
        cases h1' : o1 with
        | none => simp [o2, h1'] at h
        | some q => simp only [o2, h1'] at h; exact (si_skipWs_bounds (hB1 q h1') h).2
      apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o2)
      dsimp only [Arg.val]
      rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        si_opt_bind_bv (f := fun p => stepImpMatchChunk raw p 44 1) hB2 hMax]
      let o3 := o2 >>= fun p => stepImpMatchChunk raw p 44 1
      have hB3 : ∀ p, o3 = some p → p ≤ raw.length := fun _ h => by
        cases h2' : o2 with
        | none => simp [o3, h2'] at h
        | some q => simp only [o3, h2'] at h; exact (si_matchChunk_bounds h).2
      apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv := stepImpOptOffBv o3)
        (si_opt_pos_ok hB3 hMax)
      rw [si_opt_ref_bv hB3 hMax]
      have hXfUnf : stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st =
          (match (do
              let (fromId, xp4) ← o3 >>= stepImpParseRef raw
              let (toId, _) ← ((stepImpSkipWs raw xp4 >>= fun p => stepImpMatchChunk raw p 44 1) >>=
                stepImpParseRef raw)
              let fromAx ← stepImpParseAx2Pure raw ents fromId
              let toAx ← stepImpParseAx2Pure raw ents toId
              some ({ entityId := eidBv.toNat, fromId := fromId, toId := toId,
                      fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) with
           | none => .errSyntax
           | some xf => .ok { st with xforms := st.xforms ++ [xf] }) := by
        unfold stepImpExtractXformPure; rw [ite_eq_right (by omega)]
        congr 1; dsimp only [o3, o2, o1, o0, bind, Option.bind]
        cases stepImpSkipOpenName raw poffBv.toNat with
        | none => rfl
        | some q0 =>
          dsimp only; cases stepImpSkipStr raw q0 with
          | none => rfl
          | some q1 =>
            dsimp only; cases stepImpSkipWs raw q1 with
            | none => rfl
            | some q2 =>
              dsimp only; cases stepImpMatchChunk raw q2 44 1 with
              | none => rfl
              | some q3 =>
                dsimp only; cases stepImpParseRef raw q3 with
                | none => rfl
                | some pr =>
                  dsimp only; cases stepImpSkipWs raw pr.2 with
                  | none => rfl
                  | some q5 =>
                    dsimp only; cases stepImpMatchChunk raw q5 44 1 with
                    | none => rfl
                    | some q6 => rfl
      rw [hXfUnf] at hPost
      cases hRfFr : (o3 >>= stepImpParseRef raw) with
      | none =>
        dsimp only [stepImpOptRefBv]
        sym => fsteps_nogrp; ftactic =>
        rw [hRfFr] at hPost; exact hPost m (si_scene_to_raw_frame hm)
      | some prFr =>
        rcases prFr with ⟨fromId, xp4⟩
        dsimp only [stepImpOptRefBv]
        have hFrB : 1 ≤ fromId ∧ fromId < 2 ^ 32 ∧ xp4 ≤ raw.length := by
          cases h3' : o3 with
          | none => simp [h3'] at hRfFr
          | some q =>
            simp only [h3'] at hRfFr
            have hb := si_parseRef_bounds (hB3 q h3') hRfFr; exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
        have hFrNe := si_optRef_ne_zero (en := xp4) hFrB.1 hFrB.2.1
        have hFrLo := si_bv64_pack32_lo (en := xp4) hFrB.2.1
        have hFrHi := si_bv64_pack32_shr (en := xp4) (id := fromId)
          (by unfold stepImpMaxLen at hMax; omega) hFrB.2.1
        have hSh32 : (32 : BitVec 64) = 32#64 := rfl
        sym => fsteps_nogrp; ftactic =>
        have hP4Ne := si_bv64_ne_err
          (p := ((BitVec.ofNat 64 xp4 <<< (32 : Nat)) ||| BitVec.ofNat 64 fromId) >>>
            (32 : BitVec 64))
          (by rw [hSh32, hFrHi]; exact hFrB.2.2) hMax
        apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
          (posBv := ((BitVec.ofNat 64 xp4 <<< (32 : Nat)) ||| BitVec.ofNat 64 fromId) >>>
            (32 : BitVec 64))
          (Or.inr (by rw [hSh32, hFrHi]; exact hFrB.2.2))
        rw [ite_eq_right hP4Ne, hSh32, hFrHi]
        let o5 := stepImpSkipWs raw xp4
        have hB5 : ∀ p, o5 = some p → p ≤ raw.length := fun _ h => (si_skipWs_bounds hFrB.2.2 h).2
        apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o5)
        dsimp only [Arg.val]
        rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
          si_opt_bind_bv (f := fun p => stepImpMatchChunk raw p 44 1) hB5 hMax]
        let o6 := o5 >>= fun p => stepImpMatchChunk raw p 44 1
        have hB6 : ∀ p, o6 = some p → p ≤ raw.length := fun _ h => by
          cases h5' : o5 with
          | none => simp [o6, h5'] at h
          | some q => simp only [o6, h5'] at h; exact (si_matchChunk_bounds h).2
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv := stepImpOptOffBv o6)
          (si_opt_pos_ok hB6 hMax)
        rw [si_opt_ref_bv hB6 hMax]
        cases hRfTo : (o6 >>= stepImpParseRef raw) with
        | none =>
          dsimp only [stepImpOptRefBv]
          sym => fsteps_nogrp; ftactic =>
          have hToN : (do
              let (fromId, xp4) ← o3 >>= stepImpParseRef raw
              let (toId, _) ← ((stepImpSkipWs raw xp4 >>= fun p => stepImpMatchChunk raw p 44 1) >>=
                stepImpParseRef raw)
              let fromAx ← stepImpParseAx2Pure raw ents fromId
              let toAx ← stepImpParseAx2Pure raw ents toId
              some ({ entityId := eidBv.toNat, fromId := fromId, toId := toId,
                      fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) = none := by
            rw [hRfFr]; dsimp only [bind, Option.bind]
            change (o6 >>= stepImpParseRef raw >>= fun pr => _) = none
            rw [hRfTo]; rfl
          rw [hToN] at hPost; exact hPost m (si_scene_to_raw_frame hm)
        | some prTo =>
          rcases prTo with ⟨toId, toEn⟩
          dsimp only [stepImpOptRefBv]
          have hToB : 1 ≤ toId ∧ toId < 2 ^ 32 := by
            cases h6' : o6 with
            | none => simp [h6'] at hRfTo
            | some q =>
              simp only [h6'] at hRfTo
              have hb := si_parseRef_bounds (hB6 q h6') hRfTo; exact ⟨hb.1, hb.2.1⟩
          have hToNe := si_optRef_ne_zero (en := toEn) hToB.1 hToB.2
          have hToLo := si_bv64_pack32_lo (en := toEn) hToB.2
          have hToS : (do
              let (fromId, xp4) ← o3 >>= stepImpParseRef raw
              let (toId, _) ← ((stepImpSkipWs raw xp4 >>= fun p => stepImpMatchChunk raw p 44 1) >>=
                stepImpParseRef raw)
              let fromAx ← stepImpParseAx2Pure raw ents fromId
              let toAx ← stepImpParseAx2Pure raw ents toId
              some ({ entityId := eidBv.toNat, fromId := fromId, toId := toId,
                      fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) =
              (do
                let fromAx ← stepImpParseAx2Pure raw ents fromId
                let toAx ← stepImpParseAx2Pure raw ents toId
                some ({ entityId := eidBv.toNat, fromId := fromId, toId := toId,
                        fromAx2 := fromAx, toAx2 := toAx } : StepImpXformModel)) := by
            rw [hRfFr]; dsimp only [bind, Option.bind]
            change (o6 >>= stepImpParseRef raw >>= fun pr => _) = _
            rw [hRfTo]; rfl
          rw [hToS] at hPost; dsimp only [bind, Option.bind] at hPost
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_ro64 hSc.lXformsPtr
          sym => fsteps_nogrp; ftactic =>
          have hSlot := si_slot_ptr_ok hLtX hSc.hXformsPtr hSc.hXformsWrap (by decide)
          dsimp only at hSlot
          have hMulEq : ptrs.xformsPtr + BitVec.ofNat 64 st.xforms.length * (160 : BitVec 64) =
              ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) := hSlot.2.2.2
          have hP16Ne : ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 16#64 ≠ 0#64 :=
            si_ptr_add_ne_zero (by decide) (by omega)
          have hP16Wrap : (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
            16#64).toNat + 72 < 2 ^ 64 := by
            rw [BitVec.toNat_add, hSlot.2.1, si_bv64_ofNat_toNat (by decide),
              Nat.mod_eq_of_lt (by omega)]; omega
          have hP88Ne : ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64 ≠ 0#64 :=
            si_ptr_add_ne_zero (by decide) (by omega)
          have hP88Wrap : (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
            88#64).toNat + 72 < 2 ^ 64 := by
            rw [BitVec.toNat_add, hSlot.2.1, si_bv64_ofNat_toNat (by decide),
              Nat.mod_eq_of_lt (by omega)]; omega
          obtain ⟨hOutNe, hmPop⟩ := si_scene_xform_split hLtX hm
          have hRo1 : ∀ mR',
              (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
               region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
               StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
               region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                 ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
               cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
               SceneRestXform outPtr ptrs caps st ⋆ R) mR' →
              StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR' :=
            fun mR' hR' => si_ro_lift_idx
              (P := region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                    region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
                    StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                    region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                      ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                    cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                    SceneRestXform outPtr ptrs caps st)
              hRo mR' (sep_cast (by sep_perm!) hR')
          apply wp_call_stepimp_parse_ax2 hAx2 hP16Ne hP16Wrap hmPop hRo1
            rfl rfl (by dsimp only [Arg.val]; rw [hMulEq]; rfl)
          · intro hFrAxN m1 hm1
            dsimp only [Arg.val] at hFrAxN
            rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hFrLo] at hFrAxN
            dsimp only [stepImpErrSyntaxRc]
            sym => fsteps_nogrp; ftactic =>
            rw [hFrAxN] at hPost
            exact hPost m1 (si_scene_xform_rejoin_raw hOutNe hLtX hSc.hCapXforms hSc.hXformsPtr
              hSc.hXformsWrap (sep_cast (by sep_perm!) hm1))
          · intro fromAx hFrAxS m1 hm1
            dsimp only [Arg.val] at hFrAxS
            rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hFrLo] at hFrAxS
            rw [hFrAxS] at hPost; dsimp only at hPost; dsimp only [stepImpOkRc]
            have hm1b : (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
              88#64) 72 ⋆
                (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                  16#64) fromAx ⋆
                 region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                 StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                 region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                   ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                 cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                 SceneRestXform outPtr ptrs caps st ⋆ R)) m1 := sep_cast (by sep_perm!) hm1
            have hRo2 : ∀ mR',
                (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                  16#64) fromAx ⋆
                 region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                 StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                 region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                   ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                 cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                 SceneRestXform outPtr ptrs caps st ⋆ R) mR' →
                StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR' :=
              fun mR' hR' => si_ro_lift_idx
                (P := StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                  16#64) fromAx ⋆
                      region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                      StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                      region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                        ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                      cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                      SceneRestXform outPtr ptrs caps st)
                hRo mR' (sep_cast (by sep_perm!) hR')
            sym => fsteps_nogrp; ftactic =>
            apply wp_call_stepimp_parse_ax2 hAx2 hP88Ne hP88Wrap hm1b hRo2
              rfl rfl (by dsimp only [Arg.val]; rw [hMulEq]; rfl)
            · intro hToAxN m2 hm2
              dsimp only [Arg.val] at hToAxN
              rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hToLo] at hToAxN
              dsimp only [stepImpErrSyntaxRc]
              sym => fsteps_nogrp; ftactic =>
              rw [hToAxN] at hPost
              obtain ⟨mA, rA, huA, hdA, hmA, hrA⟩ := sep_iff.mp
                (sep_cast (by sep_perm!) hm2 :
                  (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                    16#64) fromAx ⋆
                   (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                    region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
                    StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                    region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                      ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                    cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                    SceneRestXform outPtr ptrs caps st ⋆ R)) m2)
              have hW : (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                16#64) 72 ⋆
                  (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                   region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) + 88#64) 72 ⋆
                   StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                   region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                     ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                   cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                   SceneRestXform outPtr ptrs caps st ⋆ R)) m2 :=
                sep_iff.mpr ⟨mA, rA, huA, hdA, ax2_to_region72 hmA, hrA⟩
              exact hPost m2 (si_scene_xform_rejoin_raw hOutNe hLtX hSc.hCapXforms hSc.hXformsPtr
                hSc.hXformsWrap (sep_cast (by sep_perm!) hW))
            · intro toAx hToAxS m2 hm2
              dsimp only [Arg.val] at hToAxS
              rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hToLo] at hToAxS
              dsimp only [stepImpOkRc]
              rcases si_region16_to_4u32
                (sep_cast (by sep_perm!) hm2 :
                  (region (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160)) 16 ⋆
                   (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                     16#64) fromAx ⋆
                    StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                      88#64) toAx ⋆
                    StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                    region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                      ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                    cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                    SceneRestXform outPtr ptrs caps st ⋆ R)) m2) with ⟨u0, u1, u2, u3, hmC⟩
              clear hm2 hm1 hm1b hm hmPop
              have hmC' : (cell (t := i32) (ptrs.xformsPtr +
                BitVec.ofNat 64 (st.xforms.length * 160)) u0 ⋆
                  cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                    4#64) u1 ⋆
                  cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                    8#64) u2 ⋆
                  cell (t := i32) (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                    12#64) u3 ⋆
                  cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
                  (StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                    16#64) fromAx ⋆
                   StepImpAx2At (ptrs.xformsPtr + BitVec.ofNat 64 (st.xforms.length * 160) +
                     88#64) toAx ⋆
                   StepImpRecList 160 StepImpXformAt ptrs.xformsPtr st.xforms ⋆
                   region (ptrs.xformsPtr + BitVec.ofNat 64 ((st.xforms.length + 1) * 160))
                     ((caps.capXforms - (st.xforms.length + 1)) * 160) ⋆
                   SceneRestXform outPtr ptrs caps st ⋆ R)) m2 := sep_cast (by sep_perm!) hmC
              clear hmC; rw [← hMulEq] at hmC'
              sym => fsteps_nogrp; ftactic =>
              rename_i m3 hm3
              rw [hMulEq] at hm3
              have hTrEid : BitVec.setWidth 32 eidBv = BitVec.ofNat 32 eidBv.toNat := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              have hTrFr : BitVec.setWidth 32
                  (((BitVec.ofNat 64 xp4 <<< (32 : Nat)) ||| BitVec.ofNat 64 fromId) &&&
                    0xFFFFFFFF#64) =
                  BitVec.ofNat 32 fromId := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hFrLo, BitVec.toNat_ofNat]
              have hTrTo : BitVec.setWidth 32
                  (((BitVec.ofNat 64 toEn <<< (32 : Nat)) ||| BitVec.ofNat 64 toId) &&&
                    0xFFFFFFFF#64) =
                  BitVec.ofNat 32 toId := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hToLo, BitVec.toNat_ofNat]
              have hAddNx : BitVec.ofNat 64 st.xforms.length + 1#64 =
                BitVec.ofNat 64 (st.xforms.length + 1) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                have hC := hSc.hCapXforms; unfold stepImpMaxOut at hC; omega
              rw [hTrEid, hTrFr, hTrTo, hAddNx] at hm3
              let xfNew : StepImpXformModel :=
                { entityId := eidBv.toNat, fromId := fromId, toId := toId,
                  fromAx2 := fromAx, toAx2 := toAx }
              rw [hToAxS] at hPost; dsimp only at hPost
              exact hPost m3 (si_scene_xform_push hOutNe hLtX hSc.hCapXforms hSc.hXformsPtr
                hSc.hXformsWrap (xfNew := xfNew) (sep_cast (by sep_perm!) hm3))

public theorem wp_call_stepimp_extract_xform {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aPoff aOut : Arg Val i64} {idxPtr eidBv poffBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_xform" brepStepimpExtractXformSpec)
    (hPoLe : poffBv.toNat ≤ raw.length)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aPoff.val = poffBv := by rfl) (h4 : aOut.val = outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st = .ok st' →
      ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st = .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_xform" (aIdx, aEid, aPoff, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractXformPure raw ents caps eidBv.toNat poffBv.toNat st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
      (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractXformSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractXformSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractXformSpec, vals]; rw [h1, h2, h3, h4]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

/-! ## 3. Function 27b (`brep_stepimp_extract_solid_wp`) -/

private def SceneRestSolid (outPtr : BitVec 64) (ptrs : StepImpScenePtrs)
    (caps : StepImpSceneCaps) (st : StepImpSceneOutModel) : Mem 64 → Prop :=
  cell64 outPtr ptrs.vertsPtr ⋆
  cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
  cell64 (outPtr + 16#64) (BitVec.ofNat 64 st.verts.length) ⋆
  cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
  cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
  cell64 (outPtr + 40#64) (BitVec.ofNat 64 st.edges.length) ⋆
  cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
  cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
  cell64 (outPtr + 64#64) (BitVec.ofNat 64 st.faces.length) ⋆
  cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
  cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
  cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
  cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
  cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
  cell64 (outPtr + 136#64) (BitVec.ofNat 64 st.xforms.length) ⋆
  StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st.verts caps.capVerts ⋆
  StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st.edges caps.capEdges ⋆
  StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st.faces caps.capFaces ⋆
  StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st.shells caps.capShells ⋆
  StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st.xforms caps.capXforms

/-- Helper committing the 4 `u32` fields of `solids[nsol]` + `out->n_solids = nsol + 1` +
  `ret 1`. -/
private theorem wp_solid_commit {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {outPtr eidBv kBv : BitVec 64} {ptrs : StepImpScenePtrs}
    {caps : StepImpSceneCaps} {st st' : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    {h1 : Ty.bool = i64.mask}
    (hLt : st'.solids.length < caps.capSolids)
    (hShLe : st.shells.length ≤ st'.shells.length)
    (hSolEq : st'.solids.length = st.solids.length)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m)
    (hPost : ∀ m',
      (StepImpSceneOutAt outPtr ptrs caps
        { st' with solids := st'.solids ++
            [{ entityId := eidBv.toNat, isVoids :=
              if kBv.toNat == stepImpKBrepWithVoids then 1 else 0,
               shellStart := st.shells.length, shellCnt := st'.shells.length -
                 st.shells.length }] } ⋆ R) m' →
      Q (1, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 96,
        ())) fun p96 =>
      Expr.load i64 (Arg.var p96.1) fun solPtr =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
        (Arg.var (BitVec.ofNat 64 st.solids.length), Arg.imm 16, ())) fun m0 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var solPtr, Arg.var m0.1,
        ())) fun b0 =>
      Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var eidBv, ())) fun tEid =>
      Expr.store (t := i32) (Arg.var tEid.1) (Arg.var b0.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
          (Arg.var (BitVec.ofNat 64 st.solids.length), Arg.imm 16, ())) fun m1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var solPtr, Arg.var m1.1,
          ())) fun b1 =>
        Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun iv =>
            Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var iv.1, ())) fun tIv =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b1.1, Arg.imm 4,
              ())) fun p4 =>
            Expr.store (t := i32) (Arg.var tIv.1) (Arg.var p4.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var (BitVec.ofNat 64 st.solids.length), Arg.imm 16, ())) fun m2 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var solPtr, Arg.var m2.1,
                ())) fun b2 =>
              Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                (Arg.var (BitVec.ofNat 64 st.shells.length), ())) fun tSs =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b2.1, Arg.imm 8,
                ())) fun p8 =>
              Expr.store (t := i32) (Arg.var tSs.1) (Arg.var p8.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                  (Arg.var (BitVec.ofNat 64 st.solids.length), Arg.imm 16, ())) fun m3 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var solPtr, Arg.var m3.1,
                  ())) fun b3 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr, Arg.imm 88,
                  ())) fun p88 =>
                Expr.load i64 (Arg.var p88.1) fun nshNow =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
                  (Arg.var nshNow, Arg.var (BitVec.ofNat 64 st.shells.length), ())) fun nshDiff =>
                Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var nshDiff.1,
                  ())) fun tSc =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var b3.1, Arg.imm 12,
                  ())) fun p12 =>
                Expr.store (t := i32) (Arg.var tSc.1) (Arg.var p12.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var (BitVec.ofNat 64 st.solids.length), Arg.imm 1, ())) fun nsol1 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var outPtr,
                    Arg.imm 112, ())) fun p112 =>
                  Expr.store (t := i64) (Arg.var nsol1.1) (Arg.var p112.1)
                    (Expr.ret (Arg.imm 1, ())))))) Blocks.nil)
          fun Js =>
          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm 28#32, ())) fun z28 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
            (Arg.var kBv, Arg.var z28.1, ())) fun c28 =>
          Expr.jnz (Arg.var c28.1) (Expr.jump Js.1 (Arg.imm 1, ())) (Expr.jump Js.1 (Arg.imm 0,
            ())))) m := by
  have hSc := si_scene_load_props hm
  have hOutLt64 := si_maxOut_lt
  have hSlot := si_slot_ptr_ok hLt hSc.hSolidsPtr hSc.hSolidsWrap (by decide)
  dsimp only at hSlot
  have hMulEq : ptrs.solidsPtr + BitVec.ofNat 64 st'.solids.length * (16 : BitVec 64) =
      ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) := hSlot.2.2.2
  obtain ⟨mS, mR, hu, hd, ⟨hOutNe, hSep⟩, hmR⟩ := sep_iff.mp hm
  have hAll : (StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr st'.solids caps.capSolids ⋆
      (cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
       SceneRestSolid outPtr ptrs caps st' ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨mS, mR, hu, hd, hSep, hmR⟩
    have hD : SceneRestSolid outPtr ptrs caps st' =
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 st'.verts.length) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       cell64 (outPtr + 136#64) (BitVec.ofNat 64 st'.xforms.length) ⋆
       StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st'.verts caps.capVerts ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
       StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st'.faces caps.capFaces ⋆
       StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st'.shells caps.capShells ⋆
       StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st'.xforms caps.capXforms) := rfl
    rw [hD]; exact sep_cast (by sep_perm!) h1
  obtain ⟨mSo, mRest, huSo, hdSo, hmSo, hmRest⟩ := sep_iff.mp hAll
  have hPop := recArray_pop_slot (by decide) hLt hmSo
  have hmPop : (region (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16)) 16 ⋆
      (StepImpRecList 16 StepImpSolidAt ptrs.solidsPtr st'.solids ⋆
       region (ptrs.solidsPtr + BitVec.ofNat 64 ((st'.solids.length + 1) * 16))
         ((caps.capSolids - (st'.solids.length + 1)) * 16) ⋆
       cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
       cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
       cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
       SceneRestSolid outPtr ptrs caps st' ⋆ R)) m :=
    sep_cast (by sep_perm!) (sep_iff.mpr ⟨mSo, mRest, huSo, hdSo, hPop, hmRest⟩)
  rcases si_region16_to_4u32 hmPop with ⟨u0, u1, u2, u3, hmC⟩
  clear hm hmPop hAll
  have hmC' : (cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16)) u0 ⋆
      cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 4#64) u1 ⋆
      cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 8#64) u2 ⋆
      cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 12#64) u3 ⋆
      cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
      cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
      cell64 (outPtr + 112#64) (BitVec.ofNat 64 st'.solids.length) ⋆
      (StepImpRecList 16 StepImpSolidAt ptrs.solidsPtr st'.solids ⋆
       region (ptrs.solidsPtr + BitVec.ofNat 64 ((st'.solids.length + 1) * 16))
         ((caps.capSolids - (st'.solids.length + 1)) * 16) ⋆
       SceneRestSolid outPtr ptrs caps st' ⋆ R)) m := sep_cast (by sep_perm!) hmC
  clear hmC; rw [← hMulEq] at hmC'; rw [← hSolEq]
  sym => fsteps_nogrp; ftactic =>
  rename_i m1 hm1
  apply wp_join_group (ts := [i64])
    (P := fun (ivBv, ()) mJ => mJ = m1 ∧
      ivBv.toNat = (if kBv.toNat == stepImpKBrepWithVoids then 1 else 0))
  · rintro _ ⟨ivBv, ⟨⟩⟩ mJ ⟨hmJ, hIvEq⟩
    rw [hmJ]
    sym => fsteps_nogrp; ftactic =>
    rename_i mS hmS
    rw [hMulEq] at hmS
    have hTrEid : BitVec.setWidth 32 eidBv = BitVec.ofNat 32 eidBv.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hTrIv : BitVec.setWidth 32 ivBv =
        BitVec.ofNat 32 (if kBv.toNat == stepImpKBrepWithVoids then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hIvEq, BitVec.toNat_ofNat]
    have hTrSs : BitVec.setWidth 32 (BitVec.ofNat 64 st.shells.length) =
        BitVec.ofNat 32 st.shells.length := si_bv64_trunc32_u32 _
    have hCapSh := hSc.hCapShells; have hShL := hSc.hShellsLe; have hCapSol := hSc.hCapSolids
    have hTrSc : BitVec.setWidth 32 (BitVec.ofNat 64 st'.shells.length -
      BitVec.ofNat 64 st.shells.length) =
        BitVec.ofNat 32 (st'.shells.length - st.shells.length) := by
      have hSub : BitVec.ofNat 64 st'.shells.length - BitVec.ofNat 64 st.shells.length =
          BitVec.ofNat 64 (st'.shells.length - st.shells.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        unfold stepImpMaxOut at hCapSh; omega
      rw [hSub, si_bv64_trunc32_u32]
    have hAddSol : BitVec.ofNat 64 st'.solids.length + 1#64 =
      BitVec.ofNat 64 (st'.solids.length + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold stepImpMaxOut at hCapSol; omega
    rw [hTrEid, hTrIv, hTrSs, hTrSc, hAddSol] at hmS
    let solNew : StepImpSolidModel :=
      { entityId := eidBv.toNat, isVoids := if kBv.toNat == stepImpKBrepWithVoids then 1 else 0,
        shellStart := st.shells.length, shellCnt := st'.shells.length - st.shells.length }
    have hSolDef : StepImpSolidAt (ptrs.solidsPtr +
      BitVec.ofNat 64 (st'.solids.length * 16)) solNew =
        (cell (t := i32) (ptrs.solidsPtr +
          BitVec.ofNat 64 (st'.solids.length * 16)) (BitVec.ofNat 32 eidBv.toNat) ⋆
         cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 4#64)
           (BitVec.ofNat 32 (if kBv.toNat == stepImpKBrepWithVoids then 1 else 0)) ⋆
         cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 8#64)
           (BitVec.ofNat 32 st.shells.length) ⋆
         cell (t := i32) (ptrs.solidsPtr + BitVec.ofNat 64 (st'.solids.length * 16) + 12#64)
           (BitVec.ofNat 32 (st'.shells.length - st.shells.length))) := rfl
    obtain ⟨mP, mQ, huP, hdP, hmP, hmQ⟩ := sep_iff.mp
      (by
        have hmS2 : ((StepImpSolidAt (ptrs.solidsPtr +
          BitVec.ofNat 64 (st'.solids.length * 16)) solNew ⋆
            (StepImpRecList 16 StepImpSolidAt ptrs.solidsPtr st'.solids ⋆
             region (ptrs.solidsPtr + BitVec.ofNat 64 ((st'.solids.length + 1) * 16))
               ((caps.capSolids - (st'.solids.length + 1)) * 16))) ⋆
           (cell64 (outPtr + 88#64) (BitVec.ofNat 64 st'.shells.length) ⋆
            cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
            cell64 (outPtr + 112#64) (BitVec.ofNat 64 (st'.solids.length + 1)) ⋆
            SceneRestSolid outPtr ptrs caps st' ⋆ R)) mS := by
          rw [hSolDef]; exact sep_cast (by sep_perm!) hmS
        exact hmS2)
    have hArr := recArray_push_slot hLt hSc.hCapSolids hSc.hSolidsPtr hSc.hSolidsWrap hmP
    have hComb := sep_iff.mpr ⟨mP, mQ, huP, hdP, hArr, hmQ⟩
    have hD : SceneRestSolid outPtr ptrs caps st' =
      (cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 st'.verts.length) ⋆
       cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
         cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
       cell64 (outPtr + 40#64) (BitVec.ofNat 64 st'.edges.length) ⋆
       cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
         cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
       cell64 (outPtr + 64#64) (BitVec.ofNat 64 st'.faces.length) ⋆
       cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
         cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
       cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
       cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
         cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
       cell64 (outPtr + 136#64) (BitVec.ofNat 64 st'.xforms.length) ⋆
       StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr st'.verts caps.capVerts ⋆
       StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr st'.edges caps.capEdges ⋆
       StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr st'.faces caps.capFaces ⋆
       StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr st'.shells caps.capShells ⋆
       StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr st'.xforms caps.capXforms) := rfl
    have hSolLen : ({ st' with solids := st'.solids ++ [solNew] }).solids.length =
      st'.solids.length + 1 := by simp
    rw [hD, ← hSolLen] at hComb
    obtain ⟨mFin, mRF, huF, hdF, hmF, hmRF⟩ := sep_iff.mp
      (sep_cast (by sep_perm!) hComb :
        ((cell64 outPtr ptrs.vertsPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 caps.capVerts) ⋆
          cell64 (outPtr +
            16#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++ [solNew] }).verts.length) ⋆
          cell64 (outPtr + 24#64) ptrs.edgesPtr ⋆
            cell64 (outPtr + 32#64) (BitVec.ofNat 64 caps.capEdges) ⋆
          cell64 (outPtr +
            40#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++ [solNew] }).edges.length) ⋆
          cell64 (outPtr + 48#64) ptrs.facesPtr ⋆
            cell64 (outPtr + 56#64) (BitVec.ofNat 64 caps.capFaces) ⋆
          cell64 (outPtr +
            64#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++ [solNew] }).faces.length) ⋆
          cell64 (outPtr + 72#64) ptrs.shellsPtr ⋆
            cell64 (outPtr + 80#64) (BitVec.ofNat 64 caps.capShells) ⋆
          cell64 (outPtr +
            88#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++ [solNew] }).shells.length) ⋆
          cell64 (outPtr + 96#64) ptrs.solidsPtr ⋆
            cell64 (outPtr + 104#64) (BitVec.ofNat 64 caps.capSolids) ⋆
          cell64 (outPtr +
            112#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++
              [solNew] }).solids.length) ⋆
          cell64 (outPtr + 120#64) ptrs.xformsPtr ⋆
            cell64 (outPtr + 128#64) (BitVec.ofNat 64 caps.capXforms) ⋆
          cell64 (outPtr +
            136#64) (BitVec.ofNat 64 ({ st' with solids := st'.solids ++
              [solNew] }).xforms.length) ⋆
          StepImpRecArray 32 StepImpVertAt ptrs.vertsPtr ({ st' with solids := st'.solids ++
            [solNew] }).verts caps.capVerts ⋆
          StepImpRecArray 160 StepImpEdgeAt ptrs.edgesPtr ({ st' with solids := st'.solids ++
            [solNew] }).edges caps.capEdges ⋆
          StepImpRecArray 128 StepImpFaceAt ptrs.facesPtr ({ st' with solids := st'.solids ++
            [solNew] }).faces caps.capFaces ⋆
          StepImpRecArray 24 StepImpShellAt ptrs.shellsPtr ({ st' with solids := st'.solids ++
            [solNew] }).shells caps.capShells ⋆
          StepImpRecArray 16 StepImpSolidAt ptrs.solidsPtr ({ st' with solids := st'.solids ++
            [solNew] }).solids caps.capSolids ⋆
          StepImpRecArray 160 StepImpXformAt ptrs.xformsPtr ({ st' with solids := st'.solids ++
            [solNew] }).xforms caps.capXforms) ⋆ R) mS)
    exact sep_iff.mpr ⟨mFin, mRF, huF, hdF, ⟨hOutNe, hmF⟩, hmRF⟩
  · intro Jt hJt
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hEq : kBv.toNat = stepImpKBrepWithVoids := by
          have h := congrArg BitVec.toNat (by assumption : kBv = 28#64); exact h
        exact ⟨rfl, by simp [hEq]⟩
      · ftactic =>
        have hNe : kBv.toNat ≠ stepImpKBrepWithVoids := by
          intro h; apply (by assumption : ¬ kBv = 28#64)
          apply BitVec.eq_of_toNat_eq; exact h
        exact ⟨rfl, by simp [beq_eq_false_iff_ne.mpr hNe]⟩

private noncomputable def siParseOcsPayload (raw : List UInt8) (poff : Nat) :
    Option (Nat × Nat) := do
  let op0 ← stepImpSkipOpenName raw poff
  let op1 ← stepImpMatchChunk raw op0 42 1
  let op2 ← stepImpSkipWs raw op1
  let op3 ← stepImpMatchChunk raw op2 44 1
  let (vcsId, op4) ← stepImpParseRef raw op3
  let op5 ← stepImpSkipWs raw op4
  let op6 ← stepImpMatchChunk raw op5 44 1
  let (ob, _) ← stepImpParseBool raw op6
  some (vcsId, 2 + ob)

/-- Helper parsing `ORIENTED_CLOSED_SHELL` payload `('',*,#vcs,.T./.F.)`. -/
private theorem wp_solid_parse_ocs {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr : BitVec 64} {raw : List UInt8} {poff : Nat} {m : Mem 64}
    {h1 h2 : Ty.bool = i64.mask}
    {kCont : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hMax : raw.length ≤ stepImpMaxLen) (hPoLe : poff ≤ raw.length)
    (hBufM : StepImpBufAt bufPtr raw m)
    (hNone : siParseOcsPayload raw poff = none → Q (6, ()) m)
    (hSome : ∀ vcsId ob rfVcsBv obBv,
      siParseOcsPayload raw poff = some (vcsId, 2 + ob) →
      (rfVcsBv &&& 0xFFFFFFFF#64).toNat = vcsId →
      (2#64 ||| ((obBv >>> 1#64) &&& 1#64)).toNat = 2 + ob →
      wp Γ Q X (kCont (rfVcsBv, ()) (obBv, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var (BitVec.ofNat 64 poff),
          ()) fun r0 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r0.1, Arg.imm 42, Arg.imm 1,
          ()) fun r1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r1.1, ()) fun r2 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1, Arg.imm 44, Arg.imm 1,
          ()) fun r3 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun rVcs =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var rVcs.1, Arg.imm 0, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64) (Arg.var rVcs.1, Arg.imm 32,
          ())) fun rHi =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var rHi.1, ()) fun r5 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r5.1, Arg.imm 44,
            Arg.imm 1, ()) fun r6 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_bool"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r6.1, ()) fun rOb =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
          (Arg.var rOb.1, Arg.imm 0, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ())) (kCont rVcs rOb))) m := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hPoNat : (BitVec.ofNat 64 poff).toNat = poff := si_bv64_ofNat_toNat (by omega)
  have hPoNe := si_bv64_ofNat_ne_err hPoLe hMax
  have hStepM : ∀ {o : Option Nat} {ch : Nat}, (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then stepImpErr
       else stepImpOptOffBv (stepImpMatchChunk raw (stepImpOptOffBv o).toNat ch 1)) =
      stepImpOptOffBv (o >>= fun p => stepImpMatchChunk raw p ch 1) := by
    intro o ch hB; cases o with
    | none => simp [stepImpOptOffBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepW : ∀ {o : Option Nat}, (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then stepImpErr
       else stepImpOptOffBv (stepImpSkipWs raw (stepImpOptOffBv o).toNat)) =
      stepImpOptOffBv (o >>= stepImpSkipWs raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepR : ∀ {o : Option Nat}, (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then 0#64
       else stepImpOptRefBv (stepImpParseRef raw (stepImpOptOffBv o).toNat)) =
      stepImpOptRefBv (o >>= stepImpParseRef raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv, stepImpOptRefBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hStepB : ∀ {o : Option Nat}, (∀ p, o = some p → p ≤ raw.length) →
      (if stepImpOptOffBv o = stepImpErr then 0#64
       else stepImpOptBoolBv (stepImpParseBool raw (stepImpOptOffBv o).toNat)) =
      stepImpOptBoolBv (o >>= stepImpParseBool raw) := by
    intro o hB; cases o with
    | none => simp [stepImpOptOffBv, stepImpOptBoolBv]
    | some q =>
      have hq := hB q rfl
      rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
        si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
  have hOptV : ∀ {o : Option Nat}, (∀ p, o = some p → p ≤ raw.length) →
      stepImpOptOffBv o = stepImpErr ∨ (stepImpOptOffBv o).toNat ≤ raw.length := by
    intro o hB; cases o with
    | none => left; rfl
    | some q => right; dsimp only [stepImpOptOffBv]; rw [si_bv64_ofNat_toNat (by
                            have := hB q rfl; omega)]; exact hB q rfl
  let o0 := stepImpSkipOpenName raw poff
  have hB0 : ∀ p, o0 = some p → p ≤ raw.length := fun _ h => (si_skipOpenName_bounds hPoLe h).2
  let o1 := o0 >>= fun p => stepImpMatchChunk raw p 42 1
  have hB1 : ∀ p, o1 = some p → p ≤ raw.length := fun _ h => by
    cases h0' : o0 with
    | none => simp [o1, h0'] at h
    | some q => simp only [o1, h0'] at h; exact (si_matchChunk_bounds h).2
  let o2 := o1 >>= stepImpSkipWs raw
  have hB2 : ∀ p, o2 = some p → p ≤ raw.length := fun _ h => by
    cases h1' : o1 with
    | none => simp [o2, h1'] at h
    | some q => simp only [o2, h1'] at h; exact (si_skipWs_bounds (hB1 q h1') h).2
  let o3 := o2 >>= fun p => stepImpMatchChunk raw p 44 1
  have hB3 : ∀ p, o3 = some p → p ≤ raw.length := fun _ h => by
    cases h2' : o2 with
    | none => simp [o3, h2'] at h
    | some q => simp only [o3, h2'] at h; exact (si_matchChunk_bounds h).2
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := BitVec.ofNat 64 poff)
    (Or.inr (by rw [hPoNat]; exact hPoLe))
  rw [ite_eq_right hPoNe, hPoNat]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o0)
  dsimp only [Arg.val]
  rw [show (42 : BitVec 64).toNat = 42 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepM hB0]
  apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := stepImpOptOffBv o1) (hOptV hB1)
  rw [hStepW hB1]
  apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o2)
  dsimp only [Arg.val]
  rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    hStepM hB2]
  apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (posBv := stepImpOptOffBv o3) (hOptV hB3)
  rw [hStepR hB3]
  have hOcsEq : siParseOcsPayload raw poff = (do
      let (vcsId, op4) ← o3 >>= stepImpParseRef raw
      let (ob, _) ← ((stepImpSkipWs raw op4 >>= fun p => stepImpMatchChunk raw p 44 1) >>=
        stepImpParseBool raw)
      some (vcsId, 2 + ob)) := by
    unfold siParseOcsPayload; dsimp only [o3, o2, o1, o0, bind, Option.bind]
    cases stepImpSkipOpenName raw poff with
    | none => rfl
    | some q0 =>
      dsimp only; cases stepImpMatchChunk raw q0 42 1 with
      | none => rfl
      | some q1 =>
        dsimp only; cases stepImpSkipWs raw q1 with
        | none => rfl
        | some q2 =>
          dsimp only; cases stepImpMatchChunk raw q2 44 1 with
          | none => rfl
          | some q3 =>
            dsimp only; cases stepImpParseRef raw q3 with
            | none => rfl
            | some pr =>
              dsimp only; cases stepImpSkipWs raw pr.2 with
              | none => rfl
              | some q5 =>
                dsimp only; cases stepImpMatchChunk raw q5 44 1 with
                | none => rfl
                | some q6 => rfl
  cases hVcs : (o3 >>= stepImpParseRef raw) with
  | none =>
    dsimp only [stepImpOptRefBv]
    sym => fsteps_nogrp; ftactic =>
    rw [hOcsEq, hVcs]; rfl
  | some prV =>
    rcases prV with ⟨vcsId, op4⟩
    dsimp only [stepImpOptRefBv]
    have hVcsB : 1 ≤ vcsId ∧ vcsId < 2 ^ 32 ∧ op4 ≤ raw.length := by
      cases h3' : o3 with
      | none => simp [h3'] at hVcs
      | some q => simp only [h3'] at hVcs; have hb :=
          si_parseRef_bounds (hB3 q h3') hVcs; exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
    have hVcsNe := si_optRef_ne_zero (en := op4) hVcsB.1 hVcsB.2.1
    have hVcsLo := si_bv64_pack32_lo (en := op4) hVcsB.2.1
    have hVcsHi := si_bv64_pack32_shr (en := op4) (id := vcsId)
      (by unfold stepImpMaxLen at hMax; omega) hVcsB.2.1
    have hSh32 : (32 : BitVec 64) = 32#64 := rfl
    sym => fsteps_nogrp; ftactic =>
    have hP4Ne := si_bv64_ne_err
      (p := ((BitVec.ofNat 64 op4 <<< (32 : Nat)) ||| BitVec.ofNat 64 vcsId) >>> (32 : BitVec 64))
      (by rw [hSh32, hVcsHi]; exact hVcsB.2.2) hMax
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
      (posBv := ((BitVec.ofNat 64 op4 <<< (32 : Nat)) ||| BitVec.ofNat 64 vcsId) >>>
        (32 : BitVec 64))
      (Or.inr (by rw [hSh32, hVcsHi]; exact hVcsB.2.2))
    rw [ite_eq_right hP4Ne, hSh32, hVcsHi]
    let o5 := stepImpSkipWs raw op4
    have hB5 : ∀ p, o5 = some p → p ≤ raw.length := fun _ h => (si_skipWs_bounds hVcsB.2.2 h).2
    let o6 := o5 >>= fun p => stepImpMatchChunk raw p 44 1
    have hB6 : ∀ p, o6 = some p → p ≤ raw.length := fun _ h => by
      cases h5' : o5 with
      | none => simp [o6, h5'] at h
      | some q => simp only [o6, h5'] at h; exact (si_matchChunk_bounds h).2
    apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpOptOffBv o5)
    dsimp only [Arg.val]
    rw [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      hStepM hB5]
    apply wp_call_stepimp_parse_bool hParseBool hLenEq hBufM (posBv :=
      stepImpOptOffBv o6) (hOptV hB6)
    rw [hStepB hB6]
    cases hOb : (o6 >>= stepImpParseBool raw) with
    | none =>
      dsimp only [stepImpOptBoolBv]
      sym => fsteps_nogrp; ftactic =>
      have hSub : siParseOcsPayload raw poff = none := by
        rw [hOcsEq, hVcs]
        change (o6 >>= stepImpParseBool raw >>= fun pr => some (vcsId, 2 + pr.1)) = none
        rw [hOb]; rfl
      exact hSub
    | some prOb =>
      rcases prOb with ⟨ob, obEn⟩
      dsimp only [stepImpOptBoolBv]
      have hObB : ob ≤ 1 ∧ obEn ≤ raw.length := by
        cases h6' : o6 with
        | none => simp [h6'] at hOb
        | some q =>
          simp only [h6'] at hOb
          have hb := si_parseBool_bounds (hB6 q h6') hOb; exact ⟨hb.1, hb.2.2⟩
      have hObNe := si_optBool_ne_zero (en := obEn) hObB.1
      have hObBit := si_bv64_pack2_bit1 (en := obEn) (b := ob)
        (by unfold stepImpMaxLen at hMax; omega) hObB.1
      have hFvoEq : (2#64 ||| (((BitVec.ofNat 64 obEn <<< (2 : Nat)) |||
          (if ob = 1 then 3#64 else 1#64)) >>> 1#64 &&& 1#64)).toNat = 2 + ob := by
        have hBitEq : ((BitVec.ofNat 64 obEn <<< (2 : Nat)) |||
            (if ob = 1 then 3#64 else 1#64)) >>> 1#64 &&& 1#64 = BitVec.ofNat 64 ob := by
          apply BitVec.eq_of_toNat_eq; rw [hObBit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hBitEq]
        have : ob = 0 ∨ ob = 1 := by omega
        rcases this with h0 | h1 <;> subst_vars <;> decide
      sym => fsteps_nogrp; ftactic =>
      have hSub : siParseOcsPayload raw poff = some (vcsId, 2 + ob) := by
        rw [hOcsEq, hVcs]
        change (o6 >>= stepImpParseBool raw >>= fun pr => some (vcsId, 2 + pr.1)) =
          some (vcsId, 2 + ob)
        rw [hOb]; rfl
      exact hSome vcsId ob _ _ hSub hVcsLo hFvoEq

private noncomputable abbrev siSolidSt2Res (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (k pAftOut nsol : Nat) (st1 : StepImpSceneOutModel) :
    StepImpRes StepImpSceneOutModel :=
  if k == stepImpKBrepWithVoids then
    match (do
      let sp0 ← stepImpSkipWs raw pAftOut
      let sp1 ← stepImpMatchChunk raw sp0 44 1
      let sp2 ← stepImpSkipWs raw sp1
      stepImpMatchChunk raw sp2 40 1) with
    | none => .errSyntax
    | some sp3 => stepImpExtractVoidsFuel raw ents caps nsol (raw.length - sp3 + 1) sp3 st1
  else .ok st1

private noncomputable abbrev siVoidsStepRes (raw : List UInt8) (ents : List StepImpEntModel)
    (caps : StepImpSceneCaps) (vcsId nsol ob pAftOcs fuel' : Nat)
    (stL : StepImpSceneOutModel) : StepImpRes StepImpSceneOutModel :=
  match stepImpExtractShellPure raw ents caps vcsId nsol (2 + ob) stL with
  | .errCap => .errCap
  | .errSyntax => .errSyntax
  | .ok st' =>
    match stepImpSkipWs raw pAftOcs with
    | none => .errSyntax
    | some pNext =>
      if pNext ≥ raw.length then .errSyntax
      else if stepImpByteAt raw pNext == 44 then
        stepImpExtractVoidsFuel raw ents caps nsol fuel' (pNext + 1) st'
      else if stepImpByteAt raw pNext == 41 then .ok st'
      else .errSyntax

private theorem si_solid_at_voids {raw : List UInt8} {ents : List StepImpEntModel}
    {caps : StepImpSceneCaps} {eid k poff outerId pAftOut : Nat}
    {st st1 : StepImpSceneOutModel}
    (hLt : st.solids.length < caps.capSolids)
    (hRf : (stepImpSkipOpenName raw poff >>= stepImpParseRef raw) = some (outerId, pAftOut))
    (hSh : stepImpExtractShellPure raw ents caps outerId st.solids.length 1 st = .ok st1) :
    stepImpExtractSolidPure raw ents caps eid k poff st =
      match siSolidSt2Res raw ents caps k pAftOut st.solids.length st1 with
      | .errCap => .errCap
      | .errSyntax => .errSyntax
      | .ok st2 =>
        .ok { st2 with solids := st2.solids ++
          [{ entityId := eid, isVoids := if k == stepImpKBrepWithVoids then 1 else 0,
             shellStart := st.shells.length,
             shellCnt := st2.shells.length - st.shells.length }] } := by
  unfold stepImpExtractSolidPure siSolidSt2Res
  rw [ite_eq_right (by omega), hRf]; dsimp only; rw [hSh]; rfl

/-- 27b. `brep_stepimp_extract_solid_wp` -/
public theorem brep_stepimp_extract_solid_wp (Γ : Env)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hShell : Γ.Has "brep_stepimp_extract_shell" brepStepimpExtractShellSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hParseBool : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec) :
    ∀ xs m Q X, brepStepimpExtractSolidSpec xs m Q X →
      Func.wp Γ brep_stepimp_extract_solid.body xs m Q X := by
  dsimp [brep_stepimp_extract_solid]
  rintro ⟨idxPtr, eidBv, kBv, poffBv, outPtr, ⟨⟩⟩ m Q X
    ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, hPost⟩
  unfold Func.wp brep_stepimp_extract_solid_body
  have hIdxP := stepImpIdxRo_props hm hRo
  rcases hIdxP with ⟨_, _, _, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM, hSl⟩
  have hSc := si_scene_load_props hm
  have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt; have hOutLt64 := si_maxOut_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lNSolids; sym => fsteps_nogrp; ftactic =>
  apply wp_load_ro64 hSc.lCapSolids
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hGe : st.solids.length ≥ caps.capSolids := by
        have hc : caps.capSolids % 2 ^ 64 ≤ st.solids.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapSolids; have hL := hSc.hSolidsLe; unfold stepImpMaxOut at hC; omega
      unfold stepImpExtractSolidPure at hPost; rw [ite_eq_left hGe] at hPost
      exact hPost m (si_scene_to_raw_frame hm)
    · ftactic =>
      have hLtSol : st.solids.length < caps.capSolids := by
        have hc : ¬ caps.capSolids % 2 ^ 64 ≤ st.solids.length % 2 ^ 64 := by assumption
        have hC := hSc.hCapSolids; have hL := hSc.hSolidsLe; unfold stepImpMaxOut at hC; omega
      have hNsolNat : (BitVec.ofNat 64 st.solids.length).toNat = st.solids.length :=
        si_bv64_ofNat_toNat (by have := hSc.hCapSolids; omega)
      apply wp_load_ro64 hL0; sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL8; sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL16; sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hL24; sym => fsteps_nogrp; ftactic =>
      apply wp_load_ro64 hSc.lNShells; sym => fsteps_nogrp; ftactic =>
      have hPoNe := si_bv64_ne_err hPoLe hMax
      apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := poffBv) (Or.inr hPoLe)
      rw [ite_eq_right hPoNe]
      have hSB : ∀ p, stepImpSkipOpenName raw poffBv.toNat = some p → p ≤ raw.length :=
        fun _ h => (si_skipOpenName_bounds hPoLe h).2
      apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
        (posBv := stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat))
        (si_opt_pos_ok hSB hMax)
      have hRefStep :
          (if stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat) = stepImpErr then 0#64
           else stepImpOptRefBv
             (stepImpParseRef raw (stepImpOptOffBv (stepImpSkipOpenName raw poffBv.toNat)).toNat)) =
          stepImpOptRefBv (stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw) := by
        cases h : stepImpSkipOpenName raw poffBv.toNat with
        | none => simp [stepImpOptOffBv, stepImpOptRefBv]
        | some q =>
          have hq := hSB q h
          rw [stepImpOptOffBv, ite_eq_right (si_bv64_ofNat_ne_err hq hMax),
            si_bv64_ofNat_toNat (n := q) (by omega)]; rfl
      rw [hRefStep]
      cases hRfOut : (stepImpSkipOpenName raw poffBv.toNat >>= stepImpParseRef raw) with
      | none =>
        dsimp only [stepImpOptRefBv]
        sym => fsteps_nogrp; ftactic =>
        unfold stepImpExtractSolidPure at hPost; rw [ite_eq_right (by omega), hRfOut] at hPost
        exact hPost m (si_scene_to_raw_frame hm)
      | some prOut =>
        rcases prOut with ⟨outerId, pAftOut⟩
        dsimp only [stepImpOptRefBv]
        have hOutB : 1 ≤ outerId ∧ outerId < 2 ^ 32 ∧ pAftOut ≤ raw.length := by
          cases hS : stepImpSkipOpenName raw poffBv.toNat with
          | none => simp [hS] at hRfOut
          | some q => simp only [hS] at hRfOut; have hb :=
              si_parseRef_bounds (hSB q hS) hRfOut; exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
        have hOutRNe := si_optRef_ne_zero (en := pAftOut) hOutB.1 hOutB.2.1
        have hOutLo := si_bv64_pack32_lo (en := pAftOut) hOutB.2.1
        have hOutHi := si_bv64_pack32_shr (en := pAftOut) (id := outerId)
          (by unfold stepImpMaxLen at hMax; omega) hOutB.2.1
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepimp_extract_shell hShell hm hRo
          (csBv := ((BitVec.ofNat 64 pAftOut <<< (32 : Nat)) ||| BitVec.ofNat 64 outerId) &&&
            0xFFFFFFFF#64)
          (solBv := BitVec.ofNat 64 st.solids.length) (fvoBv := 1#64)
        · intro st1 hShOk m1 hm1
          rw [hOutLo, hNsolNat, show (1#64 : BitVec 64).toNat = 1 from rfl] at hShOk
          have hShP := si_extractShell_pres hShOk; dsimp only [stepImpOkRc]
          let st2Res := siSolidSt2Res raw ents caps kBv.toNat pAftOut st.solids.length st1
          rw [si_solid_at_voids hLtSol hRfOut hShOk] at hPost
          rw [show siSolidSt2Res raw ents caps kBv.toNat pAftOut st.solids.length st1 =
            st2Res from rfl] at hPost
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun _ m2 => ∃ st2, st2Res = .ok st2 ∧ st2.solids.length = st.solids.length ∧
                st.shells.length ≤ st2.shells.length ∧
                  (StepImpSceneOutAt outPtr ptrs caps st2 ⋆ R) m2)
          · rintro _ ⟨_, ⟨⟩⟩ m2 ⟨st2, hOk2, hSolEq2, hShGe2, hm2⟩
            rw [hOk2] at hPost; exact wp_solid_commit (by omega) hShGe2 hSolEq2 hm2 hPost
          · intro Jv hJv
            sym =>
              fsteps_nogrp
              · ftactic =>
                -- `k == BREP_WITH_VOIDS (28)`
                have hIsBwv : kBv.toNat = stepImpKBrepWithVoids := by
                  have h := congrArg BitVec.toNat (by assumption : kBv = 28#64); exact h
                have hBuf1 := (stepImpIdxRo_props hm1 hRo).2.2.2.2.2.2.2.2.2.1
                have hSh32 : (32 : BitVec 64) = 32#64 := rfl; have hPaNe := si_bv64_ne_err
                  (p := ((BitVec.ofNat 64 pAftOut <<< (32 : Nat)) ||| BitVec.ofNat 64 outerId) >>>
                    (32 : BitVec 64))
                  (by rw [hSh32, hOutHi]; exact hOutB.2.2) hMax
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1
                  (posBv := ((BitVec.ofNat 64 pAftOut <<< (32 : Nat)) ||| BitVec.ofNat 64 outerId)
                    >>> (32 : BitVec 64))
                  (Or.inr (by rw [hSh32, hOutHi]; exact hOutB.2.2))
                rw [ite_eq_right hPaNe, hSh32, hOutHi]
                let v0 := stepImpSkipWs raw pAftOut
                have hVb0 : ∀ p, v0 = some p → p ≤ raw.length :=
                  fun _ h => (si_skipWs_bounds hOutB.2.2 h).2
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := stepImpOptOffBv v0)
                dsimp only [Arg.val]; rw [show (44 : BitVec 64).toNat = 44 from rfl,
                  show (1 : BitVec 64).toNat = 1 from rfl,
                  si_opt_bind_bv (f := fun p => stepImpMatchChunk raw p 44 1) hVb0 hMax]
                let v1 := v0 >>= fun p => stepImpMatchChunk raw p 44 1
                have hVb1 : ∀ p, v1 = some p → p ≤ raw.length := fun _ h => by
                  cases h0' : v0 with
                  | none => simp [v1, h0'] at h
                  | some q => simp only [v1, h0'] at h; exact (si_matchChunk_bounds h).2
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1 (posBv := stepImpOptOffBv v1)
                  (si_opt_pos_ok hVb1 hMax)
                rw [si_opt_bind_bv hVb1 hMax]
                let v2 := v1 >>= stepImpSkipWs raw
                have hVb2 : ∀ p, v2 = some p → p ≤ raw.length := fun _ h => by
                  cases h1' : v1 with
                  | none => simp [v2, h1'] at h
                  | some q => simp only [v2, h1'] at h; exact (si_skipWs_bounds (hVb1 q h1') h).2
                apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := stepImpOptOffBv v2)
                dsimp only [Arg.val]; rw [show (40 : BitVec 64).toNat = 40 from rfl,
                  show (1 : BitVec 64).toNat = 1 from rfl,
                  si_opt_bind_bv (f := fun p => stepImpMatchChunk raw p 40 1) hVb2 hMax]
                have hVHdrEq : (do
                    let sp0 ← stepImpSkipWs raw pAftOut
                    let sp1 ← stepImpMatchChunk raw sp0 44 1
                    let sp2 ← stepImpSkipWs raw sp1
                    stepImpMatchChunk raw sp2 40 1) =
                      (v2 >>= fun p => stepImpMatchChunk raw p 40 1) := by
                  dsimp only [v2, v1, v0, bind, Option.bind]
                  cases stepImpSkipWs raw pAftOut with | none => rfl | some q0 =>
                  dsimp only
                  cases stepImpMatchChunk raw q0 44 1 with | none => rfl | some q1 => rfl
                cases hSp3 : (v2 >>= fun p => stepImpMatchChunk raw p 40 1) with
                | none =>
                  dsimp only [stepImpOptOffBv, stepImpErr]
                  sym => fsteps_nogrp; ftactic =>
                  have hErr : st2Res = .errSyntax := by
                    dsimp only [st2Res]; rw [hVHdrEq, hSp3]; simp [hIsBwv]
                  rw [hErr] at hPost; exact hPost m1 (si_scene_to_raw_frame hm1)
                | some sp3 =>
                  dsimp only [stepImpOptOffBv]
                  have hSp3Le : sp3 ≤ raw.length := by
                    cases h2' : v2 with
                    | none => simp [h2'] at hSp3
                    | some q => simp only [h2'] at hSp3; exact (si_matchChunk_bounds hSp3).2
                  have hSp3Ne := si_bv64_ofNat_ne_err hSp3Le hMax
                  have hSp3Nat := si_bv64_ofNat_toNat (n := sp3) (by omega)
                  have hSt2Eq : st2Res =
                      stepImpExtractVoidsFuel raw ents caps st.solids.length
                        (raw.length - sp3 + 1) sp3 st1 := by
                    dsimp only [st2Res]; rw [hVHdrEq, hSp3]; simp [hIsBwv]
                  sym => fsteps_nogrp; ftactic =>
                  floop_inv
                    (inv := fun (sp, dn, ()) ml => ∃ (stL : StepImpSceneOutModel) (fuel : Nat),
                        (StepImpSceneOutAt outPtr ptrs caps stL ⋆ R) ml ∧
                        stL.solids.length = st.solids.length ∧
                          st.shells.length ≤ stL.shells.length ∧
                        sp.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
                        (dn = 0 → raw.length - sp.toNat + 1 ≤ fuel ∧
                          st2Res = stepImpExtractVoidsFuel raw ents caps st.solids.length fuel
                            sp.toNat stL) ∧
                        (dn = 1 → st2Res = .ok stL))
                    (μ := fun (sp, dn, ()) => (raw.length - sp.toNat) * 2 +
                      (if dn = 0 then 1 else 0))
                  · fjump
                    refine ⟨st1, raw.length - sp3 + 1, hm1, by rw [hShP.2.1], by omega,
                      by rw [hSp3Nat]; exact hSp3Le, Or.inl rfl,
                      fun _ => ⟨by rw [hSp3Nat]; exact Nat.le_refl _, by rw [hSt2Eq, hSp3Nat]⟩,
                      fun h => absurd h (by decide)⟩
                  · rename_i ml hMeas stL fuel hml hSolL hShGeL hSpLe hDn hE0 hE1
                    have hIdxL := stepImpIdxRo_props hml hRo
                    rcases hIdxL with ⟨_, _, _, _, _, _, _, _, _, hBufL, hEntsL, _⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hd0 : dn = 0 := by assumption
                        obtain ⟨hFuelGe, hResEq⟩ := hE0 hd0
                        cases fuel with
                        | zero => omega
                        | succ fuel' =>
                          have hSpNe := si_bv64_ne_err hSpLe hMax
                          apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufL (posBv :=
                            sp) (Or.inr hSpLe)
                          rw [ite_eq_right hSpNe]
                          cases hRfOcs : stepImpParseRef raw sp.toNat with
                          | none =>
                            dsimp only [stepImpOptRefBv]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hResEq, stepImpExtractVoidsFuel.eq_2] at hPost
                            simp only [hRfOcs] at hPost; exact hPost ml (si_scene_to_raw_frame hml)
                          | some prOcs =>
                            rcases prOcs with ⟨ocsId, pAftOcs⟩
                            dsimp only [stepImpOptRefBv]
                            have hOcsB := si_parseRef_bounds hSpLe hRfOcs
                            have hOcsNe := si_optRef_ne_zero (en := pAftOcs) hOcsB.1 hOcsB.2.1
                            have hOcsLo := si_bv64_pack32_lo (en := pAftOcs) hOcsB.2.1
                            have hOcsHi := si_bv64_pack32_shr (en := pAftOcs) (id := ocsId)
                              (by unfold stepImpMaxLen at hMax; omega) hOcsB.2.1
                            sym => fsteps_nogrp; ftactic =>
                            apply wp_call_stepimp_find_entity hFind hNEq hEntsL
                            dsimp only [Arg.val]
                            rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl, hOcsLo]
                            cases hOcsI : stepImpFindEntity ents ocsId with
                            | none =>
                              dsimp only [stepImpOptOffBv, stepImpErr]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hResEq, stepImpExtractVoidsFuel.eq_2] at hPost
                              simp only [hRfOcs, hOcsI] at hPost
                              exact hPost ml (si_scene_to_raw_frame hml)
                            | some ocsI =>
                              dsimp only [stepImpOptOffBv]; have hOcsLt := si_findEntity_lt hOcsI
                              have hOcsIdxNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hOcsLt)
                                (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                              have hOcsFld := si_ent_load_field hEntsL hOcsLt
                              have hOcsInfo := hEntsL.2 ocsI hOcsLt; have hOcsSl := hSl ocsI hOcsLt
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_load_ro32 hOcsFld.2.1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hNeK : (ents[ocsI]'hOcsLt).kind ≠
                                    stepImpKOrientedClosedShell := by
                                    intro h; apply (by assumption : ¬ BitVec.ofNat 32 _ = 26)
                                    rw [h]; rfl
                                  rw [hResEq, stepImpExtractVoidsFuel.eq_2] at hPost
                                  simp only [hRfOcs, hOcsI, si_ent_getD hOcsLt, bne_iff_ne,
                                    eq_true hNeK, ↓reduceIte] at hPost
                                  exact hPost ml (si_scene_to_raw_frame hml)
                                · ftactic =>
                                  have hEqK : (ents[ocsI]'hOcsLt).kind =
                                    stepImpKOrientedClosedShell := by
                                    have h := congrArg BitVec.toNat
                                      (by assumption : BitVec.ofNat 32 _ = 26)
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOcsInfo.2.1] at h
                                    exact h
                                  apply wp_load_ro32 hOcsFld.2.2.1
                                  have hOcsPoEq : BitVec.setWidth 64
                                      (BitVec.ofNat 32 (ents[ocsI]'hOcsLt).payloadOff) =
                                      BitVec.ofNat 64 (ents[ocsI]'hOcsLt).payloadOff := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOcsInfo.2.2.1,
                                      Nat.mod_eq_of_lt (by omega)]
                                  sym => fsteps_nogrp; ftactic =>
                                  rw [hOcsPoEq]; dsimp only
                                  apply wp_solid_parse_ocs hSkipName hSkipWs hMatch hParseRef
                                    hParseBool hMax (by omega) hBufL
                                  · intro hOcsN
                                    rw [hResEq, stepImpExtractVoidsFuel.eq_2] at hPost
                                    dsimp only at hPost; rw [hRfOcs] at hPost; dsimp only at hPost
                                    rw [hOcsI] at hPost; dsimp only at hPost
                                    rw [si_ent_getD hOcsLt, hEqK] at hPost
                                    unfold siParseOcsPayload at hOcsN
                                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                      hOcsN] at hPost
                                    exact hPost ml (si_scene_to_raw_frame hml)
                                  · intro vcsId ob rfVcsBv obBv hOcsS hVcsLo hFvoEq
                                    dsimp only
                                    have hVStep : st2Res = siVoidsStepRes raw ents caps vcsId
                                        st.solids.length ob pAftOcs fuel' stL := by
                                      rw [hResEq, stepImpExtractVoidsFuel.eq_2]
                                      dsimp only; rw [hRfOcs]; dsimp only; rw [hOcsI]; dsimp only
                                      rw [si_ent_getD hOcsLt, hEqK]
                                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                      unfold siParseOcsPayload at hOcsS; rw [hOcsS]; rfl
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_stepimp_extract_shell hShell hml hRo
                                      (csBv := rfVcsBv &&& 0xFFFFFFFF#64)
                                      (solBv := BitVec.ofNat 64 st.solids.length)
                                      (fvoBv := 2#64 ||| ((obBv >>> (1 : Nat)) &&& 1#64))
                                    · intro st2 hVOk m2 hm2
                                      rw [hVcsLo, hNsolNat, show (obBv >>> (1 : Nat)) =
                                        (obBv >>> 1#64) from rfl, hFvoEq] at hVOk
                                      have hVP := si_extractShell_pres hVOk
                                      dsimp only [stepImpOkRc]
                                      have hBuf2 := (stepImpIdxRo_props hm2 hRo).2.2.2.2.2.2.2.2.2.1
                                      have hPoNe2 := si_bv64_ne_err
                                        (p := ((BitVec.ofNat 64 pAftOcs <<< (32 : Nat))
                                          ||| BitVec.ofNat 64 ocsId) >>> (32 : BitVec 64))
                                        (by rw [hSh32, hOcsHi]; exact hOcsB.2.2.2) hMax
                                      sym => fsteps_nogrp; ftactic =>
                                      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
                                        (posBv :=
                                          ((BitVec.ofNat 64 pAftOcs <<< (32 : Nat)) ||| BitVec.ofNat
                                            64 ocsId) >>> (32 : BitVec 64))
                                        (Or.inr (by rw [hSh32, hOcsHi]; exact hOcsB.2.2.2))
                                      rw [ite_eq_right hPoNe2, hSh32, hOcsHi]
                                      cases hWn : stepImpSkipWs raw pAftOcs with
                                      | none =>
                                        dsimp only [stepImpOptOffBv, stepImpErr]
                                        sym => fsteps_nogrp; ftactic =>
                                        rw [hVStep, hVOk, hWn] at hPost
                                        exact hPost m2 (si_scene_to_raw_frame hm2)
                                      | some pNext =>
                                        dsimp only [stepImpOptOffBv]
                                        have hWnb := si_skipWs_bounds hOcsB.2.2.2 hWn
                                        have hWnNe := si_bv64_ofNat_ne_err hWnb.2 hMax
                                        have hWnNat := si_bv64_ofNat_toNat (n := pNext) (by omega)
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hGeL : pNext ≥ raw.length := by
                                              have hc : raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by
                                                assumption
                                              unfold stepImpMaxLen at hMax; omega
                                            rw [hVStep, hVOk, hWn] at hPost
                                            simp only [hGeL, ↓reduceIte] at hPost
                                            exact hPost m2 (si_scene_to_raw_frame hm2)
                                          · ftactic =>
                                            have hLtL : pNext < raw.length := by
                                              have hc : ¬ raw.length % 2 ^ 64 ≤ pNext % 2 ^ 64 := by
                                                assumption
                                              unfold stepImpMaxLen at hMax; omega
                                            apply wp_join_group (ts := [i64, i64])
                                              (P := fun (sp', dn', ()) mJ => mJ = m2 ∧
                                                sp'.toNat ≤ raw.length ∧
                                                (dn' = 0 ∨ dn' = 1) ∧
                                                (raw.length - sp'.toNat) * 2 +
                                                  (if dn' = 0 then 1 else 0) <
                                                  (raw.length - sp.toNat) * 2 + 1 ∧
                                                (dn' = 0 → raw.length - sp'.toNat + 1 ≤ fuel' ∧
                                                  st2Res = stepImpExtractVoidsFuel raw ents caps
                                                    st.solids.length fuel' sp'.toNat st2) ∧
                                                (dn' = 1 → st2Res = .ok st2))
                                            · rintro _ ⟨sp', dn', ⟨⟩⟩ mJ ⟨hmJ, hsp', hdn', hMLt,
                                                hJ0, hJ1⟩
                                              rw [hmJ]
                                              apply hMeas (sp', dn', ()) m2
                                              · dsimp only; simp only [hd0, ↓reduceIte]; exact hMLt
                                              · exact ⟨st2, fuel', hm2,
                                                  by rw [hVP.2.1]; exact hSolL,
                                                  by omega, hsp', hdn', hJ0, hJ1⟩
                                            · intro Jc hJc
                                              have hLdByte := hBuf2.2 pNext hLtL
                                              sym => fsteps_nogrp; ftactic =>
                                              refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have h44 : stepImpByteAt raw pNext = 44 := by
                                                    have h := congrArg BitVec.toNat
                                                      (by assumption : BitVec.setWidth 64 _ = 44)
                                                    rw [si_bv64_byte_load] at h; exact h
                                                  have hP1Nat : (BitVec.ofNat 64 pNext +
                                                    (1 : BitVec 64)).toNat = pNext + 1 := by
                                                    rw [BitVec.toNat_add, hWnNat]; simp; omega
                                                  refine ⟨rfl, by rw [hP1Nat]; omega, Or.inl hd0,
                                                    by simp only [hd0, ↓reduceIte, hP1Nat]; omega,
                                                    fun _ => ⟨by rw [hP1Nat]; omega, by
                                                      rw [hVStep, hVOk, hWn]
                                                      simp only
                                                        [show ¬ (pNext ≥ raw.length) by omega,
                                                          ↓reduceIte,
                                                        h44, beq_self_eq_true, hP1Nat]⟩,
                                                    fun h => absurd (hd0.symm.trans h) (by decide)⟩
                                                · ftactic =>
                                                  have hNe44 : stepImpByteAt raw pNext ≠ 44 := by
                                                    intro h
                                                    apply (by assumption : ¬ BitVec.setWidth 64 _ =
                                                      44)
                                                    apply BitVec.eq_of_toNat_eq
                                                    rw [si_bv64_byte_load, h]; rfl
                                                  refine ⟨(raw[pNext]'hLtL).toBitVec, hLdByte, ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                      have h41 : stepImpByteAt raw pNext = 41 := by
                                                        have h := congrArg BitVec.toNat
                                                          (by assumption : BitVec.setWidth 64 _ =
                                                            41)
                                                        rw [si_bv64_byte_load] at h; exact h
                                                      have h1Ne0 : (1 : BitVec 64) ≠ 0 := by decide
                                                      refine ⟨rfl, by rw [hWnNat]; omega,
                                                        Or.inr rfl,
                                                        by simp only [h1Ne0, ↓reduceIte,
                                                          hWnNat]; omega,
                                                        fun h => absurd h h1Ne0, fun _ => by
                                                          rw [hVStep, hVOk, hWn]
                                                          simp only
                                                            [show ¬ (pNext ≥ raw.length) by omega,
                                                              ↓reduceIte,
                                                            h41, show (41 == 44) = false by decide,
                                                              Bool.false_eq_true,
                                                            beq_self_eq_true]⟩
                                                    · ftactic =>
                                                      have hNe41 : stepImpByteAt raw pNext ≠ 41 :=
                                                        by
                                                        intro h
                                                        apply (by assumption : ¬ BitVec.setWidth 64
                                                          _ = 41)
                                                        apply BitVec.eq_of_toNat_eq
                                                        rw [si_bv64_byte_load, h]; rfl
                                                      rw [hVStep, hVOk, hWn] at hPost
                                                      simp only
                                                        [show ¬ (pNext ≥ raw.length) by omega,
                                                          ↓reduceIte,
                                                        beq_eq_false_iff_ne.mpr hNe44,
                                                        beq_eq_false_iff_ne.mpr hNe41,
                                                          Bool.false_eq_true] at hPost
                                                      exact hPost m2 (si_scene_to_raw_frame hm2)
                                    · intro hVCap m2 hm2
                                      rw [hVcsLo, hNsolNat, show (obBv >>> (1 : Nat)) =
                                        (obBv >>> 1#64) from rfl, hFvoEq] at hVCap
                                      dsimp only [stepImpErrCapRc]
                                      sym => fsteps_nogrp; ftactic =>
                                      rw [hVStep, hVCap] at hPost; exact hPost m2 hm2
                                    · intro hVSyn m2 hm2
                                      rw [hVcsLo, hNsolNat, show (obBv >>> (1 : Nat)) =
                                        (obBv >>> 1#64) from rfl, hFvoEq] at hVSyn
                                      dsimp only [stepImpErrSyntaxRc]
                                      sym => fsteps_nogrp; ftactic =>
                                      rw [hVStep, hVSyn] at hPost; exact hPost m2 hm2
                      · ftactic =>
                        exact ⟨stL, hE1 (hDn.resolve_left (by assumption)), hSolL, hShGeL, hml⟩
              · ftactic =>
                have hNeBwv : kBv.toNat ≠ stepImpKBrepWithVoids := by
                  intro h; apply (by assumption : ¬ kBv = 28#64)
                  apply BitVec.eq_of_toNat_eq; exact h
                have hOk1 : st2Res = .ok st1 := by simp [st2Res, beq_eq_false_iff_ne.mpr hNeBwv]
                exact ⟨st1, hOk1, by rw [hShP.2.1], by omega, hm1⟩
        · intro hShCap m1 hm1
          rw [hOutLo, hNsolNat, show (1#64 : BitVec 64).toNat = 1 from rfl] at hShCap
          dsimp only [stepImpErrCapRc]; sym => fsteps_nogrp; ftactic =>
          unfold stepImpExtractSolidPure at hPost; rw [ite_eq_right (by omega), hRfOut] at hPost
          dsimp only at hPost; rw [hShCap] at hPost; exact hPost m1 hm1
        · intro hShSyn m1 hm1
          rw [hOutLo, hNsolNat, show (1#64 : BitVec 64).toNat = 1 from rfl] at hShSyn
          dsimp only [stepImpErrSyntaxRc]; sym => fsteps_nogrp; ftactic =>
          unfold stepImpExtractSolidPure at hPost; rw [ite_eq_right (by omega), hRfOut] at hPost
          dsimp only at hPost; rw [hShSyn] at hPost; exact hPost m1 hm1

public theorem wp_call_stepimp_extract_solid {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aK aPoff aOut : Arg Val i64}
      {idxPtr eidBv kBv poffBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st : StepImpSceneOutModel}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_extract_solid" brepStepimpExtractSolidSpec)
    (hPoLe : poffBv.toNat ≤ raw.length)
    (hm : (StepImpSceneOutAt outPtr ptrs caps st ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aK.val = kBv := by rfl) (h4 : aPoff.val = poffBv := by rfl) (h5 : aOut.val =
      outPtr := by rfl)
    (hkOk : ∀ st', stepImpExtractSolidPure raw ents caps eidBv.toNat kBv.toNat poffBv.toNat st =
      .ok st' →
      ∀ m', (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m')
    (hkCap : stepImpExtractSolidPure raw ents caps eidBv.toNat kBv.toNat poffBv.toNat st = .errCap →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrCapRc, PUnit.unit)) m')
    (hkSyn : stepImpExtractSolidPure raw ents caps eidBv.toNat kBv.toNat poffBv.toNat st =
      .errSyntax →
      ∀ m', (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_extract_solid" (aIdx, aEid, aK, aPoff, aOut, PUnit.unit) k) m := by
  cases hR : stepImpExtractSolidPure raw ents caps eidBv.toNat kBv.toNat poffBv.toNat st with
  | ok st' =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧
      (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkOk st' hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractSolidSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errCap =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrCapRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkCap hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractSolidSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | errSyntax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧
      (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSyn hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpExtractSolidSpec, vals]; rw [h1, h2, h3, h4, h5]
    refine ⟨bufPtr, entsPtr, raw, ents, ptrs, caps, st, R, hPoLe, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

#assert_std3 brep_stepimp_extract_vert_wp
#assert_std3 wp_call_stepimp_extract_vert
#assert_std3 brep_stepimp_extract_xform_wp
#assert_std3 wp_call_stepimp_extract_xform
#assert_std3 brep_stepimp_extract_solid_wp
#assert_std3 wp_call_stepimp_extract_solid

end LeanQbe.T.Examples.BRep.Proofs
