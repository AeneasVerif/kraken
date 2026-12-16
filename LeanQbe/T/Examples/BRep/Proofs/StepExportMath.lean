/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Spec.StepExport
public import LeanQbe.T.Examples.BRep.Ref.StepRelSpec
import LeanQbe.T.Examples.BRep.Proofs.StepRelSpecMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Pure Mathematical Bijection, ISO-10303-21 Framing & Heap Lemmas (`StepExportMath.lean`)

Proves (`<= std3`, `0 sorry`, `#assert_std3`, FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
1. **Zero Vertex Aliasing & Canonical `GeomVert ↔ CARTESIAN_POINT` / `VERTEX_POINT` Bijection**:
   * `stepCpId_injective`, `stepVpId_injective`, `geomVertOfCpId_leftInv`,
     `geomVertOfCpId_rightInv`, `geomVertOfVpId_leftInv`, `geomVertOfVpId_rightInv`.
   * Complete 6-tier pairwise disjointness across all 16 STEP entity ID ranges.
   * `stepSceneValid_zero_degenerate_edges`, `stepSceneValid_closed_loops`.
2. **Valid ISO-10303-21 / AP214 Framing**:
   * Output starts with `"ISO-10303-21;\nHEADER;\n"`, embeds the AP214 `AUTOMOTIVE_DESIGN`
     schema and `"ENDSEC;\nDATA;\n"`, contains every canonical `GeomVert` & `GeomEdge` record,
     and ends with `"ENDSEC;\nEND-ISO-10303-21;\n"`.
3. **Decimal, Chunk, `StepBufState`, and `StepSceneAt` Bridge Lemmas** for `StepExportCoreWp`
   and `StepExportEmitWp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Ref
open scoped LeanQbe.T.FC

/-! ## 1. Canonical `GeomVert` Entity-ID Bijection & 6-Tier Disjointness (`<= std3`) -/

public theorem stepCpId_injective {i j : Nat} (h : stepCpId i = stepCpId j) : i = j := by
  unfold stepCpId at h; omega

public theorem stepVpId_injective {i j : Nat} (h : stepVpId i = stepVpId j) : i = j := by
  unfold stepVpId at h; omega

public theorem stepCpId_ne_stepVpId (i j : Nat) : stepCpId i ≠ stepVpId j := by
  unfold stepCpId stepVpId; omega

public theorem geomVertOfCpId_leftInv (i : Nat) : geomVertOfCpId (stepCpId i) = some i := by
  unfold geomVertOfCpId stepCpId
  have h1 : 20 ≤ 20 + 2 * i ∧ (20 + 2 * i - 20) % 2 = 0 := by omega
  rw [ite_eq_left h1]; congr 1; omega

public theorem geomVertOfCpId_rightInv {id i : Nat} (h : geomVertOfCpId id = some i) :
    stepCpId i = id := by
  unfold geomVertOfCpId at h
  split at h
  · rename_i hc
    have hi : (id - 20) / 2 = i := Option.some.inj h
    unfold stepCpId; omega
  · cases h

public theorem geomVertOfVpId_leftInv (i : Nat) : geomVertOfVpId (stepVpId i) = some i := by
  unfold geomVertOfVpId stepVpId
  have h1 : 20 ≤ 20 + 2 * i + 1 ∧ (20 + 2 * i + 1 - 20) % 2 = 1 := by omega
  rw [ite_eq_left h1]; congr 1; omega

public theorem geomVertOfVpId_rightInv {id i : Nat} (h : geomVertOfVpId id = some i) :
    stepVpId i = id := by
  unfold geomVertOfVpId at h
  split at h
  · rename_i hc
    have hi : (id - 20) / 2 = i := Option.some.inj h
    unfold stepVpId; omega
  · cases h

/-- Every active `GeomVert` `i < nv` has both `stepCpId i` and `stepVpId i` strictly below
`stepEdgeBase nv`, guaranteeing zero aliasing with all Tiers 2–6 (including face surface
`CARTESIAN_POINT`s `stepFaceCpId`!). -/
public theorem stepGeomVertIds_lt_edgeBase {nv i : Nat} (hi : i < nv) :
    stepCpId i < stepEdgeBase nv ∧ stepVpId i < stepEdgeBase nv := by
  unfold stepCpId stepVpId stepEdgeBase; omega

/-- Strict monotonic separation of all 6 entity-ID tiers (`1`..`6`):
Tier 1 `[10, edgeBase)`, Tier 2 `[edgeBase, heBase)`, Tier 3 `[heBase, loopBase)`,
Tier 4 `[loopBase, faceBase)`, Tier 5 `[faceBase, shellBase)`, Tier 6 `[shellBase, +∞)`. -/
public theorem stepTier_bounds {nv ne nh nl nf i e h l f s : Nat}
    (hi : i < nv) (he : e < ne) (hh : h < nh) (hl : l < nl) (hf : f < nf) :
    stepCpId i < stepEdgeBase nv ∧
    stepVpId i < stepEdgeBase nv ∧
    (stepEdgeBase nv ≤ stepEdgeDirId nv e ∧ stepEdgeEcId nv e < stepHeBase nv ne) ∧
    (stepHeBase nv ne ≤ stepOeId nv ne h ∧ stepOeId nv ne h < stepLoopBase nv ne nh) ∧
    (stepLoopBase nv ne nh ≤ stepElId nv ne nh l ∧
      stepFbId nv ne nh l < stepFaceBase nv ne nh nl) ∧
    (stepFaceBase nv ne nh nl ≤ stepFaceCpId nv ne nh nl f ∧
      stepFaceAfId nv ne nh nl f < stepShellBase nv ne nh nl nf) ∧
    (stepShellBase nv ne nh nl nf ≤ stepCsId nv ne nh nl nf s ∧
      stepCsId nv ne nh nl nf s < stepMsbId nv ne nh nl nf s) := by
  simp only [stepCpId, stepVpId, stepEdgeDirId, stepEdgeEcId, stepOeId, stepElId, stepFbId,
    stepFaceCpId, stepFaceAfId, stepCsId, stepMsbId, stepShellBase, stepFaceBase, stepLoopBase,
    stepHeBase, stepEdgeBase]
  omega

/-- Zero aliasing between canonical `GeomVert` `CARTESIAN_POINT`s and face placement
`CARTESIAN_POINT`s (`stepCpId i ≠ stepFaceCpId nv ne nh nl f` for every `i < nv`). -/
public theorem stepCpId_ne_faceCpId {nv ne nh nl i f : Nat} (hi : i < nv) :
    stepCpId i ≠ stepFaceCpId nv ne nh nl f := by
  unfold stepCpId stepFaceCpId stepFaceBase stepLoopBase stepHeBase stepEdgeBase; omega

/-- Every validated `StepSceneValid` scene has zero degenerate `EDGE_CURVE`s: every edge
connects two distinct canonical `VERTEX_POINT` IDs inverting uniquely to active `GeomVert`s. -/
public theorem stepSceneValid_zero_degenerate_edges {sc : StepSceneModel}
    (hV : StepSceneValid sc) (e : Nat) (he : e < sc.edges.length) :
    let ed := sc.edges[e]'he
    stepVpId ed.vStart ≠ stepVpId ed.vEnd ∧
    geomVertOfVpId (stepVpId ed.vStart) = some ed.vStart ∧
    geomVertOfVpId (stepVpId ed.vEnd) = some ed.vEnd ∧
    ed.vStart < sc.verts.length ∧ ed.vEnd < sc.verts.length := by
  have hE := hV.1.1.2.2 e he
  dsimp only at hE ⊢
  refine ⟨fun hEq => hE.2.2.2.1 (stepVpId_injective hEq),
    geomVertOfVpId_leftInv _, geomVertOfVpId_leftInv _, hE.2.1, hE.2.2.1⟩

/-- Every `EDGE_LOOP` in a `StepSceneValid` scene has `>= 2` half-edges forming a strictly
closed chain of canonical `VERTEX_POINT` IDs (`0` broken loops). -/
public theorem stepSceneValid_closed_loops {sc : StepSceneModel}
    (hV : StepSceneValid sc) (l : Nat) (hl : l < sc.loops.length) :
    let lp := sc.loops[l]'hl
    2 ≤ lp.heCnt ∧
    ∀ k : Nat, k < lp.heCnt →
      let h0 := lp.heStart + k
      let h1 := lp.heStart + (if k + 1 = lp.heCnt then 0 else k + 1)
      stepVpId (stepHeEndVert sc h0) = stepVpId (stepHeStartVert sc h1) := by
  have hL := hV.1.2.2.1 l hl
  have hC := hV.2 l hl
  dsimp only at hL hC ⊢
  refine ⟨hL.1, fun k hk => congrArg stepVpId (hC k hk)⟩

/-- Upper bound on all 6-tier + ABSR/SDR entity IDs when `StepCountsValid sc` holds (`< 2^33`). -/
public theorem stepShellBase_lt_2_33 {sc : StepSceneModel} (hC : StepCountsValid sc) :
    stepShellBase sc.verts.length sc.edges.length sc.hes.length sc.loops.length sc.faces.length +
      2 * sc.nSheets + 2 < 2 ^ 33 := by
  unfold StepCountsValid stepMaxCount at hC
  unfold stepShellBase stepFaceBase stepLoopBase stepHeBase stepEdgeBase
  omega

/-- Root entities `#1..#17` are strictly disjoint from Tier-1..6 (`>= 20`), and `ABSR`/`SDR`
are strictly above every shell/solid ID. -/
public theorem stepRootIds_disjoint_tiers {nv ne nh nl nf ns i s : Nat}
    (hs : s < ns) :
    17 < stepCpId i ∧
    stepMsbId nv ne nh nl nf s < stepAbsrId nv ne nh nl nf ns ∧
    stepAbsrId nv ne nh nl nf ns < stepSdrId nv ne nh nl nf ns := by
  simp only [stepCpId, stepMsbId, stepSdrId, stepAbsrId]
  omega

/-- All 4 complex entities emitted in `#9, #10, #11, #13` satisfy `StepRelSpec.StepComplexSorted`
(strict ISO 10303-21 Section 12.2.5.3 ASCII alphabetical keyword ordering). -/
public theorem stepExport_root_complex_sorted :
    StepComplexSorted ["LENGTH_UNIT", "NAMED_UNIT", "SI_UNIT"] ∧
    StepComplexSorted ["NAMED_UNIT", "PLANE_ANGLE_UNIT", "SI_UNIT"] ∧
    StepComplexSorted ["NAMED_UNIT", "SI_UNIT", "SOLID_ANGLE_UNIT"] ∧
    StepComplexSorted
      ["GEOMETRIC_REPRESENTATION_CONTEXT", "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT",
       "GLOBAL_UNIT_ASSIGNED_CONTEXT", "REPRESENTATION_CONTEXT"] := by
  simp only [StepComplexSorted, stepAsciiLt]
  refine ⟨⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩,
          ⟨by decide +kernel, ⟨by decide +kernel, ⟨by decide +kernel, trivial⟩⟩⟩⟩

#assert_std3 stepRootIds_disjoint_tiers
#assert_std3 stepExport_root_complex_sorted

#assert_std3 stepCpId_injective
#assert_std3 stepVpId_injective
#assert_std3 stepCpId_ne_stepVpId
#assert_std3 geomVertOfCpId_leftInv
#assert_std3 geomVertOfCpId_rightInv
#assert_std3 geomVertOfVpId_leftInv
#assert_std3 geomVertOfVpId_rightInv
#assert_std3 stepGeomVertIds_lt_edgeBase
#assert_std3 stepTier_bounds
#assert_std3 stepCpId_ne_faceCpId
#assert_std3 stepSceneValid_zero_degenerate_edges
#assert_std3 stepSceneValid_closed_loops
#assert_std3 stepShellBase_lt_2_33

/-! ## 2. Valid ISO-10303-21 / AP214 Framing & Record-Inclusion Theorems (`<= std3`) -/

private theorem asciiBytes_append (a b : String) :
    asciiBytes (a ++ b) = asciiBytes a ++ asciiBytes b := by
  unfold asciiBytes
  rw [String.toList_append, List.map_append]

private theorem stepHeaderAp214Prefix_split_iso :
    stepHeaderAp214PrefixBytes = asciiBytes "ISO-10303-21;\nHEADER;\n" ++
      asciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n" ++
         "ENDSEC;\n" ++
         "DATA;\n" ++
         "#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2009,#1);\n") := by
  decide +kernel

private theorem stepHeaderAp242Prefix_split_iso :
    stepHeaderAp242PrefixBytes = asciiBytes "ISO-10303-21;\nHEADER;\n" ++
      asciiBytes
        ("FILE_DESCRIPTION(('LeanQbe BRep AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" ++
           " { 1 0 10303 442 1 1 4 }'));\n" ++
         "ENDSEC;\n" ++
         "DATA;\n" ++
         "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") := by
  decide +kernel

private theorem stepHeaderAp214Prefix_split_data :
    stepHeaderAp214PrefixBytes =
      asciiBytes
        ("ISO-10303-21;\n" ++
         "HEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n") ++
      asciiBytes "ENDSEC;\nDATA;\n" ++
      asciiBytes
        ("#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2009,#1);\n") := by
  decide +kernel

private theorem stepHeaderAp242Prefix_split_data :
    stepHeaderAp242PrefixBytes =
      asciiBytes
        ("ISO-10303-21;\n" ++
         "HEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" ++
           " { 1 0 10303 442 1 1 4 }'));\n") ++
      asciiBytes "ENDSEC;\nDATA;\n" ++
      asciiBytes
        ("#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") := by
  decide +kernel

private theorem stepHeaderAp214Prefix_split_schema :
    stepHeaderAp214PrefixBytes =
      asciiBytes
        ("ISO-10303-21;\n" ++
         "HEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep AP214'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('") ++
      asciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++
      asciiBytes
        ("'));\nENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('automotive design');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'automotive_design',2009,#1);\n") := by
  decide +kernel

private theorem stepHeaderAp242Prefix_split_schema :
    stepHeaderAp242PrefixBytes =
      asciiBytes
        ("ISO-10303-21;\n" ++
         "HEADER;\n" ++
         "FILE_DESCRIPTION(('LeanQbe BRep AP242'),'2;1');\n" ++
         "FILE_NAME('brep.stp','2026-12-14T00:00:00',('brep'),(''),'','','');\n" ++
         "FILE_SCHEMA(('") ++
      asciiBytes "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++
      asciiBytes
        ("'));\nENDSEC;\nDATA;\n" ++
         "#1=APPLICATION_CONTEXT('managed model based 3d engineering');\n" ++
         "#2=APPLICATION_PROTOCOL_DEFINITION('international standard'," ++
           "'ap242_managed_model_based_3d_engineering',2013,#1);\n") := by
  decide +kernel

private theorem list_prefix_append {α : Type} {xs p r rest : List α} (h : xs = p ++ r) :
    ∃ suf, xs ++ rest = p ++ suf :=
  ⟨r ++ rest, by rw [h, List.append_assoc]⟩

private theorem list_mid_append {α : Type} {xs p m r rest : List α} (h : xs = p ++ m ++ r) :
    ∃ pre suf, xs ++ rest = pre ++ m ++ suf :=
  ⟨p, r ++ rest, by rw [h]; simp only [List.append_assoc]⟩

public theorem stepExportBytes_starts_with_iso (sc : StepSceneModel) :
    ∃ suf : List UInt8,
      stepExportBytes sc = asciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf := by
  unfold stepExportBytes stepSceneHeaderBytes
  by_cases h : sc.flags % 2 = 1
  · rw [ite_eq_left h]
    unfold stepHeaderAp242Bytes
    simpa only [List.append_assoc] using
      list_prefix_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
        stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
        stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp242Prefix_split_iso
  · rw [ite_eq_right h]
    unfold stepHeaderBytes
    simpa only [List.append_assoc] using
      list_prefix_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
        stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
        stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp214Prefix_split_iso

public theorem stepExportBytes_ends_with_end_iso (sc : StepSceneModel) :
    ∃ pre : List UInt8,
      stepExportBytes sc = pre ++ asciiBytes "ENDSEC;\nEND-ISO-10303-21;\n" := by
  unfold stepExportBytes stepFooterBytes
  exact ⟨stepSceneHeaderBytes sc ++ stepVertsBytes sc ++ stepEdgesBytes sc ++
    stepHesBytes sc ++ stepLoopsBytes sc ++ stepFacesBytes sc ++ stepShellsBytes sc,
    by simp only [List.append_assoc]⟩

public theorem stepExportBytes_contains_data_sec (sc : StepSceneModel) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc = pre ++ asciiBytes "ENDSEC;\nDATA;\n" ++ suf := by
  unfold stepExportBytes stepSceneHeaderBytes
  by_cases h : sc.flags % 2 = 1
  · rw [ite_eq_left h]
    unfold stepHeaderAp242Bytes
    simpa only [List.append_assoc] using
      list_mid_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
        stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
        stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp242Prefix_split_data
  · rw [ite_eq_right h]
    unfold stepHeaderBytes
    simpa only [List.append_assoc] using
      list_mid_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
        stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
        stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp214Prefix_split_data

public theorem stepExportBytes_contains_ap214_schema (sc : StepSceneModel)
    (hAp214 : sc.flags % 2 = 0) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc =
        pre ++ asciiBytes "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" ++ suf := by
  unfold stepExportBytes stepSceneHeaderBytes
  rw [ite_eq_right (by omega : ¬ sc.flags % 2 = 1)]
  unfold stepHeaderBytes
  simpa only [List.append_assoc] using
    list_mid_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
      stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
      stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp214Prefix_split_schema

public theorem stepExportBytes_contains_ap242_schema (sc : StepSceneModel)
    (hAp242 : sc.flags % 2 = 1) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc =
        pre ++ asciiBytes
          "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ++ suf := by
  unfold stepExportBytes stepSceneHeaderBytes
  rw [ite_eq_left hAp242]
  unfold stepHeaderAp242Bytes
  simpa only [List.append_assoc] using
    list_mid_append (rest := stepRootProdBytes ++ stepRootUnitsBytes ++ stepRootOriginBytes ++
      stepVertsBytes sc ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
      stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes) stepHeaderAp242Prefix_split_schema

public theorem stepExportBytes_contains_absr_sdr (sc : StepSceneModel) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc = pre ++ stepAbsrSdrBytes sc ++ suf := by
  unfold stepExportBytes stepShellsBytes
  exact ⟨stepSceneHeaderBytes sc ++ stepVertsBytes sc ++ stepEdgesBytes sc ++
      stepHesBytes sc ++ stepLoopsBytes sc ++ stepFacesBytes sc ++
      stepRangeBytes sc.nSheets (fun s => stepShellOneBytes sc s),
    stepFooterBytes, by simp only [List.append_assoc]⟩

public theorem stepRangeBytes_zero (f : Nat → List UInt8) : stepRangeBytes 0 f = [] := by
  simp [stepRangeBytes]

public theorem stepRangeBytes_succ (n : Nat) (f : Nat → List UInt8) :
    stepRangeBytes (n + 1) f = stepRangeBytes n f ++ f n := by
  simp [stepRangeBytes, List.range_succ]

public theorem stepRangeBytes_contains {n i : Nat} (hi : i < n) (f : Nat → List UInt8) :
    ∃ pre suf : List UInt8, stepRangeBytes n f = pre ++ f i ++ suf := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [stepRangeBytes_succ]
    by_cases hEq : i = k
    · subst hEq; exact ⟨stepRangeBytes i f, [], by simp⟩
    · obtain ⟨pre, suf, hS⟩ := ih (by omega)
      exact ⟨pre, suf ++ f k, by rw [hS]; simp only [List.append_assoc]⟩

public theorem getD_eq_getElem_step {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

public theorem stepExportBytes_contains_vert_record (sc : StepSceneModel)
    (i : Nat) (hi : i < sc.verts.length) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc = pre ++ stepVertOneBytes i (sc.verts[i]'hi) ++ suf := by
  obtain ⟨p, s, hR⟩ := stepRangeBytes_contains hi
    (fun k => stepVertOneBytes k (sc.verts.getD k default))
  rw [getD_eq_getElem_step sc.verts i hi] at hR
  unfold stepExportBytes stepVertsBytes
  rw [hR]
  exact ⟨stepSceneHeaderBytes sc ++ p,
    s ++ stepEdgesBytes sc ++ stepHesBytes sc ++ stepLoopsBytes sc ++
      stepFacesBytes sc ++ stepShellsBytes sc ++ stepFooterBytes,
    by simp only [List.append_assoc]⟩

public theorem stepExportBytes_contains_edge_record (sc : StepSceneModel)
    (e : Nat) (he : e < sc.edges.length) :
    ∃ pre suf : List UInt8,
      stepExportBytes sc =
        pre ++ stepEdgeOneBytes sc.verts.length e (sc.edges[e]'he) ++ suf := by
  obtain ⟨p, s, hR⟩ := stepRangeBytes_contains he
    (fun k => stepEdgeOneBytes sc.verts.length k (sc.edges.getD k default))
  rw [getD_eq_getElem_step sc.edges e he] at hR
  unfold stepExportBytes stepEdgesBytes
  rw [hR]
  exact ⟨stepSceneHeaderBytes sc ++ stepVertsBytes sc ++ p,
    s ++ stepHesBytes sc ++ stepLoopsBytes sc ++ stepFacesBytes sc ++
      stepShellsBytes sc ++ stepFooterBytes,
    by simp only [List.append_assoc]⟩

#assert_std3 stepExportBytes_starts_with_iso
#assert_std3 stepExportBytes_ends_with_end_iso
#assert_std3 stepExportBytes_contains_data_sec
#assert_std3 stepExportBytes_contains_ap214_schema
#assert_std3 stepExportBytes_contains_ap242_schema
#assert_std3 stepExportBytes_contains_absr_sdr
#assert_std3 stepExportBytes_contains_vert_record
#assert_std3 stepExportBytes_contains_edge_record

/-! ## 3. Chunk, Decimal & Fixed-Point Arithmetic Lemmas -/

public theorem chunkBytesLE_length (w n : Nat) : (chunkBytesLE w n).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih => simp [chunkBytesLE, ih]

public theorem chunkBytesLE_succ_right (w k : Nat) :
    chunkBytesLE w (k + 1) = chunkBytesLE w k ++ [UInt8.ofNat ((w / 256 ^ k) % 256)] := by
  induction k generalizing w with
  | zero => simp [chunkBytesLE]
  | succ m ih =>
    change UInt8.ofNat (w % 256) :: chunkBytesLE (w / 256) (m + 1) =
      (UInt8.ofNat (w % 256) :: chunkBytesLE (w / 256) m) ++
        [UInt8.ofNat ((w / 256 ^ (m + 1)) % 256)]
    rw [List.cons_append]
    congr 1
    rw [ih (w / 256), Nat.div_div_eq_div_mul, Nat.mul_comm 256 (256 ^ m), ← Nat.pow_succ]

public theorem decFixedBytes_length (d n : Nat) : (decFixedBytes d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ k ih => simp [decFixedBytes, ih]

public theorem decFixedBytes_succ_left (k n : Nat) :
    decFixedBytes (k + 1) n = UInt8.ofNat (48 + (n / 10 ^ k) % 10) :: decFixedBytes k n := by
  induction k generalizing n with
  | zero => simp [decFixedBytes]
  | succ m ih =>
    have h1 : decFixedBytes (m + 1 + 1) n =
        decFixedBytes (m + 1) (n / 10) ++ [UInt8.ofNat (48 + n % 10)] := rfl
    rw [h1, ih (n / 10), List.cons_append, Nat.div_div_eq_div_mul, Nat.mul_comm 10 (10 ^ m),
      ← Nat.pow_succ]
    rfl

private theorem decNatLenAux_eq_of_lt_pow :
    ∀ (fuel n : Nat), n < 10 ^ fuel →
      decNatLenAux (fuel + 1) n = decNatLenAux fuel n
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0; rfl
  | fuel + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; rfl
    · change (if n = 0 then 0 else 1 + decNatLenAux (fuel + 1) (n / 10)) =
        (if n = 0 then 0 else 1 + decNatLenAux fuel (n / 10))
      simp only [h0, ↓reduceIte]
      have hdiv : n / 10 < 10 ^ fuel := by
        rw [Nat.pow_succ] at hn; omega
      rw [decNatLenAux_eq_of_lt_pow fuel (n / 10) hdiv]

private theorem decNatLenAux_ge_pow :
    ∀ (fuel n : Nat), 0 < n → n < 10 ^ fuel →
      1 ≤ decNatLenAux fuel n ∧ decNatLenAux fuel n ≤ fuel ∧
      10 ^ (decNatLenAux fuel n - 1) ≤ n ∧ n < 10 ^ (decNatLenAux fuel n)
  | 0, n, hpos, hn => by simp at hn; omega
  | fuel + 1, n, hpos, hn => by
    have hne : n ≠ 0 := by omega
    simp only [decNatLenAux, hne, ↓reduceIte]
    by_cases hlt10 : n < 10
    · have hd0 : n / 10 = 0 := Nat.div_eq_of_lt hlt10
      have haux0 : decNatLenAux fuel 0 = 0 := by cases fuel <;> rfl
      rw [hd0, haux0]
      exact ⟨by omega, by omega, by simp; omega, by simpa using hlt10⟩
    · have hdpos : 0 < n / 10 := by omega
      have hdlt : n / 10 < 10 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      obtain ⟨h1, h2, h3, h4⟩ := decNatLenAux_ge_pow fuel (n / 10) hdpos hdlt
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have heq : 1 + decNatLenAux fuel (n / 10) - 1 = decNatLenAux fuel (n / 10) := by omega
        rw [heq]
        have hstep : 10 ^ (decNatLenAux fuel (n / 10) - 1) * 10 ≤ (n / 10) * 10 :=
          Nat.mul_le_mul_right 10 h3
        have hp : 10 ^ (decNatLenAux fuel (n / 10) - 1) * 10 = 10 ^ decNatLenAux fuel (n / 10) := by
          rw [← Nat.pow_succ, show (decNatLenAux fuel (n / 10) - 1).succ =
            decNatLenAux fuel (n / 10) by omega]
        omega
      · rw [Nat.add_comm 1 _, Nat.pow_succ]; omega

public theorem decNatLen_bounds {n : Nat} (hn : n < 2 ^ 64) :
    1 ≤ decNatLen n ∧ decNatLen n ≤ 20 ∧
    (0 < n → 10 ^ (decNatLen n - 1) ≤ n ∧ n < 10 ^ decNatLen n) := by
  have h20 : n < 10 ^ 20 := by
    have : 2 ^ 64 < 10 ^ 20 := by decide
    omega
  have h21 : n < 10 ^ 21 := by
    have : 10 ^ 20 < 10 ^ 21 := by decide
    omega
  unfold decNatLen
  split
  · rename_i hlt
    refine ⟨by omega, by omega, fun hpos => ⟨by simp; omega, by simpa using hlt⟩⟩
  · rename_i hge
    have hpos : 0 < n := by omega
    rw [decNatLenAux_eq_of_lt_pow 20 n h20]
    obtain ⟨h1, h2, h3, h4⟩ := decNatLenAux_ge_pow 20 n hpos h20
    exact ⟨h1, h2, fun _ => ⟨h3, h4⟩⟩

public theorem decNatLenAux_step {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    decNatLenAux 21 n = 1 + decNatLenAux 21 (n / 10) := by
  have h20 : n < 10 ^ 20 := by
    have : 2 ^ 64 < 10 ^ 20 := by decide
    omega
  have h20d : n / 10 < 10 ^ 20 := by omega
  have hne : n ≠ 0 := by omega
  rw [show decNatLenAux 21 n = 1 + decNatLenAux 20 (n / 10) by simp [decNatLenAux, hne]]
  rw [decNatLenAux_eq_of_lt_pow 20 (n / 10) h20d]

public theorem decNatBytes_length (n : Nat) : (decNatBytes n).length = decNatLen n :=
  decFixedBytes_length _ _

public theorem decNatBytes_zero : decNatBytes 0 = [UInt8.ofNat 48] := by decide

public theorem div_pow10_eq_zero_of_lt {n k : Nat} (h : n < 10 ^ k) : n / 10 ^ k = 0 :=
  Nat.div_eq_of_lt h

public theorem div_pow10_pos_of_le {n k : Nat} (h : 10 ^ k ≤ n) : 0 < n / 10 ^ k := by
  have hp : 0 < 10 ^ k := Nat.pow_pos (by decide)
  exact Nat.div_pos h hp

/-! ## 4. BitVec Arithmetic Helpers (`0` `bv_omega`) -/

public theorem bv32_zext64_toNat_st (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_ofNat_toNat_st {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofInt_toInt_st {x : Int} (hx : I64InBounds x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rcases hx with ⟨hlo, hhi⟩
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

public theorem bv64_neg_toNat_eq_natAbs {v : BitVec 64} (hneg : v.toInt < 0) :
    (0#64 - v).toNat = v.toInt.natAbs := by
  have hlt := v.isLt
  have hti := BitVec.toInt_eq_toNat_cond (x := v)
  have hsub : (0#64 - v).toNat = (2 ^ 64 - v.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp
  split at hti <;> omega

public theorem bv64_nonneg_toNat_eq_natAbs {v : BitVec 64} (hnn : ¬ v.toInt < 0) :
    v.toNat = v.toInt.natAbs := by
  have hlt := v.isLt
  have hti := BitVec.toInt_eq_toNat_cond (x := v)
  split at hti <;> omega

public theorem bv64_mul_eq_st (base i : BitVec 64) (c : Nat) :
    base + i * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]

public theorem bv64_add_toNat_st {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_sub_toNat_st {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv64_div_rem_toNat (v : BitVec 64) (d : Nat) (hd : d < 2 ^ 64) :
    (v / BitVec.ofNat 64 d).toNat = v.toNat / d ∧
    (v - (v / BitVec.ofNat 64 d) * BitVec.ofNat 64 d).toNat = v.toNat % d := by
  have hlt := v.isLt
  have hdBv : (BitVec.ofNat 64 d).toNat = d := bv64_ofNat_toNat_st hd
  have hDiv : (v / BitVec.ofNat 64 d).toNat = v.toNat / d := by
    rw [BitVec.toNat_udiv, hdBv]
  have hMulLe : (v.toNat / d) * d ≤ v.toNat := Nat.div_mul_le_self v.toNat d
  have hMul : ((v / BitVec.ofNat 64 d) * BitVec.ofNat 64 d).toNat = (v.toNat / d) * d := by
    rw [BitVec.toNat_mul, hDiv, hdBv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hDiv, ?_⟩
  rw [bv64_sub_toNat_st (by rw [hMul]; exact hMulLe), hMul]
  have hdm := Nat.div_add_mod v.toNat d
  have hmc : v.toNat / d * d = d * (v.toNat / d) := Nat.mul_comm _ _
  omega

public theorem bv64_shr8_toNat (v : BitVec 64) :
    (v >>> (8 : BitVec 64)).toNat = v.toNat / 256 := by
  have h : (v >>> (8 : BitVec 64)).toNat = v.toNat >>> (8 : BitVec 64).toNat :=
    BitVec.toNat_ushiftRight v 8
  rw [h, show (8 : BitVec 64).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow]

public theorem bv64_and_ff_setWidth8 (v : BitVec 64) :
    (v &&& 255#64).setWidth 8 = (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (255#64 : BitVec 64).toNat = 255 := rfl
  have hand : v.toNat &&& 255 = v.toNat % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod v.toNat 8
  have hmod : v.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h255, hand, UInt8.toNat_toBitVec,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod]

/-! ## 5. `StepBufState` Separation-Logic Algebra (`0` `sep_ac`) -/

public theorem stepBufState_init {bufPtr : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hCap : cap ≤ stepMaxCap) (hm : (region bufPtr cap ⋆ R) m) :
    (StepBufState bufPtr cap 0#64 [] ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepBufState
  refine ⟨hCap, ?_⟩
  rw [ite_eq_left (by simp : ([] : List UInt8).length ≤ cap)]
  refine ⟨rfl, ?_⟩
  have hnil : bytes bufPtr [] = emp := by
    rw [← byteArr_eq_bytes bufPtr [] (by decide), byteArr_nil]
  rw [hnil, List.length_nil, ptr_add_zero, Nat.sub_zero]
  fperm h0

public theorem stepBufState_ovf_append {bufPtr : BitVec 64} {cap : Nat} {bs xs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepBufState bufPtr cap stepOvf bs ⋆ R) m) :
    (StepBufState bufPtr cap stepOvf (bs ++ xs) ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepBufState at h0 ⊢
  rcases h0 with ⟨hCap, hBody⟩
  refine ⟨hCap, ?_⟩
  split at hBody
  · exfalso
    rcases hBody with ⟨hEq, _⟩
    have h1 := congrArg BitVec.toNat hEq
    have hMax : stepMaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    have hOvf : stepOvf.toNat = 0xFFFFFFFFFFFFFFFF := rfl
    rw [hOvf, bv64_ofNat_toNat_st (by omega)] at h1
    omega
  · rename_i hGt
    rw [ite_eq_right (by simp; omega)]
    exact hBody

public theorem stepBufState_to_ovf {bufPtr : BitVec 64} {cap : Nat} {pos : BitVec 64}
    {bs xs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hGt : cap < (bs ++ xs).length)
    (hm : (StepBufState bufPtr cap pos bs ⋆ R) m) :
    (StepBufState bufPtr cap stepOvf (bs ++ xs) ⋆ R) m := by
  refine sep_mono (fun m0 h0 => ?_) hm
  unfold StepBufState at h0 ⊢
  rcases h0 with ⟨hCap, hBody⟩
  refine ⟨hCap, ?_⟩
  rw [ite_eq_right (by omega)]
  refine ⟨rfl, ?_⟩
  split at hBody
  · rename_i hLe
    rcases hBody with ⟨_, hMem⟩
    have h1 : (region bufPtr bs.length ⋆
        region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) m0 :=
      sep_mono (fun _ hx => bytes_to_region hx) hMem
    have hMax : stepMaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    rwa [region_merge_of_sum (n := cap) rfl (by omega) (by omega)] at h1
  · exact hBody.2

public theorem stepBufState_active_elim {bufPtr : BitVec 64} {cap : Nat} {pos : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hNe : pos ≠ stepOvf)
    (hm : (StepBufState bufPtr cap pos bs ⋆ R) m) :
    cap ≤ stepMaxCap ∧ bs.length ≤ cap ∧ pos = BitVec.ofNat 64 bs.length ∧
    (bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hCap, hBody⟩, hR⟩
  split at hBody
  · rename_i hLe
    rcases hBody with ⟨hPos, hMem⟩
    refine ⟨hCap, hLe, hPos, ?_⟩
    have hFull : ((bytes bufPtr bs ⋆
        region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hMem, hR⟩
    fperm hFull
  · exfalso; exact hNe hBody.1

public theorem stepBufState_active_intro {bufPtr : BitVec 64} {cap : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hCap : cap ≤ stepMaxCap) (hLe : bs.length ≤ cap)
    (hm : (bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R) m) :
    (StepBufState bufPtr cap (BitVec.ofNat 64 bs.length) bs ⋆ R) m := by
  have h1 : ((bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⋆ R) m := by
    fperm hm
  refine sep_mono (fun m0 h0 => ?_) h1
  unfold StepBufState
  exact ⟨hCap, by rw [ite_eq_left hLe]; exact ⟨rfl, h0⟩⟩

public theorem stepBufState_extract_ok {bufPtr : BitVec 64} {cap : Nat} {pos : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hNe : pos ≠ stepOvf)
    (hm : (StepBufState bufPtr cap pos bs ⋆ R) m) :
    cap ≤ stepMaxCap ∧ bs.length ≤ cap ∧ pos = BitVec.ofNat 64 bs.length ∧
    (bytes bufPtr bs ⋆
      region (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆ R) m :=
  stepBufState_active_elim hNe hm

public theorem stepBufState_extract_ovf {bufPtr : BitVec 64} {cap : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepBufState bufPtr cap stepOvf bs ⋆ R) m) :
    cap < bs.length ∧ (region bufPtr cap ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hCap, hBody⟩, hR⟩
  split at hBody
  · exfalso
    have h1 := congrArg BitVec.toNat hBody.1
    have hMax : stepMaxCap = 0x0FFFFFFFFFFFFFFF := rfl
    have hOvf : stepOvf.toNat = 0xFFFFFFFFFFFFFFFF := rfl
    rw [hOvf, bv64_ofNat_toNat_st (by omega)] at h1
    omega
  · rename_i hGt
    exact ⟨by omega, sep_iff.mpr ⟨m1, m2, hu, hd, hBody.2, hR⟩⟩

/-- Store a single byte at the front of a `region a (n + 1)`, splitting off `bytes a [b]`
and advancing the remaining writable region to `region (a + 1) n`. -/
public theorem wp_store_u8_region_front {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {a : BitVec 64} {n : Nat} {b : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hFit : n + 1 ≤ 2 ^ 64)
    (hm : (region a (n + 1) ⋆ R) m)
    (hk : ∀ m', (bytes a [b] ⋆ region (a + 1#64) n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i8) (Arg.var b.toBitVec) (Arg.var a) k) m := by
  have hsp : (region a 1 ⋆ (region (a + 1#64) n ⋆ R)) m := by
    have h1 : ((region a 1 ⋆ region (a + 1#64) n) ⋆ R) m := by
      have heq := region_split (a := a) (n1 := 1) (n2 := n) (by omega)
      rw [show 1 + n = n + 1 by omega] at heq
      rw [← heq]; exact hm
    fperm h1
  obtain ⟨bs1, hbs1Len, hbs1⟩ := region_to_byteArr_frame (by decide) hsp
  rcases bs1 with _ | ⟨oldB, _ | _⟩ <;> try (simp at hbs1Len; done)
  rw [byteArr_cons, byteArr_nil] at hbs1
  have hcell : (cell (t := i8) a oldB.toBitVec ⋆ (region (a + 1#64) n ⋆ R)) m := by
    fperm hbs1
  have hst := store_cell (t := i8) (a := a) (v0 := oldB.toBitVec) (v := b.toBitVec)
    (by decide) hcell
  refine ⟨hst.1, ?_⟩
  dsimp only [Arg.val]
  apply hk
  have h1 : (byteArr a [b] ⋆ (region (a + 1#64) n ⋆ R)) (storeMem m i8 a b.toBitVec) := by
    rw [byteArr_cons, byteArr_nil]
    have hst2 := hst.2
    fperm hst2
  have h2 := byteArr_to_bytes_frame (by simp) h1
  fperm h2

/-- Store a single byte at the back of a `region a (n + 1)` (offset `n`), splitting off
`bytes (a + n) [b]` and leaving `region a n` before it. -/
public theorem wp_store_u8_region_back {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {a : BitVec 64} {n : Nat} {b : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hFit : n + 1 ≤ 2 ^ 64)
    (hm : (region a (n + 1) ⋆ R) m)
    (hk : ∀ m', (region a n ⋆ bytes (a + BitVec.ofNat 64 n) [b] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i8) (Arg.var b.toBitVec)
      (Arg.var (a + BitVec.ofNat 64 n)) k) m := by
  have hsp : (region (a + BitVec.ofNat 64 n) 1 ⋆ (region a n ⋆ R)) m := by
    have h1 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) 1) ⋆ R) m := by
      rw [← region_split (a := a) (n1 := n) (n2 := 1) hFit]; exact hm
    fperm h1
  obtain ⟨bs1, hbs1Len, hbs1⟩ := region_to_byteArr_frame (by decide) hsp
  rcases bs1 with _ | ⟨oldB, _ | _⟩ <;> try (simp at hbs1Len; done)
  rw [byteArr_cons, byteArr_nil] at hbs1
  have hcell : (cell (t := i8) (a + BitVec.ofNat 64 n) oldB.toBitVec ⋆
      (region a n ⋆ R)) m := by
    fperm hbs1
  have hst := store_cell (t := i8) (a := a + BitVec.ofNat 64 n) (v0 := oldB.toBitVec)
    (v := b.toBitVec) (by decide) hcell
  refine ⟨hst.1, ?_⟩
  dsimp only [Arg.val]
  apply hk
  have h1 : (byteArr (a + BitVec.ofNat 64 n) [b] ⋆ (region a n ⋆ R))
      (storeMem m i8 (a + BitVec.ofNat 64 n) b.toBitVec) := by
    rw [byteArr_cons, byteArr_nil]
    have hst2 := hst.2
    fperm hst2
  have h2 := byteArr_to_bytes_frame (by simp) h1
  fperm h2

public theorem bytes_append_frame {a : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hFit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  have h1 : ((bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m := by fperm hm
  have heq : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) = bytes a (xs ++ ys) :=
    (eq_append_At a xs ys hFit).symm
  rwa [heq] at h1

public theorem bytes_cons_frame {a : BitVec 64} {b : UInt8} {ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hFit : 1 + ys.length ≤ 2 ^ 64)
    (hm : (bytes a [b] ⋆ bytes (a + 1#64) ys ⋆ R) m) :
    (bytes a (b :: ys) ⋆ R) m := by
  simpa [List.singleton_append] using bytes_append_frame (a := a) (xs := [b]) (ys := ys) hFit hm

/-! ## 6. Read-Only `StepSceneAt` Framed Load Helpers -/

public theorem wp_load32_st {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_load64_st {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem loadVal_sep_lift {P R : Mem 64 → Prop} {m : Mem 64} {t : Ty} {a : BitVec 64}
    {v : Val t} (hm : (P ⋆ R) m) (hP : ∀ m0, P m0 → loadVal m0 t a = some v) :
    loadVal m t a = some v := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have heq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
  exact loadVal_frame heq (hP m1 hm1)

/-- Extract all read-only `loadVal` facts of `BrepStepDesc` and its 5 entity tables directly in
the enclosing heap `m` from `(StepSceneAt descPtr sc ⋆ R) m`! -/
public theorem stepSceneAt_in_frame {descPtr : BitVec 64} {sc : StepSceneModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (StepSceneAt descPtr sc ⋆ R) m) :
    StepSceneAt descPtr sc m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m1 ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
  rcases hm1 with ⟨hNs, hFl, vPtr, ePtr, hPtr, lPtr, fPtr,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
    ⟨hVl, hVa⟩, ⟨hEl, hEa⟩, ⟨hHl, hHa⟩, ⟨hLl, hLa⟩, ⟨hFl2, hFa⟩⟩
  refine ⟨hNs, hFl, vPtr, ePtr, hPtr, lPtr, fPtr,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    ⟨hVl, fun i hi => ?_⟩, ⟨hEl, fun i hi => ?_⟩, ⟨hHl, fun i hi => ?_⟩,
    ⟨hLl, fun i hi => ?_⟩, ⟨hFl2, fun i hi => ?_⟩⟩
  · rcases hVa i hi with ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩
    exact ⟨a0, a1, a2, a3, loadVal_frame hEq b0, loadVal_frame hEq b1,
      loadVal_frame hEq b2, loadVal_frame hEq b3⟩
  · rcases hEa i hi with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8,
      b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8,
      loadVal_frame hEq b0, loadVal_frame hEq b1, loadVal_frame hEq b2,
      loadVal_frame hEq b3, loadVal_frame hEq b4, loadVal_frame hEq b5,
      loadVal_frame hEq b6, loadVal_frame hEq b7, loadVal_frame hEq b8⟩
  · rcases hHa i hi with ⟨a0, a1, a2, b0, b1, b2⟩
    exact ⟨a0, a1, a2, loadVal_frame hEq b0, loadVal_frame hEq b1, loadVal_frame hEq b2⟩
  · rcases hLa i hi with ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩
    exact ⟨a0, a1, a2, a3, loadVal_frame hEq b0, loadVal_frame hEq b1,
      loadVal_frame hEq b2, loadVal_frame hEq b3⟩
  · rcases hFa i hi with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      a15, a16, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      loadVal_frame hEq b0, loadVal_frame hEq b1, loadVal_frame hEq b2, loadVal_frame hEq b3,
      loadVal_frame hEq b4, loadVal_frame hEq b5, loadVal_frame hEq b6, loadVal_frame hEq b7,
      loadVal_frame hEq b8, loadVal_frame hEq b9, loadVal_frame hEq b10, loadVal_frame hEq b11,
      loadVal_frame hEq b12, loadVal_frame hEq b13, loadVal_frame hEq b14, loadVal_frame hEq b15,
      loadVal_frame hEq b16⟩

/-! ## 7. Verified Literal Chunk Concatenation Identities (`<= std3`) -/

public theorem stepRootProdChunks_eq :
    chunkBytesLE (0x55444F52503D3323 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45544E4F435F5443 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x31232C2727285458 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6E616863656D272C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B29276C616369 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x55444F52503D3423 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x7065726227285443 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2770657262272C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x293323282C27272C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x52503D35230A3B29 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45445F544355444F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E4F4954494E4946 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4954414D524F465F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x27272C2727284E4F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x36230A3B2934232C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x544355444F52503D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x54494E494645445F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x544E4F435F4E4F49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x7261702728545845 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x696E696665642074 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x31232C276E6F6974 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6E6769736564272C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x503D37230A3B2927 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x445F544355444F52 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F4954494E494645 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x676973656427284E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x35232C27272C276E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x38230A3B2936232C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x544355444F52503D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x54494E494645445F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x504148535F4E4F49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2C27272C27272845 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0000000A3B293723 : BitVec 64).toNat (5 : BitVec 64).toNat =
      stepRootProdBytes := by decide +kernel

public theorem stepRootUnitsChunks_eq :
    chunkBytesLE (0x474E454C283D3923 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2854494E555F4854 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x555F44454D414E29 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4953292A2854494E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4D2E2854494E555F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4D2E2C2E494C4C49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3B29292E45525445 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x414E283D3031230A : BitVec 64).toNat 8 ++
    chunkBytesLE (0x54494E555F44454D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x454E414C50292A28 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x555F454C474E415F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F4953292854494E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2E2C242854494E55 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x292E4E4149444152 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x283D3131230A3B29 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E555F44454D414E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F4953292A285449 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2E2C242854494E55 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4149444152455453 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x44494C4F53292E4E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x555F454C474E415F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B29292854494E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45434E553D323123 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F59544E49415452 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F4552555341454D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x494E555F48544957 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4854474E454C2854 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4552555341454D5F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2937302D452E3128 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x736964272C39232C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x63615F65636E6174 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x765F796361727563 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x63272C2765756C61 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6E6F697375666E6F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6361727563636120 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    chunkBytesLE (0x0000000A3B292779 : BitVec 64).toNat (5 : BitVec 64).toNat =
      stepRootUnitsBytes := by decide +kernel

public theorem stepRootOriginChunks_eq :
    chunkBytesLE (0x4F4547283D333123 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x525F43495254454D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x544E455345525045 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F435F4E4F495441 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x293328545845544E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x555F4C41424F4C47 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E4941545245434E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x47495353415F5954 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x544E4F435F44454E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3231232828545845 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4C41424F4C472929 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x53415F54494E555F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x435F44454E474953 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2828545845544E4F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x232C3031232C3923 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5250455229293131 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x495441544E455345 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45544E4F435F4E4F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x746E6F4327285458 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2C27312320747865 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x746E6F4320443327 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B292927747865 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x545241433D343123 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F505F4E41495345 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x282C272728544E49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2E302C2E302C2E30 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3D3531230A3B2929 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F49544345524944 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2E30282C2727284E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x29292E312C2E302C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49443D3631230A3B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x284E4F4954434552 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x302C2E31282C2727 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B29292E302C2E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x534958413D373123 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4D4543414C505F32 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x272844335F544E45 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x31232C3431232C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B293631232C35 : BitVec 64).toNat (8 : BitVec 64).toNat =
      stepRootOriginBytes := by decide +kernel

public theorem stepHeaderAp214PrefixChunks_eq :
    chunkBytesLE (0x303330312D4F5349 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45480A3B31322D33 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49460A3B52454441 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x52435345445F454C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x28284E4F49545049 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6562516E61654C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5041207065524220 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x32272C2927343132 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49460A3B2927313B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x28454D414E5F454C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x74732E7065726227 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x36323032272C2770 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x305434312D32312D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2730303A30303A30 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x277065726227282C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x272C292727282C29 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2927272C27272C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x535F454C49460A3B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x272828414D454843 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49544F4D4F545541 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x47495345445F4556 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x20302031207B204E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3132203330333031 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2031203120332034 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E450A3B2929277D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x41440A3B43455344 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x413D31230A3B4154 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49544143494C5050 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45544E4F435F4E4F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6F74756127285458 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6420657669746F6D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3B29276E67697365 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4C5050413D32230A : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F4E4F4954414349 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4C4F434F544F5250 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x54494E494645445F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x746E6927284E4F49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6E6F6974616E7265 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x646E617473206C61 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x7561272C27647261 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x657669746F6D6F74 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x276E67697365645F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x31232C393030322C : BitVec 64).toNat (8 : BitVec 64).toNat ++
    chunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
      stepHeaderAp214PrefixBytes := by decide +kernel

public theorem stepHeaderAp242PrefixChunks_eq :
    chunkBytesLE (0x303330312D4F5349 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x45480A3B31322D33 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49460A3B52454441 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x52435345445F454C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x28284E4F49545049 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6562516E61654C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5041207065524220 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x32272C2927323432 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x49460A3B2927313B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x28454D414E5F454C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x74732E7065726227 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x36323032272C2770 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x305434312D32312D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2730303A30303A30 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x277065726227282C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x272C292727282C29 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2927272C27272C27 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x535F454C49460A3B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x272828414D454843 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x414D5F3234325041 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F4D5F444547414E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x455341425F4C4544 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x474E455F44335F44 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x474E495245454E49 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x20464C5F4D494D5F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x303120302031207B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x2032343420333033 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x277D203420312031 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x53444E450A3B2929 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x415441440A3B4345 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5050413D31230A3B : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E4F49544143494C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x545845544E4F435F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6567616E616D2728 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x206C65646F6D2064 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6433206465736162 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x65656E69676E6520 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x0A3B2927676E6972 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x494C5050413D3223 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x505F4E4F49544143 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5F4C4F434F544F52 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4954494E49464544 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x65746E6927284E4F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x616E6F6974616E72 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x61646E617473206C : BitVec 64).toNat 8 ++
    chunkBytesLE (0x327061272C276472 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x67616E616D5F3234 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x6C65646F6D5F6465 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x335F64657361625F : BitVec 64).toNat 8 ++
    chunkBytesLE (0x656E69676E655F64 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x322C27676E697265 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x3B2931232C333130 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x000000000000000A : BitVec 64).toNat (1 : BitVec 64).toNat =
      stepHeaderAp242PrefixBytes := by decide +kernel

public theorem chunk_absr_pre_eq :
    chunkBytesLE (0x45434E415644413D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x535F504552425F44 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5045525F45504148 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5441544E45534552 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x65726227284E4F49 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    chunkBytesLE (0x00373123282C2770 : BitVec 64).toNat (7 : BitVec 64).toNat =
      asciiBytes "=ADVANCED_BREP_SHAPE_REPRESENTATION('brep',(#17" := by decide

public theorem chunk_absr_suf_eq :
    chunkBytesLE (0x0A3B293331232C29 : BitVec 64).toNat (8 : BitVec 64).toNat =
      asciiBytes "),#13);\n" := by decide

public theorem chunk_sdr_pre_eq :
    chunkBytesLE (0x445F45504148533D : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4F4954494E494645 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x5345525045525F4E : BitVec 64).toNat 8 ++
    chunkBytesLE (0x4E4F495441544E45 : BitVec 64).toNat 8 ++
    chunkBytesLE (0x000000002C382328 : BitVec 64).toNat (4 : BitVec 64).toNat =
      asciiBytes "=SHAPE_DEFINITION_REPRESENTATION(#8," := by decide

public theorem stepFooterChunks_eq :
    chunkBytesLE 0x0A3B434553444E45 8 ++ chunkBytesLE 0x2D4F53492D444E45 8 ++
    chunkBytesLE 0x31322D3330333031 8 ++ chunkBytesLE 0x0000000000000A3B 2 =
      stepFooterBytes := by decide

public theorem chunk_hash_eq : chunkBytesLE 35 1 = asciiBytes "#" := by decide
public theorem chunk_lparen_eq : chunkBytesLE 40 1 = asciiBytes "(" := by decide
public theorem chunk_rparen_eq : chunkBytesLE 41 1 = asciiBytes ")" := by decide
public theorem chunk_comma_eq : chunkBytesLE 44 1 = asciiBytes "," := by decide
public theorem chunk_minus_eq : chunkBytesLE 45 1 = asciiBytes "-" := by decide
public theorem chunk_dot_eq : chunkBytesLE 46 1 = asciiBytes "." := by decide
public theorem chunk_true_eq : chunkBytesLE 0x2E542E 3 = asciiBytes ".T." := by decide
public theorem chunk_false_eq : chunkBytesLE 0x2E462E 3 = asciiBytes ".F." := by decide
public theorem chunk_quote_comma_eq : chunkBytesLE 0x2C27 2 = asciiBytes "'," := by decide
public theorem chunk_rparen_comma_eq : chunkBytesLE 0x2C29 2 = asciiBytes ")," := by decide
public theorem chunk_end_rec_eq : chunkBytesLE 0x0A3B29 3 = asciiBytes ");\n" := by decide
public theorem chunk_end_rec2_eq : chunkBytesLE 0x0A3B2929 4 = asciiBytes "));\n" := by decide
public theorem chunk_ec_tail_eq : chunkBytesLE 0x0A3B292E542E2C 7 = asciiBytes ",.T.);\n" := by
  decide
public theorem chunk_surf_end_eq : chunkBytesLE 0x0A3B2927 4 = asciiBytes "');\n" := by decide
public theorem chunk_af_mid_eq : chunkBytesLE 0x282C27 3 = asciiBytes "',(" := by decide

public theorem chunk_cp_gv_eq :
    chunkBytesLE 0x495345545241433D 8 ++ chunkBytesLE 0x544E494F505F4E41 8 ++
    chunkBytesLE 0x5F76672728 5 = asciiBytes "=CARTESIAN_POINT('gv_" := by decide

public theorem chunk_vp_vp_eq :
    chunkBytesLE 0x5F5845545245563D 8 ++ chunkBytesLE 0x762728544E494F50 8 ++
    chunkBytesLE 0x5F70 2 = asciiBytes "=VERTEX_POINT('vp_" := by decide

public theorem chunk_dir_empty_eq :
    chunkBytesLE 0x495443455249443D 8 ++ chunkBytesLE 0x2C2727284E4F 6 =
      asciiBytes "=DIRECTION(''," := by decide

public theorem chunk_vec_empty_eq :
    chunkBytesLE 0x28524F544345563D 8 ++ chunkBytesLE 0x2C2727 3 =
      asciiBytes "=VECTOR(''," := by decide

public theorem chunk_line_gc_eq :
    chunkBytesLE 0x672728454E494C3D 8 ++ chunkBytesLE 0x5F63 2 =
      asciiBytes "=LINE('gc_" := by decide

public theorem chunk_ec_ec_eq :
    chunkBytesLE 0x55435F454744453D 8 ++ chunkBytesLE 0x5F63652728455652 8 =
      asciiBytes "=EDGE_CURVE('ec_" := by decide

public theorem chunk_oe_pre_eq :
    chunkBytesLE 0x45544E4549524F3D 8 ++ chunkBytesLE 0x2728454744455F44 8 ++
    chunkBytesLE 0x2C2A2C2A2C27 6 = asciiBytes "=ORIENTED_EDGE('',*,*," := by decide

public theorem chunk_el_pre_eq :
    chunkBytesLE 0x4F4C5F454744453D 8 ++ chunkBytesLE 0x282C272728504F 7 =
      asciiBytes "=EDGE_LOOP('',(" := by decide

public theorem chunk_fob_pre_eq :
    chunkBytesLE 0x554F5F454341463D 8 ++ chunkBytesLE 0x4E554F425F524554 8 ++
    chunkBytesLE 0x2C27272844 5 = asciiBytes "=FACE_OUTER_BOUND(''," := by decide

public theorem chunk_fb_pre_eq :
    chunkBytesLE 0x4F425F454341463D 8 ++ chunkBytesLE 0x2C272728444E55 7 =
      asciiBytes "=FACE_BOUND(''," := by decide

public theorem chunk_cp_empty_eq :
    chunkBytesLE 0x495345545241433D 8 ++ chunkBytesLE 0x544E494F505F4E41 8 ++
    chunkBytesLE 0x2C272728 4 = asciiBytes "=CARTESIAN_POINT(''," := by decide

public theorem chunk_ax2_pre_eq :
    chunkBytesLE 0x505F32534958413D 8 ++ chunkBytesLE 0x544E454D4543414C 8 ++
    chunkBytesLE 0x2C27272844335F 7 = asciiBytes "=AXIS2_PLACEMENT_3D(''," := by decide

public theorem chunk_plane_pre_eq :
    chunkBytesLE 0x2728454E414C503D 8 ++ chunkBytesLE 0x5F66 2 =
      asciiBytes "=PLANE('f_" := by decide

public theorem chunk_cyl_pre_eq :
    chunkBytesLE 0x52444E494C59433D 8 ++ chunkBytesLE 0x5255535F4C414349 8 ++
    chunkBytesLE 0x5F66272845434146 8 = asciiBytes "=CYLINDRICAL_SURFACE('f_" := by decide

public theorem chunk_sph_pre_eq :
    chunkBytesLE 0x434952454850533D 8 ++ chunkBytesLE 0x41465255535F4C41 8 ++
    chunkBytesLE 0x5F6627284543 6 = asciiBytes "=SPHERICAL_SURFACE('f_" := by decide

public theorem chunk_cone_pre_eq :
    chunkBytesLE 0x4C4143494E4F433D 8 ++ chunkBytesLE 0x454341465255535F 8 ++
    chunkBytesLE 0x5F662728 4 = asciiBytes "=CONICAL_SURFACE('f_" := by decide

public theorem chunk_cone_zero_eq :
    chunkBytesLE 0x30303030302E302C 8 ++ chunkBytesLE 0x2C30 2 =
      asciiBytes ",0.000000," := by decide

public theorem chunk_torus_pre_eq :
    chunkBytesLE 0x4144494F524F543D 8 ++ chunkBytesLE 0x4341465255535F4C 8 ++
    chunkBytesLE 0x5F66272845 5 = asciiBytes "=TOROIDAL_SURFACE('f_" := by decide

public theorem chunk_surf_pre_eq :
    chunkBytesLE 0x454341465255533D 8 ++ chunkBytesLE 0x5F662728 4 =
      asciiBytes "=SURFACE('f_" := by decide

public theorem chunk_af_pre_eq :
    chunkBytesLE 0x45434E415644413D 8 ++ chunkBytesLE 0x2728454341465F44 8 ++
    chunkBytesLE 0x5F6661 3 = asciiBytes "=ADVANCED_FACE('af_" := by decide

public theorem chunk_cs_pre_eq :
    chunkBytesLE 0x5F4445534F4C433D 8 ++ chunkBytesLE 0x7327284C4C454853 8 ++
    chunkBytesLE 0x5F74656568 5 = asciiBytes "=CLOSED_SHELL('sheet_" := by decide

public theorem chunk_msb_pre_eq :
    chunkBytesLE 0x4C4F46494E414D3D 8 ++ chunkBytesLE 0x5F44494C4F535F44 8 ++
    chunkBytesLE 0x6F73272850455242 8 ++ chunkBytesLE 0x5F64696C 4 =
      asciiBytes "=MANIFOLD_SOLID_BREP('solid_" := by decide

public theorem stepVec3Bytes_split (x y z : Int) :
    stepVec3Bytes x y z ++ asciiBytes ");\n" =
      asciiBytes "(" ++ fixed6I64Bytes x ++ asciiBytes "," ++ fixed6I64Bytes y ++
      asciiBytes "," ++ fixed6I64Bytes z ++ asciiBytes "));\n" := by
  unfold stepVec3Bytes
  have h1 : asciiBytes ")" ++ asciiBytes ");\n" = asciiBytes "));\n" := by decide
  simp only [List.append_assoc, h1]

#assert_std3 stepRootProdChunks_eq
#assert_std3 stepRootUnitsChunks_eq
#assert_std3 stepRootOriginChunks_eq
#assert_std3 stepHeaderAp214PrefixChunks_eq
#assert_std3 stepHeaderAp242PrefixChunks_eq
#assert_std3 chunk_absr_pre_eq
#assert_std3 chunk_absr_suf_eq
#assert_std3 chunk_sdr_pre_eq
#assert_std3 stepFooterChunks_eq
#assert_std3 stepSceneAt_in_frame
#assert_std3 stepRangeBytes_zero
#assert_std3 stepRangeBytes_succ
#assert_std3 stepRangeBytes_contains
#assert_std3 getD_eq_getElem_step
#assert_std3 chunkBytesLE_length
#assert_std3 chunkBytesLE_succ_right
#assert_std3 decFixedBytes_length
#assert_std3 decFixedBytes_succ_left
#assert_std3 decNatLen_bounds
#assert_std3 decNatLenAux_step
#assert_std3 decNatBytes_length
#assert_std3 decNatBytes_zero
#assert_std3 div_pow10_eq_zero_of_lt
#assert_std3 div_pow10_pos_of_le
#assert_std3 bv32_zext64_toNat_st
#assert_std3 bv64_ofNat_toNat_st
#assert_std3 bv64_ofInt_toInt_st
#assert_std3 bv64_neg_toNat_eq_natAbs
#assert_std3 bv64_nonneg_toNat_eq_natAbs
#assert_std3 bv64_mul_eq_st
#assert_std3 bv64_add_toNat_st
#assert_std3 bv64_sub_toNat_st
#assert_std3 bv64_div_rem_toNat
#assert_std3 bv64_shr8_toNat
#assert_std3 bv64_and_ff_setWidth8
#assert_std3 stepBufState_init
#assert_std3 stepBufState_ovf_append
#assert_std3 stepBufState_to_ovf
#assert_std3 stepBufState_active_elim
#assert_std3 stepBufState_active_intro
#assert_std3 stepBufState_extract_ok
#assert_std3 stepBufState_extract_ovf
#assert_std3 wp_store_u8_region_front
#assert_std3 wp_store_u8_region_back
#assert_std3 bytes_append_frame
#assert_std3 bytes_cons_frame
#assert_std3 wp_load32_st
#assert_std3 wp_load64_st
#assert_std3 loadVal_sep_lift
#assert_std3 chunk_hash_eq
#assert_std3 chunk_lparen_eq
#assert_std3 chunk_rparen_eq
#assert_std3 chunk_comma_eq
#assert_std3 chunk_minus_eq
#assert_std3 chunk_dot_eq
#assert_std3 chunk_true_eq
#assert_std3 chunk_false_eq
#assert_std3 chunk_quote_comma_eq
#assert_std3 chunk_rparen_comma_eq
#assert_std3 chunk_end_rec_eq
#assert_std3 chunk_end_rec2_eq
#assert_std3 chunk_ec_tail_eq
#assert_std3 chunk_surf_end_eq
#assert_std3 chunk_af_mid_eq
#assert_std3 chunk_cp_gv_eq
#assert_std3 chunk_vp_vp_eq
#assert_std3 chunk_dir_empty_eq
#assert_std3 chunk_vec_empty_eq
#assert_std3 chunk_line_gc_eq
#assert_std3 chunk_ec_ec_eq
#assert_std3 chunk_oe_pre_eq
#assert_std3 chunk_el_pre_eq
#assert_std3 chunk_fob_pre_eq
#assert_std3 chunk_fb_pre_eq
#assert_std3 chunk_cp_empty_eq
#assert_std3 chunk_ax2_pre_eq
#assert_std3 chunk_plane_pre_eq
#assert_std3 chunk_cyl_pre_eq
#assert_std3 chunk_sph_pre_eq
#assert_std3 chunk_cone_pre_eq
#assert_std3 chunk_cone_zero_eq
#assert_std3 chunk_torus_pre_eq
#assert_std3 chunk_surf_pre_eq
#assert_std3 chunk_af_pre_eq
#assert_std3 chunk_cs_pre_eq
#assert_std3 chunk_msb_pre_eq
#assert_std3 stepVec3Bytes_split

end LeanQbe.T.Examples.BRep.Proofs
