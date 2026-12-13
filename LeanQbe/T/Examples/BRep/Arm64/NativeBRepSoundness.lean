/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepPureGprFull
public import LeanQbe.T.Examples.BRep.Proofs.CallSpecs
import LeanQbe.T.Examples.BRep.Proofs.ShellExportWp
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` B-Rep Soundness (`Arm64/NativeBRepSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
1. Lifts all `14` flagship `QbeCallSpec` contracts from `BRep.Proofs.CallSpecs` over the
   43-function `brepPureGprFullUnit` via `brepPureGprFullReal.lift (by decide)` to closed
   host-free AAPCS64 Arm64 `brepPureGprFullImg.image.Spec byteSem ...` theorems.
2. Connects observed AAPCS64 Arm64 machine-code runs (`brepPureGprFullImg.image.Returns byteSem`)
   directly to:
   * `brep_arm64_disjoint_boolean_sound_set3`: literal `SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³`,
     global boundary disjointness `SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B)`, and closed
     2-manifold `WatertightSheets B_C`.
   * `brep_arm64_full_dual_partition_sound_set3`: general intersecting Boolean `SetEq3` + L3
     Nullstellensatz surface-pair disjointness & surface coincidence.
   * `brep_arm64_export_watertight_and_tnp_immune`: SolveSpace `>= 2`-arc loop split invariant,
     zero-naked-edge watertight triangle mesh (`triMeshWatertight_zero_naked_edges`), and Stage-3
     TNP-immunity (`toponame_bsearch_tnp_immune`).
   * `brep_arm64_ivbox3_disjoint_set3`: Tier-0 AABB disjointness (`SetDisjoint3`) directly from
     AAPCS64 Arm64 machine code!

Scope note: At the flat-buffer `NativeAbi` `byteSem` wrapper layer (`CallSpecs`),
`brepCheckBvhCoverTreeDom` (#2) and `brepTopoNameCheckLineageDom` (#11) specialize to leaf-only
cover trees and `n_c = 0` empty-output lineage respectively; full multi-level BVH cover trees and
arbitrary `n_c > 0` lineage are proved at the QBE-IR `ModuleOk` layer (`brepPureGprFullUnit`),
and L3 Nullstellensatz algebraic disjointness/coincidence is proved in `GroebnerSet3Bridge` /
`brepFullUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepSoundness

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepPureGprFull

/-! ## 1. Lifted AAPCS64 Arm64 `byteSem` `CodeImage.Spec` Theorems (`14` Entrypoints) -/

public section

/-- 1. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_regop_bit`. -/
theorem brepCheckRegopBit_arm64_spec (op inA inB inC : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckRegopBitDom op inA inB inC) "brep_check_regop_bit"
      (brepCheckRegopBitAbi op inA inB inC) (brepCheckRegopBitPost op inA inB inC) :=
  brepPureGprFullReal.lift (by decide) (brepCheckRegopBit_callSpec op inA inB inC)

/-- 2. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_bvh_cover_tree`. -/
theorem brepCheckBvhCoverTree_arm64_spec (nItems nSteps : Nat) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckBvhCoverTreeDom nItems nSteps) "brep_check_bvh_cover_tree"
      (brepCheckBvhCoverTreeAbi nItems nSteps) (brepCheckBvhCoverTreePost nItems nSteps) :=
  brepPureGprFullReal.lift (by decide) (brepCheckBvhCoverTree_callSpec nItems nSteps)

/-- 3. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_disjoint_sheet_map`. -/
theorem brepCheckDisjointSheetMap_arm64_spec (op : UInt64) (nMap : Nat)
    (nSheetsA nSheetsB nSheetsC : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckDisjointSheetMapDom op nMap nSheetsA nSheetsB nSheetsC)
      "brep_check_disjoint_sheet_map"
      (brepCheckDisjointSheetMapAbi op nMap nSheetsA nSheetsB nSheetsC)
      (brepCheckDisjointSheetMapPost op nMap nSheetsA nSheetsB nSheetsC) :=
  brepPureGprFullReal.lift (by decide)
    (brepCheckDisjointSheetMap_callSpec op nMap nSheetsA nSheetsB nSheetsC)

/-- 4. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_ray_samples_all`. -/
theorem brepCheckRaySamplesAll_arm64_spec (op : UInt64) (nSamples : Nat) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckRaySamplesAllDom op nSamples) "brep_check_ray_samples_all"
      (brepCheckRaySamplesAllAbi op nSamples) (brepCheckRaySamplesAllPost op nSamples) :=
  brepPureGprFullReal.lift (by decide) (brepCheckRaySamplesAll_callSpec op nSamples)

/-- 5. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_uv_face_cover`. -/
theorem brepCheckUvFaceCover_arm64_spec (op : UInt64) (nFmap : Nat) (nFacesC : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckUvFaceCoverDom op nFmap nFacesC) "brep_check_uv_face_cover"
      (brepCheckUvFaceCoverAbi op nFmap nFacesC) (brepCheckUvFaceCoverPost op nFmap nFacesC) :=
  brepPureGprFullReal.lift (by decide) (brepCheckUvFaceCover_callSpec op nFmap nFacesC)

/-- 6. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_sheet_topo`. -/
theorem brepCheckSheetTopo_arm64_spec (nHe : Nat) (nTv nTe nFaces nRings : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckSheetTopoDom nHe nTv nTe nFaces nRings) "brep_check_sheet_topo"
      (brepCheckSheetTopoAbi nHe nTv nTe nFaces nRings)
      (brepCheckSheetTopoPost nHe nTv nTe nFaces nRings) :=
  brepPureGprFullReal.lift (by decide)
    (brepCheckSheetTopo_callSpec nHe nTv nTe nFaces nRings)

/-- 7. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_mesh_watertight`. -/
theorem brepCheckMeshWatertight_arm64_spec (nTris : Nat) (nVerts : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckMeshWatertightDom nTris nVerts) "brep_check_mesh_watertight"
      (brepCheckMeshWatertightAbi nTris nVerts) (brepCheckMeshWatertightPost nTris nVerts) :=
  brepPureGprFullReal.lift (by decide) (brepCheckMeshWatertight_callSpec nTris nVerts)

/-- 8. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_check_export_loops`. -/
theorem brepCheckExportLoops_arm64_spec (nLoops : Nat) :
    brepPureGprFullImg.image.Spec byteSem
      (brepCheckExportLoopsDom nLoops) "brep_check_export_loops"
      (brepCheckExportLoopsAbi nLoops) (brepCheckExportLoopsPost nLoops) :=
  brepPureGprFullReal.lift (by decide) (brepCheckExportLoops_callSpec nLoops)

/-- 9. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_toponame_map_check_sorted`. -/
theorem brepTopoNameMapCheckSorted_arm64_spec (n : Nat) :
    brepPureGprFullImg.image.Spec byteSem
      (brepTopoNameMapCheckSortedDom n) "brep_toponame_map_check_sorted"
      (brepTopoNameMapCheckSortedAbi n) (brepTopoNameMapCheckSortedPost n) :=
  brepPureGprFullReal.lift (by decide) (brepTopoNameMapCheckSorted_callSpec n)

/-- 10. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_toponame_bsearch`. -/
theorem brepTopoNameBsearch_arm64_spec (n : Nat) :
    brepPureGprFullImg.image.Spec byteSem
      (brepTopoNameBsearchDom n) "brep_toponame_bsearch"
      (brepTopoNameBsearchAbi n) (brepTopoNameBsearchPost n) :=
  brepPureGprFullReal.lift (by decide) (brepTopoNameBsearch_callSpec n)

/-- 11. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_toponame_check_lineage`. -/
theorem brepTopoNameCheckLineage_arm64_spec (nFmap : Nat) (featId : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepTopoNameCheckLineageDom nFmap featId) "brep_toponame_check_lineage"
      (brepTopoNameCheckLineageAbi nFmap featId)
      (brepTopoNameCheckLineagePost nFmap featId) :=
  brepPureGprFullReal.lift (by decide) (brepTopoNameCheckLineage_callSpec nFmap featId)

/-- 12. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_f64_ulp_within_2`. -/
theorem brepF64UlpWithin2_arm64_spec (aBits bBits : UInt64) :
    brepPureGprFullImg.image.Spec byteSem
      (brepF64UlpWithin2Dom aBits bBits) "brep_f64_ulp_within_2"
      (brepF64UlpWithin2Abi aBits bBits) (brepF64UlpWithin2Post aBits bBits) :=
  brepPureGprFullReal.lift (by decide) (brepF64UlpWithin2_callSpec aBits bBits)

/-- 13. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_ivbox3_overlaps`. -/
theorem brepIvbox3Overlaps_arm64_spec :
    brepPureGprFullImg.image.Spec byteSem
      brepIvbox3OverlapsDom "brep_ivbox3_overlaps"
      brepIvbox3OverlapsAbi brepIvbox3OverlapsPost :=
  brepPureGprFullReal.lift (by decide) brepIvbox3Overlaps_callSpec

/-- 14. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_orient2d_i128`. -/
theorem brepOrient2dI128_arm64_spec (ax ay bx by_ cx cy : UInt64)
    (hbx : (bx.toBitVec.toInt - ax.toBitVec.toInt).natAbs < 2 ^ 61)
    (hby : (by_.toBitVec.toInt - ay.toBitVec.toInt).natAbs < 2 ^ 61)
    (hcx : (cx.toBitVec.toInt - ax.toBitVec.toInt).natAbs < 2 ^ 61)
    (hcy : (cy.toBitVec.toInt - ay.toBitVec.toInt).natAbs < 2 ^ 61) :
    brepPureGprFullImg.image.Spec byteSem
      (brepOrient2dI128Dom ax ay bx by_ cx cy) "brep_orient2d_i128"
      (brepOrient2dI128Abi ax ay bx by_ cx cy) (brepOrient2dI128Post ax ay bx by_ cx cy) :=
  brepPureGprFullReal.lift (by decide)
    (brepOrient2dI128_callSpec ax ay bx by_ cx cy hbx hby hcx hcy)

/-! ## 2. End-to-End AAPCS64 Arm64 Machine-Code Soundness Corollaries (`Set3` / Mesh / TNP) -/

private theorem boolOpOfNat_toUInt64_a64 (op : BoolOp) :
    boolOpOfNat (boolOpCode op).toUInt64.toNat = op := by
  cases op <;> decide

/-- **End-to-End AAPCS64 Arm64 Disjoint-Boundary Boolean Soundness (`Set3`):**
Observed Arm64 `byteSem` executions of `brep_check_sheet_topo`, `brep_check_bvh_cover_tree`,
`brep_check_disjoint_sheet_map`, and `brep_check_ray_samples_all` all returning `BREP_OK (1#64)`
unconditionally certify `WatertightSheets B_C`, `SetDisjoint3 (GeomBoundary B_A)`
`(GeomBoundary B_B)`, and literal `SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³`! -/
theorem brep_arm64_disjoint_boolean_sound_set3
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {nodesA nodesB : List BvhNodeModel}
    {nItems nSteps nMap nSamples : Nat}
    {nSheetsA nSheetsB nSheetsC : UInt64}
    {insBvh insMap insRay : NativeInputs}
    {obsBvh obsMap obsRay : NativeObs}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hCntA : nSheetsA.toNat = B_A.sheets.length)
    (hCntB : nSheetsB.toNat = B_B.sheets.length)
    (hCntC : nSheetsC.toNat = B_C.sheets.length)
    (hTopoRuns : ∀ s ∈ B_C.sheets,
      ∃ (nTv nTe nFaces nRings : UInt64) (insT : NativeInputs) (obsT : NativeObs),
        s.numTopoVerts = nTv.toNat ∧ s.numTopoEdges = nTe.toNat ∧
        s.faces.length = nFaces.toNat ∧ s.numInnerRings = nRings.toNat ∧
        brepCheckSheetTopoDom s.halfEdges.length nTv nTe nFaces nRings insT = true ∧
        insT[0]?.bind (decodeHalfEdges? s.halfEdges.length) = some s.halfEdges ∧
        brepPureGprFullImg.image.Returns byteSem "brep_check_sheet_topo"
          (brepCheckSheetTopoAbi s.halfEdges.length nTv nTe nFaces nRings) insT obsT ∧
        obsT.rc = 1#64)
    (hDomBvh : brepCheckBvhCoverTreeDom nItems nSteps insBvh = true)
    (hRetBvh : brepPureGprFullImg.image.Returns byteSem "brep_check_bvh_cover_tree"
      (brepCheckBvhCoverTreeAbi nItems nSteps) insBvh obsBvh)
    (hOkBvh : obsBvh.rc = 1#64)
    (hBvhModels : ∀ nA nB items,
      insBvh[0]?.bind decodeBvhPairCounts? = some (nA, nB) →
      insBvh[1]?.bind (decodeRecordsExact? 40 nItems decodeDisjointItem) = some items →
      nodesA.length = nA ∧ nodesB.length = nB ∧
      ∀ it ∈ items,
        ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
          SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hRootEncA : ∀ (ha : 0 < nodesA.length) (p : Pt3),
      GeomBoundary B_A p → (nodesA[0]'ha).pointSet p)
    (hRootEncB : ∀ (hb : 0 < nodesB.length) (p : Pt3),
      GeomBoundary B_B p → (nodesB[0]'hb).pointSet p)
    (hDomMap : brepCheckDisjointSheetMapDom (boolOpCode op).toUInt64 nMap
      nSheetsA nSheetsB nSheetsC insMap = true)
    (hRetMap : brepPureGprFullImg.image.Returns byteSem "brep_check_disjoint_sheet_map"
      (brepCheckDisjointSheetMapAbi (boolOpCode op).toUInt64 nMap
        nSheetsA nSheetsB nSheetsC) insMap obsMap)
    (hOkMap : obsMap.rc = 1#64)
    (hDomRay : brepCheckRaySamplesAllDom (boolOpCode op).toUInt64 nSamples insRay = true)
    (hRetRay : brepPureGprFullImg.image.Returns byteSem "brep_check_ray_samples_all"
      (brepCheckRaySamplesAllAbi (boolOpCode op).toUInt64 nSamples) insRay obsRay)
    (hOkRay : obsRay.rc = 1#64)
    (hCover : ∀ samples,
      insRay[0]?.bind (decodeRecordsExact? 32 nSamples decodeRaySample) = some samples →
      RaySamplesCoverSolids S_A S_B S_C
        (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) samples) :
    WatertightSheets B_C ∧
    SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B) ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < B_C.sheets.length) := by
  have hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight := by
    intro s hs
    obtain ⟨nTv, nTe, nFaces, nRings, insT, obsT, hTv, hTe, hFac, hRng,
      hDomT, hDecT, hRetT, hOkT⟩ := hTopoRuns s hs
    obtain ⟨hes, hDecT', _, _, hWt⟩ := CodeImage.post_of_returns
      (brepCheckSheetTopo_arm64_spec s.halfEdges.length nTv nTe nFaces nRings) hDomT hRetT
    rw [hDecT] at hDecT'; injection hDecT' with hEqHe
    exact hWt hOkT s hEqHe hTv hTe hFac hRng
  obtain ⟨nA, nB, items, _, hCnt, hIt, _, _, hBvhOk⟩ := CodeImage.post_of_returns
    (brepCheckBvhCoverTree_arm64_spec nItems nSteps) hDomBvh hRetBvh
  obtain ⟨hLA, hLB, hItemsDisj⟩ := hBvhModels nA nB items hCnt hIt
  have hBvhRootDisj := (hBvhOk hOkBvh).2.2.2.2 nodesA nodesB hLA hLB hItemsDisj
  obtain ⟨sheetMap, _, _, _, hMapOk⟩ := CodeImage.post_of_returns
    (brepCheckDisjointSheetMap_arm64_spec (boolOpCode op).toUInt64 nMap
      nSheetsA nSheetsB nSheetsC)
    hDomMap hRetMap
  have hSheetMap : DisjointSheetMapCertOk op sheetMap
      B_A.sheets.length B_B.sheets.length B_C.sheets.length := by
    have h1 := (hMapOk hOkMap).2
    rwa [boolOpOfNat_toUInt64_a64 op, hCntA, hCntB, hCntC] at h1
  obtain ⟨samples, hDecRay, _, _, hRayOk⟩ := CodeImage.post_of_returns
    (brepCheckRaySamplesAll_arm64_spec (boolOpCode op).toUInt64 nSamples) hDomRay hRetRay
  have hRaysCert : RaySamplesCertOk op samples := by
    have h1 := (hRayOk hOkRay).2
    rwa [boolOpOfNat_toUInt64_a64 op] at h1
  obtain ⟨hW, hD, hEq, hU, _⟩ := brep_disjoint_boolean_cert_sound_set3 hRegA hRegB hRegC
    hBndA hBndB hTopoC hBvhRootDisj hRootEncA hRootEncB hSheetMap hRaysCert (hCover samples hDecRay)
  exact ⟨hW, hD, hEq, hU⟩

/-- **End-to-End AAPCS64 Arm64 General Dual-Partition + L3 Gröbner Soundness (`Set3`):**
Observed Arm64 `byteSem` runs of `brep_check_sheet_topo`, `brep_check_uv_face_cover`, and
`brep_check_ray_samples_all` returning `BREP_OK (1#64)` together with L3 Nullstellensatz
certificates certify `WatertightSheets B_C`, `SetEq3 S_C (RegOp op S_A S_B)`, L3 patch
disjointness, and L3 exact surface coincidence! -/
theorem brep_arm64_full_dual_partition_sound_set3
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {nFmap nSamples : Nat} {nFacesC : UInt64}
    {insUv insRay : NativeInputs} {obsUv obsRay : NativeObs}
    {l3Disj : List L3DisjointCertItem} {l3Coinc : List L3CoincidentCertItem}
    (hRegA : IsRegularClosed S_A) (hRegB : IsRegularClosed S_B) (hRegC : IsRegularClosed S_C)
    (hBndA : SetEq3 (GeomBoundary B_A) (Boundary S_A))
    (hBndB : SetEq3 (GeomBoundary B_B) (Boundary S_B))
    (hTopoRuns : ∀ s ∈ B_C.sheets,
      ∃ (nTv nTe nFaces nRings : UInt64) (insT : NativeInputs) (obsT : NativeObs),
        s.numTopoVerts = nTv.toNat ∧ s.numTopoEdges = nTe.toNat ∧
        s.faces.length = nFaces.toNat ∧ s.numInnerRings = nRings.toNat ∧
        brepCheckSheetTopoDom s.halfEdges.length nTv nTe nFaces nRings insT = true ∧
        insT[0]?.bind (decodeHalfEdges? s.halfEdges.length) = some s.halfEdges ∧
        brepPureGprFullImg.image.Returns byteSem "brep_check_sheet_topo"
          (brepCheckSheetTopoAbi s.halfEdges.length nTv nTe nFaces nRings) insT obsT ∧
        obsT.rc = 1#64)
    (hDomUv : brepCheckUvFaceCoverDom (boolOpCode op).toUInt64 nFmap nFacesC insUv = true)
    (hRetUv : brepPureGprFullImg.image.Returns byteSem "brep_check_uv_face_cover"
      (brepCheckUvFaceCoverAbi (boolOpCode op).toUInt64 nFmap nFacesC) insUv obsUv)
    (hOkUv : obsUv.rc = 1#64)
    (hDomRay : brepCheckRaySamplesAllDom (boolOpCode op).toUInt64 nSamples insRay = true)
    (hRetRay : brepPureGprFullImg.image.Returns byteSem "brep_check_ray_samples_all"
      (brepCheckRaySamplesAllAbi (boolOpCode op).toUInt64 nSamples) insRay obsRay)
    (hOkRay : obsRay.rc = 1#64)
    (hCover : ∀ samples,
      insRay[0]?.bind (decodeRecordsExact? 32 nSamples decodeRaySample) = some samples →
      RaySamplesCoverSolids S_A S_B S_C
        (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) samples) :
    WatertightSheets B_C ∧
    SetEq3 S_C (RegOp op S_A S_B) ∧
    (op = .union → 0 < nFacesC.toNat) ∧
    (∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2) ∧
    (∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2)) := by
  have hTopoC : ∀ s ∈ B_C.sheets, s.IsWatertight := by
    intro s hs
    obtain ⟨nTv, nTe, nFaces, nRings, insT, obsT, hTv, hTe, hFac, hRng,
      hDomT, hDecT, hRetT, hOkT⟩ := hTopoRuns s hs
    obtain ⟨hes, hDecT', _, _, hWt⟩ := CodeImage.post_of_returns
      (brepCheckSheetTopo_arm64_spec s.halfEdges.length nTv nTe nFaces nRings) hDomT hRetT
    rw [hDecT] at hDecT'; injection hDecT' with hEqHe
    exact hWt hOkT s hEqHe hTv hTe hFac hRng
  obtain ⟨fmap, _, _, _, hUvOk⟩ := CodeImage.post_of_returns
    (brepCheckUvFaceCover_arm64_spec (boolOpCode op).toUInt64 nFmap nFacesC) hDomUv hRetUv
  have hUvCert : UvFaceCoverCertOk op fmap nFacesC.toNat := by
    have h1 := (hUvOk hOkUv).2; rwa [boolOpOfNat_toUInt64_a64 op] at h1
  obtain ⟨samples, hDecRay, _, _, hRayOk⟩ := CodeImage.post_of_returns
    (brepCheckRaySamplesAll_arm64_spec (boolOpCode op).toUInt64 nSamples) hDomRay hRetRay
  have hRaysCert : RaySamplesCertOk op samples := by
    have h1 := (hRayOk hOkRay).2; rwa [boolOpOfNat_toUInt64_a64 op] at h1
  obtain ⟨hW, hEq, hU, _, _, hDisj, hCoinc⟩ :=
    brep_full_dual_partition_cert_sound_set3 (l3Disj := l3Disj) (l3Coinc := l3Coinc)
      hRegA hRegB hRegC hBndA hBndB hTopoC hUvCert hRaysCert (hCover samples hDecRay)
  exact ⟨hW, hEq, hU, hDisj, hCoinc⟩

/-- **End-to-End AAPCS64 Arm64 Watertight Export & TNP-Immunity Corollary:**
Observed Arm64 `byteSem` runs of `brep_check_export_loops`, `brep_check_mesh_watertight`, and
`brep_toponame_bsearch` directly certify SolveSpace's `>= 2`-arc loop split invariant, zero naked
edges (`triMeshWatertight_zero_naked_edges`), and Stage-3 TNP-immunity
(`toponame_bsearch_tnp_immune`)! -/
theorem brep_arm64_export_watertight_and_tnp_immune
    {nLoops nTris nEnts j : Nat} {nVerts : UInt64}
    {insLoops insMesh insSearch : NativeInputs}
    {obsLoops obsMesh obsSearch : NativeObs}
    {loops : List ExportLoopModel} {tris : List TriIdxModel} {twins : List Nat}
    {entries' : List TopoNameModel} {key : TopoNameModel}
    (hDomLoops : brepCheckExportLoopsDom nLoops insLoops = true)
    (hDecLoops : insLoops[0]?.bind (decodeRecordsExact? 16 nLoops decodeExportLoop) = some loops)
    (hRetLoops : brepPureGprFullImg.image.Returns byteSem "brep_check_export_loops"
      (brepCheckExportLoopsAbi nLoops) insLoops obsLoops)
    (hOkLoops : obsLoops.rc = 1#64)
    (hDomMesh : brepCheckMeshWatertightDom nTris nVerts insMesh = true)
    (hDecTris : insMesh[0]?.bind (decodeRecordsExact? 16 nTris decodeTriIdx) = some tris)
    (hDecTwins : insMesh[1]?.bind (decodeRecordsExact? 4 (3 * nTris) decodeU32Elem) = some twins)
    (hRetMesh : brepPureGprFullImg.image.Returns byteSem "brep_check_mesh_watertight"
      (brepCheckMeshWatertightAbi nTris nVerts) insMesh obsMesh)
    (hOkMesh : obsMesh.rc = 1#64)
    (hDomSearch : brepTopoNameBsearchDom nEnts insSearch = true)
    (hDecEnts : insSearch[0]?.bind (decodeRecordsExact? 32 nEnts decodeTopoName) = some entries')
    (hDecKey : insSearch[1]?.bind decodeTopoName? = some key)
    (hRetSearch : brepPureGprFullImg.image.Returns byteSem "brep_toponame_bsearch"
      (brepTopoNameBsearchAbi nEnts) insSearch obsSearch)
    (hj : j < entries'.length)
    (hMatch : (entries'[j]'hj).key = key.key) :
    (0 < loops.length ∧ ∀ (i : Nat) (hi : i < loops.length), exportLoopValid (loops[i]'hi)) ∧
    (∀ (e : Nat), e < 3 * tris.length →
      ∃ tw : Nat, tw < 3 * tris.length ∧ tw ≠ e ∧ twins.getD tw 0 = e ∧
        triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
          triHeDst (tris.getD (e / 3) default) (e % 3) ∧
        triHeDst (tris.getD (tw / 3) default) (tw % 3) =
          triHeSrc (tris.getD (e / 3) default) (e % 3)) ∧
    (∃ (hlt : obsSearch.rc.toNat < entries'.length),
      obsSearch.rc.toNat = j ∧
      (entries'[obsSearch.rc.toNat]'hlt).entityIdx = (entries'[j]'hj).entityIdx) := by
  obtain ⟨loops', hDL', _, _, hLOk⟩ := CodeImage.post_of_returns
    (brepCheckExportLoops_arm64_spec nLoops) hDomLoops hRetLoops
  rw [hDecLoops] at hDL'; injection hDL' with hEqL; subst hEqL
  obtain ⟨tris', twins', hDT', hDTw', _, _, _, hMOk⟩ := CodeImage.post_of_returns
    (brepCheckMeshWatertight_arm64_spec nTris nVerts) hDomMesh hRetMesh
  rw [hDecTris] at hDT'; injection hDT' with hEqT; subst hEqT
  rw [hDecTwins] at hDTw'; injection hDTw' with hEqTw; subst hEqTw
  obtain ⟨ents', key', hDE', hDK', _, hSorted, hLe, hHit, hMiss⟩ := CodeImage.post_of_returns
    (brepTopoNameBsearch_arm64_spec nEnts) hDomSearch hRetSearch
  rw [hDecEnts] at hDE'; injection hDE' with hEqE; subst hEqE
  rw [hDecKey] at hDK'; injection hDK' with hEqK; subst hEqK
  exact ⟨hLOk hOkLoops, triMeshWatertight_zero_naked_edges (hMOk hOkMesh),
    toponame_bsearch_tnp_immune hSorted hj hMatch hLe hHit hMiss⟩

/-- **Tier-0 AAPCS64 Arm64 AABB Disjointness Corollary (`Set3`):**
If `brep_ivbox3_overlaps` returns `0#64` under AAPCS64 Arm64 `byteSem`, the decoded 3D order-key
boxes `bA` and `bB` are unconditionally disjoint in `ℝ³`! -/
theorem brep_arm64_ivbox3_disjoint_set3
    {ins : NativeInputs} {obs : NativeObs} {bA bB : IvBox3Keys}
    (hDom : brepIvbox3OverlapsDom ins = true)
    (hDecA : ins[0]?.bind decodeIvBox3? = some bA)
    (hDecB : ins[1]?.bind decodeIvBox3? = some bB)
    (hRet : brepPureGprFullImg.image.Returns byteSem "brep_ivbox3_overlaps"
      brepIvbox3OverlapsAbi ins obs)
    (hZero : obs.rc = 0#64) :
    SetDisjoint3 (BoxSet3 bA.toBox3Rat) (BoxSet3 bB.toBox3Rat) := by
  obtain ⟨bA', bB', hDA', hDB', _, hDisj⟩ := CodeImage.post_of_returns
    brepIvbox3Overlaps_arm64_spec hDom hRet
  rw [hDecA] at hDA'; injection hDA' with hEqA; subst hEqA
  rw [hDecB] at hDB'; injection hDB' with hEqB; subst hEqB
  exact hDisj hZero

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`18` Public Theorems) -/

-- Warm `Std3Guard`'s private-environment cache once (`g: 0 → 1`) so all 18 guards share `impCache`.
#assert_std3 brepPureGprFullSpecs_sigs
#assert_std3 brepCheckRegopBit_arm64_spec
#assert_std3 brepCheckBvhCoverTree_arm64_spec
#assert_std3 brepCheckDisjointSheetMap_arm64_spec
#assert_std3 brepCheckRaySamplesAll_arm64_spec
#assert_std3 brepCheckUvFaceCover_arm64_spec
#assert_std3 brepCheckSheetTopo_arm64_spec
#assert_std3 brepCheckMeshWatertight_arm64_spec
#assert_std3 brepCheckExportLoops_arm64_spec
#assert_std3 brepTopoNameMapCheckSorted_arm64_spec
#assert_std3 brepTopoNameBsearch_arm64_spec
#assert_std3 brepTopoNameCheckLineage_arm64_spec
#assert_std3 brepF64UlpWithin2_arm64_spec
#assert_std3 brepIvbox3Overlaps_arm64_spec
#assert_std3 brepOrient2dI128_arm64_spec
#assert_std3 brep_arm64_disjoint_boolean_sound_set3
#assert_std3 brep_arm64_full_dual_partition_sound_set3
#assert_std3 brep_arm64_export_watertight_and_tnp_immune
#assert_std3 brep_arm64_ivbox3_disjoint_set3

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepSoundness
