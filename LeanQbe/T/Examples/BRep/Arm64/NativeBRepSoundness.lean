/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepPureGprFull
public import LeanQbe.T.Examples.BRep.Proofs.CallSpecs
public import LeanQbe.T.Examples.BRep.Proofs.CallSpecsFull
import LeanQbe.T.Examples.BRep.Proofs.ShellExportWp
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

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
3. Lifts **full arbitrary-depth multi-level BVH cover trees** (`SPLIT_A` + `SPLIT_B`,
   `BvhTreeCoverWf`) and **arbitrary `n_c > 0` Boolean face-lineage arrays** (`TopoLineageCertOk`)
   directly from `brepPureGprFullUnit` + `brepPureGprFullArm64Cert` onto the exact same closed
   host-free Arm-XML `stepB` / `byteStep1` / `ByteSteps` semantics on `brepPureGprFullImg.image`
   (including end-to-end `Set3` / TNP corollaries and concrete `X0 = 1#64` `ByteSteps` execution
   witnesses for depth-2 `3 + 3`-node BVH and `n_c = 3` lineage!).

Scope note: The flat-buffer `NativeAbi` `CodeImage.Spec byteSem` wrappers in `CallSpecs`
specialize `#2` and `#11` to leaf-only BVH / `n_c = 0` lineage because `NativeAbi` passes raw
address-independent byte slices while `BrepBvhPairView` / `BrepTopoLineageView` carry internal
64-bit pointers; Section 3 below lifts BOTH full multi-level BVH and arbitrary `n_c > 0` lineage
directly to closed host-free Arm-XML `stepB` / `ByteSteps` machine code over the exact same
`brepPureGprFullImg.image` binary, and L3 Nullstellensatz algebraic disjointness/coincidence is
proved in `GroebnerSet3Bridge` / `brepFullUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Src.PureGprFull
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

/-! ## 3. Full Pointer-Graph Host-Free AAPCS64 Arm64 `stepB`/`ByteSteps` Lifts (`#2` & `#11`) -/

private theorem arm64_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64} {off : Nat}
    {s : _root_.MachineData} {st' : _root_.MachineState}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hoff : off < img.text.size) (hra : RaOutsideImage baseAddr img.text.size ra)
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) : baseAddr.toUInt64.toNat % 4 = 0 := by
  have hpcNat := pcNat_add_off hfit hoff
  cases hsteps with
  | refl =>
    dsimp only at hpc
    have : ra.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by rw [← hpc]; exact hpcNat
    rcases hra with hlt | hgt <;> omega
  | step hfirst _ =>
    unfold byteStepRel stepB at hfirst
    dsimp only at hfirst
    have hin : baseAddr.toUInt64.toNat ≤ (baseAddr + Int64.ofNat off).toUInt64.toNat ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat <
          baseAddr.toUInt64.toNat + img.text.size := by omega
    rw [dite_eq_left hin] at hfirst
    by_cases hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat + 4 ≤
          baseAddr.toUInt64.toNat + img.text.size
    · exact hal.1
    · rw [dite_eq_right hal] at hfirst
      exact False.elim hfirst

private noncomputable abbrev arm64BrepByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
  mach := arm64Machine
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  BaseOk := fun b => b.toUInt64.toNat % 4 = 0
  ProgClean := fun p => noLitAddrProg p = true
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := arm64EffectsReach
  progOf := @_root_.Host.prog
  layoutOf := @_root_.Host.layout
  exeOf := @_root_.Host.exe
  interpOf := fun h => @_root_.Directives.interp (Kraken.Executable.labels (@_root_.Host.exe h))

private theorem arm64BrepByteSemBridge : ByteSemBridge arm64BrepByteSemOps where
  hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @_root_.Host.exe_getElem? h k
  hLoadTextSize := fun hload => by
    have hlen : (Kraken.Executable.program (@_root_.Host.exe _)).length =
        (_root_.Host.prog).length := by
      simp [_root_.Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hload.text_size_eq.symm
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hPcIff := fun _ _ => Iff.rfl
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hBaseOfByteSteps := arm64_baseAlign_of_byteSteps
  hNil := fun _ _ _ _ => rfl
  hStepInert := fun h k d _ data pc ret hpk hsz => by
    dsimp only [_root_.Directives.interp]
    exact @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@_root_.Host.exe h))
      k d hpk hsz data ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret
  hPre := fun h _ _ hc hp => @_root_.Host.directivesAtAddress_addrOf h _ _ hc hp
  hLabelSize := fun _ _ _ hpk => by unfold Kraken.Layout.size; rw [hpk]
  hByteArrayFail := fun h _ _ k bs hpk hpos => by
    have hszB : h.layout.size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
    have hneEmpty : bs.isEmpty = false := by
      cases hbs : bs.size with | zero => omega | succ _ => simp [ByteArray.isEmpty, hbs]
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hneEmpty]; exact id
  hWordFail := fun h _ _ k bytes _ hpk hpos => by
    have hszW : h.layout.size k = bytes := by unfold Kraken.Layout.size; rw [hpk]
    cases bytes with
    | zero => omega
    | succ _ =>
      dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]; exact id
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem fit0_of_size_lt_arm64 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem ra_outside_0x400000_arm64 (sz : Nat) :
    RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem brepPureGprFull_arm64_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} (Q : BitVec 64 → Prop)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 2048 ⋆ R)
    (hspec : ∀ m, P m → brepPureGprFullUnit.nativeSpec fn l args m
      (fun rets m' => m' = m ∧ Q rets.1) (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepPureGprFullImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧
        arm64BenchAbi.calleeSavedOk s st.data ∧
        arm64BenchAbi.spRestored s st.data ∧
        Q (st.data.regs.getXReg .X0).toBitVec ∧
        (st.data.dmem =⋆ P ⋆ arm64BenchAbi.exitFrame s 2048 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hostOf := ImageCheck.imageHostOf brepPureGprFullImg.core
  obtain ⟨hc, hload⟩ := brepPureGprFullImg.hosts baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepPureGprFullUnit brepPureGprFullArm64Cert
    brepPureGprFullMod_checkAcyclic rfl
    (hostOf baseAddr) hc ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := brepPureGprFullArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - 2048#64) (2048 - b)
  have hble : b ≤ 2048 := brepPureGprFullArm64Cert.bound_le_max fn
  obtain ⟨m, hm, hmEq2048⟩ := sep_extract_eq hmemSep
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmEq2048
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  have hsplit : (P_lo ⋆ arm64BenchAbi.entryFrame s ra b) ms :=
    region_split_bound sp hble (by decide) hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq m ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s ra b)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 :
      (Eq m ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s ra b)) =
      (Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ P_lo) := by
    rw [sep_comm P_lo (arm64BenchAbi.entryFrame s ra b), ← sep_assoc]
  have h2 : (Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ P_lo ⋆ R) s.dmem :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  have hmEq : s.dmem =⋆ Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ (P_lo ⋆ R) :=
    sep_cast h2 (sep_assoc (Eq m ⋆ arm64BenchAbi.entryFrame s ra b) P_lo R)
  have hevHost := abi_of_returns arm64BenchAbi (hostOf baseAddr) hfnSpec
    (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : arm64BenchAbi.T.mach.labelAddr (hostOf baseAddr) fn =
      baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (armTarget.mach.step (hostOf baseAddr))
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        Q (st.data.regs.getXReg .X0).toBitVec ∧
        (st.data.dmem =⋆ P ⋆ arm64BenchAbi.exitFrame s 2048 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', ⟨hmEqm, hq⟩, hrets, hmem'⟩ => by
        have hr : (st.data.regs.getXReg .X0).toBitVec = r := arm64BenchAbi.retGpr_eq_of_retsIn hrets
        have hP : ∀ m1, Eq m' m1 → P m1 := fun _ heq => heq ▸ hmEqm ▸ hm
        have hExitMerge : (P_lo ⋆ arm64BenchAbi.exitFrame s b) =
            arm64BenchAbi.exitFrame s 2048 := by
          have hsp' := region_split (a := sp - 2048#64) (n1 := 2048 - b) (n2 := b) (by omega)
          rw [bv64_sub_add_sub sp hble, show (2048 - b) + b = 2048 by omega] at hsp'
          exact hsp'.symm
        have hmem1 : (P ⋆ arm64BenchAbi.exitFrame s b ⋆ (P_lo ⋆ R)) st.data.dmem :=
          sep_mono (fun _ hL => sep_mono hP hL) hmem'
        have hmem2 : (P ⋆ arm64BenchAbi.exitFrame s 2048 ⋆ R) st.data.dmem := by
          have heq : ((P ⋆ arm64BenchAbi.exitFrame s b) ⋆ (P_lo ⋆ R)) =
              ((P ⋆ arm64BenchAbi.exitFrame s 2048) ⋆ R) := by
            rw [sep_assoc P (arm64BenchAbi.exitFrame s b) (P_lo ⋆ R),
              ← sep_assoc (arm64BenchAbi.exitFrame s b) P_lo R,
              sep_comm (arm64BenchAbi.exitFrame s b) P_lo, hExitMerge,
              ← sep_assoc P (arm64BenchAbi.exitFrame s 2048) R]
          exact sep_cast hmem1 heq
        exact ⟨hpc, hcal, hsp, hr.symm ▸ hq, hmem2⟩)
      hevHost
  exact arm64BrepByteSemBridge.eventually_byte_of_eventually_host halign hload
    brepPureGprFullImg_ok.size_lt (brepPureGprFull_noLitAddr baseAddr hfit) hra
    (fun st hp => hp.1) hevHost'

private theorem arm64_exists_init_2048 (payload : List UInt8)
    (hplen : payload.length ≤ maxNativeArenaBytes)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    ∃ (s : _root_.MachineData) (R : Mem 64 → Prop),
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      (s.regs.getXReg .X0).toBitVec = a0 ∧ (s.regs.getXReg .X1).toBitVec = a1 ∧
      (s.regs.getXReg .X2).toBitVec = a2 ∧ (s.regs.getXReg .X3).toBitVec = a3 ∧
      (s.regs.getXReg .X4).toBitVec = a4 ∧ (s.regs.getXReg .X5).toBitVec = a5 ∧
      (s.dmem =⋆
        Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s (0x1234 : Int64) 2048 ⋆ R) := by
  let s := arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5
  have hargs := arm64LowInitOk.args_eq payload a0 a1 a2 a3 a4 a5
  have hstack := arm64LowInitOk.stack_pre payload a0 a1 a2 a3 a4 a5
  have hmsplit := arm64LowInitOk.mem_split hplen a0 a1 a2 a3 a4 a5
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmsplit
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := arm64Machine.shrink_entryFrame s 0x1234 2048 maxNativeStack
    (by unfold maxNativeStack; decide) (by unfold maxNativeStack; decide) ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq (payload.At 0x20000#64) ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s 0x1234 2048)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 :
      (Eq (payload.At 0x20000#64) ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s 0x1234 2048)) =
      (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 2048 ⋆ P_lo) := by
    rw [sep_comm P_lo (arm64BenchAbi.entryFrame s 0x1234 2048), ← sep_assoc]
  have h2 : (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 2048 ⋆ P_lo ⋆ _)
      s.dmem := sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  exact ⟨s, P_lo ⋆ _, hstack, hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
    hargs.2.2.2.2.1, hargs.2.2.2.2.2,
    sep_cast h2
      (sep_assoc (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 2048) P_lo _)⟩

/-- **Full Multi-Level BVH Cover-Tree AAPCS64 Arm64 `stepB` WP (`brep_check_bvh_cover_tree`):**
Eliminates the leaf-only specialization for arbitrary-depth multi-level BVH cover trees
(`BvhTreeCoverWf`, `SPLIT_A` + `SPLIT_B`) under closed host-free Arm-XML `byteStep1`. -/
theorem brepCheckBvhCoverTree_arm64_byteStep_full
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_check_bvh_cover_tree" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = itemsPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 items.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = stepsPtr)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = BitVec.ofNat 64 steps.length)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hItemsDisj : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hmem : s.dmem =⋆
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps ⋆ emp) ⋆
      arm64BenchAbi.entryFrame s ra 2048 ⋆ R) :
    Eventually (byteStep1 brepPureGprFullImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧
        arm64BenchAbi.calleeSavedOk s st.data ∧
        arm64BenchAbi.spRestored s st.data ∧
        (((st.data.regs.getXReg .X0).toBitVec = 1#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 6#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 1#64 →
            ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
              SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet)) ∧
        (st.data.dmem =⋆
          (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
           DisjointItemArrayAt itemsPtr items ⋆
           BvhCoverStepArrayAt stepsPtr steps ⋆ emp) ⋆
          arm64BenchAbi.exitFrame s 2048 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hmemFn : (⟨"brep_check_bvh_cover_tree", nativeSig brepBvhFullNativeArgs, [i64],
      brep_check_bvh_cover_tree.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
    change brep_check_bvh_cover_tree ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepCertCheckV2_fns]
  exact brepPureGprFull_arm64_byteStep_of_nativeSpec hmemFn
    (fun rc => (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
        SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet))
    halign hfit hent hra (arm64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hmem
    (fun m hm => brepCheckBvhCoverTree_full_nativeSpec hWfA hWfB hIt56 hSt56 hItemsDisj hm)

/-- **Full Multi-Level BVH Operational AAPCS64 Arm64 `ByteSteps` Soundness:**
Any host-free Arm-XML `ByteSteps` trace returning `1#64` (`BREP_OK`) on an arbitrary-depth
multi-level BVH cover tree unconditionally certifies root `SetDisjoint3` over `ℝ³`. -/
theorem brepCheckBvhCoverTree_arm64_byteSteps_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_check_bvh_cover_tree" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = itemsPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 items.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = stepsPtr)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = BitVec.ofNat 64 steps.length)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hItemsDisj : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hmem : s.dmem =⋆
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps ⋆ emp) ⋆
      arm64BenchAbi.entryFrame s ra 2048 ⋆ R)
    (hsteps : ByteSteps brepPureGprFullImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra)
    (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet := by
  have hev := brepCheckBvhCoverTree_arm64_byteStep_full halign hfit hent hra
    hArg0 hArg1 hArg2 hArg3 hArg4 hstack hWfA hWfB hIt56 hSt56 hItemsDisj hmem
  have hev' : Eventually (byteStep1 brepPureGprFullImg.image baseAddr)
      (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 1#64 →
        ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
          SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2.2.1.2⟩) hev
  exact (byte_eventually_sound_at_ra hra hev' hsteps hpc) hOk

/-- **Full Multi-Level BVH Operational AAPCS64 Arm64 `ByteSteps` Totality.** -/
theorem brepCheckBvhCoverTree_arm64_byteSteps_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel}
    {R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_check_bvh_cover_tree" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = itemsPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 items.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = stepsPtr)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = BitVec.ofNat 64 steps.length)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hItemsDisj : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hmem : s.dmem =⋆
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps ⋆ emp) ⋆
      arm64BenchAbi.entryFrame s ra 2048 ⋆ R) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepPureGprFullImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ∨
        (st'.data.regs.getXReg .X0).toBitVec = 6#64) := by
  obtain ⟨st', hsteps, hpc, _, _, ⟨hrc, _⟩, _⟩ := byte_eventually_exists_steps
    (brepCheckBvhCoverTree_arm64_byteStep_full halign hfit hent hra
      hArg0 hArg1 hArg2 hArg3 hArg4 hstack hWfA hWfB hIt56 hSt56 hItemsDisj hmem)
  exact ⟨st', hsteps, hpc, hrc⟩

/-- **End-to-End AAPCS64 Arm64 Disjoint-Boundary Boolean Soundness with Full Multi-Level BVH:**
Replaces the leaf-only BVH specialization with an arbitrary-depth multi-level BVH `ByteSteps`
execution (`BvhTreeCoverWf`, `SPLIT_A` + `SPLIT_B`) composed with `brep_check_sheet_topo`,
`brep_check_disjoint_sheet_map`, and `brep_check_ray_samples_all` (`Returns byteSem`) to certify
`WatertightSheets B_C`, `SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B)`, and literal
`SetEq3 S_C (RegOp op S_A S_B)` over `ℝ³`! -/
theorem brep_arm64_disjoint_boolean_full_bvh_sound_set3
    {B_A B_B B_C : BRepRef} {S_A S_B S_C : Set3} {op : BoolOp}
    {baseAddr ra : Int64} {offBvh : Nat} {sBvh : _root_.MachineData} {stBvh : _root_.MachineState}
    {viewPtr itemsPtr stepsPtr : BitVec 64}
    {nodesA nodesB : List BvhNodeModel} {surfsA surfsB : List (Pt3 → CReal)}
    {items : List DisjointItemModel} {steps : List BvhCoverStepModel} {RBvh : Mem 64 → Prop}
    {nMap nSamples : Nat} {nSheetsA nSheetsB nSheetsC : UInt64}
    {insMap insRay : NativeInputs} {obsMap obsRay : NativeObs}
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
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hentBvh : brepPureGprFullImg.image.entry? "brep_check_bvh_cover_tree" = some offBvh)
    (hraBvh : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (sBvh.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (sBvh.regs.getXReg .X1).toBitVec = itemsPtr)
    (hArg2 : (sBvh.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 items.length)
    (hArg3 : (sBvh.regs.getXReg .X3).toBitVec = stepsPtr)
    (hArg4 : (sBvh.regs.getXReg .X4).toBitVec = BitVec.ofNat 64 steps.length)
    (hstackBvh : arm64BenchAbi.stackPre sBvh ra)
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hIt56 : items.length < 2 ^ 56) (hSt56 : steps.length < 2 ^ 56)
    (hItemsDisj : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet)
    (hmemBvh : sBvh.dmem =⋆
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps ⋆ emp) ⋆
      arm64BenchAbi.entryFrame sBvh ra 2048 ⋆ RBvh)
    (hStepsBvh : ByteSteps brepPureGprFullImg.image baseAddr
      ⟨sBvh, baseAddr + Int64.ofNat offBvh⟩ stBvh)
    (hPcBvh : stBvh.pc = ra)
    (hOkBvh : (stBvh.data.regs.getXReg .X0).toBitVec = 1#64)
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
  have hBvhRootDisj := brepCheckBvhCoverTree_arm64_byteSteps_sound halign hfit hentBvh hraBvh
    hArg0 hArg1 hArg2 hArg3 hArg4 hstackBvh hWfA hWfB hIt56 hSt56 hItemsDisj hmemBvh
    hStepsBvh hPcBvh hOkBvh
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

/-- **Non-Vacuity AAPCS64 Arm64 Multi-Level BVH Execution Witness:**
Concrete host-free Arm-XML `ByteSteps` execution of `brepPureGprFullImg.image` starting from a
constrained AAPCS64 initial state `s` holding the `816`-byte depth-2 `3 + 3`-node BVH witness
(`SPLIT_A` + `SPLIT_B`, `BREP_PRUNE_AABB`) at `0x20000#64`, returning `X0 = 1#64` (`BREP_OK`)
and certifying root `SetDisjoint3` over `ℝ³`! -/
theorem brepCheckBvhCoverTree_arm64_multilevel_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepPureGprFullImg.image.entry? "brep_check_bvh_cover_tree" = some off ∧
      off < brepPureGprFullImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      (s.regs.getXReg .X0).toBitVec = 0x20000#64 ∧
      (s.regs.getXReg .X1).toBitVec = 0x20000#64 + 432#64 ∧
      (s.regs.getXReg .X2).toBitVec = 4#64 ∧
      (s.regs.getXReg .X3).toBitVec = 0x20000#64 + 592#64 ∧
      (s.regs.getXReg .X4).toBitVec = 7#64 ∧
      (∃ R : Mem 64 → Prop,
        s.dmem =⋆ Eq ((witBvhPayload 0x20000#64).At 0x20000#64) ⋆
          arm64BenchAbi.entryFrame s (0x1234 : Int64) 2048 ⋆ R) ∧
      ByteSteps brepPureGprFullImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧
      (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (∃ (ha : 0 < witBvhNodesA.length) (hb : 0 < witBvhNodesB.length),
        SetDisjoint3 (witBvhNodesA[0]'ha).pointSet (witBvhNodesB[0]'hb).pointSet) := by
  obtain ⟨off, hent, hoff⟩ := brepPureGprFullImg_ok.entry_ok "brep_check_bvh_cover_tree" (by decide)
  have halign : (0x400000 : Int64).toUInt64.toNat % 4 = 0 := by decide
  have hfit := fit0_of_size_lt_arm64 brepPureGprFullImg_ok.size_lt
  have hra := ra_outside_0x400000_arm64 brepPureGprFullImg.image.text.size
  have hplen : (witBvhPayload 0x20000#64).length ≤ maxNativeArenaBytes := by
    rw [witBvhPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm2048⟩ :=
    arm64_exists_init_2048 (witBvhPayload 0x20000#64) hplen
      0x20000#64 (0x20000#64 + 432#64) 4#64 (0x20000#64 + 592#64) 7#64 0#64
  have hmemFn : (⟨"brep_check_bvh_cover_tree", nativeSig brepBvhFullNativeArgs, [i64],
      brep_check_bvh_cover_tree.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
    change brep_check_bvh_cover_tree ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepCertCheckV2_fns]
  have hevOk := brepPureGprFull_arm64_byteStep_of_nativeSpec hmemFn (fun rc => rc = 1#64)
    halign hfit hent hra (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4)
    hstack hm2048 (fun m hm => hm ▸ witBvh_nativeSpec_ok 0x20000#64)
  obtain ⟨st', hsteps, hpc, _, _, hrc1, _⟩ := byte_eventually_exists_steps hevOk
  have hHeap : s.dmem =⋆
      (BvhPairViewAt 0x20000#64 witBvhNodesA witBvhNodesB [] [] ⋆
       DisjointItemArrayAt (0x20000#64 + 432#64) witBvhItems ⋆
       BvhCoverStepArrayAt (0x20000#64 + 592#64) witBvhSteps ⋆ emp) ⋆
      arm64BenchAbi.entryFrame s 0x1234 2048 ⋆ R' := by
    refine sep_mono (fun _ hL => sep_mono (fun _ heq => ?_) hL) hm2048
    subst heq; simpa [sep_emp] using witBvhPayload_heap 0x20000#64
  have hDisj := brepCheckBvhCoverTree_arm64_byteSteps_sound
    (items := witBvhItems) (steps := witBvhSteps) halign hfit hent hra
    ha0 ha1 ha2 ha3 ha4 hstack
    witBvhNodesA_wf witBvhNodesB_wf (by decide) (by decide) witBvhItems_disjoint hHeap
    hsteps hpc hrc1
  exact ⟨off, s, st', hent, hoff, hstack, ha0, ha1, ha2, ha3, ha4, ⟨R', hm2048⟩,
    hsteps, hpc, hrc1, hDisj⟩

/-- **Full Arbitrary `n_c > 0` `TopoName` Lineage AAPCS64 Arm64 `stepB` WP:**
Eliminates the `n_c = 0` empty-output specialization for arbitrary `namesA`, `namesB`, `namesC`
under closed host-free Arm-XML `byteStep1`. -/
theorem brepTopoNameCheckLineage_arm64_byteStep_full
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {P R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_toponame_check_lineage" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = fmapPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 fmap.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = featId)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hLenF : fmap.length < 2 ^ 58)
    (hP : ∀ m, P m →
      TopoLineageViewAt viewPtr namesA namesB namesC m ∧
      ∃ R', (FaceMapArrayAt fmapPtr fmap ⋆ R') m)
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 2048 ⋆ R) :
    Eventually (byteStep1 brepPureGprFullImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧
        arm64BenchAbi.calleeSavedOk s st.data ∧
        arm64BenchAbi.spRestored s st.data ∧
        (((st.data.regs.getXReg .X0).toBitVec = 1#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 6#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 1#64 →
            TopoLineageCertOk namesA namesB namesC fmap featId.toNat)) ∧
        (st.data.dmem =⋆ P ⋆ arm64BenchAbi.exitFrame s 2048 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hmemFn : (⟨"brep_toponame_check_lineage", nativeSig brepLineageFullNativeArgs, [i64],
      brep_toponame_check_lineage.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
    change brep_toponame_check_lineage ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepTopoName_fns]
  exact brepPureGprFull_arm64_byteStep_of_nativeSpec hmemFn
    (fun rc => (rc = 1#64 ∨ rc = 6#64) ∧
      (rc = 1#64 → TopoLineageCertOk namesA namesB namesC fmap featId.toNat))
    halign hfit hent hra (arm64Machine.argsIn_4 hArg0 hArg1 hArg2 hArg3) hstack hmem
    (fun m hm =>
      let ⟨hView, _, hFmap⟩ := hP m hm
      brepTopoNameCheckLineage_full_nativeSpec hLenF hView hFmap)

/-- **Full Arbitrary `n_c > 0` `TopoName` Lineage Operational AAPCS64 Arm64 `ByteSteps` Soundness:**
Any host-free Arm-XML `ByteSteps` trace returning `1#64` (`BREP_OK`) unconditionally certifies
full `TopoLineageCertOk namesA namesB namesC fmap featId.toNat`. -/
theorem brepTopoNameCheckLineage_arm64_byteSteps_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {P R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_toponame_check_lineage" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = fmapPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 fmap.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = featId)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hLenF : fmap.length < 2 ^ 58)
    (hP : ∀ m, P m →
      TopoLineageViewAt viewPtr namesA namesB namesC m ∧
      ∃ R', (FaceMapArrayAt fmapPtr fmap ⋆ R') m)
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 2048 ⋆ R)
    (hsteps : ByteSteps brepPureGprFullImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra)
    (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    TopoLineageCertOk namesA namesB namesC fmap featId.toNat := by
  have hev := brepTopoNameCheckLineage_arm64_byteStep_full halign hfit hent hra
    hArg0 hArg1 hArg2 hArg3 hstack hLenF hP hmem
  have hev' : Eventually (byteStep1 brepPureGprFullImg.image baseAddr)
      (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 1#64 →
        TopoLineageCertOk namesA namesB namesC fmap featId.toNat))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2.2.1.2⟩) hev
  exact (byte_eventually_sound_at_ra hra hev' hsteps hpc) hOk

/-- **Full Arbitrary `n_c > 0` `TopoName` Lineage Operational AAPCS64 Arm64 `ByteSteps` Totality.**
-/
theorem brepTopoNameCheckLineage_arm64_byteSteps_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {P R : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hent : brepPureGprFullImg.image.entry? "brep_toponame_check_lineage" = some off)
    (hra : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = fmapPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 fmap.length)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = featId)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hLenF : fmap.length < 2 ^ 58)
    (hP : ∀ m, P m →
      TopoLineageViewAt viewPtr namesA namesB namesC m ∧
      ∃ R', (FaceMapArrayAt fmapPtr fmap ⋆ R') m)
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 2048 ⋆ R) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepPureGprFullImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ∨
        (st'.data.regs.getXReg .X0).toBitVec = 6#64) := by
  obtain ⟨st', hsteps, hpc, _, _, ⟨hrc, _⟩, _⟩ := byte_eventually_exists_steps
    (brepTopoNameCheckLineage_arm64_byteStep_full halign hfit hent hra
      hArg0 hArg1 hArg2 hArg3 hstack hLenF hP hmem)
  exact ⟨st', hsteps, hpc, hrc⟩

/-- **End-to-End AAPCS64 Arm64 Watertight Export & Full `n_c > 0` TNP Lineage + Bsearch Soundness:**
Composes `brep_check_export_loops`, `brep_check_mesh_watertight`, and `brep_toponame_bsearch`
(`Returns byteSem`) with full arbitrary `n_c > 0` `brep_toponame_check_lineage` (`ByteSteps`) via
`brep_export_watertight_and_tnp_immune`! -/
theorem brep_arm64_export_watertight_and_full_tnp_sound
    {nLoops nTris nEnts j : Nat} {nVerts : UInt64}
    {insLoops insMesh insSearch : NativeInputs}
    {obsLoops obsMesh obsSearch : NativeObs}
    {loops : List ExportLoopModel} {tris : List TriIdxModel} {twins : List Nat}
    {entries' : List TopoNameModel} {key : TopoNameModel}
    {baseAddr ra : Int64} {offLin : Nat} {sLin : _root_.MachineData} {stLin : _root_.MachineState}
    {viewPtr fmapPtr featId : BitVec 64}
    {namesA namesB namesC : List TopoNameModel} {fmap : List FaceMapEntryModel}
    {PLin RLin : Mem 64 → Prop}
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
    (hMatch : (entries'[j]'hj).key = key.key)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepPureGprFullImg.image.text.size < 2 ^ 64)
    (hentLin : brepPureGprFullImg.image.entry? "brep_toponame_check_lineage" = some offLin)
    (hraLin : RaOutsideImage baseAddr brepPureGprFullImg.image.text.size ra)
    (hArg0 : (sLin.regs.getXReg .X0).toBitVec = viewPtr)
    (hArg1 : (sLin.regs.getXReg .X1).toBitVec = fmapPtr)
    (hArg2 : (sLin.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 fmap.length)
    (hArg3 : (sLin.regs.getXReg .X3).toBitVec = featId)
    (hstackLin : arm64BenchAbi.stackPre sLin ra)
    (hLenF : fmap.length < 2 ^ 58)
    (hPLin : ∀ m, PLin m →
      TopoLineageViewAt viewPtr namesA namesB namesC m ∧
      ∃ R', (FaceMapArrayAt fmapPtr fmap ⋆ R') m)
    (hmemLin : sLin.dmem =⋆ PLin ⋆ arm64BenchAbi.entryFrame sLin ra 2048 ⋆ RLin)
    (hStepsLin : ByteSteps brepPureGprFullImg.image baseAddr
      ⟨sLin, baseAddr + Int64.ofNat offLin⟩ stLin)
    (hPcLin : stLin.pc = ra)
    (hOkLin : (stLin.data.regs.getXReg .X0).toBitVec = 1#64) :
    (0 < loops.length ∧
      ∀ (i : Nat) (hi : i < loops.length),
        let lp := loops[i]'hi
        lp.isOuter ≤ 1 ∧ lp.surfKind ≠ 0 ∧ (lp.surfKind = 1 → 3 ≤ lp.nSegs) ∧ 2 ≤ lp.nSegs) ∧
    (∀ (e : Nat), e < 3 * tris.length →
      ∃ tw : Nat, tw < 3 * tris.length ∧ tw ≠ e ∧ twins.getD tw 0 = e ∧
        triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
          triHeDst (tris.getD (e / 3) default) (e % 3) ∧
        triHeDst (tris.getD (tw / 3) default) (tw % 3) =
          triHeSrc (tris.getD (e / 3) default) (e % 3)) ∧
    (∃ (hlt : obsSearch.rc.toNat < entries'.length),
      obsSearch.rc.toNat = j ∧
      (entries'[obsSearch.rc.toNat]'hlt).entityIdx = (entries'[j]'hj).entityIdx) ∧
    ((fmap.filter fun e => e.kept == 1).length = namesC.length ∧
      ∀ (i : Nat) (hi : i < fmap.length),
        (fmap[i]'hi).kept = 1 →
        ∃ (hOut : (fmap[i]'hi).outFace < namesC.length),
          let e := fmap[i]'hi
          let ch := namesC[e.outFace]'hOut
          (e.originShell = 0 ∧
            ∃ (hA : e.originFace < namesA.length),
              TopoLineagePreserved (namesA[e.originFace]'hA) ch
                e.flipOrient featId.toNat e.outFace) ∨
          (e.originShell = 1 ∧
            ∃ (hB : e.originFace < namesB.length),
              TopoLineagePreserved (namesB[e.originFace]'hB) ch
                e.flipOrient featId.toNat e.outFace)) ∧
    TopoLineageCertOk namesA namesB namesC fmap featId.toNat := by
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
  have hLin := brepTopoNameCheckLineage_arm64_byteSteps_sound halign hfit hentLin hraLin
    hArg0 hArg1 hArg2 hArg3 hstackLin hLenF hPLin hmemLin hStepsLin hPcLin hOkLin
  obtain ⟨hLp, hMesh, hTnp, hLinOut⟩ := brep_export_watertight_and_tnp_immune (hLOk hOkLoops)
    (hMOk hOkMesh) hSorted hj hMatch hLe hHit hMiss hLin
  exact ⟨hLp, hMesh, hTnp, hLinOut, hLin⟩

/-- **Non-Vacuity AAPCS64 Arm64 `n_c = 3` Boolean Lineage Execution Witness:**
Concrete host-free Arm-XML `ByteSteps` execution of `brepPureGprFullImg.image` starting from a
constrained AAPCS64 initial state `s` holding the `368`-byte `n_c = 3 > 0` Boolean face-lineage
witness (dropped face + split sub-faces with distinct `cellRank` + cavity `flipOrient = 1`) at
`0x20000#64`, returning `X0 = 1#64` (`BREP_OK`) and certifying `TopoLineageCertOk`! -/
theorem brepTopoNameCheckLineage_arm64_nc3_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepPureGprFullImg.image.entry? "brep_toponame_check_lineage" = some off ∧
      off < brepPureGprFullImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      (s.regs.getXReg .X0).toBitVec = 0x20000#64 ∧
      (s.regs.getXReg .X1).toBitVec = 0x20000#64 + 240#64 ∧
      (s.regs.getXReg .X2).toBitVec = 4#64 ∧
      (s.regs.getXReg .X3).toBitVec = witLinFeatId ∧
      (∃ R : Mem 64 → Prop,
        s.dmem =⋆ Eq ((witLineagePayload 0x20000#64).At 0x20000#64) ⋆
          arm64BenchAbi.entryFrame s (0x1234 : Int64) 2048 ⋆ R) ∧
      ByteSteps brepPureGprFullImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧
      (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      0 < witLinNamesC.length ∧
      TopoLineageCertOk witLinNamesA witLinNamesB witLinNamesC witLinFmap 7 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepPureGprFullImg_ok.entry_ok "brep_toponame_check_lineage" (by decide)
  have halign : (0x400000 : Int64).toUInt64.toNat % 4 = 0 := by decide
  have hfit := fit0_of_size_lt_arm64 brepPureGprFullImg_ok.size_lt
  have hra := ra_outside_0x400000_arm64 brepPureGprFullImg.image.text.size
  have hplen : (witLineagePayload 0x20000#64).length ≤ maxNativeArenaBytes := by
    rw [witLineagePayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, _, _, hm2048⟩ :=
    arm64_exists_init_2048 (witLineagePayload 0x20000#64) hplen
      0x20000#64 (0x20000#64 + 240#64) 4#64 witLinFeatId 0#64 0#64
  have hmemFn : (⟨"brep_toponame_check_lineage", nativeSig brepLineageFullNativeArgs, [i64],
      brep_toponame_check_lineage.body⟩ : Fn) ∈ brepPureGprFullUnit.mod.fns := by
    change brep_toponame_check_lineage ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepTopoName_fns]
  have hevOk := brepPureGprFull_arm64_byteStep_of_nativeSpec hmemFn (fun rc => rc = 1#64)
    halign hfit hent hra (arm64Machine.argsIn_4 ha0 ha1 ha2 ha3)
    hstack hm2048 (fun m hm => hm ▸ witLineage_nativeSpec_ok 0x20000#64)
  obtain ⟨st', hsteps, hpc, _, _, hrc1, _⟩ := byte_eventually_exists_steps hevOk
  have hLin := brepTopoNameCheckLineage_arm64_byteSteps_sound
    (fmap := witLinFmap) halign hfit hent hra
    ha0 ha1 ha2 ha3 hstack (by decide)
    (fun m hm => hm ▸ witLineagePayload_heap 0x20000#64) hm2048 hsteps hpc hrc1
  exact ⟨off, s, st', hent, hoff, hstack, ha0, ha1, ha2, ha3, ⟨R', hm2048⟩,
    hsteps, hpc, hrc1, by decide, hLin⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`28` Public Theorems) -/

-- Warm `Std3Guard`'s private-environment cache once (`g: 0 → 1`) so all 28 guards share `impCache`.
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
#assert_std3 brepCheckBvhCoverTree_arm64_byteStep_full
#assert_std3 brepCheckBvhCoverTree_arm64_byteSteps_sound
#assert_std3 brepCheckBvhCoverTree_arm64_byteSteps_total
#assert_std3 brep_arm64_disjoint_boolean_full_bvh_sound_set3
#assert_std3 brepCheckBvhCoverTree_arm64_multilevel_witness
#assert_std3 brepTopoNameCheckLineage_arm64_byteStep_full
#assert_std3 brepTopoNameCheckLineage_arm64_byteSteps_sound
#assert_std3 brepTopoNameCheckLineage_arm64_byteSteps_total
#assert_std3 brep_arm64_export_watertight_and_full_tnp_sound
#assert_std3 brepTopoNameCheckLineage_arm64_nc3_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepSoundness
