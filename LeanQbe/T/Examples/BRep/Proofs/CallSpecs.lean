/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.PureGprFullUnit
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
public import LeanQbe.T.Exec.Abi
import LeanQbe.T.Examples.BRep.Proofs.TopoNameWp
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Arch-Free `QbeCallSpec` & `NativeProc` Contracts for the 43-Function Pure-GPR B-Rep Kernel
  (`BRep/Proofs/CallSpecs.lean`)

Provides clean, non-vacuous, arch-free `QbeCallSpec brepPureGprFullUnit ...` theorems (`<= std3`,
`0` `sorry`, all `#assert_std3`-guarded) for `14` flagship B-Rep entrypoints across Stages 1, 2a,
2b, and 3:
1.  `brepCheckRegopBit_callSpec` (`"brep_check_regop_bit"`)
2.  `brepCheckBvhCoverTree_callSpec` (`"brep_check_bvh_cover_tree"`)
3.  `brepCheckDisjointSheetMap_callSpec` (`"brep_check_disjoint_sheet_map"`)
4.  `brepCheckRaySamplesAll_callSpec` (`"brep_check_ray_samples_all"`)
5.  `brepCheckUvFaceCover_callSpec` (`"brep_check_uv_face_cover"`)
6.  `brepCheckSheetTopo_callSpec` (`"brep_check_sheet_topo"`)
7.  `brepCheckMeshWatertight_callSpec` (`"brep_check_mesh_watertight"`)
8.  `brepCheckExportLoops_callSpec` (`"brep_check_export_loops"`)
9.  `brepTopoNameMapCheckSorted_callSpec` (`"brep_toponame_map_check_sorted"`)
10. `brepTopoNameBsearch_callSpec` (`"brep_toponame_bsearch"`)
11. `brepTopoNameCheckLineage_callSpec` (`"brep_toponame_check_lineage"`)
12. `brepF64UlpWithin2_callSpec` (`"brep_f64_ulp_within_2"`)
13. `brepIvbox3Overlaps_callSpec` (`"brep_ivbox3_overlaps"`)
14. `brepOrient2dI128_callSpec` (`"brep_orient2d_i128"`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Tier0
open LeanQbe.T.Examples.BRep.Src.CertCheck
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Src.TopoName
open LeanQbe.T.Examples.BRep.Src.CertStage1
open LeanQbe.T.Examples.BRep.Src.PureGprFull
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Little-Endian Byte-Slice Codecs & Decidable Guards -/

@[expose] public section

/-- Decode a 4-byte little-endian slice into a 32-bit word. -/
def decodeWord32LE (bs : List UInt8) : BitVec 32 :=
  BitVec.ofInt 32 (Int.ofBytes bs)

/-- Decode an 8-byte little-endian slice into a 64-bit word. -/
def decodeWord64LE (bs : List UInt8) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes bs)

/-- Read the little-endian `u32` at byte offset `off` inside `bs`. -/
def decodeU32At (bs : List UInt8) (off : Nat) : Nat :=
  (decodeWord32LE ((bs.drop off).take 4)).toNat

/-- Read the little-endian `u64` at byte offset `off` inside `bs`. -/
def decodeU64At (bs : List UInt8) (off : Nat) : BitVec 64 :=
  decodeWord64LE ((bs.drop off).take 8)

/-- Decode `n` fixed-stride `stride`-byte records from `bs`. -/
def decodeRecords {α : Type} (stride : Nat) (dec : List UInt8 → α) :
    Nat → List UInt8 → List α
  | 0, _ => []
  | n + 1, bs => dec (bs.take stride) :: decodeRecords stride dec n (bs.drop stride)

/-- Checked fixed-stride record decoder verifying exact byte length `stride * n`. -/
def decodeRecordsExact? {α : Type} (stride n : Nat) (dec : List UInt8 → α)
    (bs : List UInt8) : Option (List α) :=
  if bs.length == stride * n then some (decodeRecords stride dec n bs) else none

/-- Decidable check for `IvBox3Keys.Wf`. -/
def ivBox3WfBool (b : IvBox3Keys) : Bool :=
  keyIsFinite b.xmin_k && keyIsFinite b.xmax_k &&
  keyIsFinite b.ymin_k && keyIsFinite b.ymax_k &&
  keyIsFinite b.zmin_k && keyIsFinite b.zmax_k &&
  decide (b.xmin_k ≤ b.xmax_k) && decide (b.ymin_k ≤ b.ymax_k) && decide (b.zmin_k ≤ b.zmax_k)

/-- Decode a 48-byte well-formed `BrepIvBox3` buffer. -/
def decodeIvBox3? (bs : List UInt8) : Option IvBox3Keys :=
  if bs.length == 48 then
    let b : IvBox3Keys :=
      { xmin_k := decodeU64At bs 0, xmax_k := decodeU64At bs 8
      , ymin_k := decodeU64At bs 16, ymax_k := decodeU64At bs 24
      , zmin_k := decodeU64At bs 32, zmax_k := decodeU64At bs 40 }
    if ivBox3WfBool b then some b else none
  else none

/-- Decode one 32-byte `BrepSheetMapEntry`. -/
def decodeSheetMapEntry (c : List UInt8) : SheetMapEntryModel :=
  { originShell := decodeU32At c 0, originSheet := decodeU32At c 4
  , inOther := decodeU32At c 8, kept := decodeU32At c 12
  , outSheet := decodeU32At c 16, flipOrient := decodeU32At c 20
  , rayInA := decodeU32At c 24, rayInC := decodeU32At c 28 }

/-- Decode one 32-byte `BrepRaySample`. -/
def decodeRaySample (c : List UInt8) : RaySampleModel :=
  { inA := decodeU32At c 0, inB := decodeU32At c 4
  , inC := decodeU32At c 8, transverse := decodeU32At c 12
  , infWindA := decodeU32At c 16, infWindB := decodeU32At c 20
  , infWindC := decodeU32At c 24, cellId := decodeU32At c 28 }

/-- Decode one 32-byte `BrepFaceMapEntry`. -/
def decodeFaceMapEntry (c : List UInt8) : FaceMapEntryModel :=
  { originShell := decodeU32At c 0, originFace := decodeU32At c 4
  , inOther := decodeU32At c 8, kept := decodeU32At c 12
  , outFace := decodeU32At c 16, flipOrient := decodeU32At c 20
  , uvLoopsOk := decodeU32At c 24, noCrossOk := decodeU32At c 28 }

/-- Decode one 48-byte `BrepHalfEdge`. -/
def decodeHalfEdge (c : List UInt8) : HalfEdgeRef :=
  { srcVert := decodeU32At c 0, dstVert := decodeU32At c 4
  , geomVertS := decodeU32At c 8, geomVertD := decodeU32At c 12
  , topoEdge := decodeU32At c 16, geomCurve := decodeU32At c 20
  , faceIdx := decodeU32At c 24, twin := decodeU32At c 28
  , next := decodeU32At c 32, prev := decodeU32At c 36
  , isPoleEdge := decodeWord32LE ((c.drop 40).take 4) == 1#32 }

/-- Decidable check that every 48-byte `BrepHalfEdge` record has `isPoleEdge ∈ {0, 1}`. -/
def halfEdgesPoleBool : Nat → List UInt8 → Bool
  | 0, _ => true
  | n + 1, bs =>
      let w := decodeWord32LE (((bs.take 48).drop 40).take 4)
      (w == 0#32 || w == 1#32) && halfEdgesPoleBool n (bs.drop 48)

/-- Checked decoder for `nHe` 48-byte `BrepHalfEdge` records (`isPoleEdge ∈ {0, 1}`). -/
def decodeHalfEdges? (nHe : Nat) (bs : List UInt8) : Option (List HalfEdgeRef) :=
  if bs.length == 48 * nHe && halfEdgesPoleBool nHe bs then
    some (decodeRecords 48 decodeHalfEdge nHe bs)
  else none

/-- Decode one 16-byte `BrepExportLoop`. -/
def decodeExportLoop (c : List UInt8) : ExportLoopModel :=
  { surfKind := decodeU32At c 0, nSegs := decodeU32At c 4
  , isOuter := decodeU32At c 8, flags := decodeU32At c 12 }

/-- Decode one 16-byte `TriIdxModel` (`v0@0, v1@4, v2@8, pad@12`). -/
def decodeTriIdx (c : List UInt8) : TriIdxModel :=
  { v0 := decodeU32At c 0, v1 := decodeU32At c 4, v2 := decodeU32At c 8 }

/-- Decode one 4-byte `u32` twin index. -/
def decodeU32Elem (c : List UInt8) : Nat :=
  decodeU32At c 0

/-- Decode one 32-byte `BrepTopoName`. -/
def decodeTopoName (c : List UInt8) : TopoNameModel :=
  { key :=
      { creatorFeature := decodeU32At c 0, toolFeature := decodeU32At c 4
      , surfKind := decodeU32At c 8, originFace := decodeU32At c 12
      , cellRank := decodeU32At c 16, orientBit := decodeU32At c 20
      , entityKind := decodeU32At c 24 }
  , entityIdx := decodeU32At c 28 }

/-- Checked decoder for a single 32-byte `BrepTopoName`. -/
def decodeTopoName? (bs : List UInt8) : Option TopoNameModel :=
  if bs.length == 32 then some (decodeTopoName bs) else none

/-- Decidable strict sortedness check for a `TopoNameModel` list (`TopoMapSorted`). -/
def topoMapSortedBool : List TopoNameModel → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (topoKeyCmp a.key b.key == 0) && topoMapSortedBool (b :: rest)

/-- Decode the `(n_nodes_a, n_nodes_b)` counts from a 48-byte `BrepBvhPairView`. -/
def decodeBvhPairCounts? (bs : List UInt8) : Option (Nat × Nat) :=
  if bs.length == 48 then
    some ((decodeU64At bs 32).toNat, (decodeU64At bs 40).toNat)
  else none

/-- Decode one 40-byte `BrepDisjointItem`. -/
def decodeDisjointItem (c : List UInt8) : DisjointItemModel :=
  { nodeA := decodeU32At c 0, nodeB := decodeU32At c 4
  , reason := decodeWord32LE ((c.drop 8).take 4)
  , meta32 := decodeWord32LE ((c.drop 12).take 4)
  , sepNx := decodeU64At c 16, sepNy := decodeU64At c 24, sepNz := decodeU64At c 32 }

/-- Decode one 32-byte `BrepBvhCoverStep`. -/
def decodeBvhCoverStep (c : List UInt8) : BvhCoverStepModel :=
  { kind := decodeWord32LE (c.take 4)
  , nodeA := decodeU32At c 4, nodeB := decodeU32At c 8
  , child0 := decodeU32At c 12, child1 := decodeU32At c 16
  , pad0 := decodeWord32LE ((c.drop 20).take 4)
  , pad1 := decodeU64At c 24 }

/-- Decode `(n_a, n_b, n_c)` counts from a 48-byte `BrepTopoLineageView`. -/
def decodeTopoLineageCounts? (bs : List UInt8) : Option (Nat × Nat × Nat) :=
  if bs.length == 48 then
    some ((decodeU64At bs 24).toNat, (decodeU64At bs 32).toNat, (decodeU64At bs 40).toNat)
  else none

/-! ## 2. Native ABIs, Decidable Domains, & Postconditions (`14` Entrypoints) -/

-- 1. `brep_check_regop_bit`
def brepCheckRegopBitAbi (op inA inB inC : UInt64) : NativeAbi :=
  NativeAbi.imms #[op, inA, inB, inC]

def brepCheckRegopBitDom (op inA inB inC : UInt64) : NativeDom :=
  nativeArenaDom (brepCheckRegopBitAbi op inA inB inC) maxNativeArenaBytes

def brepCheckRegopBitPost (op inA inB inC : UInt64) : NativePost := fun _ obs =>
  (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
  (obs.rc = 1#64 ↔
    op.toNat ≤ 2 ∧ inA.toNat ≤ 1 ∧ inB.toNat ≤ 1 ∧ inC.toNat ≤ 1 ∧
    decide (inC.toNat = 1) =
      regOpBitBool op.toNat (decide (inA.toNat = 1)) (decide (inB.toNat = 1)))

-- 2. `brep_check_bvh_cover_tree` (flat leaf-cover arena domain)
def brepCheckBvhCoverTreeAbi (nItems nSteps : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .roPtr, .val nItems.toUInt64, .roPtr, .val nSteps.toUInt64]

def brepCheckBvhCoverTreeDom (nItems nSteps : Nat) : NativeDom :=
  (brepCheckBvhCoverTreeAbi nItems nSteps).guardDom fun ins =>
    nativeArenaDom (brepCheckBvhCoverTreeAbi nItems nSteps) maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]?, ins[2]? with
    | some bView, some bItems, some bSteps =>
        decide (bView.length = 48) &&
        decide (bItems.length = 40 * nItems) &&
        decide (bSteps.length = 32 * nSteps) &&
        (decodeRecords 32 decodeBvhCoverStep nSteps bSteps).all fun s =>
          s.kind != 1#32 && s.kind != 2#32
    | _, _, _ => false

def brepCheckBvhCoverTreePost (nItems nSteps : Nat) : NativePost := fun ins obs =>
  ∃ (nNodesA nNodesB : Nat) (items : List DisjointItemModel) (steps : List BvhCoverStepModel),
    ins[0]?.bind decodeBvhPairCounts? = some (nNodesA, nNodesB) ∧
    ins[1]?.bind (decodeRecordsExact? 40 nItems decodeDisjointItem) = some items ∧
    ins[2]?.bind (decodeRecordsExact? 32 nSteps decodeBvhCoverStep) = some steps ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 →
      0 < nNodesA ∧ 0 < nNodesB ∧ 0 < steps.length ∧
      (∃ (idx : Nat) (hIdx : idx < items.length),
        (items[idx]'hIdx).nodeA = 0 ∧ (items[idx]'hIdx).nodeB = 0) ∧
      ∀ (nodesA nodesB : List BvhNodeModel),
        nodesA.length = nNodesA → nodesB.length = nNodesB →
        (∀ it ∈ items,
          ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
            SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) →
        ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
          SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet)

-- 3. `brep_check_disjoint_sheet_map`
def brepCheckDisjointSheetMapAbi (op : UInt64) (nMap : Nat)
    (nSheetsA nSheetsB nSheetsC : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs
    #[.val op, .roPtr, .val nMap.toUInt64, .val nSheetsA, .val nSheetsB, .val nSheetsC]

def brepCheckDisjointSheetMapDom (op : UInt64) (nMap : Nat)
    (nSheetsA nSheetsB nSheetsC : UInt64) : NativeDom :=
  let abi := brepCheckDisjointSheetMapAbi op nMap nSheetsA nSheetsB nSheetsC
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => decide (bs.length = 32 * nMap)
    | none => false

def brepCheckDisjointSheetMapPost (op : UInt64) (nMap : Nat)
    (nSheetsA nSheetsB nSheetsC : UInt64) : NativePost := fun ins obs =>
  ∃ entries : List SheetMapEntryModel,
    ins[0]?.bind (decodeRecordsExact? 32 nMap decodeSheetMapEntry) = some entries ∧
    entries.length = nMap ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 →
      op.toNat ≤ 2 ∧
      DisjointSheetMapCertOk (boolOpOfNat op.toNat) entries
        nSheetsA.toNat nSheetsB.toNat nSheetsC.toNat)

-- 4. `brep_check_ray_samples_all`
def brepCheckRaySamplesAllAbi (op : UInt64) (nSamples : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.val op, .roPtr, .val nSamples.toUInt64]

def brepCheckRaySamplesAllDom (op : UInt64) (nSamples : Nat) : NativeDom :=
  let abi := brepCheckRaySamplesAllAbi op nSamples
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => decide (bs.length = 32 * nSamples)
    | none => false

def brepCheckRaySamplesAllPost (op : UInt64) (nSamples : Nat) : NativePost := fun ins obs =>
  ∃ samples : List RaySampleModel,
    ins[0]?.bind (decodeRecordsExact? 32 nSamples decodeRaySample) = some samples ∧
    samples.length = nSamples ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 →
      op.toNat ≤ 2 ∧ RaySamplesCertOk (boolOpOfNat op.toNat) samples)

-- 5. `brep_check_uv_face_cover`
def brepCheckUvFaceCoverAbi (op : UInt64) (nFmap : Nat) (nFacesC : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.val op, .roPtr, .val nFmap.toUInt64, .val nFacesC]

def brepCheckUvFaceCoverDom (op : UInt64) (nFmap : Nat) (nFacesC : UInt64) : NativeDom :=
  let abi := brepCheckUvFaceCoverAbi op nFmap nFacesC
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => decide (bs.length = 32 * nFmap)
    | none => false

def brepCheckUvFaceCoverPost (op : UInt64) (nFmap : Nat) (nFacesC : UInt64) : NativePost :=
  fun ins obs =>
    ∃ entries : List FaceMapEntryModel,
      ins[0]?.bind (decodeRecordsExact? 32 nFmap decodeFaceMapEntry) = some entries ∧
      entries.length = nFmap ∧
      (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
      (obs.rc = 1#64 →
        op.toNat ≤ 2 ∧ UvFaceCoverCertOk (boolOpOfNat op.toNat) entries nFacesC.toNat)

-- 6. `brep_check_sheet_topo`
def brepCheckSheetTopoAbi (nHe : Nat) (nTv nTe nFaces nRings : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val nHe.toUInt64, .val nTv, .val nTe, .val nFaces, .val nRings]

def brepCheckSheetTopoDom (nHe : Nat) (nTv nTe nFaces nRings : UInt64) : NativeDom :=
  let abi := brepCheckSheetTopoAbi nHe nTv nTe nFaces nRings
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => (decodeHalfEdges? nHe bs).isSome
    | none => false

def brepCheckSheetTopoPost (nHe : Nat) (nTv nTe nFaces nRings : UInt64) : NativePost :=
  fun ins obs =>
    ∃ hes : List HalfEdgeRef,
      ins[0]?.bind (decodeHalfEdges? nHe) = some hes ∧
      hes.length = nHe ∧
      (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
      (obs.rc = 1#64 →
        ∀ s : SheetRef,
          s.halfEdges = hes →
          s.numTopoVerts = nTv.toNat →
          s.numTopoEdges = nTe.toNat →
          s.faces.length = nFaces.toNat →
          s.numInnerRings = nRings.toNat →
          s.IsWatertight)

-- 7. `brep_check_mesh_watertight`
def brepCheckMeshWatertightAbi (nTris : Nat) (nVerts : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .roPtr, .val nTris.toUInt64, .val nVerts]

def brepCheckMeshWatertightDom (nTris : Nat) (nVerts : UInt64) : NativeDom :=
  let abi := brepCheckMeshWatertightAbi nTris nVerts
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]? with
    | some bTris, some bTwins =>
        decide (bTris.length = 16 * nTris) && decide (bTwins.length = 4 * (3 * nTris))
    | _, _ => false

def brepCheckMeshWatertightPost (nTris : Nat) (nVerts : UInt64) : NativePost := fun ins obs =>
  ∃ (tris : List TriIdxModel) (twins : List Nat),
    ins[0]?.bind (decodeRecordsExact? 16 nTris decodeTriIdx) = some tris ∧
    ins[1]?.bind (decodeRecordsExact? 4 (3 * nTris) decodeU32Elem) = some twins ∧
    tris.length = nTris ∧ twins.length = 3 * nTris ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 → TriMeshWatertight nVerts.toNat tris twins)

-- 8. `brep_check_export_loops`
def brepCheckExportLoopsAbi (nLoops : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val nLoops.toUInt64]

def brepCheckExportLoopsDom (nLoops : Nat) : NativeDom :=
  let abi := brepCheckExportLoopsAbi nLoops
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => decide (bs.length = 16 * nLoops)
    | none => false

def brepCheckExportLoopsPost (nLoops : Nat) : NativePost := fun ins obs =>
  ∃ loops : List ExportLoopModel,
    ins[0]?.bind (decodeRecordsExact? 16 nLoops decodeExportLoop) = some loops ∧
    loops.length = nLoops ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 →
      0 < loops.length ∧
      ∀ (i : Nat) (hi : i < loops.length), exportLoopValid (loops[i]'hi))

-- 9. `brep_toponame_map_check_sorted`
def brepTopoNameMapCheckSortedAbi (n : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val n.toUInt64]

def brepTopoNameMapCheckSortedDom (n : Nat) : NativeDom :=
  let abi := brepTopoNameMapCheckSortedAbi n
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]? with
    | some bs => decide (bs.length = 32 * n)
    | none => false

def brepTopoNameMapCheckSortedPost (n : Nat) : NativePost := fun ins obs =>
  ∃ entries : List TopoNameModel,
    ins[0]?.bind (decodeRecordsExact? 32 n decodeTopoName) = some entries ∧
    entries.length = n ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 → TopoMapSorted entries)

-- 10. `brep_toponame_bsearch`
def brepTopoNameBsearchAbi (n : Nat) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .val n.toUInt64, .roPtr]

def brepTopoNameBsearchDom (n : Nat) : NativeDom :=
  let abi := brepTopoNameBsearchAbi n
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]? with
    | some bEnts, some bKey =>
        decide (bEnts.length = 32 * n) && decide (bKey.length = 32) &&
        topoMapSortedBool (decodeRecords 32 decodeTopoName n bEnts)
    | _, _ => false

def brepTopoNameBsearchPost (n : Nat) : NativePost := fun ins obs =>
  ∃ (entries : List TopoNameModel) (key : TopoNameModel),
    ins[0]?.bind (decodeRecordsExact? 32 n decodeTopoName) = some entries ∧
    ins[1]?.bind decodeTopoName? = some key ∧
    entries.length = n ∧
    TopoMapSorted entries ∧
    obs.rc.toNat ≤ entries.length ∧
    (∀ (h : obs.rc.toNat < entries.length), (entries[obs.rc.toNat]'h).key = key.key) ∧
    (obs.rc.toNat = entries.length →
      ∀ (i : Nat) (hi : i < entries.length), (entries[i]'hi).key ≠ key.key)

-- 11. `brep_toponame_check_lineage` (flat-arena empty-output `n_c = 0` lineage domain)
def brepTopoNameCheckLineageAbi (nFmap : Nat) (featId : UInt64) : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .roPtr, .val nFmap.toUInt64, .val featId]

def brepTopoNameCheckLineageDom (nFmap : Nat) (featId : UInt64) : NativeDom :=
  let abi := brepTopoNameCheckLineageAbi nFmap featId
  abi.guardDom fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]? with
    | some bView, some bFmap =>
        decide (bView.length = 48) &&
        decide (decodeU64At bView 40 = 0#64) &&
        decide (bFmap.length = 32 * nFmap)
    | _, _ => false

def brepTopoNameCheckLineagePost (nFmap : Nat) (featId : UInt64) : NativePost := fun ins obs =>
  ∃ (nA nB : Nat) (fmap : List FaceMapEntryModel),
    ins[0]?.bind decodeTopoLineageCounts? = some (nA, nB, 0) ∧
    ins[1]?.bind (decodeRecordsExact? 32 nFmap decodeFaceMapEntry) = some fmap ∧
    fmap.length = nFmap ∧
    (obs.rc = 1#64 ∨ obs.rc = 6#64) ∧
    (obs.rc = 1#64 →
      ∀ (namesA namesB : List TopoNameModel),
        TopoLineageCertOk namesA namesB [] fmap featId.toNat)

-- 12. `brep_f64_ulp_within_2`
def brepF64UlpWithin2Abi (aBits bBits : UInt64) : NativeAbi :=
  NativeAbi.imms #[aBits, bBits]

def brepF64UlpWithin2Dom (aBits bBits : UInt64) : NativeDom :=
  nativeArenaDom (brepF64UlpWithin2Abi aBits bBits) maxNativeArenaBytes

def brepF64UlpWithin2Post (aBits bBits : UInt64) : NativePost := fun _ obs =>
  obs.rc = if f64BitsWithin2Ulp aBits.toBitVec bBits.toBitVec then 1#64 else 0#64

-- 13. `brep_ivbox3_overlaps`
def brepIvbox3OverlapsAbi : NativeAbi :=
  NativeAbi.ofBufArgs #[.roPtr, .roPtr]

def brepIvbox3OverlapsDom : NativeDom :=
  brepIvbox3OverlapsAbi.guardDom fun ins =>
    nativeArenaDom brepIvbox3OverlapsAbi maxNativeArenaBytes ins &&
    match ins[0]?, ins[1]? with
    | some ba, some bb => (decodeIvBox3? ba).isSome && (decodeIvBox3? bb).isSome
    | _, _ => false

def brepIvbox3OverlapsPost : NativePost := fun ins obs =>
  ∃ bA bB : IvBox3Keys,
    ins[0]?.bind decodeIvBox3? = some bA ∧
    ins[1]?.bind decodeIvBox3? = some bB ∧
    obs.rc = (if IvBox3Keys.overlaps bA bB then 1#64 else 0#64) ∧
    (obs.rc = 0#64 → SetDisjoint3 (BoxSet3 bA.toBox3Rat) (BoxSet3 bB.toBox3Rat))

-- 14. `brep_orient2d_i128`
def brepOrient2dI128Abi (ax ay bx by_ cx cy : UInt64) : NativeAbi :=
  NativeAbi.imms #[ax, ay, bx, by_, cx, cy]

def brepOrient2dI128Dom (ax ay bx by_ cx cy : UInt64) : NativeDom :=
  nativeArenaDom (brepOrient2dI128Abi ax ay bx by_ cx cy) maxNativeArenaBytes

def brepOrient2dI128Post (ax ay bx by_ cx cy : UInt64) : NativePost := fun _ obs =>
  obs.rc = BitVec.ofInt 64
    (intSign (orient2dDetInt ax.toBitVec.toInt ay.toBitVec.toInt
      bx.toBitVec.toInt by_.toBitVec.toInt cx.toBitVec.toInt cy.toBitVec.toInt))

end

/-! ## 3. Private Byte-Layout, Arena-Unpack, & Environment Helpers -/

private theorem brepPureGprFullSpecs_nodup :
    (brepPureGprFullSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem brepPureGprFullEnv_has {e : SpecEntry}
    (hmem : e ∈ brepPureGprFullSpecs) (hnoex : e.noExit = false) :
    brepPureGprFullEnv.Has e.name e.spec :=
  (Env.Sat.ofTable_self brepPureGprFullSpecs_nodup).has_of_noExit_false hmem hnoex

private theorem toBytes_ofInt32_eq (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 x).toInt = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 32 := by decide
  have hx : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 32 x).msb <;> simp

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := by decide
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb <;> simp

private theorem eq_At_4_eq_cell32 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 4) :
    Eq (bs.At p) = cell (t := i32) p (decodeWord32LE bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 4 ((decodeWord32LE bs).setWidth 32).toInt).At p)
  simp only [BitVec.setWidth_eq]
  unfold decodeWord32LE
  rw [toBytes_ofInt32_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem eq_At_8_eq_cell64 (p : BitVec 64) {bs : List UInt8} (hl : bs.length = 8) :
    Eq (bs.At p) = cell64 p (decodeWord64LE bs) := by
  change Eq (bs.At p) = Eq ((Int.toBytes 8 (decodeWord64LE bs).toInt).At p)
  unfold decodeWord64LE
  rw [toBytes_ofInt64_eq, ← hl, Int.toBytes_ofBytes_all]

private theorem loadVal_i32_of_eq_At_off {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) (hfit : bs.length ≤ 2 ^ 64)
    {off : Nat} (hoff : off + 4 ≤ bs.length) :
    loadVal m i32 (p + BitVec.ofNat 64 off) =
      some (decodeWord32LE ((bs.drop off).take 4)) := by
  let b1 := bs.take off
  let b2 := (bs.drop off).take 4
  let b3 := bs.drop (off + 4)
  have hl1 : b1.length = off := by simp [b1]; omega
  have hl2 : b2.length = 4 := by simp [b2]; omega
  have hl3 : b3.length = bs.length - (off + 4) := by simp [b3]
  have hdrop : bs.drop off = b2 ++ b3 := by
    have h := (List.take_append_drop 4 (bs.drop off)).symm
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using h
  have hcat : bs = b1 ++ (b2 ++ b3) := by
    rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (by simp [hl1, hl2, hl3]; omega)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off) (by simp [hl2, hl3]; omega)
  rw [← hcat, hl1, hsep2, eq_At_4_eq_cell32 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  exact loadVal_cell (t := i32) (by decide) (by framecalc using hm)

private theorem loadVal_i64_of_eq_At_off {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) (hfit : bs.length ≤ 2 ^ 64)
    {off : Nat} (hoff : off + 8 ≤ bs.length) :
    loadVal m i64 (p + BitVec.ofNat 64 off) =
      some (decodeWord64LE ((bs.drop off).take 8)) := by
  let b1 := bs.take off
  let b2 := (bs.drop off).take 8
  let b3 := bs.drop (off + 8)
  have hl1 : b1.length = off := by simp [b1]; omega
  have hl2 : b2.length = 8 := by simp [b2]; omega
  have hl3 : b3.length = bs.length - (off + 8) := by simp [b3]
  have hdrop : bs.drop off = b2 ++ b3 := by
    have h := (List.take_append_drop 8 (bs.drop off)).symm
    simpa [b2, b3, List.drop_drop, Nat.add_comm] using h
  have hcat : bs = b1 ++ (b2 ++ b3) := by
    rw [← hdrop]; exact (List.take_append_drop off bs).symm
  have hsep1 := Mem.At_append_sep b1 (b2 ++ b3) p (by simp [hl1, hl2, hl3]; omega)
  have hsep2 := Mem.At_append_sep b2 b3 (p + BitVec.ofNat 64 off) (by simp [hl2, hl3]; omega)
  rw [← hcat, hl1, hsep2, eq_At_8_eq_cell64 (p + BitVec.ofNat 64 off) hl2] at hsep1
  rw [hsep1] at hm
  exact loadVal_cell (t := i64) (by decide) (by framecalc using hm)

private theorem decodeRecords_length {α : Type} (stride : Nat) (dec : List UInt8 → α) :
    ∀ (n : Nat) (bs : List UInt8), (decodeRecords stride dec n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by simp [decodeRecords, decodeRecords_length stride dec n]

private theorem decodeRecords_getElem {α : Type} (stride : Nat) (dec : List UInt8 → α) :
    ∀ (n : Nat) (bs : List UInt8) (i : Nat) (hi : i < n),
      (decodeRecords stride dec n bs)[i]'(by rw [decodeRecords_length]; exact hi) =
        dec ((bs.drop (stride * i)).take stride)
  | 0, _, _, hi => nomatch hi
  | _ + 1, bs, 0, _ => by simp [decodeRecords]
  | n + 1, bs, i + 1, hi => by
    simp only [decodeRecords, List.getElem_cons_succ]
    rw [decodeRecords_getElem stride dec n (bs.drop stride) i (Nat.lt_of_succ_lt_succ hi),
      List.drop_drop, Nat.mul_succ, Nat.add_comm]

private theorem eq_At_recordArray {α : Type} (stride : Nat) (dec : List UInt8 → α)
    (ElemAt : BitVec 64 → α → Mem 64 → Prop)
    (ArrAt : BitVec 64 → List α → Mem 64 → Prop)
    (hnil : ∀ p, ArrAt p [] = emp)
    (hcons : ∀ p x xs, ArrAt p (x :: xs) = (ElemAt p x ⋆ ArrAt (p + BitVec.ofNat 64 stride) xs))
    (helem : ∀ p chunk, chunk.length = stride → ∀ m, Eq (chunk.At p) m → ElemAt p (dec chunk) m) :
    ∀ (n : Nat) (p : BitVec 64) (bs : List UInt8),
      bs.length = stride * n → stride * n ≤ 2 ^ 64 →
      ∀ m, Eq (bs.At p) m → ArrAt p (decodeRecords stride dec n bs) m
  | 0, p, bs, hl, _, m, hm => by
    have hnilBs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hnilBs
    rw [decodeRecords, hnil, emp_iff, ← hm, list_At_nil_eq_empty]
  | n + 1, p, bs, hl, hfit, m, hm => by
    have hge : stride ≤ stride * (n + 1) := by rw [Nat.mul_succ]; omega
    have hlTake : (bs.take stride).length = stride := by rw [List.length_take, hl]; omega
    have hlDrop : (bs.drop stride).length = stride * n := by
      rw [List.length_drop, hl, Nat.mul_succ]; omega
    have hcat : bs = bs.take stride ++ bs.drop stride := (List.take_append_drop stride bs).symm
    have hsep := Mem.At_append_sep (bs.take stride) (bs.drop stride) p (by
      rw [hlTake, hlDrop]; rw [Nat.mul_succ] at hfit; omega)
    rw [← hcat, hlTake] at hsep
    rw [hsep] at hm
    rw [decodeRecords, hcons]
    exact sep_mono (helem p (bs.take stride) hlTake)
      (sep_mono_r (eq_At_recordArray stride dec ElemAt ArrAt hnil hcons helem n
        (p + BitVec.ofNat 64 stride) (bs.drop stride) hlDrop (by
          rw [Nat.mul_succ] at hfit; omega)) hm)

private theorem eq_At_u32_array :
    ∀ (k : Nat) (p : BitVec 64) (xs : List UInt8),
      xs.length = 4 * k → 4 * k ≤ 2 ^ 64 →
      Eq (xs.At p) = array (t := i32) p
        (List.ofFn fun i : Fin k => decodeWord32LE ((xs.drop (4 * i.val)).take 4))
  | 0, p, xs, hxs, _ => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
    subst this; funext m; apply propext
    simp [array, emp_iff, list_At_nil_eq_empty, eq_comm]
  | k + 1, p, xs, hxs, hle => by
    have hlt : (xs.take 4).length = 4 := by rw [List.length_take, hxs, Nat.mul_succ]; omega
    have hld : (xs.drop 4).length = 4 * k := by rw [List.length_drop, hxs, Nat.mul_succ]; omega
    have hcat : xs = xs.take 4 ++ xs.drop 4 := (List.take_append_drop 4 xs).symm
    have hsep := Mem.At_append_sep (xs.take 4) (xs.drop 4) p (by
      rw [hlt, hld]; rw [Nat.mul_succ] at hle; omega)
    rw [← hcat, hlt, eq_At_4_eq_cell32 p hlt,
      eq_At_u32_array k (p + 4#64) (xs.drop 4) hld (by omega)] at hsep
    rw [hsep, List.ofFn_succ]
    simp only [array, Ty.bytes, Ty.size, i32, Fin.val_zero, Fin.val_succ, Nat.mul_zero,
      List.drop_zero]
    congr 2; congr 1; funext i
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]

private theorem eq_At_u64_array :
    ∀ (k : Nat) (p : BitVec 64) (xs : List UInt8),
      xs.length = 8 * k → 8 * k ≤ 2 ^ 64 →
      Eq (xs.At p) = array64 p
        (List.ofFn fun i : Fin k => decodeU64At xs (8 * i.val))
  | 0, p, xs, hxs, _ => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hxs)
    subst this; funext m; apply propext
    simp [emp_iff, list_At_nil_eq_empty, eq_comm]
  | k + 1, p, xs, hxs, hle => by
    have hlt : (xs.take 8).length = 8 := by rw [List.length_take, hxs, Nat.mul_succ]; omega
    have hld : (xs.drop 8).length = 8 * k := by rw [List.length_drop, hxs, Nat.mul_succ]; omega
    have hcat : xs = xs.take 8 ++ xs.drop 8 := (List.take_append_drop 8 xs).symm
    have hsep := Mem.At_append_sep (xs.take 8) (xs.drop 8) p (by
      rw [hlt, hld]; rw [Nat.mul_succ] at hle; omega)
    rw [← hcat, hlt, eq_At_8_eq_cell64 p hlt,
      eq_At_u64_array k (p + 8#64) (xs.drop 8) hld (by omega)] at hsep
    rw [hsep, List.ofFn_succ]
    simp only [array64, Fin.val_zero, Fin.val_succ, Nat.mul_zero, List.drop_zero, decodeU64At]
    congr 2; congr 1; funext i
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]

private theorem decodeU32At_lt (bs : List UInt8) (off : Nat) : decodeU32At bs off < 2 ^ 32 :=
  (decodeWord32LE ((bs.drop off).take 4)).isLt

private theorem decodeU32At_ofNat32 (bs : List UInt8) (off : Nat) :
    BitVec.ofNat 32 (decodeU32At bs off) = decodeWord32LE ((bs.drop off).take 4) := by
  unfold decodeU32At
  simp [BitVec.ofNat_toNat]

private theorem eq_At_8xu32_array (p : BitVec 64) {c : List UInt8} (hl : c.length = 32) :
    Eq (c.At p) = array (t := i32) p
      [ BitVec.ofNat 32 (decodeU32At c 0), BitVec.ofNat 32 (decodeU32At c 4)
      , BitVec.ofNat 32 (decodeU32At c 8), BitVec.ofNat 32 (decodeU32At c 12)
      , BitVec.ofNat 32 (decodeU32At c 16), BitVec.ofNat 32 (decodeU32At c 20)
      , BitVec.ofNat 32 (decodeU32At c 24), BitVec.ofNat 32 (decodeU32At c 28) ] := by
  have h8 := eq_At_u32_array 8 p c hl (by decide)
  simpa [List.ofFn_succ, decodeU32At_ofNat32] using h8

private theorem eq_At_6xu64_array (p : BitVec 64) {c : List UInt8} (hl : c.length = 48) :
    Eq (c.At p) = array64 p
      [ decodeU64At c 0, decodeU64At c 8, decodeU64At c 16
      , decodeU64At c 24, decodeU64At c 32, decodeU64At c 40 ] := by
  have h6 := eq_At_u64_array 6 p c hl (by decide)
  simpa [List.ofFn_succ] using h6

private theorem topoMapSorted_of_bool :
    ∀ entries : List TopoNameModel, topoMapSortedBool entries = true → TopoMapSorted entries := by
  intro entries hbool
  apply topoMapSorted_of_adj
  intro k hk
  induction entries generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b tail =>
      simp only [topoMapSortedBool, Bool.and_eq_true, beq_iff_eq] at hbool
      cases k with
      | zero => exact hbool.1
      | succ k' => exact ih hbool.2 k' (Nat.lt_of_succ_lt_succ hk)

private theorem ivBox3Wf_of_bool {b : IvBox3Keys} (h : ivBox3WfBool b = true) : b.Wf := by
  unfold ivBox3WfBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem decodeIvBox3_sound {bs : List UInt8} {b : IvBox3Keys}
    (hdec : decodeIvBox3? bs = some b) (p : BitVec 64) {m : Mem 64}
    (hm : Eq (bs.At p) m) : IvBox3At p b m := by
  unfold decodeIvBox3? at hdec
  split at hdec
  · rename_i hlen
    have hl : bs.length = 48 := beq_iff_eq.mp hlen
    dsimp only at hdec
    split at hdec
    · rename_i hwf
      injection hdec with hb
      subst hb
      refine ⟨ivBox3Wf_of_bool hwf, ?_⟩
      rwa [eq_At_6xu64_array p hl] at hm
    · cases hdec
  · cases hdec

private theorem eq_At_halfEdgeArrayAt :
    ∀ (n : Nat) (p : BitVec 64) (bs : List UInt8),
      bs.length = 48 * n → 48 * n ≤ 2 ^ 64 → halfEdgesPoleBool n bs = true →
      ∀ m, Eq (bs.At p) m → HalfEdgeArrayAt p (decodeRecords 48 decodeHalfEdge n bs) m
  | 0, p, bs, hl, _, _, m, hm => by
    have hnilBs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hnilBs
    rw [decodeRecords, HalfEdgeArrayAt, emp_iff, ← hm, list_At_nil_eq_empty]
  | n + 1, p, bs, hl, hfit, hpole, m, hm => by
    simp only [halfEdgesPoleBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpole
    have hlTake : (bs.take 48).length = 48 := by rw [List.length_take, hl, Nat.mul_succ]; omega
    have hlDrop : (bs.drop 48).length = 48 * n := by rw [List.length_drop, hl, Nat.mul_succ]; omega
    have hcat : bs = bs.take 48 ++ bs.drop 48 := (List.take_append_drop 48 bs).symm
    have hsep := Mem.At_append_sep (bs.take 48) (bs.drop 48) p (by
      rw [hlTake, hlDrop]; rw [Nat.mul_succ] at hfit; omega)
    rw [← hcat, hlTake] at hsep
    rw [hsep] at hm
    rw [decodeRecords, HalfEdgeArrayAt]
    refine sep_mono (fun m1 hm1 => ?_)
      (sep_mono_r (eq_At_halfEdgeArrayAt n (p + 48#64) (bs.drop 48) hlDrop (by omega) hpole.2) hm)
    let c := bs.take 48
    have hArr := eq_At_u32_array 12 p c hlTake (by decide)
    rw [hArr] at hm1
    have hPoleEq : (if (decodeHalfEdge c).isPoleEdge then 1#32 else 0#32) =
        decodeWord32LE ((c.drop 40).take 4) := by
      dsimp only [decodeHalfEdge]
      rcases hpole.1 with h0 | h1
      · simp [c, h0]
      · simp [c, h1]
    refine ⟨decodeWord32LE ((c.drop 44).take 4),
      decodeU32At_lt c 0, decodeU32At_lt c 4, decodeU32At_lt c 8, decodeU32At_lt c 12,
      decodeU32At_lt c 16, decodeU32At_lt c 20, decodeU32At_lt c 24, decodeU32At_lt c 28,
      decodeU32At_lt c 32, decodeU32At_lt c 36, ?_⟩
    dsimp only [decodeHalfEdge] at hPoleEq ⊢
    rw [hPoleEq]
    simpa [List.ofFn_succ, decodeU32At_ofNat32] using hm1

private def dummyFace_cs : TrimmedFaceRef :=
  { patch := { degU := 0, degV := 0, ctrl := fun _ _ => ⟨0, 0, 0, 1⟩ }
  , implEval := fun _ => 0, inUvDom := fun _ _ => False, outNormal := fun _ => (0, 0, 1) }

private theorem sheetRef_isWatertight_transfer {s1 s2 : SheetRef}
    (h1 : s1.IsWatertight)
    (hHe : s2.halfEdges = s1.halfEdges) (hTv : s2.numTopoVerts = s1.numTopoVerts)
    (hTe : s2.numTopoEdges = s1.numTopoEdges) (hFac : s2.faces.length = s1.faces.length)
    (hRng : s2.numInnerRings = s1.numInnerRings) : s2.IsWatertight := by
  unfold SheetRef.IsWatertight SheetRef.eulerChar at h1 ⊢
  rw [hHe, hTv, hTe, hFac, hRng]; exact h1

private theorem arena_sum_le_of_dom {abi : NativeAbi} {ins : NativeInputs}
    (hdom : nativeArenaDom abi maxNativeArenaBytes ins = true) :
    (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxNativeArenaBytes :=
  of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)

private theorem bv64_toNat_of_nat_le_arena {n : Nat} (h : n ≤ maxNativeArenaBytes) :
    n.toUInt64.toBitVec = BitVec.ofNat 64 n ∧ n.toUInt64.toBitVec.toNat = n := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at h; omega
  exact ⟨by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt],
    by simp [Nat.mod_eq_of_lt hlt]⟩

private theorem arena_len_at_le {ins : NativeInputs} {bound i : Nat}
    (hsum : (ins.toList.map List.length).sum ≤ bound) (hi : i < ins.size) :
    ins[i].length ≤ bound := by
  have go : ∀ (xs : List (List UInt8)) (k : Nat) (hk : k < xs.length),
      xs[k].length ≤ (xs.map List.length).sum := by
    intro xs
    induction xs with
    | nil => intro _ hk; nomatch hk
    | cons x rest ih =>
      intro k hk
      cases k with
      | zero => simp
      | succ k' =>
        have := ih k' (Nat.lt_of_succ_lt_succ hk)
        simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]; omega
  have h1 := go ins.toList i (by simpa using hi)
  have h2 : ins.toList[i]'(by simpa using hi) = ins[i] := by simp
  rw [h2] at h1; omega

private theorem arenaUnpack_1_0 {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (h0lt : 0 < ins.size) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs #[]) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 restIn, inBufs = (p0, ins[0]) :: restIn ∧ scrBufs = [] ∧
      (Eq (ins[0].At p0) ⋆ (arenaMem restIn ⋆ emp)) m := by
  obtain ⟨hinLen, hinGet⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp at hinLen; omega
  | cons b0 restIn =>
    cases scrBufs with
    | cons _ _ => simp at hscrLen
    | nil =>
      have hb0 : b0.2 = ins[0] := hinGet 0 h0lt
      refine ⟨b0.1, restIn, by rw [← hb0], rfl, ?_⟩
      rw [← hb0]; simpa [arenaMem, sep_assoc] using hm

private theorem arenaUnpack_2_0 {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (h1lt : 1 < ins.size) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs #[]) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 p1 restIn, inBufs = (p0, ins[0]) :: (p1, ins[1]) :: restIn ∧ scrBufs = [] ∧
      (Eq (ins[0].At p0) ⋆ (Eq (ins[1].At p1) ⋆ (arenaMem restIn ⋆ emp))) m := by
  obtain ⟨hinLen, hinGet⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp at hinLen; omega
  | cons b0 r1 =>
    cases r1 with
    | nil => simp at hinLen; omega
    | cons b1 restIn =>
      cases scrBufs with
      | cons _ _ => simp at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinGet 0 (by omega)
        have hb1 : b1.2 = ins[1] := hinGet 1 h1lt
        refine ⟨b0.1, b1.1, restIn, by rw [← hb0, ← hb1], rfl, ?_⟩
        rw [← hb0, ← hb1]; simpa [arenaMem, sep_assoc] using hm

private theorem arenaUnpack_3_0 {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {m : Mem 64} (h2lt : 2 < ins.size) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs #[]) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ∃ p0 p1 p2 restIn,
      inBufs = (p0, ins[0]) :: (p1, ins[1]) :: (p2, ins[2]) :: restIn ∧ scrBufs = [] ∧
      (Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ Eq (ins[2].At p2) ⋆ (arenaMem restIn ⋆ emp)) m := by
  obtain ⟨hinLen, hinGet⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp at hinLen; omega
  | cons b0 r1 =>
    cases r1 with
    | nil => simp at hinLen; omega
    | cons b1 r2 =>
      cases r2 with
      | nil => simp at hinLen; omega
      | cons b2 restIn =>
        cases scrBufs with
        | cons _ _ => simp at hscrLen
        | nil =>
          have hb0 : b0.2 = ins[0] := hinGet 0 (by omega)
          have hb1 : b1.2 = ins[1] := hinGet 1 (by omega)
          have hb2 : b2.2 = ins[2] := hinGet 2 h2lt
          refine ⟨b0.1, b1.1, b2.1, restIn, by rw [← hb0, ← hb1, ← hb2], rfl, ?_⟩
          rw [← hb0, ← hb1, ← hb2]; simpa [arenaMem, sep_assoc] using hm

private theorem wp_load32_cs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_cs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_cs (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_add_cs (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv64_stride_add (p k : BitVec 64) (s off : Nat) :
    p + k * BitVec.ofNat 64 s + BitVec.ofNat 64 off =
      p + BitVec.ofNat 64 (s * k.toNat + off) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mul_comm]
  have h1 := Nat.mod_mul_mod s k.toNat (2 ^ 64)
  have h2 := Nat.mul_mod_mod s k.toNat (2 ^ 64)
  omega

private theorem loadVal_i32_record {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) {stride n : Nat}
    (hl : bs.length = stride * n) (hfit : stride * n ≤ 2 ^ 64)
    (k : BitVec 64) (hk : k.toNat < n) {off : Nat} (hoff : off + 4 ≤ stride) :
    loadVal m i32 (p + k * BitVec.ofNat 64 stride + BitVec.ofNat 64 off) =
      some (decodeWord32LE ((((bs.drop (stride * k.toNat)).take stride).drop off).take 4)) := by
  have hbound : stride * k.toNat + off + 4 ≤ bs.length := by
    have : stride * (k.toNat + 1) ≤ stride * n := Nat.mul_le_mul_left stride (by omega)
    rw [Nat.mul_succ] at this; omega
  have hld := loadVal_i32_of_eq_At_off hm (by omega) hbound
  rw [bv64_stride_add]
  have hslice : (((bs.drop (stride * k.toNat)).take stride).drop off).take 4 =
      (bs.drop (stride * k.toNat + off)).take 4 := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rwa [hslice]

/-! ## 4. Direct Flat-Arena WP Lemmas for Pointer-View Entrypoints (`2`, `11`) -/

private theorem ret6_ok {P : Prop} :
    ((6#64, ()).1 = 1#64 ∨ (6#64, ()).1 = 6#64) ∧ ((6#64, ()).1 = 1#64 → P) :=
  ⟨Or.inr rfl, fun h => absurd h (by decide)⟩

private theorem brep_check_bvh_cover_tree_leaf_wp (Γ : Env)
    {viewPtr itemsPtr stepsPtr : BitVec 64} {bView bItems bSteps : List UInt8}
    {nItems nSteps : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hViewLen : bView.length = 48)
    (hItemsLen : bItems.length = 40 * nItems) (hItemsFit : 40 * nItems ≤ maxNativeArenaBytes)
    (hStepsLen : bSteps.length = 32 * nSteps) (hStepsFit : 32 * nSteps ≤ maxNativeArenaBytes)
    (hLeafOnly : ∀ s ∈ decodeRecords 32 decodeBvhCoverStep nSteps bSteps,
      s.kind ≠ 1#32 ∧ s.kind ≠ 2#32)
    (hm : (Eq (bView.At viewPtr) ⋆ Eq (bItems.At itemsPtr) ⋆ Eq (bSteps.At stepsPtr) ⋆ R) m) :
    let nNodesA := (decodeU64At bView 32).toNat
    let nNodesB := (decodeU64At bView 40).toNat
    let items := decodeRecords 40 decodeDisjointItem nItems bItems
    let steps := decodeRecords 32 decodeBvhCoverStep nSteps bSteps
    Func.wp Γ brep_check_bvh_cover_tree.body
      (viewPtr, itemsPtr, BitVec.ofNat 64 nItems, stepsPtr, BitVec.ofNat 64 nSteps, ()) m
      (fun rets _ =>
        (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 →
          0 < nNodesA ∧ 0 < nNodesB ∧ 0 < steps.length ∧
          ∃ (idx : Nat) (hIdx : idx < items.length),
            (items[idx]'hIdx).nodeA = 0 ∧ (items[idx]'hIdx).nodeB = 0))
      (fun _ _ _ _ => False) := by
  dsimp only [brep_check_bvh_cover_tree]
  let nNodesA := (decodeU64At bView 32).toNat
  let nNodesB := (decodeU64At bView 40).toNat
  let items := decodeRecords 40 decodeDisjointItem nItems bItems
  let steps := decodeRecords 32 decodeBvhCoverStep nSteps bSteps
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hmView : (Eq (bView.At viewPtr) ⋆ (Eq (bItems.At itemsPtr) ⋆
      Eq (bSteps.At stepsPtr) ⋆ R)) m := by framecalc using hm
  have hmItems : (Eq (bItems.At itemsPtr) ⋆ (Eq (bView.At viewPtr) ⋆
      Eq (bSteps.At stepsPtr) ⋆ R)) m := by framecalc using hm
  have hmSteps : (Eq (bSteps.At stepsPtr) ⋆ (Eq (bView.At viewPtr) ⋆
      Eq (bItems.At itemsPtr) ⋆ R)) m := by framecalc using hm
  have hLdV0 : loadVal m i64 viewPtr = some (decodeU64At bView 0) := by
    simpa [decodeU64At] using loadVal_i64_of_eq_At_off hmView (by omega) (off := 0) (by omega)
  have hLdV8 : loadVal m i64 (viewPtr + 8#64) = some (decodeU64At bView 8) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 8) (by omega)
  have hLdV32 : loadVal m i64 (viewPtr + 32#64) = some (decodeU64At bView 32) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 32) (by omega)
  have hLdV40 : loadVal m i64 (viewPtr + 40#64) = some (decodeU64At bView 40) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 40) (by omega)
  have hItLen64 : (BitVec.ofNat 64 nItems).toNat = nItems := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hStLen64 : (BitVec.ofNat 64 nSteps).toNat = nSteps := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_check_bvh_cover_tree_body
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨Or.inr rfl, fun h => absurd h (by decide)⟩
    · ftactic =>
        apply wp_load64_cs hLdV32
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨Or.inr rfl, fun h => absurd h (by decide)⟩
          · ftactic =>
              apply wp_load64_cs hLdV40
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨Or.inr rfl, fun h => absurd h (by decide)⟩
                · ftactic =>
                    apply wp_load64_cs hLdV0; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_cs hLdV8; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_cs hLdV32; sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_cs hLdV40
                    have hStPos : 0 < nSteps := Classical.byContradiction fun h0 => by
                      have hne : BitVec.ofNat 64 nSteps ≠ 0#64 := by assumption
                      have hz : nSteps = 0 := by omega
                      exact hne (by simp [hz])
                    have hAPos : 0 < nNodesA := Classical.byContradiction fun h0 => by
                      have hne : decodeU64At bView 32 ≠ 0#64 := by assumption
                      apply hne; apply BitVec.eq_of_toNat_eq; change nNodesA = 0; omega
                    have hBPos : 0 < nNodesB := Classical.byContradiction fun h0 => by
                      have hne : decodeU64At bView 40 ≠ 0#64 := by assumption
                      apply hne; apply BitVec.eq_of_toNat_eq; change nNodesB = 0; omega
                    sym =>
                      fsteps_nogrp; ftactic =>
                      floop_inv
                        (inv := fun (k, ()) ml =>
                          ml = m ∧ k.toNat ≤ nSteps ∧
                          ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < steps.length),
                            let s := steps[j]'hjL
                            ∃ (idx : Nat) (hIdx : idx < items.length),
                              (items[idx]'hIdx).nodeA = s.nodeA ∧
                              (items[idx]'hIdx).nodeB = s.nodeB)
                        (μ := fun (k, ()) => nSteps - k.toNat)
                      · fjump
                        exact ⟨rfl, Nat.zero_le _, fun j hj _ => by change j < 0 at hj; omega⟩
                      · rename_i ih hkLe hOkCur
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkLt : k.toNat < nSteps := by
                                have hlt : k.toNat < (BitVec.ofNat 64 nSteps).toNat := by assumption
                                omega
                              have hkLtSt : k.toNat < steps.length := by
                                simp only [steps, decodeRecords_length]; exact hkLt
                              have hStEq := decodeRecords_getElem 32 decodeBvhCoverStep nSteps
                                bSteps k.toNat hkLt
                              let st := steps[k.toNat]'hkLtSt
                              have hLdKind : loadVal m i32 (stepsPtr + k * (32 : BitVec 64)) =
                                  some st.kind := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega) k hkLt
                                  (off := 0) (by decide)
                                simpa [st, steps, hStEq, decodeBvhCoverStep] using h0
                              have hLdNa : loadVal m i32
                                  (stepsPtr + k * (32 : BitVec 64) + 4#64) =
                                  some (BitVec.ofNat 32 st.nodeA) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega) k hkLt
                                  (off := 4) (by decide)
                                simpa [st, steps, hStEq, decodeBvhCoverStep, decodeU32At_ofNat32]
                                  using h0
                              have hLdNb : loadVal m i32
                                  (stepsPtr + k * (32 : BitVec 64) + 8#64) =
                                  some (BitVec.ofNat 32 st.nodeB) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega) k hkLt
                                  (off := 8) (by decide)
                                simpa [st, steps, hStEq, decodeBvhCoverStep, decodeU32At_ofNat32]
                                  using h0
                              have hLdC0 : loadVal m i32
                                  (stepsPtr + k * (32 : BitVec 64) + 12#64) =
                                  some (BitVec.ofNat 32 st.child0) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega) k hkLt
                                  (off := 12) (by decide)
                                simpa [st, steps, hStEq, decodeBvhCoverStep, decodeU32At_ofNat32]
                                  using h0
                              have hLdC1 : loadVal m i32
                                  (stepsPtr + k * (32 : BitVec 64) + 16#64) =
                                  some (BitVec.ofNat 32 st.child1) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega) k hkLt
                                  (off := 16) (by decide)
                                simpa [st, steps, hStEq, decodeBvhCoverStep, decodeU32At_ofNat32]
                                  using h0
                              have hNa32 : st.nodeA < 2 ^ 32 := by
                                simp only [st, steps, hStEq, decodeBvhCoverStep]
                                exact decodeU32At_lt _ 4
                              have hNb32 : st.nodeB < 2 ^ 32 := by
                                simp only [st, steps, hStEq, decodeBvhCoverStep]
                                exact decodeU32At_lt _ 8
                              have hC032 : st.child0 < 2 ^ 32 := by
                                simp only [st, steps, hStEq, decodeBvhCoverStep]
                                exact decodeU32At_lt _ 12
                              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              apply wp_load32_cs hLdKind; sym => fsteps_nogrp; ftactic =>
                              apply wp_load32_cs hLdNa; sym => fsteps_nogrp; ftactic =>
                              apply wp_load32_cs hLdNb
                              sym =>
                                fsteps_nogrp
                                all_goals try (ftactic => apply ret6_ok)
                                ftactic =>
                              sym =>
                                fsteps
                                · ftactic =>
                                    apply wp_load32_cs hLdC0
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic => apply ret6_ok)
                                      ftactic =>
                                    let idxBv : BitVec 64 :=
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 st.child0)
                                    have hIdxToNat : idxBv.toNat = st.child0 :=
                                      bv32_zext64_toNat_cs _ hC032
                                    have hIdxLt : st.child0 < nItems := by
                                      have hge : ¬ nItems % 2 ^ 64 ≤
                                          st.child0 % 2 ^ 32 % 2 ^ 64 := by assumption
                                      rw [Nat.mod_eq_of_lt hC032, Nat.mod_eq_of_lt (by omega),
                                        Nat.mod_eq_of_lt (by omega)] at hge
                                      omega
                                    have hIdxLtIt : st.child0 < items.length := by
                                      simp only [items, decodeRecords_length]; exact hIdxLt
                                    have hItEq := decodeRecords_getElem 40 decodeDisjointItem
                                      nItems bItems st.child0 hIdxLt
                                    let it := items[st.child0]'hIdxLtIt
                                    have hLdItA : loadVal m i32
                                        (itemsPtr + idxBv * (40 : BitVec 64)) =
                                        some (BitVec.ofNat 32 it.nodeA) := by
                                      have h0 := loadVal_i32_record hmItems hItemsLen (by omega)
                                        idxBv (by rw [hIdxToNat]; exact hIdxLt) (off := 0)
                                        (by decide)
                                      simpa [it, items, hIdxToNat, hItEq, decodeDisjointItem,
                                        decodeU32At_ofNat32] using h0
                                    have hLdItB : loadVal m i32
                                        (itemsPtr + idxBv * (40 : BitVec 64) + 4#64) =
                                        some (BitVec.ofNat 32 it.nodeB) := by
                                      have h0 := loadVal_i32_record hmItems hItemsLen (by omega)
                                        idxBv (by rw [hIdxToNat]; exact hIdxLt) (off := 4)
                                        (by decide)
                                      simpa [it, items, hIdxToNat, hItEq, decodeDisjointItem,
                                        decodeU32At_ofNat32] using h0
                                    have hItA32 : it.nodeA < 2 ^ 32 := by
                                      simp only [it, items, hItEq, decodeDisjointItem]
                                      exact decodeU32At_lt _ 0
                                    have hItB32 : it.nodeB < 2 ^ 32 := by
                                      simp only [it, items, hItEq, decodeDisjointItem]
                                      exact decodeU32At_lt _ 4
                                    apply wp_load32_cs hLdItA
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic => apply ret6_ok)
                                      ftactic =>
                                    apply wp_load32_cs hLdItB
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic => apply ret6_ok)
                                      · ftactic =>
                                          change nSteps - (k + 1#64).toNat < nSteps - k.toNat; omega
                                      · ftactic =>
                                          have hEqA : it.nodeA = st.nodeA := by
                                            have h0 :
                                                BitVec.zeroExtend 64 (BitVec.ofNat 32 it.nodeA) =
                                                BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeA) :=
                                              by assumption
                                            have h1 := congrArg BitVec.toNat h0
                                            rw [bv32_zext64_toNat_cs _ hItA32,
                                              bv32_zext64_toNat_cs _ hNa32] at h1
                                            exact h1
                                          have hEqB : it.nodeB = st.nodeB := by
                                            have h0 :
                                                BitVec.zeroExtend 64 (BitVec.ofNat 32 it.nodeB) =
                                                BitVec.zeroExtend 64 (BitVec.ofNat 32 st.nodeB) :=
                                              by assumption
                                            have h1 := congrArg BitVec.toNat h0
                                            rw [bv32_zext64_toNat_cs _ hItB32,
                                              bv32_zext64_toNat_cs _ hNb32] at h1
                                            exact h1
                                          refine ⟨rfl, by change (k + 1#64).toNat ≤ _; omega,
                                            fun j hj hjL => ?_⟩
                                          change j < (k + 1#64).toNat at hj
                                          by_cases hjEq : j = k.toNat
                                          · subst hjEq; exact ⟨st.child0, hIdxLtIt, hEqA, hEqB⟩
                                          · exact hOkCur j (by omega) hjL
                                · ftactic =>
                                    apply wp_load32_cs hLdC0; sym => fsteps_nogrp; ftactic =>
                                    apply wp_load32_cs hLdC1
                                    sym =>
                                      fsteps_nogrp
                                      all_goals try (ftactic => apply ret6_ok)
                                      ftactic =>
                                    sym =>
                                      fsteps
                                      all_goals try (ftactic => apply ret6_ok)
                                      · ftactic =>
                                          have hNotSplit := hLeafOnly st (List.getElem_mem hkLtSt)
                                          exact absurd (by assumption : st.kind = 1#32) hNotSplit.1
                                      · ftactic =>
                                          have hNotSplit := hLeafOnly st (List.getElem_mem hkLtSt)
                                          exact absurd (by assumption : st.kind = 2#32) hNotSplit.2
                          · ftactic =>
                              have hkEq : k.toNat = nSteps := by
                                have hge : ¬ k.toNat < (BitVec.ofNat 64 nSteps).toNat := by
                                  assumption
                                omega
                              have hLastToNat :
                                  (BitVec.ofNat 64 nSteps - 1#64).toNat = nSteps - 1 := by
                                rw [BitVec.toNat_sub_of_le
                                    (by rw [BitVec.le_def, hStLen64]; change 1 ≤ nSteps; omega),
                                  hStLen64]; rfl
                              have hLastLt : nSteps - 1 < steps.length := by
                                simp only [steps, decodeRecords_length]; omega
                              have hLastEq := decodeRecords_getElem 32 decodeBvhCoverStep nSteps
                                bSteps (nSteps - 1) (by omega)
                              let sLast := steps[nSteps - 1]'hLastLt
                              have hLastA32 : sLast.nodeA < 2 ^ 32 := by
                                simp only [sLast, steps, hLastEq, decodeBvhCoverStep]
                                exact decodeU32At_lt _ 4
                              have hLastB32 : sLast.nodeB < 2 ^ 32 := by
                                simp only [sLast, steps, hLastEq, decodeBvhCoverStep]
                                exact decodeU32At_lt _ 8
                              have hLdLastA : loadVal m i32
                                  (stepsPtr + (BitVec.ofNat 64 nSteps - 1#64) * (32 : BitVec 64) +
                                    4#64) = some (BitVec.ofNat 32 sLast.nodeA) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega)
                                  (BitVec.ofNat 64 nSteps - 1#64) (by rw [hLastToNat]; omega)
                                  (off := 4) (by decide)
                                simpa [sLast, steps, hLastToNat, hLastEq, decodeBvhCoverStep,
                                  decodeU32At_ofNat32] using h0
                              have hLdLastB : loadVal m i32
                                  (stepsPtr + (BitVec.ofNat 64 nSteps - 1#64) * (32 : BitVec 64) +
                                    8#64) = some (BitVec.ofNat 32 sLast.nodeB) := by
                                have h0 := loadVal_i32_record hmSteps hStepsLen (by omega)
                                  (BitVec.ofNat 64 nSteps - 1#64) (by rw [hLastToNat]; omega)
                                  (off := 8) (by decide)
                                simpa [sLast, steps, hLastToNat, hLastEq, decodeBvhCoverStep,
                                  decodeU32At_ofNat32] using h0
                              apply wp_load32_cs hLdLastA
                              sym =>
                                fsteps_nogrp
                                all_goals try (ftactic => apply ret6_ok)
                                ftactic =>
                              apply wp_load32_cs hLdLastB
                              sym =>
                                fsteps_nogrp
                                · ftactic => apply ret6_ok
                                · ftactic =>
                                    refine ⟨Or.inl rfl, fun _ => ?_⟩
                                    have hA0 : sLast.nodeA = 0 := by
                                      have h0 : BitVec.ofNat 32 sLast.nodeA = 0#32 := by assumption
                                      have h1 := congrArg BitVec.toNat h0
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLastA32] at h1
                                      exact h1
                                    have hB0 : sLast.nodeB = 0 := by
                                      have h0 : BitVec.ofNat 32 sLast.nodeB = 0#32 := by assumption
                                      have h1 := congrArg BitVec.toNat h0
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLastB32] at h1
                                      exact h1
                                    obtain ⟨idx, hIdx, hIA, hIB⟩ :=
                                      hOkCur (nSteps - 1) (by omega) hLastLt
                                    exact ⟨hAPos, hBPos,
                                      by simp only [decodeRecords_length]; exact hStPos,
                                      idx, hIdx, hIA.trans hA0, hIB.trans hB0⟩

private theorem brep_toponame_check_lineage_emptyC_wp (Γ : Env)
    {viewPtr fmapPtr : BitVec 64} {bView bFmap : List UInt8}
    {nFmap : Nat} {featId : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hViewLen : bView.length = 48) (hNc0 : decodeU64At bView 40 = 0#64)
    (hFmapLen : bFmap.length = 32 * nFmap) (hFmapFit : 32 * nFmap ≤ maxNativeArenaBytes)
    (hm : (Eq (bView.At viewPtr) ⋆ Eq (bFmap.At fmapPtr) ⋆ R) m) :
    let fmap := decodeRecords 32 decodeFaceMapEntry nFmap bFmap
    Func.wp Γ brep_toponame_check_lineage.body
      (viewPtr, fmapPtr, BitVec.ofNat 64 nFmap, featId, ()) m
      (fun rets _ =>
        (rets.1 = 1#64 ∨ rets.1 = 6#64) ∧
        (rets.1 = 1#64 →
          0 < fmap.length ∧ featId.toNat < 2 ^ 32 ∧
          ∀ (i : Nat) (hi : i < fmap.length),
            (fmap[i]'hi).kept = 0 ∧ (fmap[i]'hi).originShell ≤ 1))
      (fun _ _ _ _ => False) := by
  dsimp only [brep_toponame_check_lineage]
  let fmap := decodeRecords 32 decodeFaceMapEntry nFmap bFmap
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hmView : (Eq (bView.At viewPtr) ⋆ (Eq (bFmap.At fmapPtr) ⋆ R)) m := by framecalc using hm
  have hmFmap : (Eq (bFmap.At fmapPtr) ⋆ (Eq (bView.At viewPtr) ⋆ R)) m := by framecalc using hm
  have hLdV0 : loadVal m i64 viewPtr = some (decodeU64At bView 0) := by
    simpa [decodeU64At] using loadVal_i64_of_eq_At_off hmView (by omega) (off := 0) (by omega)
  have hLdV8 : loadVal m i64 (viewPtr + 8#64) = some (decodeU64At bView 8) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 8) (by omega)
  have hLdV16 : loadVal m i64 (viewPtr + 16#64) = some (decodeU64At bView 16) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 16) (by omega)
  have hLdV24 : loadVal m i64 (viewPtr + 24#64) = some (decodeU64At bView 24) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 24) (by omega)
  have hLdV32 : loadVal m i64 (viewPtr + 32#64) = some (decodeU64At bView 32) :=
    loadVal_i64_of_eq_At_off hmView (by omega) (off := 32) (by omega)
  have hLdV40 : loadVal m i64 (viewPtr + 40#64) = some 0#64 := by
    rw [← hNc0]; exact loadVal_i64_of_eq_At_off hmView (by omega) (off := 40) (by omega)
  have hFmap64 : (BitVec.ofNat 64 nFmap).toNat = nFmap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_toponame_check_lineage_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => apply ret6_ok)
    ftactic =>
      have hFmapPos : 0 < nFmap := Classical.byContradiction fun h0 => by
        have hne : BitVec.ofNat 64 nFmap ≠ 0#64 := by assumption
        have hz : nFmap = 0 := by omega
        exact hne (by simp [hz])
      have hFeat32 : featId.toNat < 2 ^ 32 := by
        have hge : ¬ (4294967296 : BitVec 64).toNat ≤ featId.toNat := by assumption
        have hc : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl; omega
      apply wp_load64_cs hLdV0; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_cs hLdV8; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_cs hLdV16; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_cs hLdV24; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_cs hLdV32; sym => fsteps_nogrp; ftactic =>
      apply wp_load64_cs hLdV40
      sym =>
        fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (outCnt, i, ()) ml =>
            ml = m ∧ outCnt = 0#64 ∧ i.toNat ≤ nFmap ∧
            ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < fmap.length),
              (fmap[k]'hkL).kept = 0 ∧ (fmap[k]'hkL).originShell ≤ 1)
          (μ := fun (_, i, ()) => nFmap - i.toNat)
        · fjump
          exact ⟨rfl, rfl, Nat.zero_le _, fun k hk _ => by change k < 0 at hk; omega⟩
        · rename_i ih hOut0 hiLe hPrev
          subst hOut0
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < nFmap := by
                  have hlt : i.toNat < (BitVec.ofNat 64 nFmap).toNat := by assumption
                  omega
                have hiLtF : i.toNat < fmap.length := by
                  simp only [fmap, decodeRecords_length]; exact hiLt
                have hFEq := decodeRecords_getElem 32 decodeFaceMapEntry nFmap bFmap i.toNat hiLt
                let e := fmap[i.toNat]'hiLtF
                have hSh32 : e.originShell < 2 ^ 32 := by
                  simp only [e, fmap, hFEq, decodeFaceMapEntry]; exact decodeU32At_lt _ 0
                have hKp32 : e.kept < 2 ^ 32 := by
                  simp only [e, fmap, hFEq, decodeFaceMapEntry]; exact decodeU32At_lt _ 12
                have hLdSh : loadVal m i32 (fmapPtr + i * (32 : BitVec 64)) =
                    some (BitVec.ofNat 32 e.originShell) := by
                  have h0 := loadVal_i32_record hmFmap hFmapLen (by omega) i hiLt
                    (off := 0) (by decide)
                  simpa [e, fmap, hFEq, decodeFaceMapEntry, decodeU32At_ofNat32] using h0
                have hLdOf : loadVal m i32 (fmapPtr + i * (32 : BitVec 64) + 4#64) =
                    some (BitVec.ofNat 32 e.originFace) := by
                  have h0 := loadVal_i32_record hmFmap hFmapLen (by omega) i hiLt
                    (off := 4) (by decide)
                  simpa [e, fmap, hFEq, decodeFaceMapEntry, decodeU32At_ofNat32] using h0
                have hLdKp : loadVal m i32 (fmapPtr + i * (32 : BitVec 64) + 12#64) =
                    some (BitVec.ofNat 32 e.kept) := by
                  have h0 := loadVal_i32_record hmFmap hFmapLen (by omega) i hiLt
                    (off := 12) (by decide)
                  simpa [e, fmap, hFEq, decodeFaceMapEntry, decodeU32At_ofNat32] using h0
                have hLdOut : loadVal m i32 (fmapPtr + i * (32 : BitVec 64) + 16#64) =
                    some (BitVec.ofNat 32 e.outFace) := by
                  have h0 := loadVal_i32_record hmFmap hFmapLen (by omega) i hiLt
                    (off := 16) (by decide)
                  simpa [e, fmap, hFEq, decodeFaceMapEntry, decodeU32At_ofNat32] using h0
                have hLdFl : loadVal m i32 (fmapPtr + i * (32 : BitVec 64) + 20#64) =
                    some (BitVec.ofNat 32 e.flipOrient) := by
                  have h0 := loadVal_i32_record hmFmap hFmapLen (by omega) i hiLt
                    (off := 20) (by decide)
                  simpa [e, fmap, hFEq, decodeFaceMapEntry, decodeU32At_ofNat32] using h0
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                apply wp_load32_cs hLdKp; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_cs hLdSh
                sym =>
                  fsteps_nogrp
                  all_goals try (ftactic => apply ret6_ok)
                  ftactic =>
                have hKpLe1 : e.kept ≤ 1 := by
                  have hc : ¬ (1 : BitVec 64).toNat < e.kept % 2 ^ 32 % 2 ^ 64 := by assumption
                  rw [Nat.mod_eq_of_lt hKp32, Nat.mod_eq_of_lt (by omega)] at hc
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                have hShLe1 : e.originShell ≤ 1 := by
                  have hc : ¬ (1 : BitVec 64).toNat < e.originShell % 2 ^ 32 % 2 ^ 64 := by
                    assumption
                  rw [Nat.mod_eq_of_lt hSh32, Nat.mod_eq_of_lt (by omega)] at hc
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                sym =>
                  fsteps
                  · ftactic =>
                      apply wp_load32_cs hLdOf; sym => fsteps_nogrp; ftactic =>
                      apply wp_load32_cs hLdOut; sym => fsteps_nogrp; ftactic =>
                      apply wp_load32_cs hLdFl
                      sym =>
                        fsteps_nogrp
                        all_goals try (ftactic => apply ret6_ok)
                  · ftactic =>
                      change nFmap - (i + 1#64).toNat < nFmap - i.toNat; omega
                  · ftactic =>
                      have hKp0 : e.kept = 0 := by
                        have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.kept) ≠ 1#64 := by
                          assumption
                        by_cases h1 : e.kept = 1
                        · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
                          rw [bv32_zext64_toNat_cs _ hKp32]; simpa using h1
                        · omega
                      refine ⟨rfl, rfl, by change (i + 1#64).toNat ≤ _; omega, fun k hk hkL => ?_⟩
                      change k < (i + 1#64).toNat at hk
                      by_cases hki : k = i.toNat
                      · subst hki; exact ⟨hKp0, hShLe1⟩
                      · exact hPrev k (by omega) hkL
            · ftactic =>
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨Or.inl rfl, fun _ => ?_⟩
                    have hiEq : i.toNat = nFmap := by
                      have hge : ¬ i.toNat < (BitVec.ofNat 64 nFmap).toNat := by assumption
                      omega
                    exact ⟨by simp only [decodeRecords_length]; exact hFmapPos, hFeat32,
                      fun k hk =>
                        hPrev k (by simp only [decodeRecords_length] at hk; omega) hk⟩

/-! ## 5. Closed `QbeCallSpec` Theorems Over `brepPureGprFullUnit` (`14` Entrypoints) -/

private theorem topoNameAt_of_eq_At {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) (hl : bs.length = 32) :
    TopoNameAt p (decodeTopoName bs) m := by
  have hfit : bs.length ≤ 2 ^ 64 := by omega
  have h0 := loadVal_i32_of_eq_At_off hm hfit (off := 0) (by omega)
  have h4 := loadVal_i32_of_eq_At_off hm hfit (off := 4) (by omega)
  have h8 := loadVal_i32_of_eq_At_off hm hfit (off := 8) (by omega)
  have h12 := loadVal_i32_of_eq_At_off hm hfit (off := 12) (by omega)
  have h16 := loadVal_i32_of_eq_At_off hm hfit (off := 16) (by omega)
  have h20 := loadVal_i32_of_eq_At_off hm hfit (off := 20) (by omega)
  have h24 := loadVal_i32_of_eq_At_off hm hfit (off := 24) (by omega)
  have h28 := loadVal_i32_of_eq_At_off hm hfit (off := 28) (by omega)
  refine ⟨decodeU32At_lt bs 0, decodeU32At_lt bs 4, decodeU32At_lt bs 8, decodeU32At_lt bs 12,
    decodeU32At_lt bs 16, decodeU32At_lt bs 20, decodeU32At_lt bs 24, decodeU32At_lt bs 28,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h0
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h4
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h8
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h12
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h16
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h20
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h24
  · simpa [decodeTopoName, decodeU32At_ofNat32] using h28

private theorem topoNameArrayAt_of_eq_At {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Eq (bs.At p) ⋆ R) m) {n : Nat}
    (hl : bs.length = 32 * n) (hFit : 32 * n ≤ maxNativeArenaBytes) :
    TopoNameArrayAt p (decodeRecords 32 decodeTopoName n bs) m := by
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  refine ⟨by rw [decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega, fun i hi => ?_⟩
  have hiN : i < n := by simpa [decodeRecords_length] using hi
  have hEq := decodeRecords_getElem 32 decodeTopoName n bs i hiN
  have hld : ∀ off : Nat, off + 4 ≤ 32 →
      loadVal m i32 (p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off) =
        some (BitVec.ofNat 32 (decodeU32At ((bs.drop (32 * i)).take 32) off)) := by
    intro off hoff
    have h1 := loadVal_i32_of_eq_At_off hm (by omega) (off := 32 * i + off) (by omega)
    have ha : p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off =
        p + BitVec.ofNat 64 (32 * i + off) := by
      rw [BitVec.add_assoc, bv64_ofNat_add_cs]
    have hs : (((bs.drop (32 * i)).take 32).drop off).take 4 =
        (bs.drop (32 * i + off)).take 4 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [ha, decodeU32At_ofNat32, hs]; exact h1
  refine ⟨by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 0,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 4,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 8,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 12,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 16,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 20,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 24,
    by simp only [hEq, decodeTopoName]; exact decodeU32At_lt _ 28, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hEq, decodeTopoName] using hld 0 (by decide)
  · simpa [hEq, decodeTopoName] using hld 4 (by decide)
  · simpa [hEq, decodeTopoName] using hld 8 (by decide)
  · simpa [hEq, decodeTopoName] using hld 12 (by decide)
  · simpa [hEq, decodeTopoName] using hld 16 (by decide)
  · simpa [hEq, decodeTopoName] using hld 20 (by decide)
  · simpa [hEq, decodeTopoName] using hld 24 (by decide)
  · simpa [hEq, decodeTopoName] using hld 28 (by decide)

public section

/-- 1. Closed `QbeCallSpec` for `brep_check_regop_bit(op, inA, inB, inC)`. -/
theorem brepCheckRegopBit_callSpec (op inA inB inC : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_check_regop_bit"
      (brepCheckRegopBitAbi op inA inB inC)
      (brepCheckRegopBitDom op inA inB inC)
      (brepCheckRegopBitPost op inA inB inC) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_regop_bit, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepCertCheckV2_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepPureGprFullEnv.Has "brep_check_regop_bit" brepCheckRegopBitSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_regop_bit", [i64, i64, i64, i64], [i64], brepCheckRegopBitSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckV2Specs]) rfl
  exact hHas (op.toBitVec, inA.toBitVec, inB.toBitVec, inC.toBitVec, ()) m _ _
    fun rc hrc hiff => ⟨#[], ArenaReadsOuts.empty, hrc, by simpa using hiff⟩

/-- 2. Closed `QbeCallSpec` for `brep_check_bvh_cover_tree` (flat leaf-cover arena domain). -/
theorem brepCheckBvhCoverTree_callSpec (nItems nSteps : Nat) :
    QbeCallSpec brepPureGprFullUnit "brep_check_bvh_cover_tree"
      (brepCheckBvhCoverTreeAbi nItems nSteps)
      (brepCheckBvhCoverTreeDom nItems nSteps)
      (brepCheckBvhCoverTreePost nItems nSteps) := by
  refine ⟨brep_check_bvh_cover_tree.body, ?_, rfl, ?_, ?_⟩
  · change brep_check_bvh_cover_tree ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepCertCheckV2_fns]
  · intro ins hdom
    unfold brepCheckBvhCoverTreeDom at hdom
    exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    unfold brepCheckBvhCoverTreeDom at hdom
    have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
    have hsum := arena_sum_le_of_dom hex.1
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h2lt : 2 < ins.size := by
      simp [brepCheckBvhCoverTreeAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf; omega
    obtain ⟨p0, p1, p2, restIn, rfl, rfl, hm'⟩ := arenaUnpack_3_0 h2lt hin hscr hm
    have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
    have hg1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem (by omega)
    have hg2 : ins[2]? = some ins[2] := Array.getElem?_eq_getElem h2lt
    have hcond := hex.2; rw [hg0, hg1, hg2] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hcond
    have hL0 : ins[0].length = 48 := hcond.1.1.1
    have hL1 : ins[1].length = 40 * nItems := hcond.1.1.2
    have hL2 : ins[2].length = 32 * nSteps := hcond.1.2
    have hFit1 : 40 * nItems ≤ maxNativeArenaBytes := by
      rw [← hL1]; exact arena_len_at_le (by omega) (by omega)
    have hFit2 : 32 * nSteps ≤ maxNativeArenaBytes := by
      rw [← hL2]; exact arena_len_at_le (by omega) h2lt
    have hItBv := bv64_toNat_of_nat_le_arena (n := nItems) (by omega)
    have hStBv := bv64_toNat_of_nat_le_arena (n := nSteps) (by omega)
    have hwp := brep_check_bvh_cover_tree_leaf_wp brepPureGprFullEnv
      hL0 hL1 hFit1 hL2 hFit2 hcond.2 hm'
    simp only [nativeArgs, brepCheckBvhCoverTreeAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hItBv.1, hStBv.1]
    refine wp_mono (fun rets _ ⟨hrc, hok⟩ => ?_) (fun _ _ _ _ h => h) _ m hwp
    refine ⟨#[], ArenaReadsOuts.empty, (decodeU64At ins[0] 32).toNat,
      (decodeU64At ins[0] 40).toNat, decodeRecords 40 decodeDisjointItem nItems ins[1],
      decodeRecords 32 decodeBvhCoverStep nSteps ins[2],
      by simp [hg0, decodeBvhPairCounts?, hL0], by simp [hg1, decodeRecordsExact?, hL1],
      by simp [hg2, decodeRecordsExact?, hL2], hrc, fun h1 => ?_⟩
    obtain ⟨hA, hB, hSt, idx, hIdx, hIA, hIB⟩ := hok h1
    refine ⟨hA, hB, hSt, ⟨idx, hIdx, hIA, hIB⟩, fun nodesA nodesB _ _ hDisj => ?_⟩
    obtain ⟨ha, hb, hD⟩ := hDisj _ (List.getElem_mem hIdx)
    exact ⟨by rwa [← hIA], by rwa [← hIB], by simpa [hIA, hIB] using hD⟩

/-- 3. Closed `QbeCallSpec` for `brep_check_disjoint_sheet_map`. -/
theorem brepCheckDisjointSheetMap_callSpec (op : UInt64) (nMap : Nat)
    (nSheetsA nSheetsB nSheetsC : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_check_disjoint_sheet_map"
      (brepCheckDisjointSheetMapAbi op nMap nSheetsA nSheetsB nSheetsC)
      (brepCheckDisjointSheetMapDom op nMap nSheetsA nSheetsB nSheetsC)
      (brepCheckDisjointSheetMapPost op nMap nSheetsA nSheetsB nSheetsC) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_disjoint_sheet_map, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepCertCheckV2_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckDisjointSheetMapDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckDisjointSheetMapDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepCheckDisjointSheetMapAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm1⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hL0 : ins[0].length = 32 * nMap := by have h := hex.2; rw [hg0] at h; simpa using h
  have hFit : 32 * nMap ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) h0lt
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hMapBv := bv64_toNat_of_nat_le_arena (n := nMap) (by omega)
  have hArr : (SheetMapArrayAt p0 (decodeRecords 32 decodeSheetMapEntry nMap ins[0]) ⋆
      (arenaMem restIn ⋆ emp)) m :=
    sep_mono (eq_At_recordArray 32 decodeSheetMapEntry SheetMapEntryAt SheetMapArrayAt
      (fun _ => rfl) (fun _ _ _ => rfl)
      (fun q c hc m1 hm1 => by
        rw [eq_At_8xu32_array q hc] at hm1
        exact ⟨decodeU32At_lt c 0, decodeU32At_lt c 4, decodeU32At_lt c 8, decodeU32At_lt c 12,
          decodeU32At_lt c 16, decodeU32At_lt c 20, decodeU32At_lt c 24, decodeU32At_lt c 28, hm1⟩)
      nMap p0 ins[0] hL0 (by omega)) hm1
  have hHas : brepPureGprFullEnv.Has "brep_check_disjoint_sheet_map"
      brepCheckDisjointSheetMapSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_disjoint_sheet_map", [i64, i64, i64, i64, i64, i64], [i64],
        brepCheckDisjointSheetMapSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckV2Specs]) rfl
  refine hHas (op.toBitVec, p0, nMap.toUInt64.toBitVec,
    nSheetsA.toBitVec, nSheetsB.toBitVec, nSheetsC.toBitVec, ()) m _ _ ?_
  refine ⟨decodeRecords 32 decodeSheetMapEntry nMap ins[0], arenaMem restIn ⋆ emp,
    by rw [decodeRecords_length, hMapBv.2],
    by rw [decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega,
    hArr, fun rc hrc hok =>
      ⟨#[], ArenaReadsOuts.empty, decodeRecords 32 decodeSheetMapEntry nMap ins[0],
        by simp [hg0, decodeRecordsExact?, hL0], decodeRecords_length 32 _ nMap _, hrc,
        fun h1 => ?_⟩⟩
  obtain ⟨hopLe, hMapPos, hAPos, hBPos, hU, hSum, hFilt, hNoMut, hEnt⟩ := hok h1
  have hopNat : op.toBitVec.toNat = op.toNat := rfl
  rw [hopNat] at hopLe hU hEnt
  have hCode : boolOpCode (boolOpOfNat op.toNat) = op.toNat := boolOpCode_ofNat hopLe
  refine ⟨hopLe, by rw [decodeRecords_length]; simpa [hMapBv.2] using hMapPos,
    hAPos, hBPos, fun hUnion => hU (by rw [← hCode, hUnion]; rfl), hSum, hFilt, hNoMut,
    fun j hj => ?_⟩
  rcases hEnt j hj with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12'⟩
  refine ⟨h1', h2', h3', h4', h5', h6', h7', h8', by rwa [hCode], h10', ?_, ?_⟩
  · match hOpVal : op.toNat with
    | 0 => simpa [boolOpOfNat, hOpVal] using h11'
    | 1 => simpa [boolOpOfNat, hOpVal] using h11'
    | 2 => simpa [boolOpOfNat, hOpVal] using h11'
    | _ + 3 => omega
  · match hOpVal : op.toNat with
    | 0 => simpa [boolOpOfNat, hOpVal] using h12'
    | 1 => simpa [boolOpOfNat, hOpVal] using h12'
    | 2 => simpa [boolOpOfNat, hOpVal] using h12'
    | _ + 3 => omega

/-- 4. Closed `QbeCallSpec` for `brep_check_ray_samples_all`. -/
theorem brepCheckRaySamplesAll_callSpec (op : UInt64) (nSamples : Nat) :
    QbeCallSpec brepPureGprFullUnit "brep_check_ray_samples_all"
      (brepCheckRaySamplesAllAbi op nSamples)
      (brepCheckRaySamplesAllDom op nSamples)
      (brepCheckRaySamplesAllPost op nSamples) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_ray_samples_all, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepCertCheckV2_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckRaySamplesAllDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckRaySamplesAllDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepCheckRaySamplesAllAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm1⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hL0 : ins[0].length = 32 * nSamples := by have h := hex.2; rw [hg0] at h; simpa using h
  have hFit : 32 * nSamples ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) h0lt
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hNBv := bv64_toNat_of_nat_le_arena (n := nSamples) (by omega)
  have hArr : (RaySampleArrayAt p0 (decodeRecords 32 decodeRaySample nSamples ins[0]) ⋆
      (arenaMem restIn ⋆ emp)) m :=
    sep_mono (eq_At_recordArray 32 decodeRaySample RaySampleAt RaySampleArrayAt
      (fun _ => rfl) (fun _ _ _ => rfl)
      (fun q c hc m1 hm1 => by
        rw [eq_At_8xu32_array q hc] at hm1
        exact ⟨decodeU32At_lt c 0, decodeU32At_lt c 4, decodeU32At_lt c 8, decodeU32At_lt c 12,
          decodeU32At_lt c 16, decodeU32At_lt c 20, decodeU32At_lt c 24, decodeU32At_lt c 28, hm1⟩)
      nSamples p0 ins[0] hL0 (by omega)) hm1
  have hHas : brepPureGprFullEnv.Has "brep_check_ray_samples_all" brepCheckRaySamplesAllSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_ray_samples_all", [i64, i64, i64], [i64],
        brepCheckRaySamplesAllSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckV2Specs]) rfl
  refine hHas (op.toBitVec, p0, nSamples.toUInt64.toBitVec, ()) m _ _ ?_
  refine ⟨decodeRecords 32 decodeRaySample nSamples ins[0], arenaMem restIn ⋆ emp,
    by rw [decodeRecords_length, hNBv.2],
    by rw [decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega,
    hArr, fun rc hrc hok =>
      ⟨#[], ArenaReadsOuts.empty, decodeRecords 32 decodeRaySample nSamples ins[0],
        by simp [hg0, decodeRecordsExact?, hL0], decodeRecords_length 32 _ nSamples _, hrc,
        fun h1 => ?_⟩⟩
  obtain ⟨hopLe, hPos, _, hAll⟩ := hok h1
  have hopNat : op.toBitVec.toNat = op.toNat := rfl
  rw [hopNat] at hopLe hAll
  have hCode : boolOpCode (boolOpOfNat op.toNat) = op.toNat := boolOpCode_ofNat hopLe
  exact ⟨hopLe, by rw [decodeRecords_length]; simpa [hNBv.2] using hPos,
    fun s hs => by simpa [hCode] using hAll s hs⟩

/-- 5. Closed `QbeCallSpec` for `brep_check_uv_face_cover`. -/
theorem brepCheckUvFaceCover_callSpec (op : UInt64) (nFmap : Nat) (nFacesC : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_check_uv_face_cover"
      (brepCheckUvFaceCoverAbi op nFmap nFacesC)
      (brepCheckUvFaceCoverDom op nFmap nFacesC)
      (brepCheckUvFaceCoverPost op nFmap nFacesC) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_uv_face_cover, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepCertCheckV2_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckUvFaceCoverDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckUvFaceCoverDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepCheckUvFaceCoverAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm1⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hL0 : ins[0].length = 32 * nFmap := by have h := hex.2; rw [hg0] at h; simpa using h
  have hFit : 32 * nFmap ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) h0lt
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hNBv := bv64_toNat_of_nat_le_arena (n := nFmap) (by omega)
  have hArr : (FaceMapArrayAt p0 (decodeRecords 32 decodeFaceMapEntry nFmap ins[0]) ⋆
      (arenaMem restIn ⋆ emp)) m :=
    sep_mono (eq_At_recordArray 32 decodeFaceMapEntry FaceMapEntryAt FaceMapArrayAt
      (fun _ => rfl) (fun _ _ _ => rfl)
      (fun q c hc m1 hm1 => by
        rw [eq_At_8xu32_array q hc] at hm1
        exact ⟨decodeU32At_lt c 0, decodeU32At_lt c 4, decodeU32At_lt c 8, decodeU32At_lt c 12,
          decodeU32At_lt c 16, decodeU32At_lt c 20, decodeU32At_lt c 24, decodeU32At_lt c 28, hm1⟩)
      nFmap p0 ins[0] hL0 (by omega)) hm1
  have hHas : brepPureGprFullEnv.Has "brep_check_uv_face_cover" brepCheckUvFaceCoverSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_uv_face_cover", [i64, i64, i64, i64], [i64],
        brepCheckUvFaceCoverSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckV2Specs]) rfl
  refine hHas (op.toBitVec, p0, nFmap.toUInt64.toBitVec, nFacesC.toBitVec, ()) m _ _ ?_
  refine ⟨decodeRecords 32 decodeFaceMapEntry nFmap ins[0], arenaMem restIn ⋆ emp,
    by rw [decodeRecords_length, hNBv.2],
    by rw [decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega,
    hArr, fun rc hrc hok =>
      ⟨#[], ArenaReadsOuts.empty, decodeRecords 32 decodeFaceMapEntry nFmap ins[0],
        by simp [hg0, decodeRecordsExact?, hL0], decodeRecords_length 32 _ nFmap _, hrc,
        fun h1 => ?_⟩⟩
  obtain ⟨hopLe, hPos, hU, hFilt, hEnt⟩ := hok h1
  have hopNat : op.toBitVec.toNat = op.toNat := rfl
  rw [hopNat] at hopLe hU hEnt
  have hCode : boolOpCode (boolOpOfNat op.toNat) = op.toNat := boolOpCode_ofNat hopLe
  refine ⟨hopLe, by rw [decodeRecords_length]; simpa [hNBv.2] using hPos,
    fun hUnion => hU (by rw [← hCode, hUnion]; rfl), hFilt, fun j hj => ?_⟩
  rcases hEnt j hj with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
  refine ⟨h1', h2', h3', h4', h5', h6', h7', ?_, ?_⟩
  · match hOpVal : op.toNat with
    | 0 => simpa [boolOpOfNat, hOpVal] using h8'
    | 1 => simpa [boolOpOfNat, hOpVal] using h8'
    | 2 => simpa [boolOpOfNat, hOpVal] using h8'
    | _ + 3 => omega
  · match hOpVal : op.toNat with
    | 0 => simpa [boolOpOfNat, hOpVal] using h9'
    | 1 => simpa [boolOpOfNat, hOpVal] using h9'
    | 2 => simpa [boolOpOfNat, hOpVal] using h9'
    | _ + 3 => omega

/-- 6. Closed `QbeCallSpec` for `brep_check_sheet_topo`. -/
theorem brepCheckSheetTopo_callSpec (nHe : Nat) (nTv nTe nFaces nRings : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_check_sheet_topo"
      (brepCheckSheetTopoAbi nHe nTv nTe nFaces nRings)
      (brepCheckSheetTopoDom nHe nTv nTe nFaces nRings)
      (brepCheckSheetTopoPost nHe nTv nTe nFaces nRings) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_sheet_topo, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepCertCheck_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckSheetTopoDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckSheetTopoDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepCheckSheetTopoAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm1⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hDecSome := hex.2; rw [hg0] at hDecSome; dsimp only at hDecSome
  unfold decodeHalfEdges? at hDecSome
  split at hDecSome
  · rename_i hCond
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    have hL0 : ins[0].length = 48 * nHe := hCond.1
    have hPole : halfEdgesPoleBool nHe ins[0] = true := hCond.2
    have hFit : 48 * nHe ≤ maxNativeArenaBytes := by
      rw [← hL0]; exact arena_len_at_le (by omega) h0lt
    have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
    have hNBv := bv64_toNat_of_nat_le_arena (n := nHe) (by omega)
    let hes := decodeRecords 48 decodeHalfEdge nHe ins[0]
    let s0 : SheetRef :=
      { numTopoVerts := nTv.toNat, numTopoEdges := nTe.toNat
      , numInnerRings := nRings.toNat, halfEdges := hes
      , faces := List.replicate nFaces.toNat dummyFace_cs }
    have hArr : (HalfEdgeArrayAt p0 s0.halfEdges ⋆ (arenaMem restIn ⋆ emp)) m :=
      sep_mono (eq_At_halfEdgeArrayAt nHe p0 ins[0] hL0 (by omega) hPole) hm1
    have hHas : brepPureGprFullEnv.Has "brep_check_sheet_topo" brepCheckSheetTopoSpec :=
      brepPureGprFullEnv_has
        (e := ⟨"brep_check_sheet_topo", [i64, i64, i64, i64, i64, i64], [i64],
          brepCheckSheetTopoSpec, false⟩)
        (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepCertCheckSpecs]) rfl
    refine hHas (p0, nHe.toUInt64.toBitVec, nTv.toBitVec, nTe.toBitVec,
      nFaces.toBitVec, nRings.toBitVec, ()) m _ _ ?_
    refine ⟨s0, arenaMem restIn ⋆ emp,
      by simp [s0, hes, decodeRecords_length, hNBv.2],
      by simp only [s0, hes, decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega,
      rfl, rfl, by simp [s0], rfl, hArr, fun rc hrc hok => ?_⟩
    refine ⟨#[], ArenaReadsOuts.empty, hes,
      by simp [hg0, decodeHalfEdges?, hL0, hPole, hes],
      decodeRecords_length 48 _ nHe _, hrc, fun h1 s hsHe hsTv hsTe hsFac hsRng => ?_⟩
    exact sheetRef_isWatertight_transfer (hok h1) hsHe hsTv hsTe (by simpa [s0] using hsFac) hsRng
  · simp at hDecSome

/-- 7. Closed `QbeCallSpec` for `brep_check_mesh_watertight`. -/
theorem brepCheckMeshWatertight_callSpec (nTris : Nat) (nVerts : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_check_mesh_watertight"
      (brepCheckMeshWatertightAbi nTris nVerts)
      (brepCheckMeshWatertightDom nTris nVerts)
      (brepCheckMeshWatertightPost nTris nVerts) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_mesh_watertight, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepShellExport_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckMeshWatertightDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckMeshWatertightDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h1lt : 1 < ins.size := by
    simp [brepCheckMeshWatertightAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; omega
  obtain ⟨p0, p1, restIn, rfl, rfl, hm0⟩ := arenaUnpack_2_0 h1lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
  have hg1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem h1lt
  have hcond := hex.2; rw [hg0, hg1] at hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hL0 : ins[0].length = 16 * nTris := hcond.1
  have hL1 : ins[1].length = 4 * (3 * nTris) := hcond.2
  have hFit0 : 16 * nTris ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) (by omega)
  have hFit1 : 4 * (3 * nTris) ≤ maxNativeArenaBytes := by
    rw [← hL1]; exact arena_len_at_le (by omega) h1lt
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hNTBv := bv64_toNat_of_nat_le_arena (n := nTris) (by omega)
  have hm1 : (Eq (ins[1].At p1) ⋆ (Eq (ins[0].At p0) ⋆ (arenaMem restIn ⋆ emp))) m := by
    framecalc using hm0
  let tris := decodeRecords 16 decodeTriIdx nTris ins[0]
  let twins := decodeRecords 4 decodeU32Elem (3 * nTris) ins[1]
  have hTrisAt : TriIdxArrayAt p0 tris m := by
    refine ⟨by simp only [tris, decodeRecords_length]; unfold maxNativeArenaBytes at hFit0; omega,
      fun i hi => ?_⟩
    have hiN : i < nTris := by simpa [tris, decodeRecords_length] using hi
    have hEq := decodeRecords_getElem 16 decodeTriIdx nTris ins[0] i hiN
    have hld : ∀ off : Nat, off + 4 ≤ 16 →
        loadVal m i32 (p0 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 off) =
          some (BitVec.ofNat 32 (decodeU32At ((ins[0].drop (16 * i)).take 16) off)) := by
      intro off hoff
      have h1 := loadVal_i32_of_eq_At_off hm0 (by omega) (off := 16 * i + off) (by omega)
      have ha : p0 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 off =
          p0 + BitVec.ofNat 64 (16 * i + off) := by rw [BitVec.add_assoc, bv64_ofNat_add_cs]
      have hs : (((ins[0].drop (16 * i)).take 16).drop off).take 4 =
          (ins[0].drop (16 * i + off)).take 4 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
      rw [ha, decodeU32At_ofNat32, hs]; exact h1
    refine ⟨by simp only [tris, hEq, decodeTriIdx]; exact decodeU32At_lt _ 0,
      by simp only [tris, hEq, decodeTriIdx]; exact decodeU32At_lt _ 4,
      by simp only [tris, hEq, decodeTriIdx]; exact decodeU32At_lt _ 8,
      by simpa [tris, hEq, decodeTriIdx] using hld 0 (by decide),
      by simpa [tris, hEq, decodeTriIdx] using hld 4 (by decide),
      by simpa [tris, hEq, decodeTriIdx] using hld 8 (by decide)⟩
  have hTwinsAt : TwinU32ArrayAt p1 twins m := by
    refine ⟨by simp only [twins, decodeRecords_length]; unfold maxNativeArenaBytes at hFit1; omega,
      fun i hi => ?_⟩
    have hiN : i < 3 * nTris := by simpa [twins, decodeRecords_length] using hi
    have hEq := decodeRecords_getElem 4 decodeU32Elem (3 * nTris) ins[1] i hiN
    have hld := loadVal_i32_of_eq_At_off hm1 (by omega) (off := 4 * i) (by omega)
    exact ⟨by simp only [twins, hEq, decodeU32Elem]; exact decodeU32At_lt _ 0,
      by simpa [twins, hEq, decodeU32Elem, decodeU32At_ofNat32, List.take_take] using hld⟩
  have hHas : brepPureGprFullEnv.Has "brep_check_mesh_watertight" brepCheckMeshWatertightSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_mesh_watertight", [i64, i64, i64, i64], [i64],
        brepCheckMeshWatertightSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepShellExportSpecs]) rfl
  refine hHas (p0, p1, nTris.toUInt64.toBitVec, nVerts.toBitVec, ()) m _ _ ?_
  exact ⟨tris, twins, by simp [tris, decodeRecords_length, hNTBv.1],
    by simp [tris, twins, decodeRecords_length], hTrisAt, hTwinsAt, fun rc hrc hok =>
      ⟨#[], ArenaReadsOuts.empty, tris, twins,
        by simp [hg0, decodeRecordsExact?, hL0, tris],
        by simp [hg1, decodeRecordsExact?, hL1, twins],
        decodeRecords_length 16 _ nTris _, decodeRecords_length 4 _ (3 * nTris) _, hrc, hok⟩⟩

/-- 8. Closed `QbeCallSpec` for `brep_check_export_loops`. -/
theorem brepCheckExportLoops_callSpec (nLoops : Nat) :
    QbeCallSpec brepPureGprFullUnit "brep_check_export_loops"
      (brepCheckExportLoopsAbi nLoops)
      (brepCheckExportLoopsDom nLoops)
      (brepCheckExportLoopsPost nLoops) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_check_export_loops, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepShellExport_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepCheckExportLoopsDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepCheckExportLoopsDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepCheckExportLoopsAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm0⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hL0 : ins[0].length = 16 * nLoops := by have h := hex.2; rw [hg0] at h; simpa using h
  have hFit : 16 * nLoops ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) h0lt
  have hMax64 : maxNativeArenaBytes ≤ 2 ^ 64 := by decide
  have hNLBv := bv64_toNat_of_nat_le_arena (n := nLoops) (by omega)
  let loops := decodeRecords 16 decodeExportLoop nLoops ins[0]
  have hLoopsAt : ExportLoopArrayAt p0 loops m := by
    refine ⟨by simp only [loops, decodeRecords_length]; unfold maxNativeArenaBytes at hFit; omega,
      fun i hi => ?_⟩
    have hiN : i < nLoops := by simpa [loops, decodeRecords_length] using hi
    have hEq := decodeRecords_getElem 16 decodeExportLoop nLoops ins[0] i hiN
    have hld : ∀ off : Nat, off + 4 ≤ 16 →
        loadVal m i32 (p0 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 off) =
          some (BitVec.ofNat 32 (decodeU32At ((ins[0].drop (16 * i)).take 16) off)) := by
      intro off hoff
      have h1 := loadVal_i32_of_eq_At_off hm0 (by omega) (off := 16 * i + off) (by omega)
      have ha : p0 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 off =
          p0 + BitVec.ofNat 64 (16 * i + off) := by rw [BitVec.add_assoc, bv64_ofNat_add_cs]
      have hs : (((ins[0].drop (16 * i)).take 16).drop off).take 4 =
          (ins[0].drop (16 * i + off)).take 4 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
      rw [ha, decodeU32At_ofNat32, hs]; exact h1
    refine ⟨by simp only [loops, hEq, decodeExportLoop]; exact decodeU32At_lt _ 0,
      by simp only [loops, hEq, decodeExportLoop]; exact decodeU32At_lt _ 4,
      by simp only [loops, hEq, decodeExportLoop]; exact decodeU32At_lt _ 8,
      by simp only [loops, hEq, decodeExportLoop]; exact decodeU32At_lt _ 12,
      by simpa [loops, hEq, decodeExportLoop] using hld 0 (by decide),
      by simpa [loops, hEq, decodeExportLoop] using hld 4 (by decide),
      by simpa [loops, hEq, decodeExportLoop] using hld 8 (by decide),
      by simpa [loops, hEq, decodeExportLoop] using hld 12 (by decide)⟩
  have hHas : brepPureGprFullEnv.Has "brep_check_export_loops" brepCheckExportLoopsSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_check_export_loops", [i64, i64], [i64], brepCheckExportLoopsSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepShellExportSpecs]) rfl
  refine hHas (p0, nLoops.toUInt64.toBitVec, ()) m _ _ ?_
  exact ⟨loops, by simp [loops, decodeRecords_length, hNLBv.1], hLoopsAt, fun rc hrc hok =>
    ⟨#[], ArenaReadsOuts.empty, loops, by simp [hg0, decodeRecordsExact?, hL0, loops],
      decodeRecords_length 16 _ nLoops _, hrc, hok⟩⟩

/-- 9. Closed `QbeCallSpec` for `brep_toponame_map_check_sorted`. -/
theorem brepTopoNameMapCheckSorted_callSpec (n : Nat) :
    QbeCallSpec brepPureGprFullUnit "brep_toponame_map_check_sorted"
      (brepTopoNameMapCheckSortedAbi n)
      (brepTopoNameMapCheckSortedDom n)
      (brepTopoNameMapCheckSortedPost n) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_toponame_map_check_sorted, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepTopoName_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepTopoNameMapCheckSortedDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepTopoNameMapCheckSortedDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h0lt : 0 < ins.size := by
    simp [brepTopoNameMapCheckSortedAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; exact hwf.1
  obtain ⟨p0, restIn, rfl, rfl, hm0⟩ := arenaUnpack_1_0 h0lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
  have hL0 : ins[0].length = 32 * n := by have h := hex.2; rw [hg0] at h; simpa using h
  have hFit : 32 * n ≤ maxNativeArenaBytes := by rw [← hL0]; exact arena_len_at_le (by omega) h0lt
  have hNBv := bv64_toNat_of_nat_le_arena (n := n) (by omega)
  have hHas : brepPureGprFullEnv.Has "brep_toponame_map_check_sorted"
      brepTopoNameMapCheckSortedSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_toponame_map_check_sorted", [i64, i64], [i64],
        brepTopoNameMapCheckSortedSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepTopoNameSpecs]) rfl
  refine hHas (p0, n.toUInt64.toBitVec, ()) m _ _ ?_
  exact ⟨decodeRecords 32 decodeTopoName n ins[0], by simp [decodeRecords_length, hNBv.1],
    topoNameArrayAt_of_eq_At hm0 hL0 hFit, fun rc hrc hok =>
      ⟨#[], ArenaReadsOuts.empty, decodeRecords 32 decodeTopoName n ins[0],
        by simp [hg0, decodeRecordsExact?, hL0], decodeRecords_length 32 _ n _, hrc, hok⟩⟩

/-- 10. Closed `QbeCallSpec` for `brep_toponame_bsearch` (TNP-immune O(log n) lookup). -/
theorem brepTopoNameBsearch_callSpec (n : Nat) :
    QbeCallSpec brepPureGprFullUnit "brep_toponame_bsearch"
      (brepTopoNameBsearchAbi n)
      (brepTopoNameBsearchDom n)
      (brepTopoNameBsearchPost n) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_toponame_bsearch, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepTopoName_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepTopoNameBsearchDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepTopoNameBsearchDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hsum := arena_sum_le_of_dom hex.1
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h1lt : 1 < ins.size := by
    simp [brepTopoNameBsearchAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; omega
  obtain ⟨p0, p1, restIn, rfl, rfl, hm0⟩ := arenaUnpack_2_0 h1lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
  have hg1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem h1lt
  have hcond := hex.2; rw [hg0, hg1] at hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hL0 : ins[0].length = 32 * n := hcond.1.1
  have hL1 : ins[1].length = 32 := hcond.1.2
  have hSorted : TopoMapSorted (decodeRecords 32 decodeTopoName n ins[0]) :=
    topoMapSorted_of_bool _ hcond.2
  have hFit : 32 * n ≤ maxNativeArenaBytes := by
    rw [← hL0]; exact arena_len_at_le (by omega) (by omega)
  have hNBv := bv64_toNat_of_nat_le_arena (n := n) (by omega)
  have hm1 : (Eq (ins[1].At p1) ⋆ (Eq (ins[0].At p0) ⋆ (arenaMem restIn ⋆ emp))) m := by
    framecalc using hm0
  have hHas : brepPureGprFullEnv.Has "brep_toponame_bsearch" brepTopoNameBsearchSpec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_toponame_bsearch", [i64, i64, i64], [i64], brepTopoNameBsearchSpec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepTopoNameSpecs]) rfl
  refine hHas (p0, n.toUInt64.toBitVec, p1, ()) m _ _ ?_
  refine ⟨decodeRecords 32 decodeTopoName n ins[0], decodeTopoName ins[1],
    by simp [decodeRecords_length, hNBv.1],
    topoNameArrayAt_of_eq_At hm0 hL0 hFit, topoNameAt_of_eq_At hm1 hL1, hSorted,
    fun idx hIdxLe hHit hMiss => ?_⟩
  have hIdxLt64 : idx < 2 ^ 64 := by
    rw [decodeRecords_length] at hIdxLe; unfold maxNativeArenaBytes at hFit; omega
  have hIdxToNat : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIdxLt64]
  exact ⟨#[], ArenaReadsOuts.empty, decodeRecords 32 decodeTopoName n ins[0],
    decodeTopoName ins[1], by simp [hg0, decodeRecordsExact?, hL0],
    by simp [hg1, decodeTopoName?, hL1], decodeRecords_length 32 _ n _, hSorted,
    by simpa [hIdxToNat] using hIdxLe,
    fun h => by simpa [hIdxToNat] using hHit (by simpa [hIdxToNat] using h),
    fun h => hMiss (by simpa [hIdxToNat] using h)⟩

/-- 11. Closed `QbeCallSpec` for `brep_toponame_check_lineage` (empty-output `n_c = 0` domain). -/
theorem brepTopoNameCheckLineage_callSpec (nFmap : Nat) (featId : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_toponame_check_lineage"
      (brepTopoNameCheckLineageAbi nFmap featId)
      (brepTopoNameCheckLineageDom nFmap featId)
      (brepTopoNameCheckLineagePost nFmap featId) := by
  refine ⟨brep_toponame_check_lineage.body, ?_, rfl, ?_, ?_⟩
  · change brep_toponame_check_lineage ∈ brepPureGprFullMod.fns
    simp [brepPureGprFullMod, brepPureGprFull_fns, brepCertStage1_fns, brepTopoName_fns]
  · intro ins hdom
    unfold brepTopoNameCheckLineageDom at hdom
    exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    unfold brepTopoNameCheckLineageDom at hdom
    have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
    have hsum := arena_sum_le_of_dom hex.1
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have h1lt : 1 < ins.size := by
      simp [brepTopoNameCheckLineageAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
        NativeAbi.wellFormed] at hwf; omega
    obtain ⟨p0, p1, restIn, rfl, rfl, hm0⟩ := arenaUnpack_2_0 h1lt hin hscr hm
    have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
    have hg1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem h1lt
    have hcond := hex.2; rw [hg0, hg1] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hL0 : ins[0].length = 48 := hcond.1.1
    have hNc0 : decodeU64At ins[0] 40 = 0#64 := hcond.1.2
    have hL1 : ins[1].length = 32 * nFmap := hcond.2
    have hFit : 32 * nFmap ≤ maxNativeArenaBytes := by
      rw [← hL1]; exact arena_len_at_le (by omega) h1lt
    have hNFBv := bv64_toNat_of_nat_le_arena (n := nFmap) (by omega)
    have hm' : (Eq (ins[0].At p0) ⋆ Eq (ins[1].At p1) ⋆ (arenaMem restIn ⋆ emp)) m := by
      framecalc using hm0
    have hwp := brep_toponame_check_lineage_emptyC_wp brepPureGprFullEnv
      (featId := featId.toBitVec) hL0 hNc0 hL1 hFit hm'
    simp only [nativeArgs, brepTopoNameCheckLineageAbi, NativeAbi.ofBufArgs, ofBufArgsList,
      NativeAbi.ofArgs, evalNativeArg, List.toList_toArray, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hNFBv.1]
    refine wp_mono (fun rets _ ⟨hrc, hok⟩ => ?_) (fun _ _ _ _ h => h) _ m hwp
    refine ⟨#[], ArenaReadsOuts.empty, (decodeU64At ins[0] 24).toNat,
      (decodeU64At ins[0] 32).toNat, decodeRecords 32 decodeFaceMapEntry nFmap ins[1],
      by simp [hg0, decodeTopoLineageCounts?, hL0, hNc0],
      by simp [hg1, decodeRecordsExact?, hL1], decodeRecords_length 32 _ nFmap _, hrc,
      fun h1 namesA namesB => ?_⟩
    obtain ⟨hPos, hFeat32, hAll0⟩ := hok h1
    have hFilt0 : ((decodeRecords 32 decodeFaceMapEntry nFmap ins[1]).filter
        fun e => e.kept == 1).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hk0 := (hAll0 i hi).1; simp [hk0]
    refine ⟨hPos, hFeat32, by simpa using hFilt0, fun i hi => ?_,
      fun j _ hj _ _ hkj => absurd hkj (by have := (hAll0 j hj).1; omega)⟩
    have ⟨hk0, hsh1⟩ := hAll0 i hi
    exact ⟨by omega, hsh1, fun h => absurd h (by omega)⟩

/-- 12. Closed `QbeCallSpec` for `brep_f64_ulp_within_2(aBits, bBits)`. -/
theorem brepF64UlpWithin2_callSpec (aBits bBits : UInt64) :
    QbeCallSpec brepPureGprFullUnit "brep_f64_ulp_within_2"
      (brepF64UlpWithin2Abi aBits bBits)
      (brepF64UlpWithin2Dom aBits bBits)
      (brepF64UlpWithin2Post aBits bBits) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_f64_ulp_within_2, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepPureGprFullEnv.Has "brep_f64_ulp_within_2" brepF64UlpWithin2Spec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_f64_ulp_within_2", [i64, i64], [i64], brepF64UlpWithin2Spec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs]) rfl
  exact hHas (aBits.toBitVec, bBits.toBitVec, ()) m _ _ ⟨#[], ArenaReadsOuts.empty, rfl⟩

/-- 13. Closed `QbeCallSpec` for `brep_ivbox3_overlaps(a, b)` certifying `SetDisjoint3`. -/
theorem brepIvbox3Overlaps_callSpec :
    QbeCallSpec brepPureGprFullUnit "brep_ivbox3_overlaps"
      brepIvbox3OverlapsAbi brepIvbox3OverlapsDom brepIvbox3OverlapsPost := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_ivbox3_overlaps, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepTier0_fns], rfl⟩,
     rfl, fun ins hdom => by
        unfold brepIvbox3OverlapsDom at hdom
        exact (Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)).1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  unfold brepIvbox3OverlapsDom at hdom
  have hex := Bool.and_eq_true _ _ |>.mp (NativeAbi.extra_of_guardDom hdom)
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  have h1lt : 1 < ins.size := by
    simp [brepIvbox3OverlapsAbi, NativeAbi.ofBufArgs, ofBufArgsList, NativeAbi.ofArgs,
      NativeAbi.wellFormed] at hwf; omega
  obtain ⟨p0, p1, restIn, rfl, rfl, hm0⟩ := arenaUnpack_2_0 h1lt hin hscr hm
  have hg0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem (by omega)
  have hg1 : ins[1]? = some ins[1] := Array.getElem?_eq_getElem h1lt
  have hcond := hex.2; rw [hg0, hg1] at hcond
  cases hda : decodeIvBox3? ins[0] with
  | none => simp [hda] at hcond
  | some bA =>
    cases hdb : decodeIvBox3? ins[1] with
    | none => simp [hda, hdb] at hcond
    | some bB =>
      have hBoxes1 : (IvBox3At p0 bA ⋆ (IvBox3At p1 bB ⋆ (arenaMem restIn ⋆ emp))) m :=
        sep_mono (fun _ h => decodeIvBox3_sound hda p0 h)
          (sep_mono_r (fun _ => sep_mono (fun _ h => decodeIvBox3_sound hdb p1 h)) hm0)
      have hBoxes : (IvBox3At p0 bA ⋆ IvBox3At p1 bB ⋆ (arenaMem restIn ⋆ emp)) m := by
        framecalc using hBoxes1
      have hHas : brepPureGprFullEnv.Has "brep_ivbox3_overlaps" brepIvBox3OverlapsSpec :=
        brepPureGprFullEnv_has
          (e := ⟨"brep_ivbox3_overlaps", [i64, i64], [i64], brepIvBox3OverlapsSpec, false⟩)
          (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepTier0Specs]) rfl
      exact hHas (p0, p1, ()) m _ _ ⟨bA, bB, arenaMem restIn ⋆ emp, hBoxes,
        fun rc hrc hdisj =>
          ⟨#[], ArenaReadsOuts.empty, bA, bB, by simp [hg0, hda], by simp [hg1, hdb], hrc, hdisj⟩⟩

/-- 14. Closed `QbeCallSpec` for `brep_orient2d_i128(ax, ay, bx, by, cx, cy)`. -/
theorem brepOrient2dI128_callSpec (ax ay bx by_ cx cy : UInt64)
    (hbx : (bx.toBitVec.toInt - ax.toBitVec.toInt).natAbs < 2 ^ 61)
    (hby : (by_.toBitVec.toInt - ay.toBitVec.toInt).natAbs < 2 ^ 61)
    (hcx : (cx.toBitVec.toInt - ax.toBitVec.toInt).natAbs < 2 ^ 61)
    (hcy : (cy.toBitVec.toInt - ay.toBitVec.toInt).natAbs < 2 ^ 61) :
    QbeCallSpec brepPureGprFullUnit "brep_orient2d_i128"
      (brepOrient2dI128Abi ax ay bx by_ cx cy)
      (brepOrient2dI128Dom ax ay bx by_ cx cy)
      (brepOrient2dI128Post ax ay bx by_ cx cy) := by
  refine QbeCallSpec.ofIn
    ⟨⟨brep_orient2d_i128, by
        simp [brepPureGprFullUnit, brepPureGprFullMod, brepPureGprFull_fns,
          brepCertStage1_fns, brepTier0_fns], rfl⟩,
     rfl, fun _ h => h, ?_⟩
  intro ins _ inBufs scrBufs _ _ _ _ m _
  have hHas : brepPureGprFullEnv.Has "brep_orient2d_i128" brepOrient2dI128Spec :=
    brepPureGprFullEnv_has
      (e := ⟨"brep_orient2d_i128", [i64, i64, i64, i64, i64, i64], [i64],
        brepOrient2dI128Spec, false⟩)
      (by simp [brepPureGprFullSpecs, brepCertStage1Specs, brepTier0Specs]) rfl
  exact hHas (ax.toBitVec, ay.toBitVec, bx.toBitVec, by_.toBitVec, cx.toBitVec, cy.toBitVec, ())
    m _ _ ⟨hbx, hby, hcx, hcy, ⟨#[], ArenaReadsOuts.empty, rfl⟩⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 brepCheckRegopBit_callSpec
#assert_std3 brepCheckBvhCoverTree_callSpec
#assert_std3 brepCheckDisjointSheetMap_callSpec
#assert_std3 brepCheckRaySamplesAll_callSpec
#assert_std3 brepCheckUvFaceCover_callSpec
#assert_std3 brepCheckSheetTopo_callSpec
#assert_std3 brepCheckMeshWatertight_callSpec
#assert_std3 brepCheckExportLoops_callSpec
#assert_std3 brepTopoNameMapCheckSorted_callSpec
#assert_std3 brepTopoNameBsearch_callSpec
#assert_std3 brepTopoNameCheckLineage_callSpec
#assert_std3 brepF64UlpWithin2_callSpec
#assert_std3 brepIvbox3Overlaps_callSpec
#assert_std3 brepOrient2dI128_callSpec

end

end LeanQbe.T.Examples.BRep.Proofs
