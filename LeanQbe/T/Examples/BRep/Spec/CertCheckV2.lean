/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Examples.BRep.Spec.CertCheck

/-!
# Arch-Free `Spec.XFree` Contracts for Stage 2a 5-Part Proof-Carrying Boolean Verifier
  (`BRep/Spec/CertCheckV2.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `5` pure-GPR dual-arch
verifiers in `BRep/Src/CertCheckV2.lean`:
* `brep_check_regop_bit`: exact `RegOp` Boolean truth table.
* `brep_check_bvh_cover_tree`: lifts leaf disjointness (`brep_check_disjoint_items_all`) to global
  `SetDisjoint3 (nodesA[0].pointSet) (nodesB[0].pointSet)` (`GeomBoundary A ∩ GeomBoundary B = ∅`)!
* `brep_check_disjoint_sheet_map`: Cond3 disjoint-boundary sheet bijection & cavity
  orientation flip.
* `brep_check_ray_samples_all`: Cond5 generic transverse ray-parity & zero infinity-winding check.
* `brep_check_uv_face_cover`: Cond2 + Cond3 dual-partition sub-face bijection, UV loop/hole &
  non-crossing check.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Pure Logical Predicates & Heap Models -/

/-- Exact Boolean membership truth table for `RegOp` (`0=UNION`, `1=INTER`, `2=DIFF`). -/
@[expose] public def regOpBitBool (op : Nat) (inA inB : Bool) : Bool :=
  match op with
  | 0 => inA || inB
  | 1 => inA && inB
  | _ => inA && !inB

/-- Every internal BVH node's point set is covered by the union of its two children's point sets. -/
@[expose] public def BvhTreeCoverWf (nodes : List BvhNodeModel) : Prop :=
  ∀ (k : Nat) (hk : k < nodes.length),
    let n := nodes[k]'hk
    (n.flags &&& 1#32) = 0#32 →
    ∃ (hl : n.leftOrFirst < nodes.length) (hr : n.rightOrCnt < nodes.length),
      ∀ pt : Pt3, n.pointSet pt →
        (nodes[n.leftOrFirst]'hl).pointSet pt ∨ (nodes[n.rightOrCnt]'hr).pointSet pt

/-- Logical descriptor of one 32-byte `BrepBvhCoverStep`. -/
public structure BvhCoverStepModel where
  kind   : BitVec 32
  nodeA  : Nat
  nodeB  : Nat
  child0 : Nat
  child1 : Nat
  pad0   : BitVec 32
  pad1   : BitVec 64

@[expose] public def BvhCoverStepAt (p : BitVec 64) (s : BvhCoverStepModel) : Mem 64 → Prop :=
  fun m =>
    s.nodeA < 2 ^ 32 ∧ s.nodeB < 2 ^ 32 ∧ s.child0 < 2 ^ 32 ∧ s.child1 < 2 ^ 32 ∧
    (cell (t := i32) p s.kind ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.nodeA) ⋆
     cell (t := i32) (p + 8#64) (BitVec.ofNat 32 s.nodeB) ⋆
     cell (t := i32) (p + 12#64) (BitVec.ofNat 32 s.child0) ⋆
     cell (t := i32) (p + 16#64) (BitVec.ofNat 32 s.child1) ⋆
     cell (t := i32) (p + 20#64) s.pad0 ⋆
     cell64 (p + 24#64) s.pad1) m

@[expose] public def BvhCoverStepArrayAt (p : BitVec 64) : List BvhCoverStepModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => BvhCoverStepAt p s ⋆ BvhCoverStepArrayAt (p + 32#64) rest

/-- Logical descriptor of one 32-byte `BrepSheetMapEntry`. -/
public structure SheetMapEntryModel where
  originShell : Nat
  originSheet : Nat
  inOther     : Nat
  kept        : Nat
  outSheet    : Nat
  flipOrient  : Nat
  rayInA      : Nat
  rayInC      : Nat

@[expose] public def SheetMapEntryAt (p : BitVec 64) (e : SheetMapEntryModel) : Mem 64 → Prop :=
  fun m =>
    e.originShell < 2 ^ 32 ∧ e.originSheet < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outSheet < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.rayInA < 2 ^ 32 ∧ e.rayInC < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 e.originShell, BitVec.ofNat 32 e.originSheet
      , BitVec.ofNat 32 e.inOther, BitVec.ofNat 32 e.kept
      , BitVec.ofNat 32 e.outSheet, BitVec.ofNat 32 e.flipOrient
      , BitVec.ofNat 32 e.rayInA, BitVec.ofNat 32 e.rayInC ]) m

@[expose] public def SheetMapArrayAt (p : BitVec 64) : List SheetMapEntryModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => SheetMapEntryAt p e ⋆ SheetMapArrayAt (p + 32#64) rest

/-- Logical descriptor of one 32-byte `BrepRaySample`. -/
public structure RaySampleModel where
  inA        : Nat
  inB        : Nat
  inC        : Nat
  transverse : Nat
  infWindA   : Nat
  infWindB   : Nat
  infWindC   : Nat
  cellId     : Nat

@[expose] public def RaySampleAt (p : BitVec 64) (s : RaySampleModel) : Mem 64 → Prop :=
  fun m =>
    s.inA < 2 ^ 32 ∧ s.inB < 2 ^ 32 ∧ s.inC < 2 ^ 32 ∧ s.transverse < 2 ^ 32 ∧
    s.infWindA < 2 ^ 32 ∧ s.infWindB < 2 ^ 32 ∧ s.infWindC < 2 ^ 32 ∧ s.cellId < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 s.inA, BitVec.ofNat 32 s.inB
      , BitVec.ofNat 32 s.inC, BitVec.ofNat 32 s.transverse
      , BitVec.ofNat 32 s.infWindA, BitVec.ofNat 32 s.infWindB
      , BitVec.ofNat 32 s.infWindC, BitVec.ofNat 32 s.cellId ]) m

@[expose] public def RaySampleArrayAt (p : BitVec 64) : List RaySampleModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => RaySampleAt p s ⋆ RaySampleArrayAt (p + 32#64) rest

/-- Logical descriptor of one 32-byte `BrepFaceMapEntry`. -/
public structure FaceMapEntryModel where
  originShell : Nat
  originFace  : Nat
  inOther     : Nat
  kept        : Nat
  outFace     : Nat
  flipOrient  : Nat
  uvLoopsOk   : Nat
  noCrossOk   : Nat

@[expose] public def FaceMapEntryAt (p : BitVec 64) (e : FaceMapEntryModel) : Mem 64 → Prop :=
  fun m =>
    e.originShell < 2 ^ 32 ∧ e.originFace < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outFace < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.uvLoopsOk < 2 ^ 32 ∧ e.noCrossOk < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 e.originShell, BitVec.ofNat 32 e.originFace
      , BitVec.ofNat 32 e.inOther, BitVec.ofNat 32 e.kept
      , BitVec.ofNat 32 e.outFace, BitVec.ofNat 32 e.flipOrient
      , BitVec.ofNat 32 e.uvLoopsOk, BitVec.ofNat 32 e.noCrossOk ]) m

@[expose] public def FaceMapArrayAt (p : BitVec 64) : List FaceMapEntryModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest

/-! ## 2. Stage 2a Proof-Carrying Verifier Contracts (`1`–`5`) -/

@[expose] public def brepCheckRegopBitSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, inA, inB, inC, ()) m Q _ =>
    ∀ rc : BitVec 64,
      (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔
        op.toNat ≤ 2 ∧ inA.toNat ≤ 1 ∧ inB.toNat ≤ 1 ∧ inC.toNat ≤ 1 ∧
        decide (inC.toNat = 1) =
          regOpBitBool op.toNat (decide (inA.toNat = 1)) (decide (inB.toNat = 1))) →
      Q (rc, ()) m

@[expose] public def brepCheckBvhCoverTreeSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (viewPtr, itemsPtr, nItems, stepsPtr, nSteps, ()) m Q _ =>
    ∃ (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal))
      (items : List DisjointItemModel) (steps : List BvhCoverStepModel) (R : Mem 64 → Prop),
      BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
      items.length = nItems.toNat ∧ items.length < 2 ^ 56 ∧
      steps.length = nSteps.toNat ∧ steps.length < 2 ^ 56 ∧
      (∀ it ∈ items,
        ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
          SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) ∧
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemArrayAt itemsPtr items ⋆
       BvhCoverStepArrayAt stepsPtr steps ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
            SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet) →
        Q (rc, ()) m

@[expose] public def brepCheckDisjointSheetMapSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (op, mapPtr, nMap, nSheetsA, nSheetsB, nSheetsC, ()) m Q _ =>
    ∃ (entries : List SheetMapEntryModel) (R : Mem 64 → Prop),
      entries.length = nMap.toNat ∧ entries.length < 2 ^ 56 ∧
      (SheetMapArrayAt mapPtr entries ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          op.toNat ≤ 2 ∧
          0 < nMap.toNat ∧ 0 < nSheetsA.toNat ∧ 0 < nSheetsB.toNat ∧
          (op.toNat = 0 → 0 < nSheetsC.toNat) ∧
          entries.length = nSheetsA.toNat + nSheetsB.toNat ∧
          (entries.filter fun e => e.kept == 1).length = nSheetsC.toNat ∧
          (∃ e ∈ entries, e.inOther = 0) ∧
          ∀ (j : Nat) (hj : j < entries.length),
            let e := entries[j]'hj
            (j < nSheetsA.toNat → e.originShell = 0 ∧ e.originSheet = j) ∧
            (nSheetsA.toNat ≤ j →
              e.originShell = 1 ∧ e.originSheet = j - nSheetsA.toNat) ∧
            e.inOther ≤ 1 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
            e.rayInA ≤ 1 ∧ e.rayInC ≤ 1 ∧
            e.rayInA = (if e.originShell = 0 then 1 else e.inOther) ∧
            decide (e.rayInC = 1) =
              regOpBitBool op.toNat (decide (e.rayInA = 1))
                (decide ((if e.originShell = 0 then e.inOther else 1) = 1)) ∧
            (e.kept = 1 →
              e.outSheet = ((entries.take j).filter fun x => x.kept == 1).length) ∧
            (e.kept = 1 ↔
              match op.toNat with
              | 0 => e.inOther = 0
              | 1 => e.inOther = 1
              | _ => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1) ∧
            (e.flipOrient = 1 ↔ op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)) →
        Q (rc, ()) m

@[expose] public def brepCheckRaySamplesAllSpec : Spec [i64, i64, i64] [i64] :=
  fun (op, samplesPtr, nSamples, ()) m Q _ =>
    ∃ (samples : List RaySampleModel) (R : Mem 64 → Prop),
      samples.length = nSamples.toNat ∧ samples.length < 2 ^ 56 ∧
      (RaySampleArrayAt samplesPtr samples ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          op.toNat ≤ 2 ∧ 0 < nSamples.toNat ∧ samples ≠ [] ∧
          ∀ s ∈ samples,
            s.transverse = 1 ∧ s.infWindA = 0 ∧ s.infWindB = 0 ∧ s.infWindC = 0 ∧
            s.inA ≤ 1 ∧ s.inB ≤ 1 ∧ s.inC ≤ 1 ∧
            decide (s.inC = 1) =
              regOpBitBool op.toNat (decide (s.inA = 1)) (decide (s.inB = 1))) →
        Q (rc, ()) m

@[expose] public def brepCheckUvFaceCoverSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, fmapPtr, nFmap, nFacesC, ()) m Q _ =>
    ∃ (entries : List FaceMapEntryModel) (R : Mem 64 → Prop),
      entries.length = nFmap.toNat ∧ entries.length < 2 ^ 56 ∧
      (FaceMapArrayAt fmapPtr entries ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          op.toNat ≤ 2 ∧ 0 < nFmap.toNat ∧
          (op.toNat = 0 → 0 < nFacesC.toNat) ∧
          (entries.filter fun e => e.kept == 1).length = nFacesC.toNat ∧
          ∀ (j : Nat) (hj : j < entries.length),
            let e := entries[j]'hj
            e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
            e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
            (e.kept = 1 →
              e.outFace = ((entries.take j).filter fun x => x.kept == 1).length) ∧
            (e.kept = 1 ↔
              match op.toNat with
              | 0 => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
              | 1 => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
              | _ => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
                     (e.originShell = 1 ∧ e.inOther = 1)) ∧
            (e.flipOrient = 1 ↔ op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)) →
        Q (rc, ()) m

@[expose] public def brepCertCheckV2Specs : List SpecEntry :=
  [ { name := "brep_check_regop_bit", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepCheckRegopBitSpec }
  , { name := "brep_check_bvh_cover_tree", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepCheckBvhCoverTreeSpec }
  , { name := "brep_check_disjoint_sheet_map", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepCheckDisjointSheetMapSpec }
  , { name := "brep_check_ray_samples_all", as := [i64, i64, i64], rs := [i64],
      spec := brepCheckRaySamplesAllSpec }
  , { name := "brep_check_uv_face_cover", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepCheckUvFaceCoverSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
