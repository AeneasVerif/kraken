/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.Tier0

/-!
# Arch-Free `Spec.XFree` Contracts for Sheet Topology & Zero-Bignum Disjoint Certifier
  (`BRep/Spec/CertCheck.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `3` pure-GPR dual-arch
proof-carrying checker functions in `BRep/Src/CertCheck.lean`:
* `brep_check_sheet_topo`: returning `BREP_OK (1)` unconditionally certifies
  `SheetRef.IsWatertight s`!
* `brep_check_disjoint_item`: returning `BREP_OK (1)` unconditionally certifies that BVH node
  `it.node_a` and BVH node `it.node_b` have disjoint point sets in `ℝ³` (via `PRUNE_AABB`,
  `PRUNE_IMPLICIT_A`, or `PRUNE_IMPLICIT_B`, zero bignums)!
* `brep_check_disjoint_items_all`: returning `BREP_OK (1)` certifies disjointness for every
  witness item in `wit->items[0..wit->n_items)`!

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Heap Predicates (`HalfEdgeAt`, `BvhNodeAt`, `DisjointItemAt`, `BvhPairViewAt`) -/

/-- 48-byte `BrepHalfEdge` struct at `p` denoting `h : HalfEdgeRef`. -/
@[expose] public def HalfEdgeAt (p : BitVec 64) (h : HalfEdgeRef) : Mem 64 → Prop :=
  fun m => ∃ pad : BitVec 32,
    h.srcVert < 2 ^ 32 ∧ h.dstVert < 2 ^ 32 ∧ h.geomVertS < 2 ^ 32 ∧ h.geomVertD < 2 ^ 32 ∧
    h.topoEdge < 2 ^ 32 ∧ h.geomCurve < 2 ^ 32 ∧ h.faceIdx < 2 ^ 32 ∧
    h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧ h.prev < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 h.srcVert, BitVec.ofNat 32 h.dstVert
      , BitVec.ofNat 32 h.geomVertS, BitVec.ofNat 32 h.geomVertD
      , BitVec.ofNat 32 h.topoEdge, BitVec.ofNat 32 h.geomCurve
      , BitVec.ofNat 32 h.faceIdx, BitVec.ofNat 32 h.twin
      , BitVec.ofNat 32 h.next, BitVec.ofNat 32 h.prev
      , if h.isPoleEdge then 1#32 else 0#32, pad ]) m

/-- Contiguous array of 48-byte `BrepHalfEdge` structs starting at `p`. -/
@[expose] public def HalfEdgeArrayAt (p : BitVec 64) : List HalfEdgeRef → Mem 64 → Prop
  | [] => emp
  | h :: hs => HalfEdgeAt p h ⋆ HalfEdgeArrayAt (p + 48#64) hs

/-- Raw 48-byte `BrepIvBox3` at `p` without assuming `b.Wf` (validated at runtime!). -/
@[expose] public def IvBox3RawAt (p : BitVec 64) (b : IvBox3Keys) : Mem 64 → Prop :=
  array64 p [b.xmin_k, b.xmax_k, b.ymin_k, b.ymax_k, b.zmin_k, b.zmax_k]

/-- Logical descriptor of one 64-byte `BrepBvhNode`. -/
public structure BvhNodeModel where
  bbox         : IvBox3Keys
  leftOrFirst  : Nat
  rightOrCnt   : Nat
  flags        : BitVec 32
  pointSet     : Set3

/-- 64-byte `BrepBvhNode` at `p` whose `bbox` soundly encloses `nod.pointSet` (when finite and
ordered) and whose leaf surface proxy matches `surfs` when `(flags &&& 1) ≠ 0 ∧ rightOrCnt = 1`. -/
@[expose] public def BvhNodeAt (p : BitVec 64) (nod : BvhNodeModel)
    (surfs : List (Pt3 → CReal)) : Mem 64 → Prop :=
  fun m => ∃ pad : BitVec 32,
    nod.leftOrFirst < 2 ^ 32 ∧ nod.rightOrCnt < 2 ^ 32 ∧
    (∀ pt : Pt3, nod.pointSet pt → InBox3 pt nod.bbox.toBox3Rat) ∧
    ((nod.flags &&& 1#32) ≠ 0#32 → nod.rightOrCnt = 1 → nod.leftOrFirst < surfs.length →
      ∀ pt : Pt3, nod.pointSet pt →
        (surfs.getD nod.leftOrFirst (fun _ => (0 : CReal))) pt = (0 : CReal)) ∧
    (IvBox3RawAt p nod.bbox ⋆
     cell (t := i32) (p + 48#64) (BitVec.ofNat 32 nod.leftOrFirst) ⋆
     cell (t := i32) (p + 52#64) (BitVec.ofNat 32 nod.rightOrCnt) ⋆
     cell (t := i32) (p + 56#64) nod.flags ⋆
     cell (t := i32) (p + 60#64) pad) m

@[expose] public def BvhNodeArrayAt (p : BitVec 64) (surfs : List (Pt3 → CReal)) :
    List BvhNodeModel → Mem 64 → Prop
  | [] => emp
  | n :: ns => BvhNodeAt p n surfs ⋆ BvhNodeArrayAt (p + 64#64) surfs ns

@[expose] public def SurfProxyArrayAt (p : BitVec 64) : List (Pt3 → CReal) → Mem 64 → Prop
  | [] => emp
  | f :: fs => SurfProxyAt p f ⋆ SurfProxyArrayAt (p + 224#64) fs

/-- Logical descriptor of one 40-byte `BrepDisjointItem`. -/
public structure DisjointItemModel where
  nodeA  : Nat
  nodeB  : Nat
  reason : BitVec 32
  meta32 : BitVec 32
  sepNx  : BitVec 64
  sepNy  : BitVec 64
  sepNz  : BitVec 64

@[expose] public def DisjointItemAt (p : BitVec 64) (it : DisjointItemModel) : Mem 64 → Prop :=
  fun m =>
    it.nodeA < 2 ^ 32 ∧ it.nodeB < 2 ^ 32 ∧
    (cell (t := i32) p (BitVec.ofNat 32 it.nodeA) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 it.nodeB) ⋆
     cell (t := i32) (p + 8#64) it.reason ⋆
     cell (t := i32) (p + 12#64) it.meta32 ⋆
     cell64 (p + 16#64) it.sepNx ⋆
     cell64 (p + 24#64) it.sepNy ⋆
     cell64 (p + 32#64) it.sepNz) m

@[expose] public def DisjointItemArrayAt (p : BitVec 64) : List DisjointItemModel → Mem 64 → Prop
  | [] => emp
  | it :: rest => DisjointItemAt p it ⋆ DisjointItemArrayAt (p + 40#64) rest

/-- 48-byte `BrepBvhPairView` owning read-only views of BVH A, BVH B, and surface proxy arrays. -/
@[expose] public def BvhPairViewAt (p : BitVec 64)
    (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal)) : Mem 64 → Prop :=
  fun m => ∃ (pa pb sa sb : BitVec 64),
    nodesA.length < 2 ^ 56 ∧ nodesB.length < 2 ^ 56 ∧
    surfsA.length < 2 ^ 56 ∧ surfsB.length < 2 ^ 56 ∧
    (cell64 p pa ⋆ cell64 (p + 8#64) pb ⋆
     cell64 (p + 16#64) sa ⋆ cell64 (p + 24#64) sb ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 nodesA.length) ⋆
     cell64 (p + 40#64) (BitVec.ofNat 64 nodesB.length) ⋆
     BvhNodeArrayAt pa surfsA nodesA ⋆
     BvhNodeArrayAt pb surfsB nodesB ⋆
     SurfProxyArrayAt sa surfsA ⋆
     SurfProxyArrayAt sb surfsB) m

/-! ## 2. Proof-Carrying Checker Contracts (`1`–`3`) -/

/-- `brep_check_sheet_topo(he, n_he, n_tv, n_te, n_faces, n_rings) -> {1, 6}`:
returning `1#64` (`BREP_OK`) unconditionally certifies `s.IsWatertight` (including
`n_he ≤ 0x1FFFFFFF`, `is_pole ≤ 1`, `he[nxt].src_gv = he[i].dst_gv`, and per-edge strict
degree-2 `topo_edge` manifoldness)! -/
@[expose] public def brepCheckSheetTopoSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hePtr, nHe, nTv, nTe, nFaces, nRings, ()) m Q _ =>
    ∃ (s : SheetRef) (R : Mem 64 → Prop),
      s.halfEdges.length = nHe.toNat ∧ s.halfEdges.length < 2 ^ 56 ∧
      s.numTopoVerts = nTv.toNat ∧ s.numTopoEdges = nTe.toNat ∧
      s.faces.length = nFaces.toNat ∧ s.numInnerRings = nRings.toNat ∧
      (HalfEdgeArrayAt hePtr s.halfEdges ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → s.IsWatertight) →
        Q (rc, ()) m

/-- `brep_check_disjoint_item(view, it, n_surfs_a, n_surfs_b, scr) -> {1, 6}`:
returning `1#64` (`BREP_OK`) unconditionally certifies finite ordered boxes AND
`SetDisjoint3 nodA.pointSet nodB.pointSet`! -/
@[expose] public def brepCheckDisjointItemSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (viewPtr, itPtr, nSurfsA, nSurfsB, scrPtr, ()) m Q _ =>
    ∃ (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal))
      (it : DisjointItemModel) (R : Mem 64 → Prop),
      surfsA.length = nSurfsA.toNat ∧ surfsB.length = nSurfsB.toNat ∧
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
            (nodesA[it.nodeA]'ha).bbox.Wf ∧ (nodesB[it.nodeB]'hb).bbox.Wf ∧
            SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) →
        (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
         DisjointItemAt itPtr it ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_check_disjoint_items_all(view, wit, n_surfs_a, n_surfs_b, scr) -> {1, 6}`:
returning `1#64` (`BREP_OK`) certifies every leaf item in `wit->items` is strictly disjoint
in `ℝ³` (with non-empty, non-null `wit->items`)! -/
@[expose] public def brepCheckDisjointItemsAllSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (viewPtr, witPtr, nSurfsA, nSurfsB, scrPtr, ()) m Q _ =>
    ∃ (nodesA nodesB : List BvhNodeModel) (surfsA surfsB : List (Pt3 → CReal))
      (items : List DisjointItemModel) (mode itemsPtr nRays raysPtr mapPtr g0 g1 : BitVec 64)
      (R : Mem 64 → Prop),
      surfsA.length = nSurfsA.toNat ∧ surfsB.length = nSurfsB.toNat ∧
      items.length < 2 ^ 56 ∧
      (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
       cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
       cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
       cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
       cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆
       DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          items ≠ [] ∧ itemsPtr ≠ 0#64 ∧
          ∀ it ∈ items,
            ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
              (nodesA[it.nodeA]'ha).bbox.Wf ∧ (nodesB[it.nodeB]'hb).bbox.Wf ∧
              SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet) →
        (BvhPairViewAt viewPtr nodesA nodesB surfsA surfsB ⋆
         cell64 witPtr mode ⋆ cell64 (witPtr + 8#64) (BitVec.ofNat 64 items.length) ⋆
         cell64 (witPtr + 16#64) itemsPtr ⋆ cell64 (witPtr + 24#64) nRays ⋆
         cell64 (witPtr + 32#64) raysPtr ⋆ cell64 (witPtr + 40#64) mapPtr ⋆
         cell64 (witPtr + 48#64) g0 ⋆ cell64 (witPtr + 56#64) g1 ⋆
         DisjointItemArrayAt itemsPtr items ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def brepCertCheckSpecs : List SpecEntry :=
  [ { name := "brep_check_sheet_topo", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepCheckSheetTopoSpec }
  , { name := "brep_check_disjoint_item", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepCheckDisjointItemSpec }
  , { name := "brep_check_disjoint_items_all", as := [i64, i64, i64, i64, i64],
      rs := [i64], spec := brepCheckDisjointItemsAllSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
