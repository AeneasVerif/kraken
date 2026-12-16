/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Phase 5a 3D Polyhedral BSP/Nef Booleans
  (`BRep/Spec/Bsp3D.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `12` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/Bsp3D.lean` (`10` exported public API + `2` internal
helpers `brep_bsp3d_graft_part_b` and `brep_bsp3d_classify_poly_sided`):
1. `brep_bsp3d_eval_plane`: exact overflow-checked plane sign (`-1 / 0 / +1`, or `2` on error).
2. `brep_bsp3d_check_tree_wf`: exact `↔` flat topological-DAG well-formedness (`Bsp3DFlatWf`).
3. `brep_bsp3d_point_in_tree`: exact deterministic point-in-tree classifier matching
   `bspTreeEvalInt (flatToBspTree nodes 0) p` (`0=OUT, 1=IN, 2=ON_BOUNDARY, 6=ERR`).
4. `brep_bsp3d_complement`: exact in-place (`dst = src`) or out-buffer BSP complement
   producing `bsp3dCompNodes nodes`.
5. `brep_bsp3d_prune_inplace`: exact bottom-up plane-coincidence + leaf-pair pruner producing
   `bsp3dPruneNodes nodes` and returning `bsp3dPrunedCount nodes` (or `0` when `n_nodes = 0`).
6. `brep_bsp3d_graft_part_b` (internal) + `brep_bsp3d_boolean_merge`: exact linear-space total
   iterative BSP Boolean producer writing `bsp3dPruneNodes (bsp3dGraftNodes a b op)` and setting
   `out->count = bsp3dPrunedCount ...` (matching `bsp3dMergeNodes a b op` in prefix `0..count-1`).
7. `brep_bsp3d_classify_poly`: exact convex-polygon vs plane classifier matching `classifyPoly`.
8. `brep_bsp3d_check_poly_wf`: exact `↔` polygon well-formedness validator (`Bsp3DPolyWf`).
9. `brep_bsp3d_classify_poly_sided` (internal): upfront `Bsp3DPolyWf`-checked single-sided
   polygon-in-DAG classifier matching `classifyPolySided` (failing closed with `6` on invalid poly).
10. `brep_bsp3d_classify_poly_in_tree`: exact coplanar tie-breaking polygon-in-tree classifier
    matching `classifyPolyInTree` (failing closed with `6` on invalid poly even on 1-node leaves).
11. `brep_bsp3d_filter_faces`: batch boundary face filter with full `rc = 1 ↔ ...` biconditional,
    writing `bsp3dFilterKeptPolys` (with `DIFF` cavity normal flip) + `bsp3dFilterSplitCount`, and
    preserving full `outPtr`/`dstPtr`/`R` ownership on `rc = 5` / `rc = 6`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Separation-Logic Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def bsp3dInI64Range (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 64-byte `BrepBsp3DNode` at `p`. -/
@[expose] public def Bsp3DNodeRoAt (p : BitVec 64) (nd : Bsp3DNodeModel) (m : Mem 64) : Prop :=
  bsp3dInI64Range nd.a ∧ bsp3dInI64Range nd.b ∧
  bsp3dInI64Range nd.c ∧ bsp3dInI64Range nd.d ∧
  nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧
  nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 nd.a) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 nd.b) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 nd.c) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 nd.d) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nd.isLeaf) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nd.solid) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 nd.childNeg) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 nd.childPos)

/-- Contiguous read-only array of `BrepBsp3DNode` records (stride `64`). -/
@[expose] public def Bsp3DNodeRoArrayAt (base : BitVec 64) (nodes : List Bsp3DNodeModel)
    (m : Mem 64) : Prop :=
  nodes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < nodes.length),
    Bsp3DNodeRoAt (base + BitVec.ofNat 64 (64 * i)) (nodes[i]'hi) m

/-- Owned separation-logic 64-byte `BrepBsp3DNode` at `p`. -/
@[expose] public def Bsp3DNodeAt (p : BitVec 64) (nd : Bsp3DNodeModel) : Mem 64 → Prop :=
  fun m =>
    bsp3dInI64Range nd.a ∧ bsp3dInI64Range nd.b ∧
    bsp3dInI64Range nd.c ∧ bsp3dInI64Range nd.d ∧
    nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧
    nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 nd.a, BitVec.ofInt 64 nd.b
      , BitVec.ofInt 64 nd.c, BitVec.ofInt 64 nd.d
      , BitVec.ofNat 64 nd.isLeaf, BitVec.ofNat 64 nd.solid
      , BitVec.ofNat 64 nd.childNeg, BitVec.ofNat 64 nd.childPos ] m

/-- Writable uninitialized 64-byte `BrepBsp3DNode` slot at `p`. -/
@[expose] public def Bsp3DNodeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepBsp3DNode` records starting at `p` (stride `64`). -/
@[expose] public def Bsp3DNodeArrayAt (p : BitVec 64) : List Bsp3DNodeModel → Mem 64 → Prop
  | [] => emp
  | nd :: rest => Bsp3DNodeAt p nd ⋆ Bsp3DNodeArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepBsp3DNode` slots starting at `p` (stride `64`). -/
@[expose] public def Bsp3DNodeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => Bsp3DNodeSlot p ⋆ Bsp3DNodeSlots (p + 64#64) n

/-- Owned 32-byte `BrepBsp3DBuf` header at `p`. -/
@[expose] public def Bsp3DBufAt (p dstPtr : BitVec 64) (cap count pad : Nat) : Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p
      [ dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 pad ] m

/-- Exact read-only layout of one 32-byte `BrepBsp3DVert` at `p`. -/
@[expose] public def Bsp3DVertRoAt (p : BitVec 64) (v : Bsp3DVertModel) (m : Mem 64) : Prop :=
  bsp3dInI64Range v.x ∧ bsp3dInI64Range v.y ∧ bsp3dInI64Range v.z ∧ v.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.pad)

/-- Contiguous read-only array of `BrepBsp3DVert` records (stride `32`). -/
@[expose] public def Bsp3DVertRoArrayAt (base : BitVec 64) (verts : List Bsp3DVertModel)
    (m : Mem 64) : Prop :=
  verts.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < verts.length),
    Bsp3DVertRoAt (base + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m

/-- Exact read-only layout of one 64-byte `BrepBsp3DPoly` at `p`. -/
@[expose] public def Bsp3DPolyRoAt (p : BitVec 64) (poly : Bsp3DPolyModel) (m : Mem 64) : Prop :=
  bsp3dInI64Range poly.a ∧ bsp3dInI64Range poly.b ∧
  bsp3dInI64Range poly.c ∧ bsp3dInI64Range poly.d ∧
  poly.vStart < 2 ^ 64 ∧ poly.vCount < 2 ^ 64 ∧
  poly.srcSolid < 2 ^ 64 ∧ poly.faceId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 poly.a) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 poly.b) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 poly.c) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 poly.d) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 poly.vStart) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 poly.vCount) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 poly.srcSolid) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 poly.faceId)

/-- Contiguous read-only array of `BrepBsp3DPoly` records (stride `64`). -/
@[expose] public def Bsp3DPolyRoArrayAt (base : BitVec 64) (polys : List Bsp3DPolyModel)
    (m : Mem 64) : Prop :=
  polys.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < polys.length),
    Bsp3DPolyRoAt (base + BitVec.ofNat 64 (64 * i)) (polys[i]'hi) m

/-- Owned separation-logic 64-byte `BrepBsp3DPoly` at `p`. -/
@[expose] public def Bsp3DPolyAt (p : BitVec 64) (poly : Bsp3DPolyModel) : Mem 64 → Prop :=
  fun m =>
    bsp3dInI64Range poly.a ∧ bsp3dInI64Range poly.b ∧
    bsp3dInI64Range poly.c ∧ bsp3dInI64Range poly.d ∧
    poly.vStart < 2 ^ 64 ∧ poly.vCount < 2 ^ 64 ∧
    poly.srcSolid < 2 ^ 64 ∧ poly.faceId < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 poly.a, BitVec.ofInt 64 poly.b
      , BitVec.ofInt 64 poly.c, BitVec.ofInt 64 poly.d
      , BitVec.ofNat 64 poly.vStart, BitVec.ofNat 64 poly.vCount
      , BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId ] m

/-- Writable uninitialized 64-byte `BrepBsp3DPoly` slot at `p`. -/
@[expose] public def Bsp3DPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepBsp3DPoly` records starting at `p` (stride `64`). -/
@[expose] public def Bsp3DPolyArrayAt (p : BitVec 64) : List Bsp3DPolyModel → Mem 64 → Prop
  | [] => emp
  | poly :: rest => Bsp3DPolyAt p poly ⋆ Bsp3DPolyArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepBsp3DPoly` slots starting at `p` (stride `64`). -/
@[expose] public def Bsp3DPolySlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => Bsp3DPolySlot p ⋆ Bsp3DPolySlots (p + 64#64) n

/-- Read-only 32-byte `BrepBsp3DPolySet` header pointing to `polys` and `verts`. -/
@[expose] public def Bsp3DPolySetRoAt (p : BitVec 64)
    (polys : List Bsp3DPolyModel) (verts : List Bsp3DVertModel) (m : Mem 64) : Prop :=
  ∃ (polysPtr vertsPtr : BitVec 64),
    loadVal m i64 p = some polysPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 polys.length) ∧
    loadVal m i64 (p + 16#64) = some vertsPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 verts.length) ∧
    Bsp3DPolyRoArrayAt polysPtr polys m ∧
    Bsp3DVertRoArrayAt vertsPtr verts m

/-- Owned 32-byte `BrepBsp3DPolyBuf` header at `p`. -/
@[expose] public def Bsp3DPolyBufAt (p dstPtr : BitVec 64) (cap count splits : Nat) :
    Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ splits < 2 ^ 64 ∧
    array64 p
      [ dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 splits ] m

/-- Unified separation-logic memory invariant for `brep_bsp3d_complement` supporting BOTH
in-place (`dstPtr = srcPtr`) and disjoint out-buffer (`dstPtr ≠ srcPtr`) execution. -/
@[expose] public def Bsp3DCompMem (srcPtr dstPtr : BitVec 64) (nodes : List Bsp3DNodeModel)
    (cap : Nat) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (dstPtr = srcPtr ∧ (Bsp3DNodeArrayAt srcPtr nodes ⋆ R) m) ∨
  ((Bsp3DNodeSlots dstPtr cap ⋆ R) m ∧ ∀ mR, R mR → Bsp3DNodeRoArrayAt srcPtr nodes mR)

/-- Post-state of `brep_bsp3d_complement` matching `Bsp3DCompMem`. -/
@[expose] public def Bsp3DCompPost (srcPtr dstPtr : BitVec 64) (nodes : List Bsp3DNodeModel)
    (cap : Nat) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  (dstPtr = srcPtr ∧ (Bsp3DNodeArrayAt srcPtr (bsp3dCompNodes nodes) ⋆ R) m') ∨
  ((Bsp3DNodeArrayAt dstPtr (bsp3dCompNodes nodes) ⋆
    Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * nodes.length)) (cap - nodes.length) ⋆ R) m')

/-! ## 2. Phase 5a `Bsp3D` `Spec.XFree` Contracts (`12` Functions) -/

/-- 1. `brep_bsp3d_eval_plane(nd, x, y, z) -> {-1, 0, +1, 2}` computes exact `bspIntSign` of
`evalPlaneInt ⟨x, y, z⟩ nd.plane` when plane & point are bounded and non-zero, else `2`. -/
@[expose] public def brepBsp3DEvalPlaneSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ndPtr, xBv, yBv, zBv, ()) m Q _ =>
    ∃ (nd : Bsp3DNodeModel),
      Bsp3DNodeRoAt ndPtr nd m ∧
      ∀ (rc : BitVec 64),
        let p : Pt3Int := ⟨xBv.toInt, yBv.toInt, zBv.toInt⟩
        ((nd.plane.Bounded ∧ p.Bounded) →
          rc = BitVec.ofInt 64 (bspIntSign (evalPlaneInt p nd.plane))) →
        (¬ (nd.plane.Bounded ∧ p.Bounded) → rc = 2#64) →
        Q (rc, ()) m

/-- 2. `brep_bsp3d_check_tree_wf(nodes, n_nodes) -> {1, 6}` certifies `Bsp3DFlatWf nodes`. -/
@[expose] public def brepBsp3DCheckTreeWfSpec : Spec [i64, i64] [i64] :=
  fun (nodesPtr, nBv, ()) m Q _ =>
    ∃ (nodes : List Bsp3DNodeModel),
      nBv = BitVec.ofNat 64 nodes.length ∧
      Bsp3DNodeRoArrayAt nodesPtr nodes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Bsp3DFlatWf nodes) →
        Q (rc, ()) m

/-- 3. `brep_bsp3d_point_in_tree(nodes, n_nodes, x, y, z) -> {0, 1, 2, 6}` returns exact
`bspTreeEvalInt (flatToBspTree nodes 0) ⟨x, y, z⟩` for well-formed trees and bounded points,
failing closed with `6` otherwise. -/
@[expose] public def brepBsp3DPointInTreeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (nodesPtr, nBv, xBv, yBv, zBv, ()) m Q _ =>
    ∃ (nodes : List Bsp3DNodeModel),
      nBv = BitVec.ofNat 64 nodes.length ∧
      Bsp3DNodeRoArrayAt nodesPtr nodes m ∧
      ∀ (rc : BitVec 64),
        let p : Pt3Int := ⟨xBv.toInt, yBv.toInt, zBv.toInt⟩
        ((Bsp3DFlatWf nodes ∧ p.Bounded) →
          rc = BitVec.ofNat 64 (bspTreeEvalInt (flatToBspTree nodes 0) p)) →
        (¬ (Bsp3DFlatWf nodes ∧ p.Bounded) → rc = 6#64) →
        Q (rc, ()) m

/-- 4. `brep_bsp3d_complement(src, n_src, dst, cap) -> {1, 5, 6}` computes exact complement
`bsp3dCompNodes nodes` either in-place (`dst = src`) or into disjoint `dst`. -/
@[expose] public def brepBsp3DComplementSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, nSrcBv, dstPtr, capBv, ()) m Q _ =>
    ∃ (nodes : List Bsp3DNodeModel) (R : Mem 64 → Prop),
      nSrcBv = BitVec.ofNat 64 nodes.length ∧
      nodes.length < 2 ^ 57 ∧
      capBv.toNat < 2 ^ 57 ∧
      Bsp3DCompMem srcPtr dstPtr nodes capBv.toNat R m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Bsp3DFlatWf nodes ∧ nodes.length ≤ capBv.toNat) →
        (rc = 1#64 → Bsp3DCompPost srcPtr dstPtr nodes capBv.toNat R m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 5. `brep_bsp3d_prune_inplace(nodes, n_nodes) -> final_n` performs exact bottom-up
plane-coincidence short-circuiting & identical-leaf collapse on a well-formed flat DAG
(returning `0` without reading memory when `n_nodes = 0`). -/
@[expose] public def brepBsp3DPruneInplaceSpec : Spec [i64, i64] [i64] :=
  fun (nodesPtr, nBv, ()) m Q _ =>
    ∃ (nodes : List Bsp3DNodeModel) (R : Mem 64 → Prop),
      nBv = BitVec.ofNat 64 nodes.length ∧
      (nodes = [] ∨ Bsp3DFlatWf nodes) ∧
      (Bsp3DNodeArrayAt nodesPtr nodes ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (nodes = [] → m' = m) →
        (Bsp3DFlatWf nodes → (Bsp3DNodeArrayAt nodesPtr (bsp3dPruneNodes nodes) ⋆ R) m') →
        Q (if nodes.isEmpty then 0#64 else BitVec.ofNat 64 (bsp3dPrunedCount nodes), ()) m'

/-- 6a. Helper: `brep_bsp3d_graft_part_b(b, n_b, n_a, op, dst) -> 1` copies and shifts
`b[0..n_b-1]` into `dst[n_a..n_a+n_b-1]`, complementing leaves when `op = 2`. -/
@[expose] public def brepBsp3DGraftPartBSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bPtr, nBBv, nABv, opBv, dstPtr, ()) m Q _ =>
    ∃ (b : List Bsp3DNodeModel) (R : Mem 64 → Prop),
      nBBv = BitVec.ofNat 64 b.length ∧
      Bsp3DFlatWf b ∧
      nABv.toNat + b.length ≤ bsp3dMaxCount ∧
      opBv.toNat ≤ 2 ∧
      (Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * nABv.toNat)) b.length ⋆ R) m ∧
      (∀ mR, R mR → Bsp3DNodeRoArrayAt bPtr b mR) ∧
      ∀ (m' : Mem 64),
        (Bsp3DNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * nABv.toNat))
          (b.map (bsp3dShiftNodeB nABv.toNat opBv.toNat)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 6. `brep_bsp3d_boolean_merge(a, n_a, b, n_b, op, out) -> {1, 5, 6}` performs total
linear-space `O(|A|+|B|)` DAG grafting + bottom-up pruning into `out->nodes`, setting
`out->count = bsp3dPrunedCount (bsp3dGraftNodes a b op)` (prefix `bsp3dMergeNodes a b op`). -/
@[expose] public def brepBsp3DBooleanMergeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aPtr, nABv, bPtr, nBBv, opBv, outPtr, ()) m Q _ =>
    ∃ (a b : List Bsp3DNodeModel) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nABv = BitVec.ofNat 64 a.length ∧
      nBBv = BitVec.ofNat 64 b.length ∧
      a.length < 2 ^ 57 ∧ b.length < 2 ^ 57 ∧ cap < 2 ^ 57 ∧
      (Bsp3DBufAt outPtr dstPtr cap count0 pad ⋆ Bsp3DNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → Bsp3DNodeRoArrayAt aPtr a mR ∧ Bsp3DNodeRoArrayAt bPtr b mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          opBv.toNat ≤ 2 ∧ Bsp3DFlatWf a ∧ Bsp3DFlatWf b ∧
          a.length + b.length ≤ bsp3dMaxCount ∧ a.length + b.length ≤ cap) →
        (rc = 1#64 →
          let pruned := bsp3dPruneNodes (bsp3dGraftNodes a b opBv.toNat)
          let finalN := bsp3dPrunedCount (bsp3dGraftNodes a b opBv.toNat)
          (Bsp3DBufAt outPtr dstPtr cap finalN pad ⋆
           Bsp3DNodeArrayAt dstPtr pruned ⋆
           Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (a.length + b.length)))
             (cap - (a.length + b.length)) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 7. `brep_bsp3d_classify_poly(poly, verts, n_verts, plane_nd) -> {0, 1, 2, 3, 4, 6}`
classifies a convex 3D integer polygon against `plane_nd` matching `classifyPoly`. -/
@[expose] public def brepBsp3DClassifyPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (polyPtr, vertsPtr, nVertsBv, planePtr, ()) m Q _ =>
    ∃ (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel) (plNd : Bsp3DNodeModel),
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      Bsp3DPolyRoAt polyPtr poly m ∧
      Bsp3DVertRoArrayAt vertsPtr verts m ∧
      Bsp3DNodeRoAt planePtr plNd m ∧
      ∀ (rc : BitVec 64),
        ((Bsp3DPolyWf verts poly ∧ plNd.plane.Bounded) →
          rc = BitVec.ofNat 64 (classifyPoly poly verts plNd.plane).toNat) →
        (¬ (Bsp3DPolyWf verts poly ∧ plNd.plane.Bounded) → rc = 6#64) →
        Q (rc, ()) m

/-- 7b. `brep_bsp3d_check_poly_wf(poly, verts, n_verts) -> {1, 6}` validates `Bsp3DPolyWf`
(`n_verts <= max`, `v_count >= 3`, `v_start + v_count <= n_verts`, non-zero bounded plane,
and all vertices within `[-2^18, 2^18]`). -/
@[expose] public def brepBsp3DCheckPolyWfSpec : Spec [i64, i64, i64] [i64] :=
  fun (polyPtr, vertsPtr, nVertsBv, ()) m Q _ =>
    ∃ (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel),
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      Bsp3DPolyRoAt polyPtr poly m ∧
      Bsp3DVertRoArrayAt vertsPtr verts m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Bsp3DPolyWf verts poly) →
        Q (rc, ()) m

/-- 8. `brep_bsp3d_classify_poly_sided(poly, verts, n_verts, tree, n_nodes, probe_sign)`
validates `Bsp3DPolyWf` upfront (returning `6` on invalid polygons even for 1-node leaf trees)
and returns exact `classifyPolySided poly verts tree probeSign` on a well-formed flat DAG. -/
@[expose] public def brepBsp3DClassifyPolySidedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (polyPtr, vertsPtr, nVertsBv, treePtr, nNodesBv, probeBv, ()) m Q _ =>
    ∃ (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel),
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      nNodesBv = BitVec.ofNat 64 tree.length ∧
      Bsp3DFlatWf tree ∧
      Bsp3DPolyRoAt polyPtr poly m ∧
      Bsp3DVertRoArrayAt vertsPtr verts m ∧
      Bsp3DNodeRoArrayAt treePtr tree m ∧
      ∀ (rc : BitVec 64),
        (Bsp3DPolyWf verts poly →
          rc = BitVec.ofNat 64 (classifyPolySided poly verts tree probeBv.toNat)) →
        (¬ Bsp3DPolyWf verts poly → rc = 6#64) →
        Q (rc, ()) m

/-- 9. `brep_bsp3d_classify_poly_in_tree(poly, verts, n_verts, tree, n_nodes, op)` returns exact
`classifyPolyInTree poly verts tree op` (`0=DISCARD, 1=KEEP, 2=SPLIT_NEEDED, 6=ERR`), failing
closed with `6` whenever `op > 2`, `srcSolid > 1`, `¬ Bsp3DFlatWf tree`, or `¬ Bsp3DPolyWf`. -/
@[expose] public def brepBsp3DClassifyPolyInTreeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (polyPtr, vertsPtr, nVertsBv, treePtr, nNodesBv, opBv, ()) m Q _ =>
    ∃ (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel),
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      nNodesBv = BitVec.ofNat 64 tree.length ∧
      Bsp3DPolyRoAt polyPtr poly m ∧
      Bsp3DVertRoArrayAt vertsPtr verts m ∧
      Bsp3DNodeRoArrayAt treePtr tree m ∧
      ∀ (rc : BitVec 64),
        ((opBv.toNat ≤ 2 ∧ poly.srcSolid ≤ 1 ∧ Bsp3DFlatWf tree ∧ Bsp3DPolyWf verts poly) →
          rc = BitVec.ofNat 64 (classifyPolyInTree poly verts tree opBv.toNat)) →
        (¬ (opBv.toNat ≤ 2 ∧ poly.srcSolid ≤ 1 ∧ Bsp3DFlatWf tree ∧ Bsp3DPolyWf verts poly) →
          rc = 6#64) →
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 6#64) →
        Q (rc, ()) m

/-- 10. `brep_bsp3d_filter_faces(src, tree, n_nodes, op, out) -> {1, 5, 6}` batch-filters faces
against `tree` with full `rc = 1 ↔ ...` biconditional, writing `bsp3dFilterKeptPolys` (with
`DIFF` cavity normal flip) + `out->count` / `out->splits`, and preserving `outPtr`/`dstPtr`/`R`
ownership on `rc = 5` and `rc = 6`. -/
@[expose] public def brepBsp3DFilterFacesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, treePtr, nNodesBv, opBv, outPtr, ()) m Q _ =>
    ∃ (polys : List Bsp3DPolyModel) (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel)
      (dstPtr : BitVec 64) (cap count0 splits0 : Nat) (R : Mem 64 → Prop),
      nNodesBv = BitVec.ofNat 64 tree.length ∧
      cap < 2 ^ 57 ∧
      (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ Bsp3DPolySlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → Bsp3DPolySetRoAt srcPtr polys verts mR ∧ Bsp3DNodeRoArrayAt treePtr tree mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          opBv.toNat ≤ 2 ∧ Bsp3DFlatWf tree ∧
          polys.length ≤ bsp3dMaxCount ∧ verts.length ≤ bsp3dMaxCount ∧
          (∀ p ∈ polys, p.srcSolid ≤ 1 ∧ Bsp3DPolyWf verts p ∧
            classifyPolyInTree p verts tree opBv.toNat ≠ 6) ∧
          (bsp3dFilterKeptPolys polys verts tree opBv.toNat).length ≤ cap) →
        (rc = 1#64 →
          let kept := bsp3dFilterKeptPolys polys verts tree opBv.toNat
          let nSplits := bsp3dFilterSplitCount polys verts tree opBv.toNat
          (Bsp3DPolyBufAt outPtr dstPtr cap kept.length nSplits ⋆
           Bsp3DPolyArrayAt dstPtr kept ⋆
           Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * kept.length))
             (cap - kept.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
           Bsp3DPolySlots dstPtr cap ⋆ R) m') →
        (¬ (opBv.toNat ≤ 2 ∧ Bsp3DFlatWf tree ∧
            polys.length ≤ bsp3dMaxCount ∧ verts.length ≤ bsp3dMaxCount) →
          rc = 6#64 ∧ m' = m) →
        Q (rc, ()) m'

@[expose] public def brepBsp3DSpecs : List SpecEntry :=
  [ { name := "brep_bsp3d_eval_plane", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DEvalPlaneSpec }
  , { name := "brep_bsp3d_check_tree_wf", as := [i64, i64], rs := [i64],
      spec := brepBsp3DCheckTreeWfSpec }
  , { name := "brep_bsp3d_point_in_tree", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DPointInTreeSpec }
  , { name := "brep_bsp3d_complement", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DComplementSpec }
  , { name := "brep_bsp3d_prune_inplace", as := [i64, i64], rs := [i64],
      spec := brepBsp3DPruneInplaceSpec }
  , { name := "brep_bsp3d_graft_part_b", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DGraftPartBSpec }
  , { name := "brep_bsp3d_boolean_merge", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DBooleanMergeSpec }
  , { name := "brep_bsp3d_classify_poly", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DClassifyPolySpec }
  , { name := "brep_bsp3d_check_poly_wf", as := [i64, i64, i64], rs := [i64],
      spec := brepBsp3DCheckPolyWfSpec }
  , { name := "brep_bsp3d_classify_poly_sided", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DClassifyPolySidedSpec }
  , { name := "brep_bsp3d_classify_poly_in_tree", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DClassifyPolyInTreeSpec }
  , { name := "brep_bsp3d_filter_faces", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBsp3DFilterFacesSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
