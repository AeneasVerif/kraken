/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.PolyBoolTotal

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Track T1 Total Polyhedral Booleans
  (`BRep/Spec/PolyBoolTotal.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `16` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/PolyBoolTotal.lean`:
1. `brep_pbt_bi_cmp_mag`, `brep_pbt_bi_cmp`, `brep_pbt_bi_add_sub`, `brep_pbt_bi_mul`
   (arbitrary-precision base-`2^32` signed limb engine in monotonic `BrepPbtArena`).
2. `brep_pbt_eval_plane_hom`, `brep_pbt_plane_dot_sgn`, `brep_pbt_hom_pt_eq`,
   `brep_pbt_hom_edge_isect`, `brep_pbt_copy_pt`, `brep_pbt_sh_split_poly_hom`
   (exact homogeneous `ℚ³` evaluation, intersection, and total Sutherland-Hodgman splitting).
3. `brep_pbt_check_bsp_wf`, `brep_pbt_filter_poly_in_bsp`
   (total iterative worklist homogeneous BSP face filtering with ZERO `SPLIT_NEEDED`).
4. `brep_pbt_cancel_coplanar_seams`, `brep_pbt_dihedral_lt`, `brep_pbt_pair_pinch_edge`,
   `brep_pbt_extract_cellular_shells`
   (coplanar seam cancellation, non-manifold edge-pinch dihedral twin pairing, and cellular
    watertight multi-shell extraction).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Read-Only & Owned Separation-Logic Heap Predicates -/

/-- Committed-in-arena validity of a `PbtNumModel` inside `st`. -/
@[expose] public def PbtNumInArena (st : PbtArenaState) (n : PbtNumModel) : Prop :=
  n.off + n.len ≤ st.len ∧ PbtNumWf st.limbs n

/-- Committed-in-arena validity of all 4 components of a `PbtHomPtModel` (note: `W > 0` checked
by `PbtHomPtValidInArena`). -/
@[expose] public def PbtHomPtInArena (st : PbtArenaState) (p : PbtHomPtModel) : Prop :=
  PbtNumInArena st p.x ∧ PbtNumInArena st p.y ∧ PbtNumInArena st p.z ∧ PbtNumInArena st p.w

/-- Committed-in-arena validity of a `PbtHomPtModel` with strictly positive denominator `W > 0`. -/
@[expose] public def PbtHomPtValidInArena (st : PbtArenaState) (p : PbtHomPtModel) : Prop :=
  PbtHomPtInArena st p ∧ 0 < p.w.len ∧ p.w.neg = 0

/-- Committed-in-arena validity of all 4 coefficients of a `PbtHomPlaneModel`. -/
@[expose] public def PbtHomPlaneInArena (st : PbtArenaState) (pl : PbtHomPlaneModel) : Prop :=
  PbtNumInArena st pl.a ∧ PbtNumInArena st pl.b ∧
  PbtNumInArena st pl.c ∧ PbtNumInArena st pl.d

/-- Committed-in-arena validity of a non-degenerate `PbtHomPlaneModel`. -/
@[expose] public def PbtHomPlaneValidInArena (st : PbtArenaState) (pl : PbtHomPlaneModel) : Prop :=
  PbtHomPlaneInArena st pl ∧ (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)

/-- Committed-in-arena validity of a `PbtPinchHeModel`. -/
@[expose] public def PbtPinchHeInArena (st : PbtArenaState) (it : PbtPinchHeModel) : Prop :=
  PbtNumInArena st it.wu ∧ PbtNumInArena st it.wv

/-- Read-only contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def PbtU64RoArrayAt (base : BitVec 64) (xs : List Nat) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 60 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    xs[i]'hi < 2 ^ 64 ∧ loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) =
      some (BitVec.ofNat 64 (xs[i]'hi))

/-- Owned contiguous `u64` array starting at `base` (stride `8`). -/
@[expose] public def PbtU64ArrayAt (base : BitVec 64) (xs : List Nat) : Mem 64 → Prop :=
  fun m =>
    (∀ x ∈ xs, x < 2 ^ 64) ∧
    array64 base (xs.map (BitVec.ofNat 64)) m

/-- Owned writable array of `n` uninitialized `u64` slots starting at `base`. -/
@[expose] public def PbtU64Slots (base : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = n ∧ array64 base ws m

/-- Read-only 32-byte `BrepPbtNum` at `p`. -/
@[expose] public def PbtNumRoAt (p : BitVec 64) (n : PbtNumModel) (m : Mem 64) : Prop :=
  n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 n.off) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 n.len) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 n.neg) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 n.pad)

/-- Owned 32-byte `BrepPbtNum` at `p`. -/
@[expose] public def PbtNumAt (p : BitVec 64) (n : PbtNumModel) : Mem 64 → Prop :=
  fun m =>
    n.off < 2 ^ 64 ∧ n.len < 2 ^ 64 ∧ n.neg < 2 ^ 64 ∧ n.pad < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 n.off, BitVec.ofNat 64 n.len
      , BitVec.ofNat 64 n.neg, BitVec.ofNat 64 n.pad ] m

/-- Writable uninitialized 32-byte `BrepPbtNum` slot at `p`. -/
@[expose] public def PbtNumSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Owned contiguous array of `BrepPbtNum` records starting at `p` (stride `32`). -/
@[expose] public def PbtNumArrayAt (p : BitVec 64) : List PbtNumModel → Mem 64 → Prop
  | [] => emp
  | n :: rest => PbtNumAt p n ⋆ PbtNumArrayAt (p + 32#64) rest

/-- Owned contiguous writable array of `k` `BrepPbtNum` slots starting at `p` (stride `32`). -/
@[expose] public def PbtNumSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | k + 1 => PbtNumSlot p ⋆ PbtNumSlots (p + 32#64) k

/-- Owned `BrepPbtArena` header + limb array (WITHOUT `tmp[0..7]` so `bi_add_sub`/`bi_mul` can
write directly into `&arena->tmp[k]`!). -/
@[expose] public def PbtArenaLimbsAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : PbtArenaState) : Mem 64 → Prop :=
  fun m =>
    st.Wf ∧
    (array64 arenaPtr
      [ limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr ] ⋆
     PbtU64ArrayAt limbsPtr st.limbs) m

/-- Owned `BrepPbtArena` header + limb array + `k` leading scratch `BrepPbtNum` slots
(`tmp[0..k-1]`, leaving `tmp[k..7]` in the caller's frame `R`!). -/
@[expose] public def PbtArenaPrefixAt (arenaPtr limbsPtr tmpPtr : BitVec 64)
    (st : PbtArenaState) (k : Nat) : Mem 64 → Prop :=
  PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlots tmpPtr k

/-- Full owned `BrepPbtArena` including its `8`-slot `tmp[0..7]` scratch array. -/
@[expose] public def PbtArenaAt (arenaPtr : BitVec 64) (st : PbtArenaState) : Mem 64 → Prop :=
  fun m =>
    ∃ (limbsPtr tmpPtr : BitVec 64),
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlots tmpPtr 8) m

/-- Read-only 128-byte `BrepPbtHomPt` at `p`. -/
@[expose] public def PbtHomPtRoAt (p : BitVec 64) (pt : PbtHomPtModel) (m : Mem 64) : Prop :=
  PbtNumRoAt p pt.x m ∧ PbtNumRoAt (p + 32#64) pt.y m ∧
  PbtNumRoAt (p + 64#64) pt.z m ∧ PbtNumRoAt (p + 96#64) pt.w m

/-- Owned 128-byte `BrepPbtHomPt` at `p`. -/
@[expose] public def PbtHomPtAt (p : BitVec 64) (pt : PbtHomPtModel) : Mem 64 → Prop :=
  PbtNumAt p pt.x ⋆ PbtNumAt (p + 32#64) pt.y ⋆
  PbtNumAt (p + 64#64) pt.z ⋆ PbtNumAt (p + 96#64) pt.w

/-- Writable uninitialized 128-byte `BrepPbtHomPt` slot at `p`. -/
@[expose] public def PbtHomPtSlot (p : BitVec 64) : Mem 64 → Prop :=
  PbtNumSlot p ⋆ PbtNumSlot (p + 32#64) ⋆ PbtNumSlot (p + 64#64) ⋆ PbtNumSlot (p + 96#64)

/-- Read-only contiguous array of `BrepPbtHomPt` records (stride `128`). -/
@[expose] public def PbtHomPtRoArrayAt (base : BitVec 64) (pts : List PbtHomPtModel)
    (m : Mem 64) : Prop :=
  pts.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < pts.length),
    PbtHomPtRoAt (base + BitVec.ofNat 64 (128 * i)) (pts[i]'hi) m

/-- Owned contiguous array of `BrepPbtHomPt` records starting at `p` (stride `128`). -/
@[expose] public def PbtHomPtArrayAt (p : BitVec 64) : List PbtHomPtModel → Mem 64 → Prop
  | [] => emp
  | pt :: rest => PbtHomPtAt p pt ⋆ PbtHomPtArrayAt (p + 128#64) rest

/-- Owned contiguous writable array of `k` `BrepPbtHomPt` slots starting at `p` (stride `128`). -/
@[expose] public def PbtHomPtSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | k + 1 => PbtHomPtSlot p ⋆ PbtHomPtSlots (p + 128#64) k

/-- Read-only 128-byte `BrepPbtHomPlane` at `p`. -/
@[expose] public def PbtHomPlaneRoAt (p : BitVec 64) (pl : PbtHomPlaneModel) (m : Mem 64) : Prop :=
  PbtNumRoAt p pl.a m ∧ PbtNumRoAt (p + 32#64) pl.b m ∧
  PbtNumRoAt (p + 64#64) pl.c m ∧ PbtNumRoAt (p + 96#64) pl.d m

/-- Read-only contiguous array of `BrepPbtHomPlane` records (stride `128`). -/
@[expose] public def PbtHomPlaneRoArrayAt (base : BitVec 64) (pls : List PbtHomPlaneModel)
    (m : Mem 64) : Prop :=
  pls.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < pls.length),
    PbtHomPlaneRoAt (base + BitVec.ofNat 64 (128 * i)) (pls[i]'hi) m

/-- Read-only 64-byte `BrepPbtBspNode` at `p`. -/
@[expose] public def PbtBspNodeRoAt (p : BitVec 64) (nd : PbtBspNodeModel) (m : Mem 64) : Prop :=
  nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧ nd.planeId < 2 ^ 64 ∧
  nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
  nd.pad0 < 2 ^ 64 ∧ nd.pad1 < 2 ^ 64 ∧ nd.pad2 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 nd.isLeaf) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nd.solid) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 nd.planeId) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nd.childNeg) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nd.childPos) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nd.pad0) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 nd.pad1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 nd.pad2)

/-- Read-only contiguous array of `BrepPbtBspNode` records (stride `64`). -/
@[expose] public def PbtBspNodeRoArrayAt (base : BitVec 64) (nodes : List PbtBspNodeModel)
    (m : Mem 64) : Prop :=
  nodes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < nodes.length),
    PbtBspNodeRoAt (base + BitVec.ofNat 64 (64 * i)) (nodes[i]'hi) m

/-- Read-only 64-byte `BrepPbtPoly` at `p`. -/
@[expose] public def PbtPolyRoAt (p : BitVec 64) (poly : PbtPolyModel) (m : Mem 64) : Prop :=
  poly.planeId < 2 ^ 64 ∧ poly.vStart < 2 ^ 64 ∧ poly.vCount < 2 ^ 64 ∧
  poly.srcSolid < 2 ^ 64 ∧ poly.faceId < 2 ^ 64 ∧ poly.flipped < 2 ^ 64 ∧
  poly.pad0 < 2 ^ 64 ∧ poly.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 poly.planeId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 poly.vStart) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 poly.vCount) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 poly.srcSolid) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 poly.faceId) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 poly.flipped) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 poly.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 poly.pad1)

/-- Owned 64-byte `BrepPbtPoly` at `p`. -/
@[expose] public def PbtPolyAt (p : BitVec 64) (poly : PbtPolyModel) : Mem 64 → Prop :=
  fun m =>
    poly.planeId < 2 ^ 64 ∧ poly.vStart < 2 ^ 64 ∧ poly.vCount < 2 ^ 64 ∧
    poly.srcSolid < 2 ^ 64 ∧ poly.faceId < 2 ^ 64 ∧ poly.flipped < 2 ^ 64 ∧
    poly.pad0 < 2 ^ 64 ∧ poly.pad1 < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 poly.planeId, BitVec.ofNat 64 poly.vStart
      , BitVec.ofNat 64 poly.vCount, BitVec.ofNat 64 poly.srcSolid
      , BitVec.ofNat 64 poly.faceId, BitVec.ofNat 64 poly.flipped
      , BitVec.ofNat 64 poly.pad0, BitVec.ofNat 64 poly.pad1 ] m

/-- Writable uninitialized 64-byte `BrepPbtPoly` slot at `p`. -/
@[expose] public def PbtPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepPbtPoly` records starting at `p` (stride `64`). -/
@[expose] public def PbtPolyArrayAt (p : BitVec 64) : List PbtPolyModel → Mem 64 → Prop
  | [] => emp
  | poly :: rest => PbtPolyAt p poly ⋆ PbtPolyArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `k` `BrepPbtPoly` slots starting at `p` (stride `64`). -/
@[expose] public def PbtPolySlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | k + 1 => PbtPolySlot p ⋆ PbtPolySlots (p + 64#64) k

/-- Owned 64-byte `BrepPbtWorkItem` at `p`. -/
@[expose] public def PbtWorkItemAt (p : BitVec 64) (w : PbtWorkItemModel) : Mem 64 → Prop :=
  fun m =>
    w.planeId < 2 ^ 64 ∧ w.vStart < 2 ^ 64 ∧ w.vCount < 2 ^ 64 ∧
    w.srcSolid < 2 ^ 64 ∧ w.faceId < 2 ^ 64 ∧ w.flipped < 2 ^ 64 ∧
    w.nodeIdx < 2 ^ 64 ∧ w.stage < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 w.planeId, BitVec.ofNat 64 w.vStart
      , BitVec.ofNat 64 w.vCount, BitVec.ofNat 64 w.srcSolid
      , BitVec.ofNat 64 w.faceId, BitVec.ofNat 64 w.flipped
      , BitVec.ofNat 64 w.nodeIdx, BitVec.ofNat 64 w.stage ] m

/-- Owned contiguous array of `BrepPbtWorkItem` records starting at `p` (stride `64`). -/
@[expose] public def PbtWorkArrayAt (p : BitVec 64) : List PbtWorkItemModel → Mem 64 → Prop
  | [] => emp
  | w :: rest => PbtWorkItemAt p w ⋆ PbtWorkArrayAt (p + 64#64) rest

/-- Owned 64-byte `BrepPbtWorkItem` slot at `p`. -/
@[expose] public def PbtWorkSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous writable array of `k` `BrepPbtWorkItem` slots starting at `p` (stride `64`). -/
@[expose] public def PbtWorkSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | k + 1 => PbtWorkSlot p ⋆ PbtWorkSlots (p + 64#64) k

/-- Owned `BrepPbtCtx` header + arena + growable vertex buffer + eval scratch (WITHOUT `poly_tmp`
so `filter_poly_in_bsp` can pass `&poly_tmp[0..2]` to `sh_split_poly_hom` cleanly!). -/
@[expose] public def PbtCtxSplitAt (ctxPtr polyTmpPtr : BitVec 64) (st : PbtArenaState)
    (verts : List PbtHomPtModel) (vCap evalCap : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (arenaPtr vertsPtr evalPtr : BitVec 64) (pad : Nat),
      verts.length ≤ vCap ∧ vCap ≤ pbtMaxCount ∧ evalCap ≤ pbtMaxCount ∧ pad < 2 ^ 64 ∧
      (∀ v ∈ verts, PbtHomPtInArena st v) ∧
      (array64 ctxPtr
        [ arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap
        , evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad ] ⋆
       PbtArenaAt arenaPtr st ⋆
       PbtHomPtArrayAt vertsPtr verts ⋆
       PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * verts.length)) (vCap - verts.length) ⋆
       PbtNumSlots evalPtr evalCap) m

/-- Full owned `BrepPbtCtx` including its 3-slot `poly_tmp[0..2]` scratch array. -/
@[expose] public def PbtCtxAt (ctxPtr : BitVec 64) (st : PbtArenaState)
    (verts : List PbtHomPtModel) (vCap evalCap : Nat) : Mem 64 → Prop :=
  fun m =>
    ∃ (polyTmpPtr : BitVec 64),
      (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆ PbtPolySlots polyTmpPtr 3) m

/-- Read-only 48-byte `BrepPbtBspView` header + read-only `nodes[]` & `planes[]` (worklist owned
separately so `filter_poly_in_bsp` can mutate `work[]`). -/
@[expose] public def PbtBspViewRoAt (p workPtr : BitVec 64) (workCap : Nat)
    (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel) (m : Mem 64) : Prop :=
  ∃ (nodesPtr planesPtr : BitVec 64),
    workCap ≤ pbtMaxCount ∧
    loadVal m i64 p = some nodesPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nodes.length) ∧
    loadVal m i64 (p + 16#64) = some planesPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 planes.length) ∧
    loadVal m i64 (p + 32#64) = some workPtr ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 workCap) ∧
    PbtBspNodeRoArrayAt nodesPtr nodes m ∧
    PbtHomPlaneRoArrayAt planesPtr planes m

/-- Owned 32-byte `BrepPbtPolyBuf` header at `p`. -/
@[expose] public def PbtPolyBufAt (p dstPtr : BitVec 64) (cap count pad : Nat) : Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p
      [ dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 pad ] m

/-- Owned 32-byte `BrepPbtDirEdge` at `p`. -/
@[expose] public def PbtDirEdgeAt (p : BitVec 64) (e : PbtDirEdgeModel) : Mem 64 → Prop :=
  fun m =>
    e.v0 < 2 ^ 64 ∧ e.v1 < 2 ^ 64 ∧ e.faceId < 2 ^ 64 ∧ e.cancelled < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 e.v0, BitVec.ofNat 64 e.v1
      , BitVec.ofNat 64 e.faceId, BitVec.ofNat 64 e.cancelled ] m

/-- Owned contiguous array of `BrepPbtDirEdge` records starting at `p` (stride `32`). -/
@[expose] public def PbtDirEdgeArrayAt (p : BitVec 64) : List PbtDirEdgeModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => PbtDirEdgeAt p e ⋆ PbtDirEdgeArrayAt (p + 32#64) rest

/-- Read-only 80-byte `BrepPbtPinchHe` at `p`. -/
@[expose] public def PbtPinchHeRoAt (p : BitVec 64) (it : PbtPinchHeModel) (m : Mem 64) : Prop :=
  it.heId < 2 ^ 64 ∧ it.dir < 2 ^ 64 ∧
  PbtNumRoAt p it.wu m ∧ PbtNumRoAt (p + 32#64) it.wv m ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofNat 64 it.heId) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 it.dir)

/-- Read-only contiguous array of `BrepPbtPinchHe` records (stride `80`). -/
@[expose] public def PbtPinchHeRoArrayAt (base : BitVec 64) (items : List PbtPinchHeModel)
    (m : Mem 64) : Prop :=
  items.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < items.length),
    PbtPinchHeRoAt (base + BitVec.ofNat 64 (80 * i)) (items[i]'hi) m

/-- Read-only 64-byte `BrepPbtCellHe` at `p`. -/
@[expose] public def PbtCellHeRoAt (p : BitVec 64) (e : PbtCellHeModel) (m : Mem 64) : Prop :=
  e.faceId < 2 ^ 64 ∧ e.v0 < 2 ^ 64 ∧ e.v1 < 2 ^ 64 ∧
  e.twin < 2 ^ 64 ∧ e.next < 2 ^ 64 ∧ e.prev < 2 ^ 64 ∧
  e.pad0 < 2 ^ 64 ∧ e.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 e.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 e.v0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 e.v1) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 e.twin) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 e.next) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 e.prev) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 e.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 e.pad1)

/-- Read-only contiguous array of `BrepPbtCellHe` records (stride `64`). -/
@[expose] public def PbtCellHeRoArrayAt (base : BitVec 64) (hes : List PbtCellHeModel)
    (m : Mem 64) : Prop :=
  hes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < hes.length),
    PbtCellHeRoAt (base + BitVec.ofNat 64 (64 * i)) (hes[i]'hi) m

/-- Read-only contiguous `i64` array starting at `base` (stride `8`). -/
@[expose] public def PbtI64RoArrayAt (base : BitVec 64) (xs : List Int) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 60 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    -(2 ^ 63 : Int) ≤ xs[i]'hi ∧ xs[i]'hi < 2 ^ 63 ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofInt 64 (xs[i]'hi))

/-- Read-only 32-byte `BrepPbtNestForestView` header + read-only `parent[]`, `depth[]`,
`in_shell[]` arrays. -/
@[expose] public def PbtNestForestViewRoAt (p : BitVec 64) (n : Nat)
    (parent depth inSh : List Nat) (m : Mem 64) : Prop :=
  ∃ (parentPtr depthPtr inShPtr : BitVec 64),
    n < 2 ^ 60 ∧
    parent.length = n ∧ depth.length = n ∧ inSh.length = n ∧
    loadVal m i64 p = some parentPtr ∧
    loadVal m i64 (p + 8#64) = some depthPtr ∧
    loadVal m i64 (p + 16#64) = some inShPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 n) ∧
    PbtU64RoArrayAt parentPtr parent m ∧
    PbtU64RoArrayAt depthPtr depth m ∧
    PbtU64RoArrayAt inShPtr inSh m

/-- Owned 48-byte `BrepPbtNestedBoolOut` at `p`. -/
@[expose] public def PbtNestedBoolOutAt (p : BitVec 64) (o : PbtNestedBoolOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.inSolidA < 2 ^ 64 ∧ o.inSolidB < 2 ^ 64 ∧ o.inResult < 2 ^ 64 ∧
    o.surviveAAtCell < 2 ^ 64 ∧ o.surviveBAtCell < 2 ^ 64 ∧ o.flipBOp < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.inSolidA, BitVec.ofNat 64 o.inSolidB
      , BitVec.ofNat 64 o.inResult, BitVec.ofNat 64 o.surviveAAtCell
      , BitVec.ofNat 64 o.surviveBAtCell, BitVec.ofNat 64 o.flipBOp ] m

/-- Writable uninitialized 48-byte `BrepPbtNestedBoolOut` slot at `p`. -/
@[expose] public def PbtNestedBoolOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 p ws m

/-- Helper: decode a `PbtPolyModel` vertex slice inside `(st, verts)` to `List HomPt3`. -/
@[expose] public def pbtPolyVerts (limbs : List Nat) (verts : List PbtHomPtModel)
    (poly : PbtPolyModel) : List HomPt3 :=
  ((verts.drop poly.vStart).take poly.vCount).map (PbtHomPtModel.toHomPt3 limbs)

/-- Helper: decode a `PbtPolyModel` inside `(st, verts, planes)` to `HomPoly3`. -/
@[expose] public def pbtDecodePoly (limbs : List Nat) (verts : List PbtHomPtModel)
    (planes : List PbtHomPlaneModel) (poly : PbtPolyModel) : HomPoly3 :=
  { plane := (planes.getD poly.planeId default).toHomPlane3 limbs
  , verts := pbtPolyVerts limbs verts poly
  , srcSolid := poly.srcSolid
  , faceId := poly.faceId
  , flipped := decide (poly.flipped % 2 = 1) }

/-- Extract the `PbtPolyModel` fields from a `PbtWorkItemModel`. -/
@[expose] public def pbtWorkToPoly (w : PbtWorkItemModel) : PbtPolyModel :=
  ⟨w.planeId, w.vStart, w.vCount, w.srcSolid, w.faceId, w.flipped, 0, 0⟩

/-- Decode a `PbtWorkItemModel` to a mathematical worklist entry `(HomPoly3, nodeIdx, stage)`. -/
@[expose] public def pbtDecodeWorkItem (limbs : List Nat) (verts : List PbtHomPtModel)
    (planes : List PbtHomPlaneModel) (w : PbtWorkItemModel) : HomPoly3 × Nat × Nat :=
  (pbtDecodePoly limbs verts planes (pbtWorkToPoly w), w.nodeIdx, w.stage)

/-- Validity invariant for a worklist item inside `(st, verts, nodes, planes)`. -/
@[expose] public def PbtWorkItemValid (verts : List PbtHomPtModel) (nodes : List PbtBspNodeModel)
    (planes : List PbtHomPlaneModel) (w : PbtWorkItemModel) : Prop :=
  w.planeId < planes.length ∧
  (let pl := planes.getD w.planeId default; 0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
  3 ≤ w.vCount ∧ w.vStart ≤ verts.length ∧ w.vCount ≤ verts.length - w.vStart ∧
  w.srcSolid ≤ 1 ∧ w.faceId < 2 ^ 64 ∧ w.flipped ≤ 1 ∧
  w.nodeIdx < nodes.length ∧ w.stage ≤ 1 ∧
  ∀ k, k < w.vCount →
    let v := verts.getD (w.vStart + k) default
    0 < v.w.len ∧ v.w.neg = 0

/-! ## 2. Track T1 `PolyBoolTotal` `Spec.XFree` Contracts (`21` Functions) -/

/-- 1. `brep_pbt_bi_cmp_mag(limbs, off_a, len_a, off_b, len_b) -> {-1, 0, +1}` computes exact
unsigned comparison of canonical base-`2^32` limb slices. -/
@[expose] public def brepPbtBiCmpMagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, offABv, lenABv, offBBv, lenBBv, ()) m Q _ =>
    ∃ (limbs : List Nat),
      PbtU64RoArrayAt limbsPtr limbs m ∧
      let na : PbtNumModel := ⟨offABv.toNat, lenABv.toNat, 0, 0⟩
      let nb : PbtNumModel := ⟨offBBv.toNat, lenBBv.toNat, 0, 0⟩
      PbtNumWf limbs na ∧ PbtNumWf limbs nb ∧
      let va := pbtLimbsVal (pbtNumSlice limbs na)
      let vb := pbtLimbsVal (pbtNumSlice limbs nb)
      Q (BitVec.ofInt 64 (pbtIntSign ((va : Int) - (vb : Int))), ()) m

/-- 2. `brep_pbt_bi_cmp(limbs, a, b) -> {-1, 0, +1}` computes exact signed arbitrary-precision
comparison `pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b)`. -/
@[expose] public def brepPbtBiCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (limbsPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (limbs : List Nat) (a b : PbtNumModel),
      PbtU64RoArrayAt limbsPtr limbs m ∧
      PbtNumRoAt aPtr a m ∧ PbtNumRoAt bPtr b m ∧
      PbtNumWf limbs a ∧ PbtNumWf limbs b ∧
      Q (BitVec.ofInt 64 (pbtIntSign (pbtNumVal limbs a - pbtNumVal limbs b)), ()) m

/-- 3a. Internal helper: `brep_pbt_mag_add(arena, hi, lo, rneg, out) -> {1, 5}` computes exact
unsigned magnitude sum `mag(hi) + mag(lo)` with sign `rneg` (`0 < hi.len`, `lo.len ≤ hi.len`). -/
@[expose] public def brepPbtMagAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (hi lo : PbtNumModel) (R : Mem 64 → Prop),
      PbtNumInArena st hi ∧ PbtNumInArena st lo ∧
      0 < hi.len ∧ lo.len ≤ hi.len ∧ rnegBv.toNat ≤ 1 ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt hiPtr hi mR ∧ PbtNumRoAt loPtr lo mR) ∧
      let mag : Nat :=
        pbtLimbsVal (pbtNumSlice st.limbs hi) + pbtLimbsVal (pbtNumSlice st.limbs lo)
      let target : Int := if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : PbtNumModel,
          PbtNumInArena st' res ∧
          pbtNumVal st'.limbs res = target ∧
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 3b. Internal helper: `brep_pbt_mag_sub(arena, hi, lo, rneg, out) -> {1, 5}` computes exact
unsigned magnitude difference `mag(hi) - mag(lo)` with sign `rneg` (`mag(lo) < mag(hi)`). -/
@[expose] public def brepPbtMagSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (hi lo : PbtNumModel) (R : Mem 64 → Prop),
      PbtNumInArena st hi ∧ PbtNumInArena st lo ∧
      0 < hi.len ∧ lo.len ≤ hi.len ∧ rnegBv.toNat ≤ 1 ∧
      pbtLimbsVal (pbtNumSlice st.limbs lo) < pbtLimbsVal (pbtNumSlice st.limbs hi) ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt hiPtr hi mR ∧ PbtNumRoAt loPtr lo mR) ∧
      let mag : Nat :=
        pbtLimbsVal (pbtNumSlice st.limbs hi) - pbtLimbsVal (pbtNumSlice st.limbs lo)
      let target : Int := if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : PbtNumModel,
          PbtNumInArena st' res ∧
          pbtNumVal st'.limbs res = target ∧
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 3. `brep_pbt_bi_add_sub(arena, a, b, flip_b, out) -> {1, 5}` computes exact signed `a ± b`
allocating monotonically in `arena` (writing `PbtNumAt outPtr res` on `BREP_OK = 1`). -/
@[expose] public def brepPbtBiAddSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, flipBv, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (a b : PbtNumModel) (R : Mem 64 → Prop),
      PbtNumInArena st a ∧ PbtNumInArena st b ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      let target : Int :=
        if flipBv.toNat % 2 = 0 then pbtNumVal st.limbs a + pbtNumVal st.limbs b
        else pbtNumVal st.limbs a - pbtNumVal st.limbs b
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : PbtNumModel,
          PbtNumInArena st' res ∧
          pbtNumVal st'.limbs res = target ∧
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 4. `brep_pbt_bi_mul(arena, a, b, out) -> {1, 5}` computes exact signed schoolbook base-`2^32`
product `a * b` allocating monotonically in `arena`. -/
@[expose] public def brepPbtBiMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (a b : PbtNumModel) (R : Mem 64 → Prop),
      PbtNumInArena st a ∧ PbtNumInArena st b ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      let target : Int := pbtNumVal st.limbs a * pbtNumVal st.limbs b
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ res : PbtNumModel,
          PbtNumInArena st' res ∧
          pbtNumVal st'.limbs res = target ∧
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m') →
        (rc = 5#64 →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 5. `brep_pbt_eval_plane_hom(arena, pt, pl, out_val) -> {-1, 0, +1, 2, 3}` computes exact
arbitrary-precision `A*X + B*Y + C*Z + D*W`, returning `2` iff `W ≤ 0` or zero plane normal,
`3` on arena capacity overflow, else exact sign and writing `out_val`. -/
@[expose] public def brepPbtEvalPlaneHomSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, ptPtr, plPtr, outPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (pt : PbtHomPtModel) (pl : PbtHomPlaneModel) (R : Mem 64 → Prop),
      PbtHomPtInArena st pt ∧ PbtHomPlaneInArena st pl ∧
      (PbtArenaAt arenaPtr st ⋆ PbtNumSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtHomPtRoAt ptPtr pt mR ∧ PbtHomPlaneRoAt plPtr pl mR) ∧
      let valid : Prop :=
        (0 < pt.w.len ∧ pt.w.neg = 0) ∧ (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)
      let ev : Int := evalHomPlaneInt (pt.toHomPt3 st.limbs) (pl.toHomPlane3 st.limbs)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc = 2#64 ↔ ¬ valid) →
        (¬ valid → rc = 2#64 ∧ st' = st ∧ m' = m) →
        (valid →
          rc = 3#64 ∨
          (rc = BitVec.ofInt 64 (pbtIntSign ev) ∧
           ∃ res : PbtNumModel,
             PbtNumInArena st' res ∧ pbtNumVal st'.limbs res = ev ∧
             (PbtArenaAt arenaPtr st' ⋆ PbtNumAt outPtr res ⋆ R) m')) →
        (rc = 3#64 → (PbtArenaAt arenaPtr st' ⋆ PbtNumSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 6. `brep_pbt_plane_dot_sgn(arena, p, q) -> {-1, 0, +1, 2, 3}` computes exact arbitrary-precision
normal dot-product sign `pbtIntSign (homPlaneDot p q)`. -/
@[expose] public def brepPbtPlaneDotSgnSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, qPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (p q : PbtHomPlaneModel) (R : Mem 64 → Prop),
      PbtHomPlaneInArena st p ∧ PbtHomPlaneInArena st q ∧
      (PbtArenaAt arenaPtr st ⋆ R) m ∧
      (∀ mR, R mR → PbtHomPlaneRoAt pPtr p mR ∧ PbtHomPlaneRoAt qPtr q mR) ∧
      let valid : Prop :=
        (0 < p.a.len ∨ 0 < p.b.len ∨ 0 < p.c.len) ∧
        (0 < q.a.len ∨ 0 < q.b.len ∨ 0 < q.c.len)
      let dot : Int := homPlaneDot (p.toHomPlane3 st.limbs) (q.toHomPlane3 st.limbs)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc = 2#64 ↔ ¬ valid) →
        (PbtArenaAt arenaPtr st' ⋆ R) m' →
        (¬ valid → rc = 2#64 ∧ m' = m) →
        (valid → rc = 3#64 ∨ rc = BitVec.ofInt 64 (pbtIntSign dot)) →
        Q (rc, ()) m'

/-- 7. `brep_pbt_hom_pt_eq(arena, p, q) -> {0, 1, 5, 6}` checks exact homogeneous `ℚ³` point
equality `homPtEq p q`, failing closed with `6` iff `W_p ≤ 0 ∨ W_q ≤ 0`. -/
@[expose] public def brepPbtHomPtEqSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, qPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (p q : PbtHomPtModel) (R : Mem 64 → Prop),
      PbtHomPtInArena st p ∧ PbtHomPtInArena st q ∧
      (PbtArenaAt arenaPtr st ⋆ R) m ∧
      (∀ mR, R mR → PbtHomPtRoAt pPtr p mR ∧ PbtHomPtRoAt qPtr q mR) ∧
      let valid : Prop :=
        (0 < p.w.len ∧ p.w.neg = 0) ∧ (0 < q.w.len ∧ q.w.neg = 0)
      let eqB : Bool := homPtEq (p.toHomPt3 st.limbs) (q.toHomPt3 st.limbs)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ ¬ valid) →
        (PbtArenaAt arenaPtr st' ⋆ R) m' →
        (¬ valid → rc = 6#64 ∧ m' = m) →
        (valid → rc = 5#64 ∨ rc = if eqB then 1#64 else 0#64) →
        Q (rc, ()) m'

/-- 8. `brep_pbt_hom_edge_isect(arena, p0, p1, e0, e1, out_pt) -> {1, 5, 6}` computes exact
homogeneous straddling-edge intersection `homEdgeIsect p0 p1 e0 e1` (`W* > 0`). -/
@[expose] public def brepPbtHomEdgeIsectSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, p0Ptr, p1Ptr, e0Ptr, e1Ptr, outPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (p0 p1 : PbtHomPtModel) (e0 e1 : PbtNumModel) (R : Mem 64 → Prop),
      PbtHomPtInArena st p0 ∧ PbtHomPtInArena st p1 ∧
      PbtNumInArena st e0 ∧ PbtNumInArena st e1 ∧
      (PbtArenaAt arenaPtr st ⋆ PbtHomPtSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        PbtHomPtRoAt p0Ptr p0 mR ∧ PbtHomPtRoAt p1Ptr p1 mR ∧
        PbtNumRoAt e0Ptr e0 mR ∧ PbtNumRoAt e1Ptr e1 mR) ∧
      let valid : Prop :=
        (0 < p0.w.len ∧ p0.w.neg = 0) ∧ (0 < p1.w.len ∧ p1.w.neg = 0) ∧
        0 < e0.len ∧ 0 < e1.len ∧ e0.neg ≠ e1.neg
      let target : HomPt3 :=
        homEdgeIsect (p0.toHomPt3 st.limbs) (p1.toHomPt3 st.limbs)
          (pbtNumVal st.limbs e0) (pbtNumVal st.limbs e1)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ ¬ valid) →
        (¬ valid → rc = 6#64 ∧ m' = m) →
        (rc = 1#64 → valid ∧ ∃ res : PbtHomPtModel,
          PbtHomPtValidInArena st' res ∧
          res.toHomPt3 st'.limbs = target ∧
          (PbtArenaAt arenaPtr st' ⋆ PbtHomPtAt outPtr res ⋆ R) m') →
        (rc ≠ 1#64 → (PbtArenaAt arenaPtr st' ⋆ PbtHomPtSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 8a. Internal helper: `brep_pbt_bi_gcd_u64(a, b)` computes exact 64-bit unsigned GCD. -/
@[expose] public def brepPbtBiGcdU64Spec : Spec [i64, i64] [i64] :=
  fun (aBv, bBv, ()) m Q _ =>
    Q (BitVec.ofNat 64 (Nat.gcd aBv.toNat bBv.toNat), ()) m

/-- 8b. Internal helper: `brep_pbt_divrem_shl1(limbs, r_off, rlen, bit)` shifts `limbs[r_off..)`
left by 1 bit and inserts `bit ∈ {0, 1}` in place, returning the new canonical `rlen'`. -/
@[expose] public def brepPbtDivremShl1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, rOffBv, rlenBv, bitBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (R : Mem 64 → Prop),
      limbs.length ≤ pbtMaxCount ∧
      bitBv.toNat ≤ 1 ∧
      rOffBv.toNat + rlenBv.toNat < limbs.length ∧
      (∀ k, k < rlenBv.toNat → limbs.getD (rOffBv.toNat + k) 0 < pbtLimbBase) ∧
      (0 < rlenBv.toNat → 0 < limbs.getD (rOffBv.toNat + rlenBv.toNat - 1) 0) ∧
      (PbtU64ArrayAt limbsPtr limbs ⋆ R) m ∧
      ∀ (rlen' : Nat) (limbs' : List Nat) (m' : Mem 64),
        limbs'.length = limbs.length →
        rlen' ≤ rlenBv.toNat + 1 →
        (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + rlen' ≤ i) →
          limbs'.getD i 0 = limbs.getD i 0) →
        (∀ k, k < rlen' → limbs'.getD (rOffBv.toNat + k) 0 < pbtLimbBase) →
        (0 < rlen' → 0 < limbs'.getD (rOffBv.toNat + rlen' - 1) 0) →
        pbtLimbsVal ((limbs'.drop rOffBv.toNat).take rlen') =
          2 * pbtLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) + bitBv.toNat →
        (PbtU64ArrayAt limbsPtr limbs' ⋆ R) m' →
        Q (BitVec.ofNat 64 rlen', ()) m'

/-- 8c. Internal helper: `brep_pbt_divrem_sub_trim(limbs, r_off, rlen, boff, blen)` performs
in-place `r -= b` (when `r ≥ b`) and trims leading zero limbs, returning new canonical `rlen'`. -/
@[expose] public def brepPbtDivremSubTrimSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, rOffBv, rlenBv, bOffBv, bLenBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (R : Mem 64 → Prop),
      limbs.length ≤ pbtMaxCount ∧
      bOffBv.toNat + bLenBv.toNat ≤ rOffBv.toNat ∧
      rOffBv.toNat + rlenBv.toNat ≤ limbs.length ∧
      bLenBv.toNat ≤ rlenBv.toNat ∧
      (∀ k, k < rlenBv.toNat → limbs.getD (rOffBv.toNat + k) 0 < pbtLimbBase) ∧
      (∀ k, k < bLenBv.toNat → limbs.getD (bOffBv.toNat + k) 0 < pbtLimbBase) ∧
      pbtLimbsVal ((limbs.drop bOffBv.toNat).take bLenBv.toNat) ≤
        pbtLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) ∧
      (PbtU64ArrayAt limbsPtr limbs ⋆ R) m ∧
      ∀ (rlen' : Nat) (limbs' : List Nat) (m' : Mem 64),
        limbs'.length = limbs.length →
        rlen' ≤ rlenBv.toNat →
        (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + rlenBv.toNat ≤ i) →
          limbs'.getD i 0 = limbs.getD i 0) →
        (∀ k, k < rlen' → limbs'.getD (rOffBv.toNat + k) 0 < pbtLimbBase) →
        (0 < rlen' → 0 < limbs'.getD (rOffBv.toNat + rlen' - 1) 0) →
        pbtLimbsVal ((limbs'.drop rOffBv.toNat).take rlen') =
          pbtLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) -
          pbtLimbsVal ((limbs.drop bOffBv.toNat).take bLenBv.toNat) →
        (PbtU64ArrayAt limbsPtr limbs' ⋆ R) m' →
        Q (BitVec.ofNat 64 rlen', ()) m'

/-- 8d. Internal helper: `brep_pbt_divrem_core_loop(limbs, a, b, q_off, r_off)` zeroes
`limbs[q_off .. q_off + a.len + b.len]` and runs exact restoring division `|a| = q * |b| + r`. -/
@[expose] public def brepPbtDivremCoreLoopSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (limbsPtr, aPtr, bPtr, qOffBv, rOffBv, ()) m Q _ =>
    ∃ (limbs : List Nat) (a b : PbtNumModel) (R : Mem 64 → Prop),
      limbs.length ≤ pbtMaxCount ∧
      0 < a.len ∧ 0 < b.len ∧
      a.off + a.len ≤ qOffBv.toNat ∧ b.off + b.len ≤ qOffBv.toNat ∧
      rOffBv.toNat = qOffBv.toNat + a.len ∧
      qOffBv.toNat + a.len + b.len + 1 ≤ limbs.length ∧
      PbtNumWf limbs a ∧ PbtNumWf limbs b ∧
      (PbtU64ArrayAt limbsPtr limbs ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      ∀ (rlen : Nat) (limbs' : List Nat) (m' : Mem 64),
        limbs'.length = limbs.length →
        rlen ≤ b.len →
        (∀ i, i < qOffBv.toNat → limbs'.getD i 0 = limbs.getD i 0) →
        (∀ k, k < a.len → limbs'.getD (qOffBv.toNat + k) 0 < pbtLimbBase) →
        (∀ k, k < rlen → limbs'.getD (rOffBv.toNat + k) 0 < pbtLimbBase) →
        (0 < rlen → 0 < limbs'.getD (rOffBv.toNat + rlen - 1) 0) →
        pbtLimbsVal ((limbs'.drop qOffBv.toNat).take a.len) *
            pbtLimbsVal (pbtNumSlice limbs b) +
          pbtLimbsVal ((limbs'.drop rOffBv.toNat).take rlen) =
            pbtLimbsVal (pbtNumSlice limbs a) →
        pbtLimbsVal ((limbs'.drop rOffBv.toNat).take rlen) <
          pbtLimbsVal (pbtNumSlice limbs b) →
        (PbtU64ArrayAt limbsPtr limbs' ⋆ R) m' →
        Q (BitVec.ofNat 64 rlen, ()) m'

/-- 8e. Internal helper: `brep_pbt_bi_divrem_mag(arena, a, b, out_q, out_r) -> {1, 5, 6}` computes
exact unsigned multi-limb division `|a| = q * |b| + r` (`0 ≤ r < |b|`), with **TOTAL CORRECTNESS**:
whenever `0 < b.len` and `pbtDivArenaBound a.len b.len ≤ st.cap - st.len`, ALWAYS returns `1#64`! -/
@[expose] public def brepPbtBiDivremMagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outQPtr, outRPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (a b : PbtNumModel)
      (R : Mem 64 → Prop),
      PbtNumInArena st a ∧ PbtNumInArena st b ∧
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ PbtNumSlot outQPtr ⋆
       PbtNumSlot outRPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      let va := pbtLimbsVal (pbtNumSlice st.limbs a)
      let vb := pbtLimbsVal (pbtNumSlice st.limbs b)
      let hasRoom : Prop :=
        a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
        pbtDivArenaBound a.len b.len ≤ st.cap - st.len
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ b.len = 0) →
        (b.len = 0 → rc = 6#64 ∧ st' = st ∧ m' = m) →
        (0 < b.len → hasRoom → rc = 1#64) →
        (rc = 1#64 → 0 < b.len ∧
          st'.len ≤ st.len + pbtDivArenaBound a.len b.len ∧
          ∃ q r : PbtNumModel,
            PbtNumInArena st' q ∧ PbtNumInArena st' r ∧
            q.neg = 0 ∧ r.neg = 0 ∧
            q.len ≤ a.len ∧ r.len ≤ b.len ∧
            pbtLimbsVal (pbtNumSlice st'.limbs q) = va / vb ∧
            pbtLimbsVal (pbtNumSlice st'.limbs r) = va % vb ∧
            (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
             PbtNumAt outQPtr q ⋆ PbtNumAt outRPtr r ⋆ R) m') →
        (rc ≠ 1#64 →
          (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           PbtNumSlot outQPtr ⋆ PbtNumSlot outRPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 8f. `brep_pbt_bi_divexact(arena, a, b, out_q) -> {1, 5, 6}` computes exact signed division
`a / b` (using only `tmp[0..1]`), with **TOTAL CORRECTNESS**: whenever `0 < b.len`,
`pbtNumVal st.limbs b ∣ pbtNumVal st.limbs a`, and `pbtDivArenaBound a.len b.len ≤ st.cap - st.len`,
ALWAYS returns `1#64`! -/
@[expose] public def brepPbtBiDivexactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outQPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (a b : PbtNumModel)
      (R : Mem 64 → Prop),
      PbtNumInArena st a ∧ PbtNumInArena st b ∧
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆ PbtNumSlot outQPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      let za := pbtNumVal st.limbs a
      let zb := pbtNumVal st.limbs b
      let exactDiv : Prop := 0 < b.len ∧ zb ∣ za
      let hasRoom : Prop :=
        a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
        pbtDivArenaBound a.len b.len ≤ st.cap - st.len
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 6#64 → ¬ exactDiv) →
        (exactDiv → hasRoom → rc = 1#64) →
        (rc = 1#64 → exactDiv ∧
          st'.len ≤ st.len + pbtDivArenaBound a.len b.len ∧
          ∃ q : PbtNumModel,
            PbtNumInArena st' q ∧
            q.len ≤ a.len ∧
            pbtNumVal st'.limbs q * zb = za ∧
            pbtNumVal st'.limbs q = za / zb ∧
            (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 2 ⋆ PbtNumAt outQPtr q ⋆ R) m') →
        (rc ≠ 1#64 →
          (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 2 ⋆ PbtNumSlot outQPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 8g. `brep_pbt_bi_gcd(arena, a, b, out_g) -> {1, 5}` computes exact arbitrary-precision
non-negative Euclidean `gcd(|a|, |b|)` (using only `tmp[0..3]`, ZERO artificial iteration cap!),
with **TOTAL CORRECTNESS**: whenever `a.len, b.len ≤ pbtMaxCount` and
`pbtGcdArenaBound a.len b.len ≤ st.cap - st.len`, ALWAYS returns `1#64`! -/
@[expose] public def brepPbtBiGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, outGPtr, ()) m Q _ =>
    ∃ (limbsPtr tmpPtr : BitVec 64) (st : PbtArenaState) (a b : PbtNumModel)
      (R : Mem 64 → Prop),
      PbtNumInArena st a ∧ PbtNumInArena st b ∧
      (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ PbtNumSlot outGPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtNumRoAt aPtr a mR ∧ PbtNumRoAt bPtr b mR) ∧
      let ga : Nat := Nat.gcd (pbtLimbsVal (pbtNumSlice st.limbs a))
                              (pbtLimbsVal (pbtNumSlice st.limbs b))
      let hasRoom : Prop :=
        a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
        pbtGcdArenaBound a.len b.len ≤ st.cap - st.len
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64) →
        st'.Wf → st.Extends st' →
        (hasRoom → rc = 1#64) →
        (rc = 1#64 →
          st'.len ≤ st.len + pbtGcdArenaBound a.len b.len ∧
          ∃ g : PbtNumModel,
            PbtNumInArena st' g ∧ g.neg = 0 ∧
            g.len ≤ max a.len b.len ∧
            pbtLimbsVal (pbtNumSlice st'.limbs g) = ga ∧
            pbtNumVal st'.limbs g = (ga : Int) ∧
            (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumAt outGPtr g ⋆ R) m') →
        (rc = 5#64 →
          (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 4 ⋆ PbtNumSlot outGPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- 8h. `brep_pbt_reduce_hom_pt(arena, pt) -> {1, 5, 6}` divides `(X, Y, Z, W)` in place by
`g = gcd(W, |X|, |Y|, |Z|) > 0`, with **TOTAL CORRECTNESS**:
* `rc = 6#64 ↔ ¬ (0 < pt.w.len ∧ pt.w.neg = 0)` (`m' = m` on invalid input),
* whenever `0 < pt.w.len ∧ pt.w.neg = 0` and `pbtReduceHomPtArenaBound maxL ≤ st.cap - st.len`,
  ALWAYS returns `1#64` and yields `res.toHomPt3 st'.limbs = pbtReduceHomPt (pt.toHomPt3 st.limbs)`
  with `pbtHomPtGcd = 1`! -/
@[expose] public def brepPbtReduceHomPtSpec : Spec [i64, i64] [i64] :=
  fun (arenaPtr, ptPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (pt : PbtHomPtModel) (R : Mem 64 → Prop),
      PbtHomPtInArena st pt ∧
      (PbtArenaAt arenaPtr st ⋆ PbtHomPtAt ptPtr pt ⋆ R) m ∧
      let valid : Prop := 0 < pt.w.len ∧ pt.w.neg = 0
      let maxL : Nat := max (max pt.x.len pt.y.len) (max pt.z.len pt.w.len)
      let hasRoom : Prop :=
        maxL ≤ pbtMaxCount ∧ pbtReduceHomPtArenaBound maxL ≤ st.cap - st.len
      let target : HomPt3 := pbtReduceHomPt (pt.toHomPt3 st.limbs)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ ¬ valid) →
        (¬ valid → rc = 6#64 ∧ st' = st ∧ m' = m) →
        (valid → hasRoom → rc = 1#64) →
        (rc = 1#64 → valid ∧
          st'.len ≤ st.len + pbtReduceHomPtArenaBound maxL ∧
          ∃ res : PbtHomPtModel,
            PbtHomPtValidInArena st' res ∧
            res.toHomPt3 st'.limbs = target ∧
            (PbtArenaAt arenaPtr st' ⋆ PbtHomPtAt ptPtr res ⋆ R) m') →
        (rc ≠ 1#64 →
          (PbtArenaAt arenaPtr st' ⋆ PbtHomPtAt ptPtr pt ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. `brep_pbt_copy_pt(dst, src) -> 1`: 16-word `BrepPbtHomPt` copy helper. -/
@[expose] public def brepPbtCopyPtSpec : Spec [i64, i64] [i64] :=
  fun (dstPtr, srcPtr, ()) m Q _ =>
    ∃ (pt : PbtHomPtModel) (R : Mem 64 → Prop),
      (PbtHomPtSlot dstPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtHomPtRoAt srcPtr pt mR) ∧
      ∀ (m' : Mem 64), (PbtHomPtAt dstPtr pt ⋆ R) m' → Q (1#64, ()) m'

/-- 9b. Internal helper: `brep_pbt_sh_emit_side(ctx, in_poly, target_neg, cur_v)` emits one
half-space side (`target_neg = 1` for back `≤ 0`, `0` for front `≥ 0`) into `ctx->verts[cur_v..]`,
returning `new_cur_v ≤ vCap` or `pbtMaxCount + 1` on capacity overflow. -/
@[expose] public def brepPbtShEmitSideSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, inPolyPtr, targetNegBv, curVBv, ()) m Q _ =>
    ∃ (polyTmpPtr arenaPtr vertsPtr evalPtr : BitVec 64) (st0 st : PbtArenaState)
      (verts pref : List PbtHomPtModel) (evals : List PbtNumModel) (vCap evalCap pad : Nat)
      (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel) (R : Mem 64 → Prop),
      st0.Wf ∧ st.Wf ∧ st0.Extends st ∧
      (targetNegBv = 0#64 ∨ targetNegBv = 1#64) ∧
      curVBv.toNat = verts.length + pref.length ∧
      verts.length + pref.length ≤ vCap ∧ vCap ≤ pbtMaxCount ∧
      inPoly.vCount ≤ evalCap ∧ evalCap ≤ pbtMaxCount ∧ pad < 2 ^ 64 ∧
      3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
      inPoly.vCount ≤ verts.length - inPoly.vStart ∧
      evals.length = inPoly.vCount ∧
      (∀ v ∈ verts, PbtHomPtInArena st0 v) ∧
      (∀ k, k < inPoly.vCount →
        let v := verts.getD (inPoly.vStart + k) default
        0 < v.w.len ∧ v.w.neg = 0) ∧
      (∀ t, t < inPoly.vCount →
        PbtNumInArena st (evals.getD t default) ∧
        pbtNumVal st.limbs (evals.getD t default) =
          evalHomPlaneInt ((verts.getD (inPoly.vStart + t) default).toHomPt3 st0.limbs)
            (pl.toHomPlane3 st0.limbs)) ∧
      (array64 ctxPtr
        [ arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap
        , evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad ] ⋆
       PbtArenaAt arenaPtr st ⋆
       PbtHomPtArrayAt vertsPtr (verts ++ pref) ⋆
       PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + pref.length)))
         (vCap - (verts.length + pref.length)) ⋆
       PbtNumArrayAt evalPtr evals ⋆
       PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆
       R) m ∧
      (∀ mR, R mR → PbtPolyRoAt inPolyPtr inPoly mR) ∧
      let isNeg : Bool := decide (targetNegBv = 1#64)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (extra : List PbtHomPtModel) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        verts.length + pref.length + extra.length ≤ vCap →
        (array64 ctxPtr
          [ arenaPtr, vertsPtr, BitVec.ofNat 64 verts.length, BitVec.ofNat 64 vCap
          , evalPtr, BitVec.ofNat 64 evalCap, polyTmpPtr, BitVec.ofNat 64 pad ] ⋆
         PbtArenaAt arenaPtr st' ⋆
         PbtHomPtArrayAt vertsPtr (verts ++ (pref ++ extra)) ⋆
         PbtHomPtSlots (vertsPtr + BitVec.ofNat 64 (128 * (verts.length + (pref ++ extra).length)))
           (vCap - (verts.length + (pref ++ extra).length)) ⋆
         PbtNumArrayAt evalPtr evals ⋆
         PbtNumSlots (evalPtr + BitVec.ofNat 64 (32 * evals.length)) (evalCap - evals.length) ⋆
         R) m' →
        (rc = BitVec.ofNat 64 (pbtMaxCount + 1) ∨
          (rc = BitVec.ofNat 64 (verts.length + pref.length + extra.length) ∧
           (∀ v ∈ extra, PbtHomPtValidInArena st' v) ∧
           (∀ t (ht : t < evals.length), PbtNumInArena st' (evals[t]'ht)) ∧
           extra.map (PbtHomPtModel.toHomPt3 st'.limbs) =
             (List.range inPoly.vCount).flatMap fun idx =>
               let pts := pbtPolyVerts st0.limbs verts inPoly
               let j := if idx + 1 < inPoly.vCount then idx + 1 else 0
               (if isNeg then pbtShEmitEdgeNeg else pbtShEmitEdgePos)
                 (pl.toHomPlane3 st0.limbs) (pts.getD idx default) (pts.getD j default))) →
        Q (rc, ()) m'

/-- 10. `brep_pbt_sh_split_poly_hom(ctx, in_poly, pl, out_neg, out_pos) -> {0,1,2,3,5,6}`
performs exact total arbitrary-precision homogeneous Sutherland-Hodgman polygon splitting matching
`pbtShSplitHom` (ZERO `2^18` cap, ZERO `SPLIT_NEEDED`!). -/
@[expose] public def brepPbtShSplitPolyHomSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, inPolyPtr, plPtr, outNegPtr, outPosPtr, ()) m Q _ =>
    ∃ (polyTmpPtr : BitVec 64) (st : PbtArenaState) (verts : List PbtHomPtModel)
      (vCap evalCap : Nat) (inPoly : PbtPolyModel) (pl : PbtHomPlaneModel) (R : Mem 64 → Prop),
      PbtHomPlaneInArena st pl ∧
      (PbtCtxSplitAt ctxPtr polyTmpPtr st verts vCap evalCap ⋆
       PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ R) m ∧
      (∀ mR, R mR → PbtPolyRoAt inPolyPtr inPoly mR ∧ PbtHomPlaneRoAt plPtr pl mR) ∧
      let valid : Prop :=
        3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
        inPoly.vCount ≤ verts.length - inPoly.vStart ∧
        (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
        ∀ k, k < inPoly.vCount →
          let v := verts.getD (inPoly.vStart + k) default
          0 < v.w.len ∧ v.w.neg = 0
      let res := pbtShSplitHom (pl.toHomPlane3 st.limbs) (pbtPolyVerts st.limbs verts inPoly)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (verts' : List PbtHomPtModel) (m' : Mem 64),
        st'.Wf → st.Extends st' → verts'.take verts.length = verts →
        (¬ valid → rc = 6#64) →
        (valid → rc = 5#64 ∨ rc = BitVec.ofNat 64 res.1.toNat) →
        (rc = 0#64 ∨ rc = 5#64 ∨ rc = 6#64 →
          (PbtCtxSplitAt ctxPtr polyTmpPtr st' verts' vCap evalCap ⋆
           PbtPolySlot outNegPtr ⋆ PbtPolySlot outPosPtr ⋆ R) m') →
        (rc = 1#64 →
          let negP : PbtPolyModel := { inPoly with pad0 := 0, pad1 := 0 }
          (PbtCtxSplitAt ctxPtr polyTmpPtr st' verts' vCap evalCap ⋆
           PbtPolyAt outNegPtr negP ⋆ PbtPolySlot outPosPtr ⋆ R) m') →
        (rc = 2#64 →
          let posP : PbtPolyModel := { inPoly with pad0 := 0, pad1 := 0 }
          (PbtCtxSplitAt ctxPtr polyTmpPtr st' verts' vCap evalCap ⋆
           PbtPolySlot outNegPtr ⋆ PbtPolyAt outPosPtr posP ⋆ R) m') →
        (rc = 3#64 → ∃ (negP posP : PbtPolyModel),
          negP.planeId = inPoly.planeId ∧ negP.srcSolid = inPoly.srcSolid ∧
          negP.faceId = inPoly.faceId ∧ negP.flipped = inPoly.flipped ∧
          posP.planeId = inPoly.planeId ∧ posP.srcSolid = inPoly.srcSolid ∧
          posP.faceId = inPoly.faceId ∧ posP.flipped = inPoly.flipped ∧
          negP.vStart + negP.vCount ≤ verts'.length ∧
          posP.vStart + posP.vCount ≤ verts'.length ∧
          pbtPolyVerts st'.limbs verts' negP = res.2.1 ∧
          pbtPolyVerts st'.limbs verts' posP = res.2.2 ∧
          (∀ v ∈ (verts'.drop negP.vStart).take negP.vCount, PbtHomPtValidInArena st' v) ∧
          (∀ v ∈ (verts'.drop posP.vStart).take posP.vCount, PbtHomPtValidInArena st' v) ∧
          (PbtCtxSplitAt ctxPtr polyTmpPtr st' verts' vCap evalCap ⋆
           PbtPolyAt outNegPtr negP ⋆ PbtPolyAt outPosPtr posP ⋆ R) m') →
        Q (rc, ()) m'

/-- 11. `brep_pbt_check_bsp_wf(nodes, n_nodes, planes, n_planes) -> {1, 6}` certifies
`PbtBspFlatWf nodes planes` (`rc = 1 ↔ PbtBspFlatWf nodes planes`). -/
@[expose] public def brepPbtCheckBspWfSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (nodesPtr, nNodesBv, planesPtr, nPlanesBv, ()) m Q _ =>
    ∃ (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel),
      nNodesBv = BitVec.ofNat 64 nodes.length ∧
      nPlanesBv = BitVec.ofNat 64 planes.length ∧
      PbtBspNodeRoArrayAt nodesPtr nodes m ∧
      PbtHomPlaneRoArrayAt planesPtr planes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ PbtBspFlatWf nodes planes) →
        Q (rc, ()) m

/-- 11b. Internal helper: `brep_pbt_filter_leaf_step(nd, work, sp, op, out_buf)` executes one
leaf-node pop step of `pbtFilterWorkAux` on popped item `work[sp]`. -/
@[expose] public def brepPbtFilterLeafStepSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ndPtr, workPtr, spBv, opBv, outBufPtr, ()) m Q _ =>
    ∃ (nd : PbtBspNodeModel) (top : PbtWorkItemModel) (dstPtr : BitVec 64)
      (outCap outPad : Nat) (cur : List PbtPolyModel) (R : Mem 64 → Prop),
      nd.isLeaf = 1 ∧ nd.solid ≤ 1 ∧ opBv.toNat ≤ 2 ∧
      spBv.toNat < pbtMaxCount ∧
      top.srcSolid ≤ 1 ∧ top.flipped ≤ 1 ∧ top.stage ≤ 1 ∧
      cur.length ≤ outCap ∧ outCap ≤ pbtMaxCount ∧
      (PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
       PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
       PbtPolyArrayAt dstPtr cur ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆ R) m ∧
      (∀ mR, R mR → PbtBspNodeRoAt ndPtr nd mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = BitVec.ofNat 64 (pbtMaxCount + 1) →
          (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
           PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
           PbtPolyArrayAt dstPtr cur ⋆
           PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆
           R) m') →
        (rc ≠ BitVec.ofNat 64 (pbtMaxCount + 1) →
          if top.srcSolid = 0 then
            let keep : Bool := if opBv.toNat = 1 then nd.solid == 1 else nd.solid == 0
            let em : List PbtPolyModel := if keep then [pbtWorkToPoly top] else []
            rc = spBv ∧ cur.length + em.length ≤ outCap ∧
            (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
             PbtPolyBufAt outBufPtr dstPtr outCap (cur.length + em.length) outPad ⋆
             PbtPolyArrayAt dstPtr (cur ++ em) ⋆
             PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length + em.length)))
               (outCap - (cur.length + em.length)) ⋆ R) m'
          else
            let want : Nat := if opBv.toNat = 0 then 0 else 1
            if nd.solid = want then
              if top.stage = 0 then
                let nxt : PbtWorkItemModel := { top with nodeIdx := 0, stage := 1 }
                rc = spBv + 1#64 ∧
                (PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) nxt ⋆
                 PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
                 PbtPolyArrayAt dstPtr cur ⋆
                 PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆
                 R) m'
              else
                let flp := if opBv.toNat = 2 then 1 - top.flipped else top.flipped
                let em : List PbtPolyModel := [{ pbtWorkToPoly top with flipped := flp }]
                rc = spBv ∧ cur.length + em.length ≤ outCap ∧
                (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
                 PbtPolyBufAt outBufPtr dstPtr outCap (cur.length + em.length) outPad ⋆
                 PbtPolyArrayAt dstPtr (cur ++ em) ⋆
                 PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (cur.length + em.length)))
                   (outCap - (cur.length + em.length)) ⋆ R) m'
            else
              rc = spBv ∧
              (PbtWorkSlot (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) ⋆
               PbtPolyBufAt outBufPtr dstPtr outCap cur.length outPad ⋆
               PbtPolyArrayAt dstPtr cur ⋆
               PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * cur.length)) (outCap - cur.length) ⋆
               R) m') →
        Q (rc, ()) m'

/-- 11c0. Internal helper: `brep_pbt_poly_to_work(dst, src, nidx, stg)` writes `src`'s 6 polygon
fields plus `(nidx, stg)` into a `BrepPbtWorkItem` slot. -/
@[expose] public def brepPbtPolyToWorkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstPtr, srcPtr, nidxBv, stgBv, ()) m Q _ =>
    ∃ (src : PbtPolyModel) (nidx stg : Nat) (R : Mem 64 → Prop),
      nidx < 2 ^ 64 ∧ stg < 2 ^ 64 ∧
      nidxBv = BitVec.ofNat 64 nidx ∧ stgBv = BitVec.ofNat 64 stg ∧
      (PbtWorkSlot dstPtr ⋆ PbtPolyAt srcPtr src ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (PbtWorkItemAt dstPtr ⟨src.planeId, src.vStart, src.vCount, src.srcSolid,
          src.faceId, src.flipped, nidx, stg⟩ ⋆ PbtPolyAt srcPtr src ⋆ R) m' →
        Q (1#64, ()) m'

/-- 11c. Internal helper: `brep_pbt_filter_node_step(ctx, bsp, sp, op)` executes one internal-node
pop step of `pbtFilterWorkAux` on popped item `work[sp]`, writing 1 or 2 child work items at
`work[sp..sp+1]`. -/
@[expose] public def brepPbtFilterNodeStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, bspPtr, spBv, opBv, ()) m Q _ =>
    ∃ (st : PbtArenaState) (verts : List PbtHomPtModel) (vCap evalCap : Nat)
      (workPtr : BitVec 64) (workCap : Nat) (nodes : List PbtBspNodeModel)
      (planes : List PbtHomPlaneModel) (top : PbtWorkItemModel) (R : Mem 64 → Prop),
      opBv.toNat ≤ 2 ∧ spBv.toNat < workCap ∧ workCap ≤ pbtMaxCount ∧
      PbtBspFlatWf nodes planes ∧
      (∀ pl ∈ planes, PbtHomPlaneInArena st pl) ∧
      PbtWorkItemValid verts nodes planes top ∧
      (nodes.getD top.nodeIdx default).isLeaf = 0 ∧
      (PbtCtxAt ctxPtr st verts vCap evalCap ⋆
       PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) top ⋆
       PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
         (workCap - (spBv.toNat + 1)) ⋆ R) m ∧
      (∀ mR, R mR → PbtBspViewRoAt bspPtr workPtr workCap nodes planes mR) ∧
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (verts' : List PbtHomPtModel) (m' : Mem 64),
        st'.Wf → st.Extends st' → verts'.take verts.length = verts →
        (rc = BitVec.ofNat 64 (pbtMaxCount + 1) ∨ rc = BitVec.ofNat 64 (pbtMaxCount + 2) →
          (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
           PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * spBv.toNat))
             (workCap - spBv.toNat) ⋆ R) m') →
        (rc ≠ BitVec.ofNat 64 (pbtMaxCount + 1) ∧ rc ≠ BitVec.ofNat 64 (pbtMaxCount + 2) →
          let nd := nodes.getD top.nodeIdx default
          let planesM := planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)
          let curM := pbtDecodePoly st.limbs verts planes (pbtWorkToPoly top)
          let splPl := planesM.getD nd.planeId default
          match pbtShSplitHom splPl curM.verts with
          | (.back, negVs, _) =>
              ∃ c0 : PbtWorkItemModel,
                rc = spBv + 1#64 ∧ PbtWorkItemValid verts' nodes planes c0 ∧
                pbtDecodeWorkItem st'.limbs verts' planes c0 =
                  ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
                (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
                 PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
                 PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
                   (workCap - (spBv.toNat + 1)) ⋆ R) m'
          | (.front, _, posVs) =>
              ∃ c0 : PbtWorkItemModel,
                rc = spBv + 1#64 ∧ PbtWorkItemValid verts' nodes planes c0 ∧
                pbtDecodeWorkItem st'.limbs verts' planes c0 =
                  ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
                (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
                 PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
                 PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
                   (workCap - (spBv.toNat + 1)) ⋆ R) m'
          | (.both, negVs, posVs) =>
              ∃ (cPos cNeg : PbtWorkItemModel),
                rc = spBv + 2#64 ∧ spBv.toNat + 2 ≤ workCap ∧
                PbtWorkItemValid verts' nodes planes cPos ∧
                PbtWorkItemValid verts' nodes planes cNeg ∧
                pbtDecodeWorkItem st'.limbs verts' planes cPos =
                  ({ curM with verts := posVs }, nd.childPos, top.stage) ∧
                pbtDecodeWorkItem st'.limbs verts' planes cNeg =
                  ({ curM with verts := negVs }, nd.childNeg, top.stage) ∧
                (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
                 PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) cPos ⋆
                 PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1))) cNeg ⋆
                 PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 2)))
                   (workCap - (spBv.toNat + 2)) ⋆ R) m'
          | (.coplanar, _, _) =>
              let ds := homPlaneDot curM.plane splPl
              let probePos := if curM.srcSolid == 0 then (opBv.toNat == 0) else (top.stage == 1)
              let goPos := if 0 < ds then probePos else !probePos
              let nxt := if goPos then nd.childPos else nd.childNeg
              ∃ c0 : PbtWorkItemModel,
                rc = spBv + 1#64 ∧ PbtWorkItemValid verts' nodes planes c0 ∧
                pbtDecodeWorkItem st'.limbs verts' planes c0 = (curM, nxt, top.stage) ∧
                (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
                 PbtWorkItemAt (workPtr + BitVec.ofNat 64 (64 * spBv.toNat)) c0 ⋆
                 PbtWorkSlots (workPtr + BitVec.ofNat 64 (64 * (spBv.toNat + 1)))
                   (workCap - (spBv.toNat + 1)) ⋆ R) m') →
        Q (rc, ()) m'

/-- 12. `brep_pbt_filter_poly_in_bsp(ctx, bsp, in_poly, op, out_buf) -> {1, 5, 6}` executes the
total iterative worklist arbitrary-precision BSP face filter with ZERO `SPLIT_NEEDED` exits,
appending exact `pbtFilterPolyInBsp` surviving polygons to `out_buf`. -/
@[expose] public def brepPbtFilterPolyInBspSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, bspPtr, inPolyPtr, opBv, outBufPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (verts : List PbtHomPtModel) (vCap evalCap : Nat)
      (workPtr dstPtr : BitVec 64) (workCap outCap outPad : Nat)
      (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel)
      (inPoly : PbtPolyModel) (existing : List PbtPolyModel) (R : Mem 64 → Prop),
      existing.length ≤ outCap ∧ outCap ≤ pbtMaxCount ∧
      (∀ pl ∈ planes, PbtHomPlaneInArena st pl) ∧
      (PbtCtxAt ctxPtr st verts vCap evalCap ⋆
       PbtWorkSlots workPtr workCap ⋆
       PbtPolyBufAt outBufPtr dstPtr outCap existing.length outPad ⋆
       PbtPolyArrayAt dstPtr existing ⋆
       PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * existing.length)) (outCap - existing.length) ⋆
       R) m ∧
      (∀ mR, R mR →
        PbtBspViewRoAt bspPtr workPtr workCap nodes planes mR ∧
        PbtPolyRoAt inPolyPtr inPoly mR) ∧
      let planesMath := planes.map (PbtHomPlaneModel.toHomPlane3 st.limbs)
      let inPolyMath := pbtDecodePoly st.limbs verts planes inPoly
      let validPoly : Prop :=
        opBv.toNat ≤ 2 ∧ inPoly.srcSolid ≤ 1 ∧
        PbtBspFlatWf nodes planes ∧
        inPoly.planeId < planes.length ∧
        (let pl := planes.getD inPoly.planeId default; 0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len) ∧
        3 ≤ inPoly.vCount ∧ inPoly.vStart ≤ verts.length ∧
        inPoly.vCount ≤ verts.length - inPoly.vStart ∧
        (∀ k, k < inPoly.vCount →
          let v := verts.getD (inPoly.vStart + k) default
          0 < v.w.len ∧ v.w.neg = 0)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (verts' : List PbtHomPtModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' → verts'.take verts.length = verts →
        (¬ validPoly → rc = 6#64) →
        (rc = 1#64 → validPoly ∧ ∃ emitted : List PbtPolyModel,
          existing.length + emitted.length ≤ outCap ∧
          emitted.map (pbtDecodePoly st'.limbs verts' planes) =
            pbtFilterPolyInBsp nodes planesMath opBv.toNat inPolyMath ∧
          (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
           PbtWorkSlots workPtr workCap ⋆
           PbtPolyBufAt outBufPtr dstPtr outCap (existing.length + emitted.length) outPad ⋆
           PbtPolyArrayAt dstPtr (existing ++ emitted) ⋆
           PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * (existing.length + emitted.length)))
             (outCap - (existing.length + emitted.length)) ⋆ R) m') →
        (rc ≠ 1#64 →
          (PbtCtxAt ctxPtr st' verts' vCap evalCap ⋆
           PbtWorkSlots workPtr workCap ⋆
           PbtPolyBufAt outBufPtr dstPtr outCap existing.length outPad ⋆
           PbtPolyArrayAt dstPtr existing ⋆
           PbtPolySlots (dstPtr + BitVec.ofNat 64 (64 * existing.length))
             (outCap - existing.length) ⋆ R) m') →
        Q (rc, ()) m'

/-- 13. `brep_pbt_cancel_coplanar_seams(arena, verts, n_verts, edges, n_edges) -> {1, 5, 6}`
performs exact homogeneous 1-to-1 opposite directed seam cancellation preserving exact 1-chain
boundary flux identically across all pairs `(a, b)`. -/
@[expose] public def brepPbtCancelCoplanarSeamsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, vertsPtr, nVertsBv, edgesPtr, nEdgesBv, ()) m Q _ =>
    ∃ (st : PbtArenaState) (verts : List PbtHomPtModel) (edges : List PbtDirEdgeModel)
      (R : Mem 64 → Prop),
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      nEdgesBv = BitVec.ofNat 64 edges.length ∧
      edges.length < 2 ^ 58 ∧
      (∀ v ∈ verts, PbtHomPtInArena st v) ∧
      (PbtArenaAt arenaPtr st ⋆ PbtDirEdgeArrayAt edgesPtr edges ⋆ R) m ∧
      (∀ mR, R mR → PbtHomPtRoArrayAt vertsPtr verts mR) ∧
      let vertsMath := verts.map (PbtHomPtModel.toHomPt3 st.limbs)
      let resetEdges := edges.map fun e => { e with cancelled := 0 }
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (edges' : List PbtDirEdgeModel) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' → edges'.length = edges.length →
        (PbtArenaAt arenaPtr st' ⋆ PbtDirEdgeArrayAt edgesPtr edges' ⋆ R) m' →
        (rc = 1#64 →
          verts.length ≤ pbtMaxCount ∧ edges.length ≤ pbtMaxCount ∧
          (∀ (i : Nat) (hi : i < edges'.length),
            (edges'[i]'hi).v0 = (edges.getD i default).v0 ∧
            (edges'[i]'hi).v1 = (edges.getD i default).v1 ∧
            (edges'[i]'hi).faceId = (edges.getD i default).faceId ∧
            (edges'[i]'hi).cancelled ≤ 1) ∧
          (∀ a b : HomPt3,
            pbtEdgeListFlux vertsMath edges' a b = pbtEdgeListFlux vertsMath resetEdges a b) ∧
          (∀ (i j : Nat) (hi : i < edges'.length) (hj : j < edges'.length),
            i < j → (edges'[i]'hi).cancelled = 0 → (edges'[j]'hj).cancelled = 0 →
            ¬ (homPtEq (vertsMath.getD (edges'[i]'hi).v0 default)
                       (vertsMath.getD (edges'[j]'hj).v1 default) = true ∧
               homPtEq (vertsMath.getD (edges'[i]'hi).v1 default)
                       (vertsMath.getD (edges'[j]'hj).v0 default) = true))) →
        Q (rc, ()) m'

/-- 14. `brep_pbt_dihedral_lt(arena, a, b) -> {0, 1, 5, 6}` evaluates exact arbitrary-precision
strict CCW dihedral radial ordering `pbtDihedralLt` around edge direction `+d`. -/
@[expose] public def brepPbtDihedralLtSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (a b : PbtPinchHeModel) (R : Mem 64 → Prop),
      PbtPinchHeInArena st a ∧ PbtPinchHeInArena st b ∧
      (PbtArenaAt arenaPtr st ⋆ R) m ∧
      (∀ mR, R mR → PbtPinchHeRoAt aPtr a mR ∧ PbtPinchHeRoAt bPtr b mR) ∧
      let valid : Prop := (0 < a.wu.len ∨ 0 < a.wv.len) ∧ (0 < b.wu.len ∨ 0 < b.wv.len)
      let ltB : Bool :=
        pbtDihedralLt (pbtNumVal st.limbs a.wu) (pbtNumVal st.limbs a.wv)
                      (pbtNumVal st.limbs b.wu) (pbtNumVal st.limbs b.wv)
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc = 6#64 ↔ ¬ valid) →
        (PbtArenaAt arenaPtr st' ⋆ R) m' →
        (¬ valid → rc = 6#64 ∧ m' = m) →
        (valid → rc = 5#64 ∨ rc = if ltB then 1#64 else 0#64) →
        Q (rc, ()) m'

/-- 15. `brep_pbt_pair_pinch_edge(arena, items, deg, order, out_twins) -> {1, 5, 6}` sorts `2k`
balanced incident half-edges around a non-manifold edge strictly by `pbtDihedralLt`, certifies
alternation, and emits exact interior-bounding `(BWD, next CCW FWD)` twin pairs. -/
@[expose] public def brepPbtPairPinchEdgeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, itemsPtr, degBv, orderPtr, twinsPtr, ()) m Q _ =>
    ∃ (st : PbtArenaState) (items : List PbtPinchHeModel) (R : Mem 64 → Prop),
      degBv = BitVec.ofNat 64 items.length ∧
      (∀ it ∈ items, PbtPinchHeInArena st it) ∧
      (PbtArenaAt arenaPtr st ⋆ PbtU64Slots orderPtr items.length ⋆
       PbtU64Slots twinsPtr items.length ⋆ R) m ∧
      (∀ mR, R mR → PbtPinchHeRoArrayAt itemsPtr items mR) ∧
      let decItems : List PbtPinchItem := items.map fun it =>
        ⟨pbtNumVal st.limbs it.wu, pbtNumVal st.limbs it.wv, it.heId, it.dir⟩
      ∀ (rc : BitVec 64) (st' : PbtArenaState) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → ∃ (ord twins : List Nat),
          2 ≤ items.length ∧ items.length ≤ pbtMaxCount ∧ items.length % 2 = 0 ∧
          ord.length = items.length ∧ twins.length = items.length ∧
          (∀ k, k < items.length → ord.getD k 0 < items.length) ∧
          (∀ k1 k2, k1 < items.length → k2 < items.length → k1 ≠ k2 →
            ord.getD k1 0 ≠ ord.getD k2 0) ∧
          (let sorted := ord.map fun idx => decItems.getD idx default
           (∀ k, k + 1 < items.length →
             let a := sorted.getD k default; let b := sorted.getD (k + 1) default
             pbtDihedralLt a.wu a.wv b.wu b.wv = true) ∧
           (∀ k, k < items.length →
             (sorted.getD k default).dir ≤ 1 ∧
             (sorted.getD k default).dir ≠ (sorted.getD ((k + 1) % items.length) default).dir) ∧
           twins = (pbtDihedralTwinPairs sorted).flatMap fun pr => [pr.1, pr.2]) ∧
          (PbtArenaAt arenaPtr st' ⋆ PbtU64ArrayAt orderPtr ord ⋆
           PbtU64ArrayAt twinsPtr twins ⋆ R) m') →
        (rc ≠ 1#64 →
          (PbtArenaAt arenaPtr st' ⋆ PbtU64Slots orderPtr items.length ⋆
           PbtU64Slots twinsPtr items.length ⋆ R) m') →
        Q (rc, ()) m'

/-- 16. `brep_pbt_extract_cellular_shells(hes, n_he, n_faces, face_shell, queue, n_shells_out)`
certifies `PbtCellManifoldOk hes nFaces` (`∂C = 0` exact twin involution + closed face loops) and
partitions faces into `nShells` disjoint watertight 2-manifold closed shells via iterative BFS
(returning `nShells = 0` on empty solid `A \ A = ∅`). -/
@[expose] public def brepPbtExtractCellularShellsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, nFacesBv, fShellPtr, queuePtr, nShellsOutPtr, ()) m Q _ =>
    ∃ (hes : List PbtCellHeModel) (oldOut : BitVec 64) (R : Mem 64 → Prop),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      nFacesBv.toNat < 2 ^ 60 ∧
      (PbtU64Slots fShellPtr nFacesBv.toNat ⋆
       PbtU64Slots queuePtr nFacesBv.toNat ⋆
       cell64 nShellsOutPtr oldOut ⋆ R) m ∧
      (∀ mR, R mR → PbtCellHeRoArrayAt hesPtr hes mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ PbtCellManifoldOk hes nFacesBv.toNat) →
        (rc = 1#64 → ∃ (nShells : Nat) (faceShell : List Nat),
          nShells ≤ nFacesBv.toNat ∧
          PbtShellPartitionOk hes nFacesBv.toNat nShells faceShell ∧
          (PbtU64ArrayAt fShellPtr faceShell ⋆
           PbtU64Slots queuePtr nFacesBv.toNat ⋆
           cell64 nShellsOutPtr (BitVec.ofNat 64 nShells) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 17a. Internal helper: `brep_pbt_validate_nesting_input(n, vol_sign, contains) -> {1, 6}`
certifies **EXACT BICONDITIONAL TOTAL CORRECTNESS**: `rc = 1#64 ↔ PbtNestingInputValid`. -/
@[expose] public def brepPbtValidateNestingInputSpec : Spec [i64, i64, i64] [i64] :=
  fun (nBv, volSignPtr, containsPtr, ()) m Q _ =>
    ∃ (volSign : List Int) (contains : List Nat),
      nBv.toNat < 2 ^ 30 ∧
      volSign.length = nBv.toNat ∧
      contains.length = nBv.toNat * nBv.toNat ∧
      PbtI64RoArrayAt volSignPtr volSign m ∧
      PbtU64RoArrayAt containsPtr contains m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ PbtNestingInputValid nBv.toNat volSign contains) →
        Q (rc, ()) m

/-- 17. `brep_pbt_build_nesting_tree(n, vol_sign, contains, out_parent, out_depth) -> {1, 6}`
builds the unique arbitrary-depth shell nesting forest with **EXACT BICONDITIONAL TOTAL
CORRECTNESS**: `rc = 1#64 ↔ PbtNestingInputValid`, writing exact `pbtBuildNestingParent` &
`pbtBuildNestingDepth` on `1#64` and preserving `m' = m` on `6#64`. -/
@[expose] public def brepPbtBuildNestingTreeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (nBv, volSignPtr, containsPtr, outParentPtr, outDepthPtr, ()) m Q _ =>
    ∃ (volSign : List Int) (contains : List Nat) (R : Mem 64 → Prop),
      nBv.toNat < 2 ^ 30 ∧
      volSign.length = nBv.toNat ∧
      contains.length = nBv.toNat * nBv.toNat ∧
      (PbtU64Slots outParentPtr nBv.toNat ⋆ PbtU64Slots outDepthPtr nBv.toNat ⋆ R) m ∧
      (∀ mR, R mR → PbtI64RoArrayAt volSignPtr volSign mR ∧
        PbtU64RoArrayAt containsPtr contains mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ PbtNestingInputValid nBv.toNat volSign contains) →
        (rc = 1#64 →
          (PbtU64ArrayAt outParentPtr (pbtBuildNestingParent nBv.toNat contains) ⋆
           PbtU64ArrayAt outDepthPtr (pbtBuildNestingDepth nBv.toNat contains) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 18a. Internal helper: `brep_pbt_eval_forest_parity(fv) -> {0, 1, 6}` validates a nesting forest
and membership bitvector with **EXACT BICONDITIONAL TOTAL CORRECTNESS**: returns `0#64` or `1#64`
(`pbtForestParityMem`) iff `PbtNestForestViewValid`, else `6#64`. -/
@[expose] public def brepPbtEvalForestParitySpec : Spec [i64] [i64] :=
  fun (fvPtr, ()) m Q _ =>
    ∃ (n : Nat) (parent depth inSh : List Nat),
      PbtNestForestViewRoAt fvPtr n parent depth inSh m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) →
        (rc ≠ 6#64 ↔ PbtNestForestViewValid n parent depth inSh) →
        (PbtNestForestViewValid n parent depth inSh →
          pbtForestParityMem n depth inSh ≤ 1 ∧
          rc = BitVec.ofNat 64 (pbtForestParityMem n depth inSh)) →
        Q (rc, ()) m

/-- 18. `brep_pbt_eval_nested_bool_mask(forest_A, forest_B, op, out, out_flags_A, out_flags_B)`
evaluates exact arbitrary-depth parity-depth solid membership & regularized Boolean truth/survival/
orientation flags with **EXACT BICONDITIONAL TOTAL CORRECTNESS**:
`rc = 1#64 ↔ (op ≤ 2 ∧ PbtNestForestViewValid A ∧ PbtNestForestViewValid B)`. -/
@[expose] public def brepPbtEvalNestedBoolMaskSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (fvAPtr, fvBPtr, opBv, outPtr, flagsAPtr, flagsBPtr, ()) m Q _ =>
    ∃ (nA nB : Nat) (parA depA inShA parB depB inShB : List Nat) (R : Mem 64 → Prop),
      (PbtNestedBoolOutSlot outPtr ⋆ PbtU64Slots flagsAPtr nA ⋆
       PbtU64Slots flagsBPtr nB ⋆ R) m ∧
      (∀ mR, R mR →
        PbtNestForestViewRoAt fvAPtr nA parA depA inShA mR ∧
        PbtNestForestViewRoAt fvBPtr nB parB depB inShB mR) ∧
      let valid : Prop :=
        opBv.toNat ≤ 2 ∧
        PbtNestForestViewValid nA parA depA inShA ∧
        PbtNestForestViewValid nB parB depB inShB
      let inA := pbtForestParityMem nA depA inShA
      let inB := pbtForestParityMem nB depB inShB
      let flagsA := (List.range nA).map fun i =>
        pbtNestedShellFlagA opBv.toNat inB (depA.getD i 0) (inShA.getD i 0)
      let flagsB := (List.range nB).map fun j =>
        pbtNestedShellFlagB opBv.toNat inA (depB.getD j 0) (inShB.getD j 0)
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid) →
        (rc = 1#64 →
          (PbtNestedBoolOutAt outPtr (pbtEvalNestedBoolOut opBv.toNat inA inB) ⋆
           PbtU64ArrayAt flagsAPtr flagsA ⋆
           PbtU64ArrayAt flagsBPtr flagsB ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- Complete `34`-function `SpecEntry` table aligned 1-to-1 with `brepPolyBoolTotal_fns`. -/
@[expose] public def brepPolyBoolTotalSpecs : List SpecEntry :=
  [ { name := "brep_pbt_bi_cmp_mag", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiCmpMagSpec }
  , { name := "brep_pbt_bi_cmp", as := [i64, i64, i64], rs := [i64],
      spec := brepPbtBiCmpSpec }
  , { name := "brep_pbt_mag_add", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtMagAddSpec }
  , { name := "brep_pbt_mag_sub", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtMagSubSpec }
  , { name := "brep_pbt_bi_add_sub", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiAddSubSpec }
  , { name := "brep_pbt_bi_mul", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiMulSpec }
  , { name := "brep_pbt_eval_plane_hom", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtEvalPlaneHomSpec }
  , { name := "brep_pbt_plane_dot_sgn", as := [i64, i64, i64], rs := [i64],
      spec := brepPbtPlaneDotSgnSpec }
  , { name := "brep_pbt_hom_pt_eq", as := [i64, i64, i64], rs := [i64],
      spec := brepPbtHomPtEqSpec }
  , { name := "brep_pbt_hom_edge_isect", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtHomEdgeIsectSpec }
  , { name := "brep_pbt_bi_gcd_u64", as := [i64, i64], rs := [i64],
      spec := brepPbtBiGcdU64Spec }
  , { name := "brep_pbt_divrem_shl1", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtDivremShl1Spec }
  , { name := "brep_pbt_divrem_sub_trim", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtDivremSubTrimSpec }
  , { name := "brep_pbt_divrem_core_loop", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtDivremCoreLoopSpec }
  , { name := "brep_pbt_bi_divrem_mag", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiDivremMagSpec }
  , { name := "brep_pbt_bi_divexact", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiDivexactSpec }
  , { name := "brep_pbt_bi_gcd", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBiGcdSpec }
  , { name := "brep_pbt_reduce_hom_pt", as := [i64, i64], rs := [i64],
      spec := brepPbtReduceHomPtSpec }
  , { name := "brep_pbt_copy_pt", as := [i64, i64], rs := [i64],
      spec := brepPbtCopyPtSpec }
  , { name := "brep_pbt_sh_emit_side", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtShEmitSideSpec }
  , { name := "brep_pbt_sh_split_poly_hom", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtShSplitPolyHomSpec }
  , { name := "brep_pbt_check_bsp_wf", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtCheckBspWfSpec }
  , { name := "brep_pbt_filter_leaf_step", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtFilterLeafStepSpec }
  , { name := "brep_pbt_poly_to_work", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtPolyToWorkSpec }
  , { name := "brep_pbt_filter_node_step", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepPbtFilterNodeStepSpec }
  , { name := "brep_pbt_filter_poly_in_bsp", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtFilterPolyInBspSpec }
  , { name := "brep_pbt_cancel_coplanar_seams", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtCancelCoplanarSeamsSpec }
  , { name := "brep_pbt_dihedral_lt", as := [i64, i64, i64], rs := [i64],
      spec := brepPbtDihedralLtSpec }
  , { name := "brep_pbt_pair_pinch_edge", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtPairPinchEdgeSpec }
  , { name := "brep_pbt_extract_cellular_shells", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtExtractCellularShellsSpec }
  , { name := "brep_pbt_validate_nesting_input", as := [i64, i64, i64], rs := [i64],
      spec := brepPbtValidateNestingInputSpec }
  , { name := "brep_pbt_build_nesting_tree", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtBuildNestingTreeSpec }
  , { name := "brep_pbt_eval_forest_parity", as := [i64], rs := [i64],
      spec := brepPbtEvalForestParitySpec }
  , { name := "brep_pbt_eval_nested_bool_mask", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepPbtEvalNestedBoolMaskSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
