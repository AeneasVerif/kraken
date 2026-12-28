/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.VKernelHlr

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage V5a `NativeBRepVKernelHlr`
  (`BRep/Spec/VKernelHlr.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `17` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/VKernelHlr.lean`:
1. `brep_vkhlr_cmp_mul_u64`: exact 128-bit unsigned product comparison `a*b` vs `c*d`.
2. `brep_vkhlr_sign_lin2`: exact sign of `a*x + b*y` (`0 = neg, 1 = zero, 2 = pos`).
3. `brep_vkhlr_check_camera`: exact right-handed scaled orthogonal camera check (`M^T M = s^2 I`,
   `det = +s^3`).
4. `brep_vkhlr_classify_face`: exact face orientation (`FRONT/GRAZING/BACK`) relative to `view_d`.
5. `brep_vkhlr_project_pt`: exact integer 3D->2D orthographic point projection.
6. `brep_vkhlr_project_edge_seg`: exact 3D->2D projected edge segment builder.
7. `brep_vkhlr_project_front_tris`: exact front-facing (`area2 > 0`) triangle projector & filter.
8. `brep_vkhlr_emit_poly_silh_edges`: exact polyhedral silhouette & sharp crease edge extractor.
9. `brep_vkhlr_emit_cyl_silh`: exact cylinder silhouette tangent `t = a x d` generator.
10. `brep_vkhlr_emit_sphere_silh`: exact sphere silhouette circle generator.
11. `brep_vkhlr_emit_cone_silh`: exact cone silhouette discriminant generator (`0/1/2` lines).
12. `brep_vkhlr_seg_cross_param`: exact 2D open-edge vs closed-segment crossing `t = p / q`.
13. `brep_vkhlr_sort_splits`: exact in-place rational sort + deduplication (`t_0 < ... < t_{m-1}`).
14. `brep_vkhlr_split_edge_by_occluders`: exact 2D edge splitter over all occluder boundaries.
15. `brep_vkhlr_ray_hits_tri_front`: exact cleared-denominator midpoint ray-triangle occlusion test.
16. `brep_vkhlr_classify_segment_vis`: exact sub-segment visibility & occluder witness classifier.
17. `brep_vkhlr_run_hlr`: end-to-end pure-GPR 2D Analytical HLR & occlusion producer.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-`Spec` imports,
`0` blanket `public section`, `100%` `@[expose]`, `[M7]`-prefixed).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Owned Separation-Logic Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def vkHlrInI64 (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- All 16 fields of `VkHlrCameraModel` lie in signed `i64` range. -/
@[expose] public def VkHlrCameraInI64 (c : VkHlrCameraModel) : Prop :=
  vkHlrInI64 c.ox ∧ vkHlrInI64 c.oy ∧ vkHlrInI64 c.oz ∧
  vkHlrInI64 c.ux ∧ vkHlrInI64 c.uy ∧ vkHlrInI64 c.uz ∧
  vkHlrInI64 c.vx ∧ vkHlrInI64 c.vy ∧ vkHlrInI64 c.vz ∧
  vkHlrInI64 c.dx ∧ vkHlrInI64 c.dy ∧ vkHlrInI64 c.dz ∧
  vkHlrInI64 c.s ∧ vkHlrInI64 c.pad0 ∧ vkHlrInI64 c.pad1 ∧ vkHlrInI64 c.pad2

/-- Read-only 128-byte `BrepVkHlrCamera` at `p`. -/
@[expose] public def VkHlrCameraRoAt (p : BitVec 64) (c : VkHlrCameraModel) (m : Mem 64) : Prop :=
  VkHlrCameraInI64 c ∧
  loadVal m i64 p = some (BitVec.ofInt 64 c.ox) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 c.oy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.oz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 c.ux) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.uy) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.uz) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 c.vx) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 c.vy) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 c.vz) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 c.dx) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 c.dy) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 c.dz) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 c.s) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 c.pad0) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 c.pad1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 c.pad2)

/-- Read-only 32-byte `BrepVkHlrPt3` at `p`. -/
@[expose] public def VkHlrPt3RoAt (p : BitVec 64) (pt : VkHlrPt3Model) (m : Mem 64) : Prop :=
  vkHlrInI64 pt.x ∧ vkHlrInI64 pt.y ∧ vkHlrInI64 pt.z ∧ vkHlrInI64 pt.pad ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pt.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pt.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pt.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pt.pad)

/-- Owned 32-byte `BrepVkHlrProjPt` at `p`. -/
@[expose] public def VkHlrProjPtAt (p : BitVec 64) (pp : VkHlrProjPtModel) : Mem 64 → Prop :=
  fun m =>
    vkHlrInI64 pp.u ∧ vkHlrInI64 pp.v ∧ vkHlrInI64 pp.depth ∧ vkHlrInI64 pp.s ∧
    array64 p
      [ BitVec.ofInt 64 pp.u, BitVec.ofInt 64 pp.v
      , BitVec.ofInt 64 pp.depth, BitVec.ofInt 64 pp.s ] m

/-- Writable 32-byte `BrepVkHlrProjPt` slot at `p`. -/
@[expose] public def VkHlrProjPtSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Read-only 64-byte `BrepVkHlrProjEdge` at `p`. -/
@[expose] public def VkHlrProjEdgeRoAt (p : BitVec 64) (e : VkHlrProjEdgeModel)
    (m : Mem 64) : Prop :=
  vkHlrInI64 e.u0 ∧ vkHlrInI64 e.v0 ∧ vkHlrInI64 e.z0 ∧
  vkHlrInI64 e.u1 ∧ vkHlrInI64 e.v1 ∧ vkHlrInI64 e.z1 ∧
  e.edgeKind < 2 ^ 64 ∧ e.srcEdgeId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 e.u0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 e.v0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 e.z0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 e.u1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 e.v1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 e.z1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 e.edgeKind) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 e.srcEdgeId)

/-- Owned 64-byte `BrepVkHlrProjEdge` at `p`. -/
@[expose] public def VkHlrProjEdgeAt (p : BitVec 64) (e : VkHlrProjEdgeModel) : Mem 64 → Prop :=
  fun m =>
    vkHlrInI64 e.u0 ∧ vkHlrInI64 e.v0 ∧ vkHlrInI64 e.z0 ∧
    vkHlrInI64 e.u1 ∧ vkHlrInI64 e.v1 ∧ vkHlrInI64 e.z1 ∧
    e.edgeKind < 2 ^ 64 ∧ e.srcEdgeId < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 e.u0, BitVec.ofInt 64 e.v0, BitVec.ofInt 64 e.z0
      , BitVec.ofInt 64 e.u1, BitVec.ofInt 64 e.v1, BitVec.ofInt 64 e.z1
      , BitVec.ofNat 64 e.edgeKind, BitVec.ofNat 64 e.srcEdgeId ] m

/-- Writable 64-byte `BrepVkHlrProjEdge` slot at `p`. -/
@[expose] public def VkHlrProjEdgeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkHlrProjEdge` records (stride `64`). -/
@[expose] public def VkHlrProjEdgeArrayAt (p : BitVec 64) :
    List VkHlrProjEdgeModel → Mem 64 → Prop
  | [] => emp
  | e :: rest => VkHlrProjEdgeAt p e ⋆ VkHlrProjEdgeArrayAt (p + 64#64) rest

/-- Owned contiguous writable slots for `n` `BrepVkHlrProjEdge` records (stride `64`). -/
@[expose] public def VkHlrProjEdgeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkHlrProjEdgeSlot p ⋆ VkHlrProjEdgeSlots (p + 64#64) n

/-- Owned 32-byte `BrepVkHlrEdgeBuf` header at `p`. -/
@[expose] public def VkHlrEdgeBufAt (p dstPtr : BitVec 64) (cap count pad : Nat) :
    Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p
      [ dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 pad ] m

/-- Read-only 96-byte `BrepVkHlrPolyEdge` at `p`. -/
@[expose] public def VkHlrPolyEdgeRoAt (p : BitVec 64) (e : VkHlrPolyEdgeModel)
    (m : Mem 64) : Prop :=
  vkHlrInI64 e.x0 ∧ vkHlrInI64 e.y0 ∧ vkHlrInI64 e.z0 ∧
  vkHlrInI64 e.x1 ∧ vkHlrInI64 e.y1 ∧ vkHlrInI64 e.z1 ∧
  vkHlrInI64 e.nlx ∧ vkHlrInI64 e.nly ∧ vkHlrInI64 e.nlz ∧
  vkHlrInI64 e.nrx ∧ vkHlrInI64 e.nry ∧ vkHlrInI64 e.nrz ∧
  loadVal m i64 p = some (BitVec.ofInt 64 e.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 e.y0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 e.z0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 e.x1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 e.y1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 e.z1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 e.nlx) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 e.nly) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 e.nlz) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 e.nrx) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 e.nry) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 e.nrz)

/-- Contiguous read-only array of `BrepVkHlrPolyEdge` records (stride `96`). -/
@[expose] public def VkHlrPolyEdgeRoArrayAt (base : BitVec 64) (es : List VkHlrPolyEdgeModel)
    (m : Mem 64) : Prop :=
  es.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < es.length),
    VkHlrPolyEdgeRoAt (base + BitVec.ofNat 64 (96 * i)) (es[i]'hi) m

/-- Read-only 96-byte `BrepVkHlrTri3` at `p`. -/
@[expose] public def VkHlrTri3RoAt (p : BitVec 64) (t : VkHlrTri3Model) (m : Mem 64) : Prop :=
  vkHlrInI64 t.x0 ∧ vkHlrInI64 t.y0 ∧ vkHlrInI64 t.z0 ∧
  vkHlrInI64 t.x1 ∧ vkHlrInI64 t.y1 ∧ vkHlrInI64 t.z1 ∧
  vkHlrInI64 t.x2 ∧ vkHlrInI64 t.y2 ∧ vkHlrInI64 t.z2 ∧
  t.faceId < 2 ^ 64 ∧ t.pad0 < 2 ^ 64 ∧ t.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 t.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 t.y0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 t.z0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 t.x1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 t.y1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 t.z1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 t.x2) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 t.y2) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 t.z2) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 t.faceId) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 t.pad0) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 t.pad1)

/-- Contiguous read-only array of `BrepVkHlrTri3` records (stride `96`). -/
@[expose] public def VkHlrTri3RoArrayAt (base : BitVec 64) (ts : List VkHlrTri3Model)
    (m : Mem 64) : Prop :=
  ts.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < ts.length),
    VkHlrTri3RoAt (base + BitVec.ofNat 64 (96 * i)) (ts[i]'hi) m

/-- Read-only 96-byte `BrepVkHlrProjTri` at `p`. -/
@[expose] public def VkHlrProjTriRoAt (p : BitVec 64) (t : VkHlrProjTriModel)
    (m : Mem 64) : Prop :=
  vkHlrInI64 t.ua ∧ vkHlrInI64 t.va ∧ vkHlrInI64 t.za ∧
  vkHlrInI64 t.ub ∧ vkHlrInI64 t.vb ∧ vkHlrInI64 t.zb ∧
  vkHlrInI64 t.uc ∧ vkHlrInI64 t.vc ∧ vkHlrInI64 t.zc ∧
  vkHlrInI64 t.area2 ∧ t.faceId < 2 ^ 64 ∧ t.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 t.ua) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 t.va) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 t.za) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 t.ub) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 t.vb) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 t.zb) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 t.uc) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 t.vc) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 t.zc) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 t.area2) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 t.faceId) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 t.pad)

/-- Contiguous read-only array of `BrepVkHlrProjTri` records (stride `96`). -/
@[expose] public def VkHlrProjTriRoArrayAt (base : BitVec 64) (ts : List VkHlrProjTriModel)
    (m : Mem 64) : Prop :=
  ts.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < ts.length),
    VkHlrProjTriRoAt (base + BitVec.ofNat 64 (96 * i)) (ts[i]'hi) m

/-- Owned 96-byte `BrepVkHlrProjTri` at `p`. -/
@[expose] public def VkHlrProjTriAt (p : BitVec 64) (t : VkHlrProjTriModel) : Mem 64 → Prop :=
  fun m =>
    vkHlrInI64 t.ua ∧ vkHlrInI64 t.va ∧ vkHlrInI64 t.za ∧
    vkHlrInI64 t.ub ∧ vkHlrInI64 t.vb ∧ vkHlrInI64 t.zb ∧
    vkHlrInI64 t.uc ∧ vkHlrInI64 t.vc ∧ vkHlrInI64 t.zc ∧
    vkHlrInI64 t.area2 ∧ t.faceId < 2 ^ 64 ∧ t.pad < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 t.ua, BitVec.ofInt 64 t.va, BitVec.ofInt 64 t.za
      , BitVec.ofInt 64 t.ub, BitVec.ofInt 64 t.vb, BitVec.ofInt 64 t.zb
      , BitVec.ofInt 64 t.uc, BitVec.ofInt 64 t.vc, BitVec.ofInt 64 t.zc
      , BitVec.ofInt 64 t.area2, BitVec.ofNat 64 t.faceId, BitVec.ofNat 64 t.pad ] m

/-- Writable 96-byte `BrepVkHlrProjTri` slot at `p`. -/
@[expose] public def VkHlrProjTriSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 12 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkHlrProjTri` records (stride `96`). -/
@[expose] public def VkHlrProjTriArrayAt (p : BitVec 64) :
    List VkHlrProjTriModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => VkHlrProjTriAt p t ⋆ VkHlrProjTriArrayAt (p + 96#64) rest

/-- Owned contiguous writable slots for `n` `BrepVkHlrProjTri` records (stride `96`). -/
@[expose] public def VkHlrProjTriSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkHlrProjTriSlot p ⋆ VkHlrProjTriSlots (p + 96#64) n

/-- Read-only 16-byte `BrepVkHlrSplitParam` at `p`. -/
@[expose] public def VkHlrSplitRoAt (p : BitVec 64) (s : VkHlrSplitModel) (m : Mem 64) : Prop :=
  s.p < 2 ^ 64 ∧ s.q < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.p) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.q)

/-- Owned 16-byte `BrepVkHlrSplitParam` at `p`. -/
@[expose] public def VkHlrSplitAt (p : BitVec 64) (s : VkHlrSplitModel) : Mem 64 → Prop :=
  fun m =>
    s.p < 2 ^ 64 ∧ s.q < 2 ^ 64 ∧
    array64 p [BitVec.ofNat 64 s.p, BitVec.ofNat 64 s.q] m

/-- Writable 16-byte `BrepVkHlrSplitParam` slot at `p`. -/
@[expose] public def VkHlrSplitSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 2 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkHlrSplitParam` records (stride `16`). -/
@[expose] public def VkHlrSplitArrayAt (p : BitVec 64) : List VkHlrSplitModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkHlrSplitAt p s ⋆ VkHlrSplitArrayAt (p + 16#64) rest

/-- Owned contiguous writable slots for `n` `BrepVkHlrSplitParam` records (stride `16`). -/
@[expose] public def VkHlrSplitSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkHlrSplitSlot p ⋆ VkHlrSplitSlots (p + 16#64) n

/-- Owned 96-byte `BrepVkHlrOutSeg` at `p`. -/
@[expose] public def VkHlrOutSegAt (p : BitVec 64) (s : VkHlrOutSegModel) : Mem 64 → Prop :=
  fun m =>
    vkHlrInI64 s.u0 ∧ vkHlrInI64 s.v0 ∧ vkHlrInI64 s.u1 ∧ vkHlrInI64 s.v1 ∧
    s.p0 < 2 ^ 64 ∧ s.q0 < 2 ^ 64 ∧ s.p1 < 2 ^ 64 ∧ s.q1 < 2 ^ 64 ∧
    s.visFlag < 2 ^ 64 ∧ s.edgeKind < 2 ^ 64 ∧
    s.occluderId < 2 ^ 64 ∧ s.srcEdgeId < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 s.u0, BitVec.ofInt 64 s.v0
      , BitVec.ofInt 64 s.u1, BitVec.ofInt 64 s.v1
      , BitVec.ofNat 64 s.p0, BitVec.ofNat 64 s.q0
      , BitVec.ofNat 64 s.p1, BitVec.ofNat 64 s.q1
      , BitVec.ofNat 64 s.visFlag, BitVec.ofNat 64 s.edgeKind
      , BitVec.ofNat 64 s.occluderId, BitVec.ofNat 64 s.srcEdgeId ] m

/-- Writable 96-byte `BrepVkHlrOutSeg` slot at `p`. -/
@[expose] public def VkHlrOutSegSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 12 ∧ array64 p ws m

/-- Owned contiguous array of `BrepVkHlrOutSeg` records (stride `96`). -/
@[expose] public def VkHlrOutSegArrayAt (p : BitVec 64) : List VkHlrOutSegModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => VkHlrOutSegAt p s ⋆ VkHlrOutSegArrayAt (p + 96#64) rest

/-- Owned contiguous writable slots for `n` `BrepVkHlrOutSeg` records (stride `96`). -/
@[expose] public def VkHlrOutSegSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => VkHlrOutSegSlot p ⋆ VkHlrOutSegSlots (p + 96#64) n

/-- Read-only 64-byte `BrepVkHlrCylIn` at `p`. -/
@[expose] public def VkHlrCylInRoAt (p : BitVec 64) (cyl : VkHlrCylInModel) (m : Mem 64) : Prop :=
  vkHlrInI64 cyl.cx ∧ vkHlrInI64 cyl.cy ∧ vkHlrInI64 cyl.cz ∧
  vkHlrInI64 cyl.ax ∧ vkHlrInI64 cyl.ay ∧ vkHlrInI64 cyl.az ∧
  vkHlrInI64 cyl.radius ∧ vkHlrInI64 cyl.pad ∧
  loadVal m i64 p = some (BitVec.ofInt 64 cyl.cx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 cyl.cy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 cyl.cz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 cyl.ax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 cyl.ay) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 cyl.az) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 cyl.radius) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 cyl.pad)

/-- Owned 128-byte `BrepVkHlrCylSilhOut` at `p`. -/
@[expose] public def VkHlrCylSilhOutAt (p : BitVec 64) (o : VkHlrCylSilhOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.hasSilh < 2 ^ 64 ∧ vkHlrInI64 o.tx ∧ vkHlrInI64 o.ty ∧ vkHlrInI64 o.tz ∧
    vkHlrInI64 o.cu ∧ vkHlrInI64 o.cv ∧ vkHlrInI64 o.cz ∧
    vkHlrInI64 o.au ∧ vkHlrInI64 o.av ∧ vkHlrInI64 o.az ∧
    vkHlrInI64 o.tu ∧ vkHlrInI64 o.tv ∧ vkHlrInI64 o.radius ∧ vkHlrInI64 o.camS ∧
    vkHlrInI64 o.pad0 ∧ vkHlrInI64 o.pad1 ∧
    array64 p
      [ BitVec.ofNat 64 o.hasSilh, BitVec.ofInt 64 o.tx, BitVec.ofInt 64 o.ty, BitVec.ofInt 64 o.tz
      , BitVec.ofInt 64 o.cu, BitVec.ofInt 64 o.cv, BitVec.ofInt 64 o.cz, BitVec.ofInt 64 o.au
      , BitVec.ofInt 64 o.av, BitVec.ofInt 64 o.az, BitVec.ofInt 64 o.tu, BitVec.ofInt 64 o.tv
      , BitVec.ofInt 64 o.radius, BitVec.ofInt 64 o.camS, BitVec.ofInt 64 o.pad0
      , BitVec.ofInt 64 o.pad1 ] m

/-- Writable 128-byte `BrepVkHlrCylSilhOut` slot at `p`. -/
@[expose] public def VkHlrCylSilhOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Read-only 32-byte `BrepVkHlrSphereIn` at `p`. -/
@[expose] public def VkHlrSphereInRoAt (p : BitVec 64) (s : VkHlrSphereInModel)
    (m : Mem 64) : Prop :=
  vkHlrInI64 s.cx ∧ vkHlrInI64 s.cy ∧ vkHlrInI64 s.cz ∧ vkHlrInI64 s.radius ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.radius)

/-- Owned 64-byte `BrepVkHlrSphereSilhOut` at `p`. -/
@[expose] public def VkHlrSphereSilhOutAt (p : BitVec 64) (o : VkHlrSphereSilhOutModel) :
    Mem 64 → Prop :=
  fun m =>
    vkHlrInI64 o.cu ∧ vkHlrInI64 o.cv ∧ vkHlrInI64 o.cz ∧ vkHlrInI64 o.rScaled ∧
    vkHlrInI64 o.radius ∧ vkHlrInI64 o.camS ∧ vkHlrInI64 o.pad0 ∧ vkHlrInI64 o.pad1 ∧
    array64 p
      [ BitVec.ofInt 64 o.cu, BitVec.ofInt 64 o.cv, BitVec.ofInt 64 o.cz
      , BitVec.ofInt 64 o.rScaled, BitVec.ofInt 64 o.radius, BitVec.ofInt 64 o.camS
      , BitVec.ofInt 64 o.pad0, BitVec.ofInt 64 o.pad1 ] m

/-- Writable 64-byte `BrepVkHlrSphereSilhOut` slot at `p`. -/
@[expose] public def VkHlrSphereSilhOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Read-only 64-byte `BrepVkHlrConeIn` at `p`. -/
@[expose] public def VkHlrConeInRoAt (p : BitVec 64) (c : VkHlrConeInModel) (m : Mem 64) : Prop :=
  vkHlrInI64 c.vx ∧ vkHlrInI64 c.vy ∧ vkHlrInI64 c.vz ∧
  vkHlrInI64 c.ax ∧ vkHlrInI64 c.ay ∧ vkHlrInI64 c.az ∧
  vkHlrInI64 c.rBase ∧ vkHlrInI64 c.hCone ∧
  loadVal m i64 p = some (BitVec.ofInt 64 c.vx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 c.vy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 c.vz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 c.ax) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.ay) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.az) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 c.rBase) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 c.hCone)

/-- Owned 96-byte `BrepVkHlrConeSilhOut` at `p`. -/
@[expose] public def VkHlrConeSilhOutAt (p : BitVec 64) (o : VkHlrConeSilhOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.nGen < 2 ^ 64 ∧ vkHlrInI64 o.tx ∧ vkHlrInI64 o.ty ∧ vkHlrInI64 o.tz ∧
    vkHlrInI64 o.da ∧ o.crossNormSq < 2 ^ 64 ∧
    vkHlrInI64 o.vu ∧ vkHlrInI64 o.vv ∧ vkHlrInI64 o.vz ∧
    vkHlrInI64 o.au ∧ vkHlrInI64 o.av ∧ vkHlrInI64 o.az ∧
    array64 p
      [ BitVec.ofNat 64 o.nGen, BitVec.ofInt 64 o.tx, BitVec.ofInt 64 o.ty, BitVec.ofInt 64 o.tz
      , BitVec.ofInt 64 o.da, BitVec.ofNat 64 o.crossNormSq
      , BitVec.ofInt 64 o.vu, BitVec.ofInt 64 o.vv, BitVec.ofInt 64 o.vz
      , BitVec.ofInt 64 o.au, BitVec.ofInt 64 o.av, BitVec.ofInt 64 o.az ] m

/-- Writable 96-byte `BrepVkHlrConeSilhOut` slot at `p`. -/
@[expose] public def VkHlrConeSilhOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 12 ∧ array64 p ws m

/-- Read-only 64-byte `BrepVkHlrSceneIn` descriptor at `p`. -/
@[expose] public def VkHlrSceneInRoAt (p : BitVec 64) (tris : List VkHlrTri3Model)
    (edges : List VkHlrPolyEdgeModel) (inclCreases inclHidden : Nat) (m : Mem 64) : Prop :=
  ∃ (trisPtr edgesPtr : BitVec 64) (pad0 pad1 : Nat),
    inclCreases < 2 ^ 64 ∧ inclHidden < 2 ^ 64 ∧ pad0 < 2 ^ 64 ∧ pad1 < 2 ^ 64 ∧
    loadVal m i64 p = some trisPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 tris.length) ∧
    loadVal m i64 (p + 16#64) = some edgesPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 edges.length) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 inclCreases) ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 inclHidden) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 pad0) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pad1) ∧
    VkHlrTri3RoArrayAt trisPtr tris m ∧
    VkHlrPolyEdgeRoArrayAt edgesPtr edges m

/-- Owned 96-byte `BrepVkHlrWorkspace` header at `p`. -/
@[expose] public def VkHlrWorkspaceAt (p triPtr edgePtr splPtr : BitVec 64)
    (capT nFront scrNSpl capE nEdge ePad capS scrOcc wPad : Nat) : Mem 64 → Prop :=
  fun m =>
    capT < 2 ^ 64 ∧ nFront < 2 ^ 64 ∧ scrNSpl < 2 ^ 64 ∧
    capE < 2 ^ 64 ∧ nEdge < 2 ^ 64 ∧ ePad < 2 ^ 64 ∧
    capS < 2 ^ 64 ∧ scrOcc < 2 ^ 64 ∧ wPad < 2 ^ 64 ∧
    array64 p
      [ triPtr, BitVec.ofNat 64 capT, BitVec.ofNat 64 nFront, BitVec.ofNat 64 scrNSpl
      , edgePtr, BitVec.ofNat 64 capE, BitVec.ofNat 64 nEdge, BitVec.ofNat 64 ePad
      , splPtr, BitVec.ofNat 64 capS, BitVec.ofNat 64 scrOcc, BitVec.ofNat 64 wPad ] m

/-- Owned 32-byte `BrepVkHlrOutBuf` header at `p`. -/
@[expose] public def VkHlrOutBufAt (p segsPtr : BitVec 64) (capSegs nSegs nVis : Nat) :
    Mem 64 → Prop :=
  fun m =>
    capSegs < 2 ^ 64 ∧ nSegs < 2 ^ 64 ∧ nVis < 2 ^ 64 ∧
    array64 p
      [ segsPtr, BitVec.ofNat 64 capSegs, BitVec.ofNat 64 nSegs, BitVec.ofNat 64 nVis ] m

/-! ## 2. Exit-Insensitive `Spec.XFree` Function Contracts (All `17` Pure-GPR Functions) -/

/-- 1. `brep_vkhlr_cmp_mul_u64(a, b, c, d) -> {0, 1, 2}`. -/
@[expose] public def brepVkHlrCmpMulU64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkHlrCmpMulNat a.toNat b.toNat c.toNat d.toNat), ()) m

/-- 2. `brep_vkhlr_sign_lin2(a, x, b, y) -> {0, 1, 2}`. -/
@[expose] public def brepVkHlrSignLin2Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, x, b, y, ()) m Q _ =>
    -(2 ^ 63 : Int) < x.toInt ∧ -(2 ^ 63 : Int) < y.toInt ∧
    Q (BitVec.ofNat 64 (vkHlrSignLin2 a.toNat x.toInt b.toNat y.toInt), ()) m

/-- 3. `brep_vkhlr_check_camera(cam) -> {1, 6}`. -/
@[expose] public def brepVkHlrCheckCameraSpec : Spec [i64] [i64] :=
  fun (camPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel),
      VkHlrCameraRoAt camPtr cam m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCameraOk cam) →
        Q (rc, ()) m

/-- 4. `brep_vkhlr_classify_face(cam, nx, ny, nz) -> {0, 1, 2, 6}`. -/
@[expose] public def brepVkHlrClassifyFaceSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (camPtr, nx, ny, nz, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel),
      VkHlrCameraRoAt camPtr cam m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 6#64) →
        (rc = 6#64 ↔ ¬ (VkHlrCameraOk cam ∧ VkHlrNormalWf nx.toInt ny.toInt nz.toInt)) →
        (VkHlrCameraOk cam ∧ VkHlrNormalWf nx.toInt ny.toInt nz.toInt →
          rc = BitVec.ofNat 64 (vkHlrClassifyFaceCode cam nx.toInt ny.toInt nz.toInt)) →
        Q (rc, ()) m

/-- 5. `brep_vkhlr_project_pt(cam, pt, out) -> {1, 6}`. -/
@[expose] public def brepVkHlrProjectPtSpec : Spec [i64, i64, i64] [i64] :=
  fun (camPtr, ptPtr, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (pt : VkHlrPt3Model) (R : Mem 64 → Prop),
      (VkHlrProjPtSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrPt3RoAt ptPtr pt mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCameraOk cam ∧ VkHlrPt3Wf pt) →
        (rc = 1#64 → (VkHlrProjPtAt outPtr (vkHlrProjectPt cam pt.x pt.y pt.z) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 6. `brep_vkhlr_project_edge_seg(cam, p0, p1, edge_kind, out) -> {1, 6}`. -/
@[expose] public def brepVkHlrProjectEdgeSegSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (camPtr, p0Ptr, p1Ptr, kindBv, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (p0 p1 : VkHlrPt3Model) (R : Mem 64 → Prop),
      (VkHlrProjEdgeSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        VkHlrCameraRoAt camPtr cam mR ∧ VkHlrPt3RoAt p0Ptr p0 mR ∧ VkHlrPt3RoAt p1Ptr p1 mR) ∧
      let q0 := vkHlrProjectPt cam p0.x p0.y p0.z
      let q1 := vkHlrProjectPt cam p1.x p1.y p1.z
      let outE : VkHlrProjEdgeModel :=
        { u0 := q0.u, v0 := q0.v, z0 := q0.depth
          u1 := q1.u, v1 := q1.v, z1 := q1.depth
          edgeKind := kindBv.toNat, srcEdgeId := 0 }
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          VkHlrCameraOk cam ∧ VkHlrPt3Wf p0 ∧ VkHlrPt3Wf p1 ∧
          VkHlrProjPtBounded q0 ∧ VkHlrProjPtBounded q1) →
        (rc = 1#64 → (VkHlrProjEdgeAt outPtr outE ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 7. `brep_vkhlr_project_front_tris(cam, tris, n_tris, out_tris, cap_tris, n_out) -> {1,5,6}`. -/
@[expose] public def brepVkHlrProjectFrontTrisSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (camPtr, trisPtr, nTrisBv, outPtr, capBv, nOutPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (tris : List VkHlrTri3Model) (nOut0 : BitVec 64)
      (R : Mem 64 → Prop),
      nTrisBv = BitVec.ofNat 64 tris.length ∧
      capBv.toNat < 2 ^ 56 ∧
      (VkHlrProjTriSlots outPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrTri3RoArrayAt trisPtr tris mR) ∧
      let front := vkHlrProjectFrontTris cam tris
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          VkHlrCameraOk cam ∧ tris.length ≤ vkHlrMaxCount ∧
          (∀ (i : Nat) (hi : i < tris.length), VkHlrTri3Wf cam (tris[i]'hi)) ∧
          front.length ≤ capBv.toNat) →
        (rc = 1#64 →
          (VkHlrProjTriArrayAt outPtr front ⋆
           VkHlrProjTriSlots (outPtr + BitVec.ofNat 64 (96 * front.length))
             (capBv.toNat - front.length) ⋆
           cell64 nOutPtr (BitVec.ofNat 64 front.length) ⋆ R) m') →
        (rc ≠ 1#64 → (VkHlrProjTriSlots outPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) m') →
        Q (rc, ()) m'

/-- 8. `brep_vkhlr_emit_poly_silh_edges(cam, edges, n_edges, mode, out_buf) -> {1, 5, 6}`. -/
@[expose] public def brepVkHlrEmitPolySilhEdgesSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (camPtr, esPtr, nEsBv, modeBv, bufPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (es : List VkHlrPolyEdgeModel) (dstPtr : BitVec 64)
      (cap cnt0 pad0 : Nat) (R : Mem 64 → Prop),
      nEsBv = BitVec.ofNat 64 es.length ∧
      cap < 2 ^ 57 ∧
      (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrPolyEdgeRoArrayAt esPtr es mR) ∧
      let emitted := vkHlrEmitPolySilhEdges cam modeBv.toNat es
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          VkHlrCameraOk cam ∧ es.length ≤ vkHlrMaxCount ∧
          (∀ (i : Nat) (hi : i < es.length), VkHlrPolyEdgeWf cam (es[i]'hi)) ∧
          emitted.length ≤ cap) →
        (rc = 1#64 →
          (VkHlrEdgeBufAt bufPtr dstPtr cap emitted.length pad0 ⋆
           VkHlrProjEdgeArrayAt dstPtr emitted ⋆
           VkHlrProjEdgeSlots (dstPtr + BitVec.ofNat 64 (64 * emitted.length))
             (cap - emitted.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkHlrEdgeBufAt bufPtr dstPtr cap cnt0 pad0 ⋆ VkHlrProjEdgeSlots dstPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. `brep_vkhlr_emit_cyl_silh(cam, cyl, out) -> {1, 6}`. -/
@[expose] public def brepVkHlrEmitCylSilhSpec : Spec [i64, i64, i64] [i64] :=
  fun (camPtr, cylPtr, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (cyl : VkHlrCylInModel) (R : Mem 64 → Prop),
      (VkHlrCylSilhOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrCylInRoAt cylPtr cyl mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCameraOk cam ∧ VkHlrCylInWf cyl) →
        (rc = 1#64 → (VkHlrCylSilhOutAt outPtr (vkHlrEmitCylSilh cam cyl) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 10. `brep_vkhlr_emit_sphere_silh(cam, sph, out) -> {1, 6}`. -/
@[expose] public def brepVkHlrEmitSphereSilhSpec : Spec [i64, i64, i64] [i64] :=
  fun (camPtr, sphPtr, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (sph : VkHlrSphereInModel) (R : Mem 64 → Prop),
      (VkHlrSphereSilhOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrSphereInRoAt sphPtr sph mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCameraOk cam ∧ VkHlrSphereInWf sph) →
        (rc = 1#64 → (VkHlrSphereSilhOutAt outPtr (vkHlrEmitSphereSilh cam sph) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 11. `brep_vkhlr_emit_cone_silh(cam, cone, out) -> {1, 6}`. -/
@[expose] public def brepVkHlrEmitConeSilhSpec : Spec [i64, i64, i64] [i64] :=
  fun (camPtr, conePtr, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (cone : VkHlrConeInModel) (R : Mem 64 → Prop),
      (VkHlrConeSilhOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrCameraRoAt camPtr cam mR ∧ VkHlrConeInRoAt conePtr cone mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCameraOk cam ∧ VkHlrConeInWf cam cone) →
        (rc = 1#64 → (VkHlrConeSilhOutAt outPtr (vkHlrEmitConeSilh cam cone) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 12. `brep_vkhlr_seg_cross_param(edge, cu0, cv0, cu1, cv1, out_param) -> {0, 1, 6}`. -/
@[expose] public def brepVkHlrSegCrossParamSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (edgePtr, cu0, cv0, cu1, cv1, outPtr, ()) m Q _ =>
    ∃ (e : VkHlrProjEdgeModel) (R : Mem 64 → Prop),
      (VkHlrSplitSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrProjEdgeRoAt edgePtr e mR) ∧
      let inDom :=
        vkHlrInCoord e.u0 ∧ vkHlrInCoord e.v0 ∧ vkHlrInCoord e.u1 ∧ vkHlrInCoord e.v1 ∧
        vkHlrInCoord cu0.toInt ∧ vkHlrInCoord cv0.toInt ∧
        vkHlrInCoord cu1.toInt ∧ vkHlrInCoord cv1.toInt
      let res := vkHlrSegCrossParam e cu0.toInt cv0.toInt cu1.toInt cv1.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) →
        (rc = 6#64 ↔ ¬ inDom) →
        (rc = 6#64 → m' = m) →
        (inDom →
          (rc = 1#64 ↔ res.isSome = true) ∧
          (∀ sp, res = some sp → rc = 1#64 ∧ (VkHlrSplitAt outPtr sp ⋆ R) m') ∧
          (res = none → rc = 0#64 ∧ m' = m)) →
        Q (rc, ()) m'

/-- 13. `brep_vkhlr_sort_splits(splits, n_inout) -> {1, 6}`. -/
@[expose] public def brepVkHlrSortSplitsSpec : Spec [i64, i64] [i64] :=
  fun (splPtr, nPtr, ()) m Q _ =>
    ∃ (xs : List VkHlrSplitModel) (R : Mem 64 → Prop),
      xs.length < 2 ^ 59 ∧
      (VkHlrSplitArrayAt splPtr xs ⋆ cell64 nPtr (BitVec.ofNat 64 xs.length) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          xs.length ≤ vkHlrMaxCount ∧
          (∀ (i : Nat) (hi : i < xs.length), VkHlrSplitWf (xs[i]'hi))) →
        (rc = 1#64 →
          ∃ ys : List VkHlrSplitModel,
            ys.length ≤ xs.length ∧
            VkHlrSplitsStrictlyMono ys ∧
            VkHlrSplitsRatEquiv xs ys ∧
            (VkHlrSplitArrayAt splPtr ys ⋆
             VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * ys.length)) (xs.length - ys.length) ⋆
             cell64 nPtr (BitVec.ofNat 64 ys.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 14. `brep_vkhlr_split_edge_by_occluders(edge, tris, n_tris, splits, cap, n_out) -> {1,5,6}`. -/
@[expose] public def brepVkHlrSplitEdgeByOccludersSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (edgePtr, trisPtr, nTrisBv, splPtr, capBv, nOutPtr, ()) m Q _ =>
    ∃ (e : VkHlrProjEdgeModel) (tris : List VkHlrProjTriModel) (nOut0 : BitVec 64)
      (R : Mem 64 → Prop),
      nTrisBv = BitVec.ofNat 64 tris.length ∧
      capBv.toNat < 2 ^ 59 ∧
      (VkHlrSplitSlots splPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) m ∧
      (∀ mR, R mR → VkHlrProjEdgeRoAt edgePtr e mR ∧ VkHlrProjTriRoArrayAt trisPtr tris mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          VkHlrProjEdgeWf e ∧ tris.length ≤ vkHlrMaxCount ∧
          2 ≤ capBv.toNat ∧ capBv.toNat ≤ vkHlrMaxCount ∧
          (∀ (i : Nat) (hi : i < tris.length), VkHlrProjTriWf (tris[i]'hi)) ∧
          ∃ ys : List VkHlrSplitModel,
            ys.length ≤ capBv.toNat ∧
            VkHlrSplitsCoverUnit ys ∧
            VkHlrSplitsCoverCrossings e tris ys ∧
            (VkHlrSplitArrayAt splPtr ys ⋆
             VkHlrSplitSlots (splPtr + BitVec.ofNat 64 (16 * ys.length))
               (capBv.toNat - ys.length) ⋆
             cell64 nOutPtr (BitVec.ofNat 64 ys.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkHlrSplitSlots splPtr capBv.toNat ⋆ cell64 nOutPtr nOut0 ⋆ R) m') →
        Q (rc, ()) m'

/-- 15. `brep_vkhlr_ray_hits_tri_front(edge, p_num, q_den, tri) -> {0, 1, 6}`. -/
@[expose] public def brepVkHlrRayHitsTriFrontSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (edgePtr, pBv, qBv, triPtr, ()) m Q _ =>
    ∃ (e : VkHlrProjEdgeModel) (tri : VkHlrProjTriModel),
      VkHlrProjEdgeRoAt edgePtr e m ∧ VkHlrProjTriRoAt triPtr tri m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) →
        (rc = 6#64 ↔ ¬ (VkHlrProjEdgeWf e ∧ VkHlrProjTriWf tri ∧
          VkHlrRayParamWf pBv.toNat qBv.toNat)) →
        (VkHlrProjEdgeWf e ∧ VkHlrProjTriWf tri ∧ VkHlrRayParamWf pBv.toNat qBv.toNat →
          (rc = 1#64 ↔ vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = true) ∧
          (rc = 0#64 ↔ vkHlrRayHitsTriFront e pBv.toNat qBv.toNat tri = false)) →
        Q (rc, ()) m

/-- 16. `brep_vkhlr_classify_segment_vis(edge, sp0, sp1, tris, n_tris, occ_out) -> {0, 1, 6}`. -/
@[expose] public def brepVkHlrClassifySegmentVisSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (edgePtr, sp0Ptr, sp1Ptr, trisPtr, nTrisBv, occPtr, ()) m Q _ =>
    ∃ (e : VkHlrProjEdgeModel) (sp0 sp1 : VkHlrSplitModel) (tris : List VkHlrProjTriModel)
      (occ0 : BitVec 64) (R : Mem 64 → Prop),
      nTrisBv = BitVec.ofNat 64 tris.length ∧
      (cell64 occPtr occ0 ⋆ R) m ∧
      (∀ mR, R mR →
        VkHlrProjEdgeRoAt edgePtr e mR ∧
        VkHlrSplitRoAt sp0Ptr sp0 mR ∧
        VkHlrSplitRoAt sp1Ptr sp1 mR ∧
        VkHlrProjTriRoArrayAt trisPtr tris mR) ∧
      let w := vkHlrInteriorWitness sp0 sp1
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          VkHlrProjEdgeWf e ∧ VkHlrSplitWf sp0 ∧ VkHlrSplitWf sp1 ∧ VkHlrSplitLt sp0 sp1 ∧
          tris.length ≤ vkHlrMaxCount ∧
          (∀ (j : Nat) (hj : j < tris.length),
            VkHlrProjTriWf (tris[j]'hj) ∧
            vkHlrRayHitsTriFront e w.p w.q (tris[j]'hj) = false) ∧
          (cell64 occPtr (BitVec.ofNat 64 vkHlrNoOccluder) ⋆ R) m') →
        (rc = 0#64 →
          VkHlrProjEdgeWf e ∧ VkHlrSplitWf sp0 ∧ VkHlrSplitWf sp1 ∧ VkHlrSplitLt sp0 sp1 ∧
          tris.length ≤ vkHlrMaxCount ∧
          ∃ (j : Nat) (hj : j < tris.length),
            VkHlrProjTriWf (tris[j]'hj) ∧
            vkHlrRayHitsTriFront e w.p w.q (tris[j]'hj) = true ∧
            (cell64 occPtr (BitVec.ofNat 64 (tris[j]'hj).faceId) ⋆ R) m') →
        (rc = 6#64 →
          (¬ (VkHlrProjEdgeWf e ∧ VkHlrSplitWf sp0 ∧ VkHlrSplitWf sp1 ∧ VkHlrSplitLt sp0 sp1 ∧
              tris.length ≤ vkHlrMaxCount ∧
              ∀ (j : Nat) (hj : j < tris.length), VkHlrProjTriWf (tris[j]'hj))) ∧
          m' = m) →
        Q (rc, ()) m'

/-- 17. `brep_vkhlr_run_hlr(cam, scene, ws, out_buf) -> {1, 5, 6}`. -/
@[expose] public def brepVkHlrRunHlrSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (camPtr, scenePtr, wsPtr, outPtr, ()) m Q _ =>
    ∃ (cam : VkHlrCameraModel) (tris : List VkHlrTri3Model) (edges : List VkHlrPolyEdgeModel)
      (inclCreases inclHidden : Nat)
      (triBufPtr edgeBufPtr splBufPtr segBufPtr : BitVec 64)
      (capT nFront0 scrNSpl0 capE nEdge0 ePad0 capS scrOcc0 wPad0 : Nat)
      (capSegs nSegs0 nVis0 : Nat) (R : Mem 64 → Prop),
      capT < 2 ^ 56 ∧ capE < 2 ^ 57 ∧ capS < 2 ^ 59 ∧ capSegs < 2 ^ 56 ∧
      (VkHlrWorkspaceAt wsPtr triBufPtr edgeBufPtr splBufPtr
         capT nFront0 scrNSpl0 capE nEdge0 ePad0 capS scrOcc0 wPad0 ⋆
       VkHlrProjTriSlots triBufPtr capT ⋆
       VkHlrProjEdgeSlots edgeBufPtr capE ⋆
       VkHlrSplitSlots splBufPtr capS ⋆
       VkHlrOutBufAt outPtr segBufPtr capSegs nSegs0 nVis0 ⋆
       VkHlrOutSegSlots segBufPtr capSegs ⋆ R) m ∧
      (∀ mR, R mR →
        VkHlrCameraRoAt camPtr cam mR ∧
        VkHlrSceneInRoAt scenePtr tris edges inclCreases inclHidden mR) ∧
      let frontTris := vkHlrProjectFrontTris cam tris
      let projEdges := vkHlrEmitPolySilhEdges cam inclCreases edges
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          VkHlrCameraOk cam ∧
          tris.length ≤ vkHlrMaxCount ∧ edges.length ≤ vkHlrMaxCount ∧
          (∀ (i : Nat) (hi : i < tris.length), VkHlrTri3Wf cam (tris[i]'hi)) ∧
          (∀ (i : Nat) (hi : i < edges.length), VkHlrPolyEdgeWf cam (edges[i]'hi)) ∧
          frontTris.length ≤ capT ∧ projEdges.length ≤ capE ∧
          ∃ (segs : List VkHlrOutSegModel) (scrNSpl1 scrOcc1 : Nat),
            segs.length ≤ capSegs ∧
            (∀ (i : Nat) (hi : i < segs.length),
              VkHlrOutSegSound projEdges frontTris (segs[i]'hi)) ∧
            (VkHlrWorkspaceAt wsPtr triBufPtr edgeBufPtr splBufPtr
               capT frontTris.length scrNSpl1 capE projEdges.length ePad0
               capS scrOcc1 wPad0 ⋆
             VkHlrProjTriArrayAt triBufPtr frontTris ⋆
             VkHlrProjTriSlots (triBufPtr + BitVec.ofNat 64 (96 * frontTris.length))
               (capT - frontTris.length) ⋆
             VkHlrProjEdgeArrayAt edgeBufPtr projEdges ⋆
             VkHlrProjEdgeSlots (edgeBufPtr + BitVec.ofNat 64 (64 * projEdges.length))
               (capE - projEdges.length) ⋆
             VkHlrSplitSlots splBufPtr capS ⋆
             VkHlrOutBufAt outPtr segBufPtr capSegs segs.length
               (segs.filter (fun s => s.visFlag == vkHlrVisVisible)).length ⋆
             VkHlrOutSegArrayAt segBufPtr segs ⋆
             VkHlrOutSegSlots (segBufPtr + BitVec.ofNat 64 (96 * segs.length))
               (capSegs - segs.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ (nF1 sN1 nE1 sO1 nS1 nV1 : Nat),
            (VkHlrWorkspaceAt wsPtr triBufPtr edgeBufPtr splBufPtr
               capT nF1 sN1 capE nE1 ePad0 capS sO1 wPad0 ⋆
             VkHlrProjTriSlots triBufPtr capT ⋆
             VkHlrProjEdgeSlots edgeBufPtr capE ⋆
             VkHlrSplitSlots splBufPtr capS ⋆
             VkHlrOutBufAt outPtr segBufPtr capSegs nS1 nV1 ⋆
             VkHlrOutSegSlots segBufPtr capSegs ⋆ R) m') →
        Q (rc, ()) m'

/-! ## 3. Stage V5b / Track D Curved Analytic HLR v2 Heap Predicates & Specs (100% Additive) -/

/-- All fields of `VkHlrSurfModel` lie in LP64 struct range (`u32`/`u64`/`i64`). -/
@[expose] public def VkHlrSurfInRange (s : VkHlrSurfModel) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.frameScale < 2 ^ 64 ∧
  vkHlrInI64 s.cx ∧ vkHlrInI64 s.cy ∧ vkHlrInI64 s.cz ∧
  vkHlrInI64 s.ux ∧ vkHlrInI64 s.uy ∧ vkHlrInI64 s.uz ∧
  vkHlrInI64 s.vx ∧ vkHlrInI64 s.vy ∧ vkHlrInI64 s.vz ∧
  vkHlrInI64 s.wx ∧ vkHlrInI64 s.wy ∧ vkHlrInI64 s.wz ∧
  vkHlrInI64 s.r1 ∧ vkHlrInI64 s.r2

/-- Read-only 128-byte `BrepVkHlrSurf` at `p` (ABI-identical to `BrepVkabSurf`). -/
@[expose] public def VkHlrSurfRoAt (p : BitVec 64) (s : VkHlrSurfModel) (m : Mem 64) : Prop :=
  VkHlrSurfInRange s ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ux) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.uy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.uz) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.vx) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.vy) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.vz) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2)

/-- Owned 128-byte `BrepVkHlrCurvedSilhOut` at `p`. -/
@[expose] public def VkHlrCurvedSilhOutAt (p : BitVec 64) (o : VkHlrCurvedSilhOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.silhKind < 2 ^ 64 ∧ o.nGen < 2 ^ 64 ∧
    vkHlrInI64 o.gx ∧ vkHlrInI64 o.gy ∧ vkHlrInI64 o.gz ∧
    vkHlrInI64 o.du ∧ vkHlrInI64 o.dv ∧ vkHlrInI64 o.dw ∧
    o.rhoDSq < 2 ^ 64 ∧ vkHlrInI64 o.rOuter ∧ vkHlrInI64 o.rInner ∧
    vkHlrInI64 o.planeNx ∧ vkHlrInI64 o.planeNy ∧ vkHlrInI64 o.planeNz ∧
    o.frameScale < 2 ^ 64 ∧ o.pad < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.silhKind, BitVec.ofNat 64 o.nGen
      , BitVec.ofInt 64 o.gx, BitVec.ofInt 64 o.gy, BitVec.ofInt 64 o.gz
      , BitVec.ofInt 64 o.du, BitVec.ofInt 64 o.dv, BitVec.ofInt 64 o.dw
      , BitVec.ofNat 64 o.rhoDSq, BitVec.ofInt 64 o.rOuter, BitVec.ofInt 64 o.rInner
      , BitVec.ofInt 64 o.planeNx, BitVec.ofInt 64 o.planeNy, BitVec.ofInt 64 o.planeNz
      , BitVec.ofNat 64 o.frameScale, BitVec.ofNat 64 o.pad ] m

/-- Writable 128-byte `BrepVkHlrCurvedSilhOut` slot at `p`. -/
@[expose] public def VkHlrCurvedSilhOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Read-only 96-byte `BrepVkHlrRayOccIn` at `p`. -/
@[expose] public def VkHlrRayOccInRoAt (p : BitVec 64) (r : VkHlrRayOccInModel)
    (m : Mem 64) : Prop :=
  vkHlrInI64 r.ox ∧ vkHlrInI64 r.oy ∧ vkHlrInI64 r.oz ∧
  vkHlrInI64 r.dx ∧ vkHlrInI64 r.dy ∧ vkHlrInI64 r.dz ∧
  r.tNum < 2 ^ 64 ∧ r.tDen < 2 ^ 64 ∧ r.hasSlab < 2 ^ 64 ∧
  vkHlrInI64 r.zLo ∧ vkHlrInI64 r.zHi ∧ r.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 r.ox) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 r.oy) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 r.oz) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 r.dx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 r.dy) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 r.dz) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 r.tNum) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 r.tDen) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofNat 64 r.hasSlab) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 r.zLo) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 r.zHi) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 r.pad)

/-- Owned 64-byte `BrepVkHlrRayOccOut` at `p`. -/
@[expose] public def VkHlrRayOccOutAt (p : BitVec 64) (o : VkHlrRayOccOutModel) :
    Mem 64 → Prop :=
  fun m =>
    o.occluded < 2 ^ 64 ∧ o.surfKind < 2 ^ 64 ∧
    vkHlrInI64 o.coefA ∧ vkHlrInI64 o.coefB ∧ vkHlrInI64 o.coefC ∧
    o.discNeg < 2 ^ 64 ∧ o.nRoots < 2 ^ 64 ∧ o.pad < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 o.occluded, BitVec.ofNat 64 o.surfKind
      , BitVec.ofInt 64 o.coefA, BitVec.ofInt 64 o.coefB, BitVec.ofInt 64 o.coefC
      , BitVec.ofNat 64 o.discNeg, BitVec.ofNat 64 o.nRoots, BitVec.ofNat 64 o.pad ] m

/-- Writable 64-byte `BrepVkHlrRayOccOut` slot at `p`. -/
@[expose] public def VkHlrRayOccOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Spec 18: `brep_vkhlr_mul_i64_u64_hi(x, y)` — exact signed*unsigned high 64 bits. -/
@[expose] public def brepVkHlrMulI64U64HiSpec : Spec [i64, i64] [i64] :=
  fun (x, y, ()) m Q _ =>
    let prod : Int := x.toInt * (y.toNat : Int)
    let lo : Int := (((x * y).toNat : Nat) : Int)
    let hi : Int := (prod - lo) / (2 ^ 64 : Int)
    Q (BitVec.ofInt 64 hi, ()) m

/-- Spec 19: `brep_vkhlr_sign_quad_rat(a, b, c, p, q)` — exact 128-bit quadratic sign. -/
@[expose] public def brepVkHlrSignQuadRatSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (a, b, c, p, q, ()) m Q _ =>
    -(2 ^ 60 : Int) ≤ a.toInt ∧ a.toInt ≤ (2 ^ 60 : Int) ∧
    -(2 ^ 60 : Int) ≤ b.toInt ∧ b.toInt ≤ (2 ^ 60 : Int) ∧
    -(2 ^ 60 : Int) ≤ c.toInt ∧ c.toInt ≤ (2 ^ 60 : Int) ∧
    p.toNat ≤ 2 ^ 24 ∧ q.toNat ≤ 2 ^ 24 ∧
    Q (BitVec.ofNat 64 (vkHlrSignQuadRat a.toInt b.toInt c.toInt p.toNat q.toNat), ()) m

/-- Spec 20: `brep_vkhlr_quad_root_count(sa, sb, va_vb, ab_cl, dzero)`. -/
@[expose] public def brepVkHlrQuadRootCountSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (sa, sb, vaVb, abCl, dz, ()) m Q _ =>
    Q (BitVec.ofNat 64 (vkHlrQuadRootCount sa.toNat sb.toNat vaVb.toNat abCl.toNat dz.toNat), ()) m

/-- Spec 21: `brep_vkhlr_check_surf_v2(surf)`. -/
@[expose] public def brepVkHlrCheckSurfV2Spec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (s : VkHlrSurfModel),
      VkHlrSurfRoAt sPtr s m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrSurfV2Valid s) →
        Q (rc, ()) m

/-- Spec 22 [EXPORT 18]: `brep_vkhlr_curved_silhouette(d_view, surf, out)`. -/
@[expose] public def brepVkHlrCurvedSilhouetteSpec : Spec [i64, i64, i64] [i64] :=
  fun (dPtr, sPtr, outPtr, ()) m Q _ =>
    ∃ (d : VkHlrPt3Model) (s : VkHlrSurfModel) (R : Mem 64 → Prop),
      (VkHlrCurvedSilhOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrPt3RoAt dPtr d mR ∧ VkHlrSurfRoAt sPtr s mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrCurvedSilhOk d s) →
        (rc = 1#64 → (VkHlrCurvedSilhOutAt outPtr (vkHlrComputeCurvedSilh d s) ⋆ R) m') →
        (rc ≠ 1#64 → (VkHlrCurvedSilhOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- Spec 23 [EXPORT 19]: `brep_vkhlr_ray_quadric_occlude(ray, surf, out)`. -/
@[expose] public def brepVkHlrRayQuadricOccludeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rPtr, sPtr, outPtr, ()) m Q _ =>
    ∃ (r : VkHlrRayOccInModel) (s : VkHlrSurfModel) (R : Mem 64 → Prop),
      (VkHlrRayOccOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → VkHlrRayOccInRoAt rPtr r mR ∧ VkHlrSurfRoAt sPtr s mR) ∧
      ∀ rc m',
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ VkHlrRayOccOk r s) →
        (rc = 1#64 → (VkHlrRayOccOutAt outPtr (vkHlrComputeRayOcc r s) ⋆ R) m') →
        (rc ≠ 1#64 → (VkHlrRayOccOutSlot outPtr ⋆ R) m') →
        Q (rc, ()) m'

/-- Full canonical specification table for all `23` `brepVKernelHlr_fns` (V1 `17` + V2 `6`). -/
@[expose] public def brepVKernelHlrSpecs : List SpecEntry :=
  [ ⟨"brep_vkhlr_cmp_mul_u64", [i64, i64, i64, i64], [i64], brepVkHlrCmpMulU64Spec, false⟩
  , ⟨"brep_vkhlr_sign_lin2", [i64, i64, i64, i64], [i64], brepVkHlrSignLin2Spec, false⟩
  , ⟨"brep_vkhlr_check_camera", [i64], [i64], brepVkHlrCheckCameraSpec, false⟩
  , ⟨"brep_vkhlr_classify_face", [i64, i64, i64, i64], [i64], brepVkHlrClassifyFaceSpec, false⟩
  , ⟨"brep_vkhlr_project_pt", [i64, i64, i64], [i64], brepVkHlrProjectPtSpec, false⟩
  , ⟨"brep_vkhlr_project_edge_seg", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrProjectEdgeSegSpec, false⟩
  , ⟨"brep_vkhlr_project_front_tris", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrProjectFrontTrisSpec, false⟩
  , ⟨"brep_vkhlr_emit_poly_silh_edges", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrEmitPolySilhEdgesSpec, false⟩
  , ⟨"brep_vkhlr_emit_cyl_silh", [i64, i64, i64], [i64], brepVkHlrEmitCylSilhSpec, false⟩
  , ⟨"brep_vkhlr_emit_sphere_silh", [i64, i64, i64], [i64], brepVkHlrEmitSphereSilhSpec, false⟩
  , ⟨"brep_vkhlr_emit_cone_silh", [i64, i64, i64], [i64], brepVkHlrEmitConeSilhSpec, false⟩
  , ⟨"brep_vkhlr_seg_cross_param", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrSegCrossParamSpec, false⟩
  , ⟨"brep_vkhlr_sort_splits", [i64, i64], [i64], brepVkHlrSortSplitsSpec, false⟩
  , ⟨"brep_vkhlr_split_edge_by_occluders", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrSplitEdgeByOccludersSpec, false⟩
  , ⟨"brep_vkhlr_ray_hits_tri_front", [i64, i64, i64, i64], [i64],
      brepVkHlrRayHitsTriFrontSpec, false⟩
  , ⟨"brep_vkhlr_classify_segment_vis", [i64, i64, i64, i64, i64, i64], [i64],
      brepVkHlrClassifySegmentVisSpec, false⟩
  , ⟨"brep_vkhlr_run_hlr", [i64, i64, i64, i64], [i64], brepVkHlrRunHlrSpec, false⟩
  , ⟨"brep_vkhlr_mul_i64_u64_hi", [i64, i64], [i64], brepVkHlrMulI64U64HiSpec, false⟩
  , ⟨"brep_vkhlr_sign_quad_rat", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrSignQuadRatSpec, false⟩
  , ⟨"brep_vkhlr_quad_root_count", [i64, i64, i64, i64, i64], [i64],
      brepVkHlrQuadRootCountSpec, false⟩
  , ⟨"brep_vkhlr_check_surf_v2", [i64], [i64], brepVkHlrCheckSurfV2Spec, false⟩
  , ⟨"brep_vkhlr_curved_silhouette", [i64, i64, i64], [i64],
      brepVkHlrCurvedSilhouetteSpec, false⟩
  , ⟨"brep_vkhlr_ray_quadric_occlude", [i64, i64, i64], [i64],
      brepVkHlrRayQuadricOccludeSpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
