/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiProd

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Phase 6 Wave P6-4 Exact Polyhedral
  Minkowski & Chamfer Producer (`BRep/Spec/MinkowskiProd.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `14` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/MinkowskiProd.lean`:
1. `brep_minkp_support_norm`: exact `L∞`/`L1` support norm (`≥ 1`) or `-1` on invalid plane/metric.
2. `brep_minkp_offset_plane_linf`: exact single-plane erode (`dir=0`) / dilate (`dir=1`) offset.
3. `brep_minkp_check_offset_planes`: exact `↔` validator for masked offset plane arrays.
4. `brep_minkp_check_hspace_bounds`: exact `↔` validator for half-space bounds + Slater witness.
5. `brep_minkp_build_hspace_bsp`: exact right-linear `(n+2)`-node half-space `Bsp3D` builder.
6. `brep_minkp_produce_erode_bsp`: exact `L∞`/`L1` Minkowski erosion `Bsp3D` producer.
7. `brep_minkp_produce_dilate_box_bsp`: exact `8`-node rectilinear box dilation `Bsp3D` producer.
8. `brep_minkp_produce_dilate_conv_bsp`: exact convex half-space outer dilation `Bsp3D` producer.
9. `brep_minkp_make_edge_chamfer_plane`: exact integer edge bevel plane generator.
10. `brep_minkp_make_corner_chamfer_plane`: exact integer corner clip plane generator.
11. `brep_minkp_produce_chamfer_bsp`: exact polyhedral chamfer `Bsp3D` producer.
12. `brep_minkp_produce_shell_bsp`: exact `(2n+2)`-node linear-space shelling `Bsp3D` producer.
13. `brep_minkp_check_pt_in_eroded`: exact `↔` single-point eroded cavity / strict witness check.
14. `brep_minkp_check_shell_cavity_sep`: exact `↔` batch cavity vertex wall-clearance check.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-`Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Separation-Logic Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def minkpInI64Range (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 32-byte `BrepMinkPlane` at `p`. -/
@[expose] public def MinkPlaneRoAt (p : BitVec 64) (pl : Plane3D) (m : Mem 64) : Prop :=
  minkpInI64Range pl.a ∧ minkpInI64Range pl.b ∧
  minkpInI64Range pl.c ∧ minkpInI64Range pl.d ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pl.a) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pl.b) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pl.c) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pl.d)

/-- Contiguous read-only array of `BrepMinkPlane` records (stride `32`). -/
@[expose] public def MinkPlaneRoArrayAt (base : BitVec 64) (planes : List Plane3D)
    (m : Mem 64) : Prop :=
  planes.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < planes.length),
    MinkPlaneRoAt (base + BitVec.ofNat 64 (32 * i)) (planes[i]'hi) m

/-- Owned separation-logic 32-byte `BrepMinkPlane` at `p`. -/
@[expose] public def MinkPlaneAt (p : BitVec 64) (pl : Plane3D) : Mem 64 → Prop :=
  fun m =>
    minkpInI64Range pl.a ∧ minkpInI64Range pl.b ∧
    minkpInI64Range pl.c ∧ minkpInI64Range pl.d ∧
    array64 p
      [ BitVec.ofInt 64 pl.a, BitVec.ofInt 64 pl.b
      , BitVec.ofInt 64 pl.c, BitVec.ofInt 64 pl.d ] m

/-- Writable uninitialized 32-byte `BrepMinkPlane` slot at `p`. -/
@[expose] public def MinkPlaneSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Exact read-only layout of one 48-byte `BrepMinkBox` at `p`. -/
@[expose] public def MinkBoxRoAt (p : BitVec 64) (b : MinkBoxModel) (m : Mem 64) : Prop :=
  minkpInI64Range b.x0 ∧ minkpInI64Range b.x1 ∧
  minkpInI64Range b.y0 ∧ minkpInI64Range b.y1 ∧
  minkpInI64Range b.z0 ∧ minkpInI64Range b.z1 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 b.x0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 b.x1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 b.y0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 b.y1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.z0) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.z1)

/-- Exact read-only layout of one 32-byte `BrepMinkShellParams` at `p`. -/
@[expose] public def MinkShellParamsRoAt (p : BitVec 64) (sp : MinkShellParamsModel)
    (m : Mem 64) : Prop :=
  minkpInI64Range sp.radius ∧ sp.metricKind < 2 ^ 64 ∧
  sp.openMask < 2 ^ 64 ∧ sp.strict < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 sp.radius) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 sp.metricKind) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 sp.openMask) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sp.strict)

/-- Exact read-only layout of one 32-byte `BrepBsp3DVert` at `p`. -/
@[expose] public def MinkpVertRoAt (p : BitVec 64) (v : Bsp3DVertModel) (m : Mem 64) : Prop :=
  minkpInI64Range v.x ∧ minkpInI64Range v.y ∧ minkpInI64Range v.z ∧ v.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.pad)

/-- Contiguous read-only array of `BrepBsp3DVert` records (stride `32`). -/
@[expose] public def MinkpVertRoArrayAt (base : BitVec 64) (verts : List Bsp3DVertModel)
    (m : Mem 64) : Prop :=
  verts.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < verts.length),
    MinkpVertRoAt (base + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m

/-- Owned separation-logic 64-byte `BrepBsp3DNode` at `p` (identical layout to `Bsp3D`). -/
@[expose] public def MinkpNodeAt (p : BitVec 64) (nd : Bsp3DNodeModel) : Mem 64 → Prop :=
  fun m =>
    minkpInI64Range nd.a ∧ minkpInI64Range nd.b ∧
    minkpInI64Range nd.c ∧ minkpInI64Range nd.d ∧
    nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧
    nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 nd.a, BitVec.ofInt 64 nd.b
      , BitVec.ofInt 64 nd.c, BitVec.ofInt 64 nd.d
      , BitVec.ofNat 64 nd.isLeaf, BitVec.ofNat 64 nd.solid
      , BitVec.ofNat 64 nd.childNeg, BitVec.ofNat 64 nd.childPos ] m

/-- Writable uninitialized 64-byte `BrepBsp3DNode` slot at `p`. -/
@[expose] public def MinkpNodeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepBsp3DNode` records starting at `p` (stride `64`). -/
@[expose] public def MinkpNodeArrayAt (p : BitVec 64) : List Bsp3DNodeModel → Mem 64 → Prop
  | [] => emp
  | nd :: rest => MinkpNodeAt p nd ⋆ MinkpNodeArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepBsp3DNode` slots starting at `p` (stride `64`). -/
@[expose] public def MinkpNodeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => MinkpNodeSlot p ⋆ MinkpNodeSlots (p + 64#64) n

/-- Owned 32-byte `BrepBsp3DBuf` header at `p` (identical layout to `Bsp3D`). -/
@[expose] public def MinkpBufAt (p dstPtr : BitVec 64) (cap count pad : Nat) : Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p
      [ dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 pad ] m

/-! ## 2. Phase 6 Wave P6-4 `Spec.XFree` Contracts (`14` Functions) -/

/-- 1. `brep_minkp_support_norm(pl, metric_kind) -> h | -1`: exact `L∞`/`L1` support norm
when `pl.Bounded ∧ metric_kind ≤ 1`, else `-1`. -/
@[expose] public def brepMinkpSupportNormSpec : Spec [i64, i64] [i64] :=
  fun (plPtr, mkBv, ()) m Q _ =>
    ∃ (pl : Plane3D),
      MinkPlaneRoAt plPtr pl m ∧
      ∀ (rc : BitVec 64),
        ((pl.Bounded ∧ mkBv.toNat ≤ 1) →
          rc = BitVec.ofInt 64 (minkpSupportNorm pl mkBv.toNat)) →
        (¬ (pl.Bounded ∧ mkBv.toNat ≤ 1) → rc = BitVec.ofInt 64 (-1)) →
        Q (rc, ()) m

/-- 2. `brep_minkp_offset_plane_linf(in_pl, radius, metric_kind, dir, out_pl) -> {1, 6}`:
computes exact `minkpOffsetPlane pl r metric_kind dir` into `out_pl` iff `minkpOffsetPlaneOk`. -/
@[expose] public def brepMinkpOffsetPlaneLinfSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, rBv, mkBv, dirBv, outPtr, ()) m Q _ =>
    ∃ (pl : Plane3D) (R : Mem 64 → Prop),
      (MinkPlaneSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoAt inPtr pl mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ minkpOffsetPlaneOk pl rBv.toInt mkBv.toNat dirBv.toNat) →
        (rc = 1#64 →
          (MinkPlaneAt outPtr (minkpOffsetPlane pl rBv.toInt mkBv.toNat dirBv.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 3. `brep_minkp_check_offset_planes(planes, n_planes, r, mk, dir, open_mask) -> {1, 6}`:
exact `↔` read-only validator for masked offset half-space arrays. -/
@[expose] public def brepMinkpCheckOffsetPlanesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, rBv, mkBv, dirBv, omBv, ()) m Q _ =>
    ∃ (planes : List Plane3D),
      nBv = BitVec.ofNat 64 planes.length ∧
      MinkPlaneRoArrayAt planesPtr planes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat dirBv.toNat omBv.toNat) →
        Q (rc, ()) m

/-- 4. `brep_minkp_check_hspace_bounds(planes, n_planes, wit_pt) -> {1, 6}`:
exact `↔` read-only validator certifying `MinkpHspaceBoundsOk planes wit.pt`. -/
@[expose] public def brepMinkpCheckHspaceBoundsSpec : Spec [i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, witPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (wit : Bsp3DVertModel),
      nBv = BitVec.ofNat 64 planes.length ∧
      MinkPlaneRoArrayAt planesPtr planes m ∧
      MinkpVertRoAt witPtr wit m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ MinkpHspaceBoundsOk planes wit.pt) →
        Q (rc, ()) m

/-- 5. `brep_minkp_build_hspace_bsp(planes, n_planes, out) -> {1, 5, 6}`:
builds exact `(n + 2)`-node `minkpBuildHspaceNodes planes` into `out`. -/
@[expose] public def brepMinkpBuildHspaceBspSpec : Spec [i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, outPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nBv = BitVec.ofNat 64 planes.length ∧
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoArrayAt planesPtr planes mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let valid :=
          0 < planes.length ∧ planes.length ≤ minkpMaxPlanes ∧
          ∀ (i : Nat) (hi : i < planes.length), (planes[i]'hi).Bounded
        let outNodes := minkpBuildHspaceNodes planes
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid ∧ planes.length + 2 ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
             (cap - (planes.length + 2)) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 6. `brep_minkp_produce_erode_bsp(planes, n_planes, r, mk, open_mask, out) -> {1, 5, 6}`:
produces exact eroded `(n + 2)`-node `Bsp3D` tree for `A ⊖_mask B_r`. -/
@[expose] public def brepMinkpProduceErodeBspSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, rBv, mkBv, omBv, outPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nBv = BitVec.ofNat 64 planes.length ∧
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoArrayAt planesPtr planes mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let valid := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat
        let eroded := minkpMaskedPlanes planes rBv.toInt mkBv.toNat 0 omBv.toNat
        let outNodes := minkpBuildHspaceNodes eroded
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid ∧ planes.length + 2 ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
             (cap - (planes.length + 2)) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 7a. Internal helper: `brep_minkp_check_axis_dilate(lo, hi, r) -> {1, 6}` validates one axis
interval `[lo, hi]` and its dilated interval `[lo - r, hi + r]` within `[-2^18, 2^18]`. -/
@[expose] public def brepMinkpCheckAxisDilateSpec : Spec [i64, i64, i64] [i64] :=
  fun (loBv, hiBv, rBv, ()) m Q _ =>
    minkpValidRadius rBv.toInt ∧
    ∀ (rc : BitVec 64),
      let ok :=
        -bsp3dCoordBound ≤ loBv.toInt ∧ loBv.toInt ≤ bsp3dCoordBound ∧
        -bsp3dCoordBound ≤ hiBv.toInt ∧ hiBv.toInt ≤ bsp3dCoordBound ∧
        loBv.toInt < hiBv.toInt ∧
        -bsp3dCoordBound ≤ loBv.toInt - rBv.toInt ∧ loBv.toInt - rBv.toInt ≤ bsp3dCoordBound ∧
        -bsp3dCoordBound ≤ hiBv.toInt + rBv.toInt ∧ hiBv.toInt + rBv.toInt ≤ bsp3dCoordBound
      (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ ok) →
      Q (rc, ()) m

/-- 7b. Internal helper: `brep_minkp_write_axis_slab(dst, idx, axis, lo, hi) -> 1` writes two
opposite axis-aligned slab nodes at `dst[idx]` and `dst[idx + 1]`. -/
@[expose] public def brepMinkpWriteAxisSlabSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (dstPtr, idxBv, axisBv, loBv, hiBv, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      idxBv.toNat ≤ 4 ∧
      axisBv.toNat ≤ 2 ∧
      -minkpCoordBound ≤ loBv.toInt ∧ loBv.toInt ≤ minkpCoordBound ∧
      -minkpCoordBound ≤ hiBv.toInt ∧ hiBv.toInt ≤ minkpCoordBound ∧
      (MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * idxBv.toNat)) 2 ⋆ R) m ∧
      ∀ (m' : Mem 64),
        let na : Int := if axisBv.toNat == 0 then 1 else 0
        let nb : Int := if axisBv.toNat == 1 then 1 else 0
        let nc : Int := if axisBv.toNat == 2 then 1 else 0
        let n0 := minkpInternalNode ⟨-na, -nb, -nc, loBv.toInt⟩ (idxBv.toNat + 1) 7
        let n1 := minkpInternalNode ⟨na, nb, nc, -hiBv.toInt⟩ (idxBv.toNat + 2) 7
        (MinkpNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * idxBv.toNat)) [n0, n1] ⋆ R) m' →
        Q (1#64, ()) m'

/-- 7. `brep_minkp_produce_dilate_box_bsp(box, radius, out) -> {1, 5, 6}`:
produces exact `8`-node `Bsp3D` tree for `box ⊕ [-r, r]³`. -/
@[expose] public def brepMinkpProduceDilateBoxBspSpec : Spec [i64, i64, i64] [i64] :=
  fun (boxPtr, rBv, outPtr, ()) m Q _ =>
    ∃ (box : MinkBoxModel) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkBoxRoAt boxPtr box mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let outNodes := minkpBuildHspaceNodes (box.dilated rBv.toInt).planes
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ box.DilateOk rBv.toInt ∧ 8 ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap 8 pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 8)) (cap - 8) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 8. `brep_minkp_produce_dilate_conv_bsp(planes, n_planes, r, mk, out) -> {1, 5, 6}`:
produces exact `(n + 2)`-node outer-dilated half-space `Bsp3D` tree (`d_i - r * h_i`). -/
@[expose] public def brepMinkpProduceDilateConvBspSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, rBv, mkBv, outPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nBv = BitVec.ofNat 64 planes.length ∧
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoArrayAt planesPtr planes mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let valid := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 1 0
        let dilated := minkpMaskedPlanes planes rBv.toInt mkBv.toNat 1 0
        let outNodes := minkpBuildHspaceNodes dilated
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid ∧ planes.length + 2 ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
             (cap - (planes.length + 2)) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 8b. Internal helper: `brep_minkp_store_checked_plane(a, b, c, d, out) -> {1, 6}` validates
a plane `⟨a.toInt, b.toInt, c.toInt, d.toInt⟩` as `Plane3D.Bounded` and writes it to `out`. -/
@[expose] public def brepMinkpStoreCheckedPlaneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (aBv, bBv, cBv, dBv, outPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (MinkPlaneSlot outPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let pl : Plane3D := ⟨aBv.toInt, bBv.toInt, cBv.toInt, dBv.toInt⟩
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ pl.Bounded) →
        (rc = 1#64 → (MinkPlaneAt outPtr pl ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 9. `brep_minkp_make_edge_chamfer_plane(p1, p2, s1, s2, setback, out) -> {1, 6}`:
produces exact integer edge bevel plane `minkpEdgeChamferPlane p1 p2 s1 s2 setback`. -/
@[expose] public def brepMinkpMakeEdgeChamferPlaneSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, s1Bv, s2Bv, sbBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 : Plane3D) (R : Mem 64 → Prop),
      (MinkPlaneSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoAt p1Ptr p1 mR ∧ MinkPlaneRoAt p2Ptr p2 mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ minkpEdgeChamferOk p1 p2 s1Bv.toInt s2Bv.toInt sbBv.toInt) →
        (rc = 1#64 →
          (MinkPlaneAt outPtr
            (minkpEdgeChamferPlane p1 p2 s1Bv.toInt s2Bv.toInt sbBv.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 10. `brep_minkp_make_corner_chamfer_plane(p1, p2, p3, setback, out) -> {1, 6}`:
produces exact integer corner clip plane `minkpCornerChamferPlane p1 p2 p3 setback`. -/
@[expose] public def brepMinkpMakeCornerChamferPlaneSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, p3Ptr, sbBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 p3 : Plane3D) (R : Mem 64 → Prop),
      (MinkPlaneSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR →
        MinkPlaneRoAt p1Ptr p1 mR ∧ MinkPlaneRoAt p2Ptr p2 mR ∧ MinkPlaneRoAt p3Ptr p3 mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ minkpCornerChamferOk p1 p2 p3 sbBv.toInt) →
        (rc = 1#64 →
          (MinkPlaneAt outPtr (minkpCornerChamferPlane p1 p2 p3 sbBv.toInt) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 11. `brep_minkp_produce_chamfer_bsp(base, n_base, chamfers, n_chamfer, out) -> {1, 5, 6}`:
produces exact `(n_base + n_chamfer + 2)`-node `Bsp3D` tree for `base ++ chamfers`. -/
@[expose] public def brepMinkpProduceChamferBspSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (basePtr, nBaseBv, chPtr, nChBv, outPtr, ()) m Q _ =>
    ∃ (base ch : List Plane3D) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nBaseBv = BitVec.ofNat 64 base.length ∧
      nChBv = BitVec.ofNat 64 ch.length ∧
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoArrayAt basePtr base mR ∧ MinkPlaneRoArrayAt chPtr ch mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let valid :=
          0 < base.length ∧ base.length + ch.length ≤ minkpMaxPlanes ∧
          (∀ (i : Nat) (hi : i < base.length), (base[i]'hi).Bounded) ∧
          (∀ (j : Nat) (hj : j < ch.length), (ch[j]'hj).Bounded)
        let nAll := base.length + ch.length
        let outNodes := minkpBuildHspaceNodes (base ++ ch)
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid ∧ nAll + 2 ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap (nAll + 2) pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (nAll + 2)))
             (cap - (nAll + 2)) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 12. `brep_minkp_produce_shell_bsp(planes, n_planes, wall_r, mk, open_mask, out) -> {1, 5, 6}`:
produces exact `(2*n + 2)`-node linear-space `Bsp3D` tree for `A \ (A ⊖_mask B_r)`. -/
@[expose] public def brepMinkpProduceShellBspSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, rBv, mkBv, omBv, outPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (dstPtr : BitVec 64) (cap count0 pad : Nat)
      (R : Mem 64 → Prop),
      nBv = BitVec.ofNat 64 planes.length ∧
      cap < 2 ^ 57 ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap ⋆ R) m ∧
      (∀ mR, R mR → MinkPlaneRoArrayAt planesPtr planes mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let valid := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat
        let total := 2 * planes.length + 2
        let outNodes := minkpBuildShellNodes planes rBv.toInt mkBv.toNat omBv.toNat
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid ∧ total ≤ cap) →
        (rc = 1#64 →
          (MinkpBufAt outPtr dstPtr cap total pad ⋆
           MinkpNodeArrayAt dstPtr outNodes ⋆
           MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * total)) (cap - total) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 13. `brep_minkp_check_pt_in_eroded(planes, n_planes, v, params) -> {1, 6}`:
exact `↔` read-only eroded cavity membership (`strict=0`) / strict witness (`strict=1`). -/
@[expose] public def brepMinkpCheckPtInErodedSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, vPtr, paramsPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (v : Bsp3DVertModel) (sp : MinkShellParamsModel),
      nBv = BitVec.ofNat 64 planes.length ∧
      MinkPlaneRoArrayAt planesPtr planes m ∧
      MinkpVertRoAt vPtr v m ∧
      MinkShellParamsRoAt paramsPtr sp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ MinkpPtInEroded planes v.pt sp) →
        Q (rc, ()) m

/-- 14. `brep_minkp_check_shell_cavity_sep(planes, n_planes, verts, n_verts, params) -> {1, 6}`:
exact `↔` read-only batch cavity vertex wall-thickness separation & witness validator. -/
@[expose] public def brepMinkpCheckShellCavitySepSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (planesPtr, nBv, vertsPtr, nVertsBv, paramsPtr, ()) m Q _ =>
    ∃ (planes : List Plane3D) (verts : List Bsp3DVertModel) (sp : MinkShellParamsModel),
      nBv = BitVec.ofNat 64 planes.length ∧
      nVertsBv = BitVec.ofNat 64 verts.length ∧
      MinkPlaneRoArrayAt planesPtr planes m ∧
      MinkpVertRoArrayAt vertsPtr verts m ∧
      MinkShellParamsRoAt paramsPtr sp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ MinkpShellCavitySepOk planes verts sp) →
        Q (rc, ()) m

@[expose] public def brepMinkowskiProdSpecs : List SpecEntry :=
  [ { name := "brep_minkp_support_norm", as := [i64, i64], rs := [i64],
      spec := brepMinkpSupportNormSpec }
  , { name := "brep_minkp_offset_plane_linf", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpOffsetPlaneLinfSpec }
  , { name := "brep_minkp_check_offset_planes", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpCheckOffsetPlanesSpec }
  , { name := "brep_minkp_check_hspace_bounds", as := [i64, i64, i64], rs := [i64],
      spec := brepMinkpCheckHspaceBoundsSpec }
  , { name := "brep_minkp_build_hspace_bsp", as := [i64, i64, i64], rs := [i64],
      spec := brepMinkpBuildHspaceBspSpec }
  , { name := "brep_minkp_produce_erode_bsp", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpProduceErodeBspSpec }
  , { name := "brep_minkp_check_axis_dilate", as := [i64, i64, i64], rs := [i64],
      spec := brepMinkpCheckAxisDilateSpec }
  , { name := "brep_minkp_write_axis_slab", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpWriteAxisSlabSpec }
  , { name := "brep_minkp_produce_dilate_box_bsp", as := [i64, i64, i64], rs := [i64],
      spec := brepMinkpProduceDilateBoxBspSpec }
  , { name := "brep_minkp_produce_dilate_conv_bsp", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpProduceDilateConvBspSpec }
  , { name := "brep_minkp_store_checked_plane", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpStoreCheckedPlaneSpec }
  , { name := "brep_minkp_make_edge_chamfer_plane", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepMinkpMakeEdgeChamferPlaneSpec }
  , { name := "brep_minkp_make_corner_chamfer_plane", as := [i64, i64, i64, i64, i64],
      rs := [i64], spec := brepMinkpMakeCornerChamferPlaneSpec }
  , { name := "brep_minkp_produce_chamfer_bsp", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpProduceChamferBspSpec }
  , { name := "brep_minkp_produce_shell_bsp", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpProduceShellBspSpec }
  , { name := "brep_minkp_check_pt_in_eroded", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpCheckPtInErodedSpec }
  , { name := "brep_minkp_check_shell_cavity_sep", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepMinkpCheckShellCavitySepSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
