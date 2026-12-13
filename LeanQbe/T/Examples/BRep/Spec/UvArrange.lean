/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.UvArrange

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Stage 2a 2D UV Arrangement
  (`BRep/Spec/UvArrange.lean`)

Exit-insensitive (`Spec.XFree`), aliasing-safe contracts for all `8` pure-GPR dual-arch
Stage 2a UV arrangement & topology primitives in `BRep/Src/UvArrange.lean`:
1. `brep_key_widen_sat`: exact saturating lower/upper order-key shift.
2. `brep_ivbox3_widen_ulp`: aliasing-safe outward ULP `BrepIvBox3` expansion with box containment.
3. `brep_i64_mul_eq_i128`: exact 128-bit signed product equality over `ℤ`.
4. `brep_uv_dcel_check_twins`: exact `↔` arena-indirect DCEL twin-involution, cycle consistency,
   and `UV_POLE_EDGE` 2D retention validator.
5. `brep_uv_can_merge_collinear`: exact `↔` collinear `LINE` merge & strict 2D betweenness in `ℤ²`.
6. `brep_uv_cw_hole_probe_edge`: sound & complete lowest-slab CW hole probe edge selector.
7. `brep_uv_check_face_nesting`: exact `↔` UV face outer CCW + `k` CW hole nesting validator.
8. `brep_coplanar_faces_mergeable`: exact `↔` coplanar sub-face merge compatibility validator.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Heap Predicates -/

/-- 48-byte `BrepIvBox3` at `p` holding raw 6 order-keys `b`. -/
@[expose] public def IvBox3OrderAt (p : BitVec 64) (b : IvBox3OrderKeys) : Mem 64 → Prop :=
  array64 p [b.xmin_k, b.xmax_k, b.ymin_k, b.ymax_k, b.zmin_k, b.zmax_k]

/-- Writable 48-byte `BrepIvBox3` slot at `p`. -/
@[expose] public def IvBox3OrderSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 p ws m

/-- 32-byte `BrepUvHalfEdge` at `p`. -/
@[expose] public def UvHalfEdgeAt (p : BitVec 64) (h : UvHalfEdgeModel) : Mem 64 → Prop :=
  fun m =>
    h.vFrom < 2 ^ 32 ∧ h.vTo < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧
    h.prev < 2 ^ 32 ∧ h.loopId < 2 ^ 32 ∧ h.polyHandle < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 h.vFrom, BitVec.ofNat 32 h.vTo
      , BitVec.ofNat 32 h.twin, BitVec.ofNat 32 h.next
      , BitVec.ofNat 32 h.prev, BitVec.ofNat 32 h.loopId
      , h.flags, BitVec.ofNat 32 h.polyHandle ]) m

/-- Contiguous array of 32-byte `BrepUvHalfEdge` structs starting at `p`. -/
@[expose] public def UvHalfEdgeArrayAt (p : BitVec 64) : List UvHalfEdgeModel → Mem 64 → Prop
  | [] => emp
  | h :: rest => UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest

/-- 16-byte `BrepUvVert2` at `p`. -/
@[expose] public def UvVert2At (p : BitVec 64) (v : UvVert2Model) : Mem 64 → Prop :=
  cell64 p v.u ⋆ cell64 (p + 8#64) v.v

/-- Contiguous array of 16-byte `BrepUvVert2` structs starting at `p`. -/
@[expose] public def UvVert2ArrayAt (p : BitVec 64) : List UvVert2Model → Mem 64 → Prop
  | [] => emp
  | v :: rest => UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) rest

/-- 32-byte `BrepUvLoopDesc` at `p`. -/
@[expose] public def UvLoopDescAt (p : BitVec 64) (l : UvLoopDescModel) : Mem 64 → Prop :=
  fun m =>
    l.faceId < 2 ^ 32 ∧ l.orient < 2 ^ 32 ∧ l.enclosingLoop < 2 ^ 32 ∧ l.firstHe < 2 ^ 32 ∧
    l.edgeCnt < 2 ^ 32 ∧ l.probeHe < 2 ^ 32 ∧ l.minVert < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 l.faceId, BitVec.ofNat 32 l.orient
      , BitVec.ofNat 32 l.enclosingLoop, BitVec.ofNat 32 l.firstHe
      , BitVec.ofNat 32 l.edgeCnt, l.flags
      , BitVec.ofNat 32 l.probeHe, BitVec.ofNat 32 l.minVert ]) m

/-- Contiguous array of 32-byte `BrepUvLoopDesc` structs starting at `p`. -/
@[expose] public def UvLoopDescArrayAt (p : BitVec 64) : List UvLoopDescModel → Mem 64 → Prop
  | [] => emp
  | l :: rest => UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) rest

/-- 32-byte `BrepCoplanarFaceDesc` at `p`. -/
@[expose] public def CoplanarFaceDescAt (p : BitVec 64) (f : CoplanarFaceDescModel) :
    Mem 64 → Prop :=
  fun m =>
    f.surfId < 2 ^ 32 ∧ f.surfKind < 2 ^ 32 ∧ f.orientBit < 2 ^ 32 ∧ f.originShell < 2 ^ 32 ∧
    f.originClass < 2 ^ 32 ∧ f.kept < 2 ^ 32 ∧ f.heFirst < 2 ^ 32 ∧ f.heCnt < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 f.surfId, BitVec.ofNat 32 f.surfKind
      , BitVec.ofNat 32 f.orientBit, BitVec.ofNat 32 f.originShell
      , BitVec.ofNat 32 f.originClass, BitVec.ofNat 32 f.kept
      , BitVec.ofNat 32 f.heFirst, BitVec.ofNat 32 f.heCnt ]) m

/-! ## 2. Stage 2a UV Arrangement Contracts (`1`–`8`) -/

/-- `brep_key_widen_sat(k, d, is_upper) -> keyWidenSat k d (is_upper != 0)`. -/
@[expose] public def brepKeyWidenSatSpec : Spec [i64, i64, i64] [i64] :=
  fun (k, d, isUpper, ()) m Q _ =>
    Q (keyWidenSat k d (decide (isUpper ≠ 0#64)), ()) m

/-- `brep_ivbox3_widen_ulp(dst, src, delta_ulp)`: aliasing-safe outward ULP box expansion
certifying finiteness preservation (`IvBox3Keys.Wf`), `old ⊆ new`, order preservation,
and key containment. -/
@[expose] public def brepIvBox3WidenUlpSpec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, srcPtr, delta, ()) m Q _ =>
    ∃ (b : IvBox3OrderKeys) (R : Mem 64 → Prop),
      loadVal m i64 srcPtr = some b.xmin_k ∧
      loadVal m i64 (srcPtr + 8#64) = some b.xmax_k ∧
      loadVal m i64 (srcPtr + 16#64) = some b.ymin_k ∧
      loadVal m i64 (srcPtr + 24#64) = some b.ymax_k ∧
      loadVal m i64 (srcPtr + 32#64) = some b.zmin_k ∧
      loadVal m i64 (srcPtr + 40#64) = some b.zmax_k ∧
      (IvBox3OrderSlot dstPtr ⋆ R) m ∧
      ∀ m',
        let b' := b.widenUlp delta
        (b.AllFinite → b'.AllFinite) →
        (b.AllFinite → b.SubBox b') →
        (b.AllFinite → b.Ordered → b'.Ordered) →
        (b.toIvBox3Keys.Wf → b'.toIvBox3Keys.Wf) →
        (b.AllFinite → ∀ kx ky kz, b.ContainsKey kx ky kz → b'.ContainsKey kx ky kz) →
        (IvBox3OrderAt dstPtr b' ⋆ R) m' → Q () m'

/-- `brep_i64_mul_eq_i128(a, b, c, d) -> {0, 1}`: exact 128-bit `a*b == c*d` in `ℤ`
over ALL `i64` inputs (including `INT64_MIN`). -/
@[expose] public def brepI64MulEqI128Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (a, b, c, d, ()) m Q _ =>
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 ↔ a.toInt * b.toInt = c.toInt * d.toInt) →
      Q (rc, ()) m

/-- `brep_uv_dcel_check_twins(hes, n_he, n_verts, n_loops) -> {BREP_OK, BREP_ERR_CERT_FAIL}`. -/
@[expose] public def brepUvDcelCheckTwinsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHe, nVerts, nLoops, ()) m Q _ =>
    ∃ (hes : List UvHalfEdgeModel) (R : Mem 64 → Prop),
      hes.length = nHe.toNat ∧ hes.length < 2 ^ 56 ∧
      (UvHalfEdgeArrayAt hesPtr hes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ DcelTwinsValid hes nVerts.toNat nLoops.toNat) →
        Q (rc, ()) m

/-- `brep_uv_can_merge_collinear(hes, n_he, verts, n_verts, e1) -> {0, 1}`. -/
@[expose] public def brepUvCanMergeCollinearSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHe, vertsPtr, nVerts, e1, ()) m Q _ =>
    ∃ (hes : List UvHalfEdgeModel) (verts : List UvVert2Model) (R : Mem 64 → Prop),
      hes.length = nHe.toNat ∧ hes.length < 2 ^ 56 ∧
      verts.length = nVerts.toNat ∧ verts.length < 2 ^ 56 ∧
      (UvHalfEdgeArrayAt hesPtr hes ⋆ UvVert2ArrayAt vertsPtr verts ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ CanMergeCollinear hes verts e1.toNat) →
        (rc = 1#64 →
          ∃ (he1 : e1.toNat < hes.length) (he2 : (hes[e1.toNat]'he1).next < hes.length)
            (hv0 : (hes[e1.toNat]'he1).vFrom < verts.length)
            (hv1 : (hes[e1.toNat]'he1).vTo < verts.length)
            (hv2 : (hes[(hes[e1.toNat]'he1).next]'he2).vTo < verts.length),
            let p0 := verts[(hes[e1.toNat]'he1).vFrom]'hv0
            let p1 := verts[(hes[e1.toNat]'he1).vTo]'hv1
            let p2 := verts[(hes[(hes[e1.toNat]'he1).next]'he2).vTo]'hv2
            uvStrictBetweenInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt) →
        Q (rc, ()) m

/-- `brep_uv_cw_hole_probe_edge(hes, slab_keys, n_he, target_loop, min_vert) -> rc ≤ n_he`. -/
@[expose] public def brepUvCwHoleProbeEdgeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, slabPtr, nHe, targetLoop, minVert, ()) m Q _ =>
    ∃ (hes : List UvHalfEdgeModel) (slabKeys : List (BitVec 64)) (R : Mem 64 → Prop),
      hes.length = nHe.toNat ∧ slabKeys.length = nHe.toNat ∧ hes.length < 2 ^ 56 ∧
      (UvHalfEdgeArrayAt hesPtr hes ⋆ array64 slabPtr slabKeys ⋆ R) m ∧
      ∀ rc : BitVec 64,
        rc.toNat ≤ hes.length →
        (rc.toNat < hes.length →
          UvCwHoleProbeValid hes slabKeys targetLoop.toNat minVert.toNat rc.toNat) →
        (rc.toNat = hes.length →
          ¬ ∃ e, UvCwHoleProbeValid hes slabKeys targetLoop.toNat minVert.toNat e) →
        Q (rc, ()) m

/-- `brep_uv_check_face_nesting(loops, n_loops, face_id, face_he_cnt)` returning
`BREP_OK` or `BREP_ERR_CERT_FAIL`. -/
@[expose] public def brepUvCheckFaceNestingSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (loopsPtr, nLoops, faceId, faceHeCnt, ()) m Q _ =>
    ∃ (loops : List UvLoopDescModel) (R : Mem 64 → Prop),
      loops.length = nLoops.toNat ∧ loops.length < 2 ^ 56 ∧
      (UvLoopDescArrayAt loopsPtr loops ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ FaceNestingValid loops faceId.toNat faceHeCnt.toNat) →
        Q (rc, ()) m

/-- `brep_coplanar_faces_mergeable(f1, f2, hes, n_he, e1) -> {0, 1}`. -/
@[expose] public def brepCoplanarFacesMergeableSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (f1Ptr, f2Ptr, hesPtr, nHe, e1, ()) m Q _ =>
    ∃ (f1 f2 : CoplanarFaceDescModel) (hes : List UvHalfEdgeModel) (R : Mem 64 → Prop),
      hes.length = nHe.toNat ∧ hes.length < 2 ^ 56 ∧
      (CoplanarFaceDescAt f1Ptr f1 ⋆ CoplanarFaceDescAt f2Ptr f2 ⋆
       UvHalfEdgeArrayAt hesPtr hes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ CoplanarFacesMergeable f1 f2 hes e1.toNat) →
        Q (rc, ()) m

/-- Canonical spec table for all `8` Stage-2a pure-GPR UV arrangement functions. -/
@[expose] public def brepUvArrangeSpecs : List SpecEntry :=
  [ { name := "brep_key_widen_sat", as := [i64, i64, i64], rs := [i64],
      spec := brepKeyWidenSatSpec }
  , { name := "brep_ivbox3_widen_ulp", as := [i64, i64, i64], rs := [],
      spec := brepIvBox3WidenUlpSpec }
  , { name := "brep_i64_mul_eq_i128", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepI64MulEqI128Spec }
  , { name := "brep_uv_dcel_check_twins", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepUvDcelCheckTwinsSpec }
  , { name := "brep_uv_can_merge_collinear", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepUvCanMergeCollinearSpec }
  , { name := "brep_uv_cw_hole_probe_edge", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepUvCwHoleProbeEdgeSpec }
  , { name := "brep_uv_check_face_nesting", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepUvCheckFaceNestingSpec }
  , { name := "brep_coplanar_faces_mergeable", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepCoplanarFacesMergeableSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
