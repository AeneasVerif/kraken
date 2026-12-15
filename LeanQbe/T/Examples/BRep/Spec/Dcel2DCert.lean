/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.Dcel2D

/-!
# Arch-Free `Spec.XFree` Contracts for Phase 3b 2D Line+Conic DCEL Certificates
  (`BRep/Spec/Dcel2DCert.lean`)

Exit-insensitive (`Spec.XFree`) read-only separation-logic contracts for all `11` pure-GPR dual-arch
functions in `BRep/Src/Dcel2DCert.lean`:
* `brep_dcel2d_angle_lt`: returns `1` iff `dcel2dAngleLt a b`, else `0` (for bounded tangents).
* `brep_dcel2d_check_one_cycle`: returns `1` iff `Dcel2DOneCycleOk hes cyc`, else `0`.
* `brep_dcel2d_check_vertex_star`: returns `1` iff `Dcel2DVertexStarOk`, else `0`.
* `brep_dcel2d_check_twins`: returns `1` (`BREP_OK`) iff `Dcel2DTwinsOk hes nv nf`, else `6`.
* `brep_dcel2d_check_cycles`: returns `1` iff `Dcel2DCyclesOk hes cycles nf nc`, else `6`.
* `brep_dcel2d_check_cyclic_order`: returns `1` iff `Dcel2DCyclicOrderOk hes stars nv`, else `6`.
* `brep_dcel2d_check_euler_components`: returns `1` iff `Dcel2DEulerOk eu cycles`, else `6`.
* `brep_dcel2d_check_merge_seams`: returns `1` iff symmetric `MERGED_SEAM` cancellation holds.
* `brep_dcel2d_check_coplanar_merge`: returns `1` iff `Dcel2DCoplanarMergeOk`, else `6`.
* `brep_dcel2d_check_face_cycles`: returns `1` iff `Dcel2DFaceCyclesOk cycles faces`, else `6`.
* `brep_dcel2d_check_all`: returns `1` iff `Dcel2DAllOk eu hes cycles stars faces op`, else `6`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range & Read-Only Heap Layout Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def dcel2dInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 32-byte `BrepDcel2DHe` at `p`. -/
@[expose] public def Dcel2DHeAt (p : BitVec 64) (h : Dcel2DHeModel) (m : Mem 64) : Prop :=
  h.vFrom < 2 ^ 32 ∧ h.vTo < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧
  h.prev < 2 ^ 32 ∧ h.faceId < 2 ^ 32 ∧ h.curveId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 h.vFrom) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 h.vTo) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 h.twin) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 h.next) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 h.prev) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 h.faceId) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 h.curveId) ∧
  loadVal m i32 (p + 28#64) = some h.flags

/-- Contiguous read-only array of `BrepDcel2DHe` records (stride `32`). -/
@[expose] public def Dcel2DHeArrayAt (base : BitVec 64) (hes : List Dcel2DHeModel)
    (m : Mem 64) : Prop :=
  hes.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < hes.length),
    Dcel2DHeAt (base + BitVec.ofNat 64 (32 * i)) (hes[i]'hi) m

/-- Exact read-only layout of one 32-byte `BrepDcel2DCycle` at `p`. -/
@[expose] public def Dcel2DCycleAt (p : BitVec 64) (c : Dcel2DCycleModel) (m : Mem 64) : Prop :=
  c.faceId < 2 ^ 32 ∧ c.repHe < 2 ^ 32 ∧ c.cycleLen < 2 ^ 32 ∧ c.orient < 2 ^ 32 ∧
  c.enclosedFace < 2 ^ 32 ∧ c.heOffset < 2 ^ 32 ∧ c.compId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.repHe) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.cycleLen) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.orient) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 c.enclosedFace) ∧
  loadVal m i32 (p + 20#64) = some c.flags ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 c.heOffset) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.compId)

/-- Contiguous read-only array of `BrepDcel2DCycle` records (stride `32`). -/
@[expose] public def Dcel2DCycleArrayAt (base : BitVec 64) (cycles : List Dcel2DCycleModel)
    (m : Mem 64) : Prop :=
  cycles.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < cycles.length),
    Dcel2DCycleAt (base + BitVec.ofNat 64 (32 * i)) (cycles[i]'hi) m

/-- Exact read-only layout of one 64-byte `BrepDcel2DStarEntry` at `p`. -/
@[expose] public def Dcel2DStarEntryAt (p : BitVec 64) (s : Dcel2DStarEntryModel)
    (m : Mem 64) : Prop :=
  s.vertId < 2 ^ 64 ∧ s.heId < 2 ^ 64 ∧ s.starFirst < 2 ^ 64 ∧ s.starDeg < 2 ^ 64 ∧
  dcel2dInI64Range s.tx ∧ dcel2dInI64Range s.ty ∧ dcel2dInI64Range s.kappa ∧ s.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.vertId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.heId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.starFirst) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.starDeg) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.ty) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.kappa) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.pad)

/-- Contiguous read-only array of `BrepDcel2DStarEntry` records (stride `64`). -/
@[expose] public def Dcel2DStarArrayAt (base : BitVec 64) (stars : List Dcel2DStarEntryModel)
    (m : Mem 64) : Prop :=
  stars.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < stars.length),
    Dcel2DStarEntryAt (base + BitVec.ofNat 64 (64 * i)) (stars[i]'hi) m

/-- Exact read-only layout of one 64-byte `BrepDcel2DEuler` header at `p`. -/
@[expose] public def Dcel2DEulerAt (p : BitVec 64) (eu : Dcel2DEulerModel) (m : Mem 64) : Prop :=
  eu.nVerts < 2 ^ 64 ∧ eu.nHe < 2 ^ 64 ∧ eu.nFaces < 2 ^ 64 ∧
  eu.nCycles < 2 ^ 64 ∧ eu.nComponents < 2 ^ 64 ∧
  eu.pad0 < 2 ^ 64 ∧ eu.pad1 < 2 ^ 64 ∧ eu.pad2 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 eu.nVerts) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 eu.nHe) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 eu.nFaces) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 eu.nCycles) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 eu.nComponents) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 eu.pad0) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 eu.pad1) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 eu.pad2)

/-- Exact read-only layout of one 32-byte `BrepDcel2DMergeEntry` at `p`. -/
@[expose] public def Dcel2DMergeEntryAt (p : BitVec 64) (f : Dcel2DMergeEntryModel)
    (m : Mem 64) : Prop :=
  f.faceId < 2 ^ 32 ∧ f.inA < 2 ^ 32 ∧ f.inB < 2 ^ 32 ∧ f.kept < 2 ^ 32 ∧
  f.mergedFaceId < 2 ^ 32 ∧ f.isUnbounded < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧ f.orientBit < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 f.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 f.inA) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 f.inB) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 f.kept) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 f.mergedFaceId) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 f.isUnbounded) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 f.surfId) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 f.orientBit)

/-- Contiguous read-only array of `BrepDcel2DMergeEntry` records (stride `32`). -/
@[expose] public def Dcel2DMergeArrayAt (base : BitVec 64) (faces : List Dcel2DMergeEntryModel)
    (m : Mem 64) : Prop :=
  faces.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < faces.length),
    Dcel2DMergeEntryAt (base + BitVec.ofNat 64 (32 * i)) (faces[i]'hi) m

/-! ## 2. Phase 3b `Dcel2DCert` `Spec.XFree` Contracts (`11` Functions) -/

/-- Helper 1: `brep_dcel2d_angle_lt(a, b) -> {0, 1}` certifies `dcel2dAngleLt a b`. -/
@[expose] public def brepDcel2DAngleLtSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : Dcel2DStarEntryModel),
      Dcel2DStarEntryAt aPtr a m ∧
      Dcel2DStarEntryAt bPtr b m ∧
      dcel2dTangentBounded a.tx a.ty a.kappa ∧
      dcel2dTangentBounded b.tx b.ty b.kappa ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ dcel2dAngleLt a b) →
        Q (rc, ()) m

/-- Helper 2: `brep_dcel2d_check_one_cycle(hes, n_he, cyc) -> {0, 1}` certifies
`Dcel2DOneCycleOk hes cyc`. -/
@[expose] public def brepDcel2DCheckOneCycleSpec : Spec [i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, cycPtr, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (cyc : Dcel2DCycleModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      Dcel2DCycleAt cycPtr cyc m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ Dcel2DOneCycleOk hes cyc) →
        Q (rc, ()) m

/-- Helper 3: `brep_dcel2d_check_vertex_star(hes, n_he, stars, pos, deg, v) -> {0, 1}` certifies
`Dcel2DVertexStarOk hes stars pos.toNat deg.toNat v.toNat`. -/
@[expose] public def brepDcel2DCheckVertexStarSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, starsPtr, posBv, degBv, vBv, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      stars.length = hes.length ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      Dcel2DStarArrayAt starsPtr stars m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ Dcel2DVertexStarOk hes stars posBv.toNat degBv.toNat vBv.toNat) →
        Q (rc, ()) m

/-- 1. `brep_dcel2d_check_twins(hes, n_he, n_verts, n_faces) -> {1, 6}` certifies
`Dcel2DTwinsOk hes nVertsBv.toNat nFacesBv.toNat`. -/
@[expose] public def brepDcel2DCheckTwinsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, nVertsBv, nFacesBv, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DTwinsOk hes nVertsBv.toNat nFacesBv.toNat) →
        Q (rc, ()) m

/-- 2. `brep_dcel2d_check_cycles(hes, n_he, cycles, n_cycles, n_faces, n_comp) -> {1, 6}`
certifies `Dcel2DCyclesOk hes cycles nFacesBv.toNat nCompBv.toNat`. -/
@[expose] public def brepDcel2DCheckCyclesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, cycPtr, nCycBv, nFacesBv, nCompBv, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      nCycBv = BitVec.ofNat 64 cycles.length ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      Dcel2DCycleArrayAt cycPtr cycles m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DCyclesOk hes cycles nFacesBv.toNat nCompBv.toNat) →
        Q (rc, ()) m

/-- 3. `brep_dcel2d_check_cyclic_order(hes, n_he, stars, n_verts) -> {1, 6}` certifies
`Dcel2DCyclicOrderOk hes stars nVertsBv.toNat`. -/
@[expose] public def brepDcel2DCheckCyclicOrderSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHeBv, starsPtr, nVertsBv, ()) m Q _ =>
    ∃ (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      stars.length = hes.length ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      Dcel2DStarArrayAt starsPtr stars m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DCyclicOrderOk hes stars nVertsBv.toNat) →
        Q (rc, ()) m

/-- 4. `brep_dcel2d_check_euler_components(eu, cycles, n_cycles) -> {1, 6}` certifies
`Dcel2DEulerOk eu cycles`. -/
@[expose] public def brepDcel2DCheckEulerComponentsSpec : Spec [i64, i64, i64] [i64] :=
  fun (euPtr, cycPtr, nCycBv, ()) m Q _ =>
    ∃ (eu : Dcel2DEulerModel) (cycles : List Dcel2DCycleModel),
      nCycBv = BitVec.ofNat 64 cycles.length ∧
      Dcel2DEulerAt euPtr eu m ∧
      Dcel2DCycleArrayAt cycPtr cycles m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DEulerOk eu cycles) →
        Q (rc, ()) m

/-- Helper 4: `brep_dcel2d_check_merge_seams(faces, n_faces, hes, n_he) -> {1, 6}` certifies
symmetric `MERGED_SEAM` cancellation across all half-edges. -/
@[expose] public def brepDcel2DCheckMergeSeamsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (facesPtr, nFacesBv, hesPtr, nHeBv, ()) m Q _ =>
    ∃ (faces : List Dcel2DMergeEntryModel) (hes : List Dcel2DHeModel),
      nFacesBv = BitVec.ofNat 64 faces.length ∧
      nHeBv = BitVec.ofNat 64 hes.length ∧
      Dcel2DMergeArrayAt facesPtr faces m ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          ∀ (e : Nat) (he : e < hes.length),
            let h := hes[e]'he
            ∃ (htw : h.twin < hes.length) (hfa : h.faceId < faces.length)
              (hfb : (hes[h.twin]'htw).faceId < faces.length),
              let tw := hes[h.twin]'htw
              let fa := faces[h.faceId]'hfa
              let fb := faces[tw.faceId]'hfb
              let seam := (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
              let twSeam := (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
              (seam ↔ twSeam) ∧
              (seam ↔ h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
                fa.mergedFaceId = fb.mergedFaceId)) →
        Q (rc, ()) m

/-- 5. `brep_dcel2d_check_coplanar_merge(faces, n_faces, hes, n_he, op) -> {1, 6}` certifies
`Dcel2DCoplanarMergeOk faces hes opBv.toNat`. -/
@[expose] public def brepDcel2DCheckCoplanarMergeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (facesPtr, nFacesBv, hesPtr, nHeBv, opBv, ()) m Q _ =>
    ∃ (faces : List Dcel2DMergeEntryModel) (hes : List Dcel2DHeModel),
      nFacesBv = BitVec.ofNat 64 faces.length ∧
      nHeBv = BitVec.ofNat 64 hes.length ∧
      Dcel2DMergeArrayAt facesPtr faces m ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DCoplanarMergeOk faces hes opBv.toNat) →
        Q (rc, ()) m

/-- Helper 5: `brep_dcel2d_check_face_cycles(cycles, n_cycles, faces, n_faces) -> {1, 6}`
certifies `Dcel2DFaceCyclesOk cycles faces`. -/
@[expose] public def brepDcel2DCheckFaceCyclesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (cycPtr, nCycBv, facesPtr, nFacesBv, ()) m Q _ =>
    ∃ (cycles : List Dcel2DCycleModel) (faces : List Dcel2DMergeEntryModel),
      nCycBv = BitVec.ofNat 64 cycles.length ∧
      nFacesBv = BitVec.ofNat 64 faces.length ∧
      Dcel2DCycleArrayAt cycPtr cycles m ∧
      Dcel2DMergeArrayAt facesPtr faces m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DFaceCyclesOk cycles faces) →
        Q (rc, ()) m

/-- 6. `brep_dcel2d_check_all(eu, hes, cycles, stars, faces, op) -> {1, 6}` certifies
`Dcel2DAllOk eu hes cycles stars faces opBv.toNat`. -/
@[expose] public def brepDcel2DCheckAllSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (euPtr, hesPtr, cycPtr, starsPtr, facesPtr, opBv, ()) m Q _ =>
    ∃ (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
      (cycles : List Dcel2DCycleModel) (stars : List Dcel2DStarEntryModel)
      (faces : List Dcel2DMergeEntryModel),
      hes.length = eu.nHe ∧
      cycles.length = eu.nCycles ∧
      stars.length = eu.nHe ∧
      faces.length = eu.nFaces ∧
      Dcel2DEulerAt euPtr eu m ∧
      Dcel2DHeArrayAt hesPtr hes m ∧
      Dcel2DCycleArrayAt cycPtr cycles m ∧
      Dcel2DStarArrayAt starsPtr stars m ∧
      Dcel2DMergeArrayAt facesPtr faces m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ Dcel2DAllOk eu hes cycles stars faces opBv.toNat) →
        Q (rc, ()) m

@[expose] public def brepDcel2DCertSpecs : List SpecEntry :=
  [ { name := "brep_dcel2d_angle_lt", as := [i64, i64], rs := [i64],
      spec := brepDcel2DAngleLtSpec }
  , { name := "brep_dcel2d_check_one_cycle", as := [i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckOneCycleSpec }
  , { name := "brep_dcel2d_check_vertex_star", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckVertexStarSpec }
  , { name := "brep_dcel2d_check_twins", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckTwinsSpec }
  , { name := "brep_dcel2d_check_cycles", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckCyclesSpec }
  , { name := "brep_dcel2d_check_cyclic_order", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckCyclicOrderSpec }
  , { name := "brep_dcel2d_check_euler_components", as := [i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckEulerComponentsSpec }
  , { name := "brep_dcel2d_check_merge_seams", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckMergeSeamsSpec }
  , { name := "brep_dcel2d_check_coplanar_merge", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckCoplanarMergeSpec }
  , { name := "brep_dcel2d_check_face_cycles", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckFaceCyclesSpec }
  , { name := "brep_dcel2d_check_all", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepDcel2DCheckAllSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
