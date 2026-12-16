/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.QuadricSsi

/-!
# Arch-Free `Spec.XFree` Contracts for Phase 5b 3D Quadric/Torus SSI Certificates
  (`BRep/Spec/QuadricSsiCert.lean`)

Exit-insensitive (`Spec.XFree`) read-only separation-logic contracts for all `12` pure-GPR
dual-arch functions in `BRep/Src/QuadricSsiCert.lean`:
1. `brep_qssi_sector_jet_lt`: returns `1` iff `qssiSectorJetLt a b`, else `0`.
2. `brep_qssi_check_surfaces`: returns `1` iff `QssiSurfsOk surfs`, else `6`.
3. `brep_qssi_check_vert_deg`: returns `1` iff `QssiVertDegOk branches vId expectedDeg`, else `6`.
4. `brep_qssi_check_verts`: returns `1` iff `QssiVertsOk verts branches nSurfs`, else `6`.
5. `brep_qssi_check_branches`: returns `1` iff `QssiBranchesOk verts branches nSurfs nSectors`,
   else `6`.
6. `brep_qssi_check_one_branch_sectors`: returns `1` iff `QssiOneBranchSectorsOk`, else `6`.
7. `brep_qssi_check_edge_sectors`: returns `1` iff `QssiEdgeSectorsOk`, else `6`.
8. `brep_qssi_check_cells`: returns `1` iff `QssiCellsOk cells op`, else `6`.
9. `brep_qssi_check_cells_boundary`: returns `1` iff `QssiCellsBoundaryOk`, else `6`.
10. `brep_qssi_check_branch_parity`: returns `1` iff `QssiBranchParityOk`, else `6`.
11. `brep_qssi_check_sector_face_parity`: returns `1` iff `QssiSectorFaceParityOk`, else `6`.
12. `brep_qssi_check_all`: returns `1` iff `QssiAllOk`, else `6`.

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
@[expose] public def qssiInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of one 64-byte `BrepQssiSurf` at `p`. -/
@[expose] public def QssiSurfAt (p : BitVec 64) (s : QssiSurfModel) (m : Mem 64) : Prop :=
  s.surfId < 2 ^ 32 ∧ s.kind < 2 ^ 32 ∧ s.solidId < 2 ^ 32 ∧
  qssiInI64Range s.ax ∧ qssiInI64Range s.ay ∧ qssiInI64Range s.az ∧
  qssiInI64Range s.param1 ∧ qssiInI64Range s.param2 ∧ s.denom < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 s.solidId) ∧
  loadVal m i32 (p + 12#64) = some s.flags ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.ax) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.ay) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.az) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.param1) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.param2) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.denom)

/-- Contiguous read-only array of `BrepQssiSurf` records (stride `64`). -/
@[expose] public def QssiSurfArrayAt (base : BitVec 64) (surfs : List QssiSurfModel)
    (m : Mem 64) : Prop :=
  surfs.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < surfs.length),
    QssiSurfAt (base + BitVec.ofNat 64 (64 * i)) (surfs[i]'hi) m

/-- Exact read-only layout of one 32-byte `BrepQssiVert` at `p`. -/
@[expose] public def QssiVertAt (p : BitVec 64) (v : QssiVertModel) (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 32 ∧ v.expectedDeg < 2 ^ 32 ∧ v.critKind < 2 ^ 32 ∧
  v.surfA < 2 ^ 32 ∧ v.surfB < 2 ^ 32 ∧ v.algDeg < 2 ^ 32 ∧ v.pad < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 v.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 v.expectedDeg) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 v.critKind) ∧
  loadVal m i32 (p + 12#64) = some v.flags ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 v.surfA) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 v.surfB) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 v.algDeg) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 v.pad)

/-- Contiguous read-only array of `BrepQssiVert` records (stride `32`). -/
@[expose] public def QssiVertArrayAt (base : BitVec 64) (verts : List QssiVertModel)
    (m : Mem 64) : Prop :=
  verts.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < verts.length),
    QssiVertAt (base + BitVec.ofNat 64 (32 * i)) (verts[i]'hi) m

/-- Exact read-only layout of one 64-byte `BrepQssiBranch` at `p`. -/
@[expose] public def QssiBranchAt (p : BitVec 64) (b : QssiBranchModel) (m : Mem 64) : Prop :=
  b.branchId < 2 ^ 32 ∧ b.surfA < 2 ^ 32 ∧ b.surfB < 2 ^ 32 ∧
  b.v0 < 2 ^ 32 ∧ b.v1 < 2 ^ 32 ∧ b.uvCurveA < 2 ^ 32 ∧ b.uvCurveB < 2 ^ 32 ∧
  qssiInI64Range b.tLo ∧ qssiInI64Range b.tHi ∧
  b.sectorFirst < 2 ^ 64 ∧ b.sectorDeg < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.branchId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.surfA) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.surfB) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.v0) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 b.v1) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 b.uvCurveA) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 b.uvCurveB) ∧
  loadVal m i32 (p + 28#64) = some b.flags ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 b.tLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 b.tHi) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 b.sectorFirst) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 b.sectorDeg)

/-- Contiguous read-only array of `BrepQssiBranch` records (stride `64`). -/
@[expose] public def QssiBranchArrayAt (base : BitVec 64) (branches : List QssiBranchModel)
    (m : Mem 64) : Prop :=
  branches.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < branches.length),
    QssiBranchAt (base + BitVec.ofNat 64 (64 * i)) (branches[i]'hi) m

/-- Exact read-only layout of one 64-byte `BrepQssiSector` at `p`. -/
@[expose] public def QssiSectorAt (p : BitVec 64) (s : QssiSectorModel) (m : Mem 64) : Prop :=
  s.branchId < 2 ^ 32 ∧ s.faceId < 2 ^ 32 ∧ s.cellCw < 2 ^ 32 ∧
  s.cellCcw < 2 ^ 32 ∧ s.orientBit < 2 ^ 32 ∧
  qssiInI64Range s.tx ∧ qssiInI64Range s.ty ∧ qssiInI64Range s.kappa ∧
  s.surfId < 2 ^ 64 ∧ s.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.branchId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.faceId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 s.cellCw) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 s.cellCcw) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 s.orientBit) ∧
  loadVal m i32 (p + 20#64) = some s.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.ty) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.kappa) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 s.surfId) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.pad)

/-- Contiguous read-only array of `BrepQssiSector` records (stride `64`). -/
@[expose] public def QssiSectorArrayAt (base : BitVec 64) (sectors : List QssiSectorModel)
    (m : Mem 64) : Prop :=
  sectors.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < sectors.length),
    QssiSectorAt (base + BitVec.ofNat 64 (64 * i)) (sectors[i]'hi) m

/-- Exact read-only layout of one 32-byte `BrepQssiCell` at `p`. -/
@[expose] public def QssiCellAt (p : BitVec 64) (c : QssiCellModel) (m : Mem 64) : Prop :=
  c.cellId < 2 ^ 32 ∧ c.inA < 2 ^ 32 ∧ c.inB < 2 ^ 32 ∧ c.kept < 2 ^ 32 ∧
  c.isUnbounded < 2 ^ 32 ∧ c.compId < 2 ^ 32 ∧ c.pad < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.cellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.inA) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.inB) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.kept) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 c.isUnbounded) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 c.compId) ∧
  loadVal m i32 (p + 24#64) = some c.flags ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.pad)

/-- Contiguous read-only array of `BrepQssiCell` records (stride `32`). -/
@[expose] public def QssiCellArrayAt (base : BitVec 64) (cells : List QssiCellModel)
    (m : Mem 64) : Prop :=
  cells.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < cells.length),
    QssiCellAt (base + BitVec.ofNat 64 (32 * i)) (cells[i]'hi) m

/-- Exact read-only layout of one 32-byte `BrepQssiFace` at `p`. -/
@[expose] public def QssiFaceAt (p : BitVec 64) (f : QssiFaceModel) (m : Mem 64) : Prop :=
  f.faceId < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧ f.cellPos < 2 ^ 32 ∧ f.cellNeg < 2 ^ 32 ∧
  f.onBoundary < 2 ^ 32 ∧ f.flip < 2 ^ 32 ∧ f.uvLoopId < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 f.faceId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 f.surfId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 f.cellPos) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 f.cellNeg) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 f.onBoundary) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 f.flip) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 f.uvLoopId) ∧
  loadVal m i32 (p + 28#64) = some f.flags

/-- Contiguous read-only array of `BrepQssiFace` records (stride `32`). -/
@[expose] public def QssiFaceArrayAt (base : BitVec 64) (faces : List QssiFaceModel)
    (m : Mem 64) : Prop :=
  faces.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < faces.length),
    QssiFaceAt (base + BitVec.ofNat 64 (32 * i)) (faces[i]'hi) m

/-- Exact read-only layout of 128-byte `BrepQssiCert` pointing to all 6 contiguous tables. -/
@[expose] public def QssiCertAt (p : BitVec 64) (meta_ : QssiCertMetaModel)
    (surfs : List QssiSurfModel) (verts : List QssiVertModel)
    (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
    (cells : List QssiCellModel) (faces : List QssiFaceModel)
    (m : Mem 64) : Prop :=
  ∃ (pSurfs pVerts pBranches pSectors pCells pFaces : BitVec 64),
    meta_.nSurfs < 2 ^ 64 ∧ meta_.nVerts < 2 ^ 64 ∧ meta_.nBranches < 2 ^ 64 ∧
    meta_.nSectors < 2 ^ 64 ∧ meta_.nCells < 2 ^ 64 ∧ meta_.nFaces < 2 ^ 64 ∧
    meta_.op < 2 ^ 64 ∧ meta_.flags < 2 ^ 64 ∧
    meta_.pad0 < 2 ^ 64 ∧ meta_.pad1 < 2 ^ 64 ∧
    meta_.nSurfs = surfs.length ∧ meta_.nVerts = verts.length ∧
    meta_.nBranches = branches.length ∧ meta_.nSectors = sectors.length ∧
    meta_.nCells = cells.length ∧ meta_.nFaces = faces.length ∧
    loadVal m i64 p = some pSurfs ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 meta_.nSurfs) ∧
    loadVal m i64 (p + 16#64) = some pVerts ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 meta_.nVerts) ∧
    loadVal m i64 (p + 32#64) = some pBranches ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 meta_.nBranches) ∧
    loadVal m i64 (p + 48#64) = some pSectors ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 meta_.nSectors) ∧
    loadVal m i64 (p + 64#64) = some pCells ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 meta_.nCells) ∧
    loadVal m i64 (p + 80#64) = some pFaces ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 meta_.nFaces) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 meta_.op) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 meta_.flags) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 meta_.pad0) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 meta_.pad1) ∧
    QssiSurfArrayAt pSurfs surfs m ∧
    QssiVertArrayAt pVerts verts m ∧
    QssiBranchArrayAt pBranches branches m ∧
    QssiSectorArrayAt pSectors sectors m ∧
    QssiCellArrayAt pCells cells m ∧
    QssiFaceArrayAt pFaces faces m

/-! ## 2. Phase 5b `QuadricSsiCert` `Spec.XFree` Contracts (`12` Functions) -/

/-- 1. `brep_qssi_sector_jet_lt(a, b) -> {0, 1}` certifies `qssiSectorJetLt a b`. -/
@[expose] public def brepQssiSectorJetLtSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : QssiSectorModel),
      QssiSectorAt aPtr a m ∧ QssiSectorAt bPtr b m ∧
      qssiSectorJetValid a ∧ qssiSectorJetValid b ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ qssiSectorJetLt a b) →
        Q (rc, ()) m

/-- 2. `brep_qssi_check_surfaces(surfs, n_surfs) -> {1, 6}` certifies `QssiSurfsOk`. -/
@[expose] public def brepQssiCheckSurfacesSpec : Spec [i64, i64] [i64] :=
  fun (surfsPtr, nSurfsBv, ()) m Q _ =>
    ∃ (surfs : List QssiSurfModel),
      QssiSurfArrayAt surfsPtr surfs m ∧ nSurfsBv.toNat = surfs.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiSurfsOk surfs) →
        Q (rc, ()) m

/-- 3. `brep_qssi_check_vert_deg(branches, n_branches, v_id, expected_deg) -> {1, 6}`. -/
@[expose] public def brepQssiCheckVertDegSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (brPtr, nBrBv, vIdBv, expDegBv, ()) m Q _ =>
    ∃ (branches : List QssiBranchModel),
      QssiBranchArrayAt brPtr branches m ∧ nBrBv.toNat = branches.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiVertDegOk branches vIdBv.toNat expDegBv.toNat) →
        Q (rc, ()) m

/-- 4. `brep_qssi_check_verts(verts, n_verts, branches, n_branches, n_surfs) -> {1, 6}`. -/
@[expose] public def brepQssiCheckVertsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nVBv, brPtr, nBrBv, nSBv, ()) m Q _ =>
    ∃ (verts : List QssiVertModel) (branches : List QssiBranchModel),
      QssiVertArrayAt vPtr verts m ∧ QssiBranchArrayAt brPtr branches m ∧
      nVBv.toNat = verts.length ∧ nBrBv.toNat = branches.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiVertsOk verts branches nSBv.toNat) →
        Q (rc, ()) m

/-- 5. `brep_qssi_check_branches(verts, n_verts, branches, n_branches, n_surfs, n_sectors)`. -/
@[expose] public def brepQssiCheckBranchesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (vPtr, nVBv, brPtr, nBrBv, nSBv, nSecBv, ()) m Q _ =>
    ∃ (verts : List QssiVertModel) (branches : List QssiBranchModel),
      QssiVertArrayAt vPtr verts m ∧ QssiBranchArrayAt brPtr branches m ∧
      nVBv.toNat = verts.length ∧ nBrBv.toNat = branches.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiBranchesOk verts branches nSBv.toNat nSecBv.toNat) →
        Q (rc, ()) m

/-- 6. `brep_qssi_check_one_branch_sectors(sectors, sf, sd, bid, n_cells, n_faces)`. -/
@[expose] public def brepQssiCheckOneBranchSectorsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (secPtr, sfBv, sdBv, bidBv, nCBv, nFBv, ()) m Q _ =>
    ∃ (sectors : List QssiSectorModel),
      QssiSectorArrayAt secPtr sectors m ∧
      sectors.length ≤ qssiMaxSectors ∧
      sfBv.toNat + sdBv.toNat ≤ sectors.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiOneBranchSectorsOk sectors sfBv.toNat sdBv.toNat
          bidBv.toNat nCBv.toNat nFBv.toNat) →
        Q (rc, ()) m

/-- 7. `brep_qssi_check_edge_sectors(branches, n_branches, sectors, n_sectors, n_cells, n_faces)`.
Certifies `QssiEdgeSectorsOk`. -/
@[expose] public def brepQssiCheckEdgeSectorsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (brPtr, nBrBv, secPtr, nSecBv, nCBv, nFBv, ()) m Q _ =>
    ∃ (branches : List QssiBranchModel) (sectors : List QssiSectorModel),
      QssiBranchArrayAt brPtr branches m ∧ QssiSectorArrayAt secPtr sectors m ∧
      nBrBv.toNat = branches.length ∧ nSecBv.toNat = sectors.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiEdgeSectorsOk branches sectors nCBv.toNat nFBv.toNat) →
        Q (rc, ()) m

/-- 8. `brep_qssi_check_cells(cells, n_cells, op) -> {1, 6}`. -/
@[expose] public def brepQssiCheckCellsSpec : Spec [i64, i64, i64] [i64] :=
  fun (cPtr, nCBv, opBv, ()) m Q _ =>
    ∃ (cells : List QssiCellModel),
      QssiCellArrayAt cPtr cells m ∧ nCBv.toNat = cells.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiCellsOk cells opBv.toNat) →
        Q (rc, ()) m

/-- 9. `brep_qssi_check_cells_boundary(cells, n_cells, faces, n_faces, n_surfs, op)`. -/
@[expose] public def brepQssiCheckCellsBoundarySpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCBv, fPtr, nFBv, nSBv, opBv, ()) m Q _ =>
    ∃ (cells : List QssiCellModel) (faces : List QssiFaceModel),
      QssiCellArrayAt cPtr cells m ∧ QssiFaceArrayAt fPtr faces m ∧
      nCBv.toNat = cells.length ∧ nFBv.toNat = faces.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiCellsBoundaryOk cells faces nSBv.toNat opBv.toNat) →
        Q (rc, ()) m

/-- 10. `brep_qssi_check_branch_parity(br, sectors, n_sectors, faces, n_faces)`. -/
@[expose] public def brepQssiCheckBranchParitySpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (brPtr, secPtr, nSecBv, fPtr, nFBv, ()) m Q _ =>
    ∃ (br : QssiBranchModel) (sectors : List QssiSectorModel) (faces : List QssiFaceModel),
      QssiBranchAt brPtr br m ∧
      QssiSectorArrayAt secPtr sectors m ∧ QssiFaceArrayAt fPtr faces m ∧
      nSecBv.toNat = sectors.length ∧ nFBv.toNat = faces.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiBranchParityOk br sectors faces) →
        Q (rc, ()) m

/-- 11. `brep_qssi_check_sector_face_parity(branches, n_branches, sectors, n_sectors,
faces, n_faces)` certifies `QssiSectorFaceParityOk`. -/
@[expose] public def brepQssiCheckSectorFaceParitySpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (brPtr, nBrBv, secPtr, nSecBv, fPtr, nFBv, ()) m Q _ =>
    ∃ (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
        (faces : List QssiFaceModel),
      QssiBranchArrayAt brPtr branches m ∧
      QssiSectorArrayAt secPtr sectors m ∧ QssiFaceArrayAt fPtr faces m ∧
      nBrBv.toNat = branches.length ∧ nSecBv.toNat = sectors.length ∧
      nFBv.toNat = faces.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiSectorFaceParityOk branches sectors faces) →
        Q (rc, ()) m

/-- 12. `brep_qssi_check_all(cert) -> {1, 6}` certifies `QssiAllOk`. -/
@[expose] public def brepQssiCheckAllSpec : Spec [i64] [i64] :=
  fun (certPtr, ()) m Q _ =>
    ∃ (meta_ : QssiCertMetaModel)
        (surfs : List QssiSurfModel) (verts : List QssiVertModel)
        (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
        (cells : List QssiCellModel) (faces : List QssiFaceModel),
      QssiCertAt certPtr meta_ surfs verts branches sectors cells faces m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QssiAllOk meta_ surfs verts branches sectors cells faces) →
        Q (rc, ()) m

/-- Canonical `List SpecEntry` table for all `12` pure-GPR functions of `brepQuadricSsiCertMod`. -/
@[expose] public def brepQuadricSsiCertSpecs : List SpecEntry :=
  [ { name := "brep_qssi_sector_jet_lt", as := [i64, i64], rs := [i64],
      spec := brepQssiSectorJetLtSpec }
  , { name := "brep_qssi_check_surfaces", as := [i64, i64], rs := [i64],
      spec := brepQssiCheckSurfacesSpec }
  , { name := "brep_qssi_check_vert_deg", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckVertDegSpec }
  , { name := "brep_qssi_check_verts", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckVertsSpec }
  , { name := "brep_qssi_check_branches", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckBranchesSpec }
  , { name := "brep_qssi_check_one_branch_sectors", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepQssiCheckOneBranchSectorsSpec }
  , { name := "brep_qssi_check_edge_sectors", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckEdgeSectorsSpec }
  , { name := "brep_qssi_check_cells", as := [i64, i64, i64], rs := [i64],
      spec := brepQssiCheckCellsSpec }
  , { name := "brep_qssi_check_cells_boundary", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckCellsBoundarySpec }
  , { name := "brep_qssi_check_branch_parity", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQssiCheckBranchParitySpec }
  , { name := "brep_qssi_check_sector_face_parity", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepQssiCheckSectorFaceParitySpec }
  , { name := "brep_qssi_check_all", as := [i64], rs := [i64],
      spec := brepQssiCheckAllSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
