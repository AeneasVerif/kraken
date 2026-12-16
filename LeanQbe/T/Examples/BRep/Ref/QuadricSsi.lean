/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Reference Model for 3D Quadric/Torus SSI Curve-Graphs & 3-Cell Boundary
  Extraction (`BRep/Ref/QuadricSsi.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable`) for verified 3D
curved quadric/torus Surface-Surface Intersection (SSI) curve-graphs, cyclic knife-edge
curvature-jet sector ordering, 3-cell Boolean partitioning, and exact 2-chain boundary extraction:
1. Exact surface parameter bounds and real-valued implicit parameter lift (`QssiSurfModel`,
   `QssiSurfOk`, `qssiParamReal`).
2. Critical vertex & SSI curve-graph branch models (`QssiVertModel`, `QssiBranchModel`,
   `qssiIncidentDeg`, `QssiBranchesOk`).
3. Cyclic knife-edge radial + curvature-jet sector order (`qssiHalfPlane`, `qssiSectorJetLt`,
   `QssiSectorModel`, `QssiOneBranchSectorsOk`, `QssiEdgeSectorsOk`).
4. 3-cell Boolean partition, 2-chain flux conservation, and 2-manifold boundary extraction
   (`QssiCellModel`, `QssiFaceModel`, `qssiBoolOpBit`, `QssiCellsBoundaryOk`,
   `QssiSectorFaceParityOk`, `QssiAllOk`, `qssiCellFaceFlux`, `qssiExtractedFaceFlux`,
   `qssiTotalCellsFlux`, `qssiTotalBoundaryFlux`, `qssiUnionSet3`, `qssiSet3Op`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Fixed Pure-GPR Bounds, Kind Tags, & Flag Constants -/

abbrev qssiMaxSurfs : Nat := 4096
abbrev qssiMaxVerts : Nat := 4096
abbrev qssiMaxBranches : Nat := 4096
abbrev qssiMaxSectors : Nat := 16384
abbrev qssiMaxCells : Nat := 4096
abbrev qssiMaxFaces : Nat := 16384
abbrev qssiMaxCoord : Int := 1048576
abbrev qssiMaxCoordNat : Nat := 1048576
abbrev qssiMaxAlgDeg : Nat := 16

abbrev qssiSurfPlane : Nat := 0
abbrev qssiSurfCylinder : Nat := 1
abbrev qssiSurfCone : Nat := 2
abbrev qssiSurfSphere : Nat := 3
abbrev qssiSurfTorus : Nat := 4

abbrev qssiSurfActiveFlag : BitVec 32 := 1#32
abbrev qssiSurfInwardFlag : BitVec 32 := 2#32

abbrev qssiVertActiveFlag : BitVec 32 := 1#32
abbrev qssiVertAlgCertFlag : BitVec 32 := 2#32
abbrev qssiVertRequiredFlags : BitVec 32 := 3#32

abbrev qssiBrActiveFlag : BitVec 32 := 1#32
abbrev qssiBrAlgVanishFlag : BitVec 32 := 2#32
abbrev qssiBrMonotoneFlag : BitVec 32 := 4#32
abbrev qssiBrTangentFlag : BitVec 32 := 8#32
abbrev qssiBrRequiredFlags : BitVec 32 := 7#32
abbrev qssiBrTangentFlags : BitVec 32 := 15#32

abbrev qssiSecActiveFlag : BitVec 32 := 1#32
abbrev qssiSecTangentFlags : BitVec 32 := 3#32

abbrev qssiCellActiveFlag : BitVec 32 := 1#32

abbrev qssiFaceActiveFlag : BitVec 32 := 1#32
abbrev qssiFaceCancelledFlags : BitVec 32 := 3#32

abbrev qssiCertActiveFlag : Nat := 1

/-- Exact coordinate bound `|v| ≤ 2^20` (ensuring `|cross| ≤ 2^41 << 2^63`, zero `i64` overflow). -/
def qssiCoordBounded (v : Int) : Prop :=
  -qssiMaxCoord ≤ v ∧ v ≤ qssiMaxCoord

/-- Exact scaled rational parameter `v / denom` lifted into `CReal`. -/
noncomputable def qssiParamReal (v : Int) (denom : Nat) : CReal :=
  CReal.ofRat ((v : Rat) / (denom : Rat))

/-- Exact 3-bit Boolean operation on `{0, 1}` cell membership bits (`0=UNION, 1=INTER, 2=DIFF`). -/
def qssiBoolOpBit (op inA inB : Nat) : Nat :=
  if op = 0 then
    if inA = 1 ∨ inB = 1 then 1 else 0
  else if op = 1 then
    if inA = 1 ∧ inB = 1 then 1 else 0
  else
    if inA = 1 ∧ inB = 0 then 1 else 0

/-- Exact `Set3` point-set Boolean operation matching `op ∈ {0, 1, 2}`. -/
def qssiSet3Op (op : Nat) (A B : Set3) : Set3 :=
  if op = 0 then fun p => A p ∨ B p
  else if op = 1 then fun p => A p ∧ B p
  else fun p => A p ∧ ¬ B p

/-! ## 2. LP64 Certificate Record Models -/

/-- Pure mathematical model of 64-byte `BrepQssiSurf`. -/
structure QssiSurfModel where
  surfId : Nat
  kind : Nat
  solidId : Nat
  flags : BitVec 32
  ax : Int
  ay : Int
  az : Int
  param1 : Int
  param2 : Int
  denom : Nat
  deriving DecidableEq

/-- Pure mathematical model of 32-byte `BrepQssiVert`. -/
structure QssiVertModel where
  vertId : Nat
  expectedDeg : Nat
  critKind : Nat
  flags : BitVec 32
  surfA : Nat
  surfB : Nat
  algDeg : Nat
  pad : Nat
  deriving DecidableEq

/-- Pure mathematical model of 64-byte `BrepQssiBranch`. -/
structure QssiBranchModel where
  branchId : Nat
  surfA : Nat
  surfB : Nat
  v0 : Nat
  v1 : Nat
  uvCurveA : Nat
  uvCurveB : Nat
  flags : BitVec 32
  tLo : Int
  tHi : Int
  sectorFirst : Nat
  sectorDeg : Nat
  deriving DecidableEq

/-- Pure mathematical model of 64-byte `BrepQssiSector`. -/
structure QssiSectorModel where
  branchId : Nat
  faceId : Nat
  cellCw : Nat
  cellCcw : Nat
  orientBit : Nat
  flags : BitVec 32
  tx : Int
  ty : Int
  kappa : Int
  surfId : Nat
  pad : Nat
  deriving DecidableEq

/-- Pure mathematical model of 32-byte `BrepQssiCell`. -/
structure QssiCellModel where
  cellId : Nat
  inA : Nat
  inB : Nat
  kept : Nat
  isUnbounded : Nat
  compId : Nat
  flags : BitVec 32
  pad : Nat
  deriving DecidableEq

/-- Pure mathematical model of 32-byte `BrepQssiFace`. -/
structure QssiFaceModel where
  faceId : Nat
  surfId : Nat
  cellPos : Nat
  cellNeg : Nat
  onBoundary : Nat
  flip : Nat
  uvLoopId : Nat
  flags : BitVec 32
  deriving DecidableEq

/-- Pure mathematical model of 128-byte `BrepQssiCert` header fields (excluding raw pointers). -/
structure QssiCertMetaModel where
  nSurfs : Nat
  nVerts : Nat
  nBranches : Nat
  nSectors : Nat
  nCells : Nat
  nFaces : Nat
  op : Nat
  flags : Nat
  pad0 : Nat
  pad1 : Nat
  deriving DecidableEq

/-! ## 3. Exact Knife-Edge Radial + Curvature-Jet Cyclic Sector Order -/

/-- Exact half-plane classification for nonzero 2D radial tangent `(tx, ty)`:
`0` for upper half-plane (`ty > 0 ∨ (ty = 0 ∧ tx > 0)`), `1` for lower half-plane. -/
def qssiHalfPlane (tx ty : Int) : Nat :=
  if 0 < ty ∨ (ty = 0 ∧ 0 < tx) then 0 else 1

/-- Sector radial vector & curvature-jet bounds
(`|tx|, |ty|, |kappa| ≤ 2^20`, `(tx, ty) ≠ (0, 0)`). -/
def qssiSectorJetValid (s : QssiSectorModel) : Prop :=
  qssiCoordBounded s.tx ∧ qssiCoordBounded s.ty ∧ qssiCoordBounded s.kappa ∧
  (s.tx ≠ 0 ∨ s.ty ≠ 0)

/-- Exact overflow-free CCW cyclic radial + signed curvature-jet comparator on normal-plane
sector tangents (matching `QqbarGeom.sectorJetCmp` & `Dcel2D.dcel2dAngleLt`):
upper half-plane before lower; within same half-plane, positive 2D cross `tx_a*ty_b - ty_a*tx_b`;
on coincident tangent rays (knife-edge / Viviani tangency!), strict curvature-jet tie-break
`kappa_a < kappa_b`. -/
def qssiSectorJetLt (a b : QssiSectorModel) : Prop :=
  let ha := qssiHalfPlane a.tx a.ty
  let hb := qssiHalfPlane b.tx b.ty
  if ha ≠ hb then
    ha < hb
  else
    let cross := a.tx * b.ty - a.ty * b.tx
    if cross ≠ 0 then
      0 < cross
    else
      a.kappa < b.kappa

/-! ## 4. Stage-by-Stage Certificate Validity Predicates -/

/-- Stage 1: Single surface validity (plane/cylinder/cone/sphere/non-spindle torus). -/
def QssiSurfEntryOk (i : Nat) (s : QssiSurfModel) : Prop :=
  s.surfId = i ∧ s.kind ≤ qssiSurfTorus ∧ s.solidId ≤ 1 ∧
  (s.flags = qssiSurfActiveFlag ∨ s.flags = 3#32) ∧
  qssiCoordBounded s.ax ∧ qssiCoordBounded s.ay ∧ qssiCoordBounded s.az ∧
  qssiCoordBounded s.param1 ∧ qssiCoordBounded s.param2 ∧
  1 ≤ s.denom ∧ s.denom ≤ qssiMaxCoordNat ∧
  (s.kind ≠ qssiSurfSphere → (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0)) ∧
  ((s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfSphere) → 0 < s.param1) ∧
  (s.kind = qssiSurfCone → 0 < s.param1 ∧ 0 < s.param2) ∧
  (s.kind = qssiSurfTorus → 0 < s.param2 ∧ s.param2 < s.param1)

/-- Stage 1: Full surface table validity. -/
def QssiSurfsOk (surfs : List QssiSurfModel) : Prop :=
  2 ≤ surfs.length ∧ surfs.length ≤ qssiMaxSurfs ∧
  ∀ (i : Nat) (hi : i < surfs.length), QssiSurfEntryOk i (surfs[i]'hi)

/-- Exact branch-endpoint incidence degree of critical vertex `vId` across `branches`. -/
def qssiIncidentDegPrefix (branches : List QssiBranchModel) (vId : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := qssiIncidentDegPrefix branches vId n
    match branches[n]? with
    | none => prev
    | some b =>
      prev + (if b.v0 = vId then 1 else 0) + (if b.v1 = vId then 1 else 0)

def qssiIncidentDeg (branches : List QssiBranchModel) (vId : Nat) : Nat :=
  qssiIncidentDegPrefix branches vId branches.length

/-- Stage 2a: Exact degree accounting check for one critical vertex `vId`. -/
def QssiVertDegOk (branches : List QssiBranchModel) (vId expectedDeg : Nat) : Prop :=
  1 ≤ branches.length ∧ branches.length ≤ qssiMaxBranches ∧
  let cnt := qssiIncidentDeg branches vId
  cnt = expectedDeg ∧ 2 ≤ cnt ∧ cnt % 2 = 0

/-- Stage 2b: Critical-vertex table validity + exact branch-endpoint degree accounting. -/
def QssiVertsOk (verts : List QssiVertModel) (branches : List QssiBranchModel)
    (nSurfs : Nat) : Prop :=
  1 ≤ verts.length ∧ verts.length ≤ qssiMaxVerts ∧
  1 ≤ branches.length ∧ branches.length ≤ qssiMaxBranches ∧
  2 ≤ nSurfs ∧ nSurfs ≤ qssiMaxSurfs ∧
  ∀ (v : Nat) (hv : v < verts.length),
    let vt := verts[v]'hv
    vt.vertId = v ∧ 2 ≤ vt.expectedDeg ∧ vt.expectedDeg % 2 = 0 ∧
    vt.critKind ≤ 3 ∧ vt.flags = qssiVertRequiredFlags ∧
    vt.surfA < nSurfs ∧ vt.surfB < nSurfs ∧ vt.surfA ≠ vt.surfB ∧
    1 ≤ vt.algDeg ∧ vt.algDeg ≤ qssiMaxAlgDeg ∧
    QssiVertDegOk branches v vt.expectedDeg

/-- Prefix sum of `sectorDeg` across the first `n` branches. -/
def qssiSectorPrefixSum (branches : List QssiBranchModel) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    qssiSectorPrefixSum branches n +
      match branches[n]? with
      | none => 0
      | some b => b.sectorDeg

/-- Stage 2: Full SSI curve-graph branch + critical-vertex validity. -/
def QssiBranchesOk (verts : List QssiVertModel) (branches : List QssiBranchModel)
    (nSurfs nSectors : Nat) : Prop :=
  1 ≤ verts.length ∧ verts.length ≤ qssiMaxVerts ∧
  1 ≤ branches.length ∧ branches.length ≤ qssiMaxBranches ∧
  2 ≤ nSurfs ∧ nSurfs ≤ qssiMaxSurfs ∧
  2 ≤ nSectors ∧ nSectors ≤ qssiMaxSectors ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.branchId = b ∧ br.surfA < nSurfs ∧ br.surfB < nSurfs ∧ br.surfA ≠ br.surfB ∧
    br.v0 < verts.length ∧ br.v1 < verts.length ∧
    br.uvCurveA ≠ 0 ∧ br.uvCurveB ≠ 0 ∧
    (br.flags = qssiBrRequiredFlags ∨ br.flags = qssiBrTangentFlags) ∧
    qssiCoordBounded br.tLo ∧ qssiCoordBounded br.tHi ∧ br.tLo < br.tHi ∧
    br.sectorFirst = qssiSectorPrefixSum branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ nSectors) ∧
  qssiSectorPrefixSum branches branches.length = nSectors ∧
  QssiVertsOk verts branches nSurfs

/-- Stage 3a: Single SSI branch cyclic knife-edge sector ordering & cyclic 3-cell alternation. -/
def QssiOneBranchSectorsOk (sectors : List QssiSectorModel)
    (secFirst secDeg branchId nCells nFaces : Nat) : Prop :=
  2 ≤ secDeg ∧ secDeg ≤ qssiMaxSectors ∧
  secFirst + secDeg ≤ sectors.length ∧ sectors.length ≤ qssiMaxSectors ∧
  2 ≤ nCells ∧ nCells ≤ qssiMaxCells ∧
  1 ≤ nFaces ∧ nFaces ≤ qssiMaxFaces ∧
  (∀ (k : Nat) (_ : k < secDeg) (hidx : secFirst + k < sectors.length),
    let s := sectors[secFirst + k]'hidx
    s.branchId = branchId ∧ s.faceId < nFaces ∧
    s.cellCw < nCells ∧ s.cellCcw < nCells ∧ s.cellCw ≠ s.cellCcw ∧
    s.orientBit ≤ 1 ∧ (s.flags = qssiSecActiveFlag ∨ s.flags = qssiSecTangentFlags) ∧
    qssiSectorJetValid s ∧
    (∀ (_ : k + 1 < secDeg) (hidx2 : secFirst + k + 1 < sectors.length),
      let sn := sectors[secFirst + k + 1]'hidx2
      qssiSectorJetLt s sn ∧ s.cellCcw = sn.cellCw)) ∧
  (∀ (hlast : secFirst + secDeg - 1 < sectors.length) (hfirst : secFirst < sectors.length),
    (sectors[secFirst + secDeg - 1]'hlast).cellCcw = (sectors[secFirst]'hfirst).cellCw)

/-- Stage 3: All SSI branches' cyclic knife-edge sector rings partition `sectors[]`. -/
def QssiEdgeSectorsOk (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
    (nCells nFaces : Nat) : Prop :=
  1 ≤ branches.length ∧ branches.length ≤ qssiMaxBranches ∧
  2 ≤ sectors.length ∧ sectors.length ≤ qssiMaxSectors ∧
  2 ≤ nCells ∧ nCells ≤ qssiMaxCells ∧
  1 ≤ nFaces ∧ nFaces ≤ qssiMaxFaces ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.sectorFirst = qssiSectorPrefixSum branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    QssiOneBranchSectorsOk sectors br.sectorFirst br.sectorDeg b nCells nFaces) ∧
  qssiSectorPrefixSum branches branches.length = sectors.length

/-- Stage 4a: 3-cell Boolean partition validity (unique unbounded outer `cell 0` with `0, 0, 0`). -/
def QssiCellsOk (cells : List QssiCellModel) (op : Nat) : Prop :=
  2 ≤ cells.length ∧ cells.length ≤ qssiMaxCells ∧ op ≤ 2 ∧
  ∀ (c : Nat) (hc : c < cells.length),
    let cl := cells[c]'hc
    cl.cellId = c ∧ cl.inA ≤ 1 ∧ cl.inB ≤ 1 ∧ cl.kept ≤ 1 ∧
    cl.isUnbounded ≤ 1 ∧ cl.compId < cells.length ∧ cl.flags = qssiCellActiveFlag ∧
    (c = 0 → cl.isUnbounded = 1 ∧ cl.inA = 0 ∧ cl.inB = 0 ∧ cl.kept = 0) ∧
    (c ≠ 0 → cl.isUnbounded = 0) ∧
    cl.kept = qssiBoolOpBit op cl.inA cl.inB

/-- Stage 4b: Single 3D face exact 2-manifold boundary extraction & outward orientation rule. -/
def QssiFaceBoundaryOk (cells : List QssiCellModel) (nSurfs f : Nat)
    (fc : QssiFaceModel) : Prop :=
  fc.faceId = f ∧ fc.surfId < nSurfs ∧
  fc.cellPos < cells.length ∧ fc.cellNeg < cells.length ∧ fc.cellPos ≠ fc.cellNeg ∧
  fc.onBoundary ≤ 1 ∧ fc.flip ≤ 1 ∧ fc.uvLoopId ≠ 0 ∧
  (fc.flags = qssiFaceActiveFlag ∨ fc.flags = qssiFaceCancelledFlags) ∧
  ∀ (hp : fc.cellPos < cells.length) (hn : fc.cellNeg < cells.length),
    let kp := (cells[fc.cellPos]'hp).kept
    let kn := (cells[fc.cellNeg]'hn).kept
    (kp = kn →
      fc.onBoundary = 0 ∧ fc.flip = 0 ∧
      (kp = 1 → fc.flags = qssiFaceCancelledFlags) ∧
      (kp = 0 → fc.flags = qssiFaceActiveFlag)) ∧
    (kp ≠ kn →
      fc.onBoundary = 1 ∧ fc.flip = kp ∧ fc.flags = qssiFaceActiveFlag)

/-- Stage 4: Full 3-cell partition & 3D face boundary extraction validity. -/
def QssiCellsBoundaryOk (cells : List QssiCellModel) (faces : List QssiFaceModel)
    (nSurfs op : Nat) : Prop :=
  QssiCellsOk cells op ∧
  1 ≤ faces.length ∧ faces.length ≤ qssiMaxFaces ∧
  2 ≤ nSurfs ∧ nSurfs ≤ qssiMaxSurfs ∧
  ∀ (f : Nat) (hf : f < faces.length),
    QssiFaceBoundaryOk cells nSurfs f (faces[f]'hf)

/-- Count of incident `onBoundary = 1` faces among the first `m` sectors starting at `secFirst`. -/
def qssiBranchBndCountPrefix (sectors : List QssiSectorModel) (faces : List QssiFaceModel)
    (secFirst : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let prev := qssiBranchBndCountPrefix sectors faces secFirst m
    match sectors[secFirst + m]? with
    | none => prev
    | some s =>
      match faces[s.faceId]? with
      | none => prev
      | some fc => prev + fc.onBoundary

def qssiBranchBndCount (sectors : List QssiSectorModel) (faces : List QssiFaceModel)
    (secFirst secDeg : Nat) : Nat :=
  qssiBranchBndCountPrefix sectors faces secFirst secDeg

/-- Stage 5a: Cross-table sector-to-face surface/cell consistency & even boundary parity for one
branch. -/
def QssiBranchParityOk (br : QssiBranchModel) (sectors : List QssiSectorModel)
    (faces : List QssiFaceModel) : Prop :=
  2 ≤ sectors.length ∧ sectors.length ≤ qssiMaxSectors ∧
  1 ≤ faces.length ∧ faces.length ≤ qssiMaxFaces ∧
  2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
  (∀ (k : Nat) (_ : k < br.sectorDeg) (hidx : br.sectorFirst + k < sectors.length),
    let s := sectors[br.sectorFirst + k]'hidx
    s.faceId < faces.length ∧
    ∀ (hf : s.faceId < faces.length),
      let fc := faces[s.faceId]'hf
      s.surfId = fc.surfId ∧ (s.surfId = br.surfA ∨ s.surfId = br.surfB) ∧
      s.orientBit ≤ 1 ∧ fc.onBoundary ≤ 1 ∧
      (s.orientBit = 0 → s.cellCcw = fc.cellPos ∧ s.cellCw = fc.cellNeg) ∧
      (s.orientBit = 1 → s.cellCw = fc.cellPos ∧ s.cellCcw = fc.cellNeg)) ∧
  qssiBranchBndCount sectors faces br.sectorFirst br.sectorDeg % 2 = 0

/-- Stage 5: Cross-table sector-to-face linkage & even 2-manifold boundary parity across all
SSI branches. -/
def QssiSectorFaceParityOk (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
    (faces : List QssiFaceModel) : Prop :=
  1 ≤ branches.length ∧ branches.length ≤ qssiMaxBranches ∧
  2 ≤ sectors.length ∧ sectors.length ≤ qssiMaxSectors ∧
  1 ≤ faces.length ∧ faces.length ≤ qssiMaxFaces ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.sectorFirst = qssiSectorPrefixSum branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    QssiBranchParityOk br sectors faces) ∧
  qssiSectorPrefixSum branches branches.length = sectors.length

/-- Stage 6: Top-level composite 3D Quadric/Torus SSI curve-graph & 3-cell boundary certificate. -/
def QssiAllOk (meta_ : QssiCertMetaModel)
    (surfs : List QssiSurfModel) (verts : List QssiVertModel)
    (branches : List QssiBranchModel) (sectors : List QssiSectorModel)
    (cells : List QssiCellModel) (faces : List QssiFaceModel) : Prop :=
  meta_.nSurfs = surfs.length ∧ meta_.nVerts = verts.length ∧
  meta_.nBranches = branches.length ∧ meta_.nSectors = sectors.length ∧
  meta_.nCells = cells.length ∧ meta_.nFaces = faces.length ∧
  meta_.op ≤ 2 ∧ meta_.flags = qssiCertActiveFlag ∧
  QssiSurfsOk surfs ∧
  QssiBranchesOk verts branches surfs.length sectors.length ∧
  QssiEdgeSectorsOk branches sectors cells.length faces.length ∧
  QssiCellsBoundaryOk cells faces surfs.length meta_.op ∧
  QssiSectorFaceParityOk branches sectors faces

/-! ## 5. 2-Chain Flux Conservation & `Set3` 3-Cell Partition Semantics -/

/-- Signed 2-chain flux contribution of a face `fc` summed across the two adjacent 3-cells
(`+fluxVal` out of `cellNeg` when `kept(cellNeg)=1`, `-fluxVal` out of `cellPos` when
`kept(cellPos)=1`). -/
noncomputable def qssiCellFaceFlux (cells : List QssiCellModel) (fc : QssiFaceModel)
    (fluxVal : CReal) : CReal :=
  let kp := match cells[fc.cellPos]? with | some c => c.kept | none => 0
  let kn := match cells[fc.cellNeg]? with | some c => c.kept | none => 0
  (if kn = 1 then fluxVal else (0 : CReal)) +
    (if kp = 1 then -fluxVal else (0 : CReal))

/-- Signed 2-chain flux of the extracted oriented boundary face (`0` if `onBoundary = 0`,
`+fluxVal` if `onBoundary = 1 ∧ flip = 0`, `-fluxVal` if `onBoundary = 1 ∧ flip = 1`). -/
noncomputable def qssiExtractedFaceFlux (fc : QssiFaceModel) (fluxVal : CReal) : CReal :=
  if fc.onBoundary = 1 then
    if fc.flip = 1 then -fluxVal else fluxVal
  else
    (0 : CReal)

/-- Total summed 2-chain flux over all kept 3-cells across `faces`. -/
noncomputable def qssiTotalCellsFlux (cells : List QssiCellModel)
    (fluxFn : QssiFaceModel → CReal) : List QssiFaceModel → CReal
  | [] => (0 : CReal)
  | fc :: rest => qssiCellFaceFlux cells fc (fluxFn fc) + qssiTotalCellsFlux cells fluxFn rest

/-- Total summed 2-chain flux over the extracted oriented boundary faces. -/
noncomputable def qssiTotalBoundaryFlux (fluxFn : QssiFaceModel → CReal) :
    List QssiFaceModel → CReal
  | [] => (0 : CReal)
  | fc :: rest => qssiExtractedFaceFlux fc (fluxFn fc) + qssiTotalBoundaryFlux fluxFn rest

/-- Union of all 3-cell regions selected by predicate `sel` over `cells`. -/
def qssiSelectedCellsSet3 (cells : List QssiCellModel) (cellRegion : Nat → Set3)
    (sel : QssiCellModel → Prop) : Set3 :=
  fun p => ∃ (c : Nat) (hc : c < cells.length), sel (cells[c]'hc) ∧ cellRegion c p

/-- Pairwise disjointness of the 3-cell decomposition regions `0 .. nCells - 1`. -/
def QssiCellsDisjoint (nCells : Nat) (cellRegion : Nat → Set3) : Prop :=
  ∀ c1 c2 : Nat, c1 < nCells → c2 < nCells → c1 ≠ c2 →
    SetDisjoint3 (cellRegion c1) (cellRegion c2)

/-- Exact cyclic alternation of `(cw, ccw)` cell-ID pairs around a closed sector ring of length
`deg ≥ 2`. -/
def QssiCyclicCellRing (ring : List (Nat × Nat)) : Prop :=
  2 ≤ ring.length ∧
  (∀ (k : Nat) (hkn : k + 1 < ring.length),
    (ring[k]'(by omega)).2 = (ring[k + 1]'hkn).1) ∧
  (∀ (hlast : ring.length - 1 < ring.length) (h0 : 0 < ring.length),
    (ring[ring.length - 1]'hlast).2 = (ring[0]'h0).1)

/-- Number of boundary transitions `kept cw ≠ kept ccw` in the first `m` entries of `ring`. -/
def qssiRingTransCountPrefix (kept : Nat → Bool) (ring : List (Nat × Nat)) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    qssiRingTransCountPrefix kept ring m +
      match ring[m]? with
      | none => 0
      | some (cw, ccw) => if kept cw != kept ccw then 1 else 0

def qssiRingTransCount (kept : Nat → Bool) (ring : List (Nat × Nat)) : Nat :=
  qssiRingTransCountPrefix kept ring ring.length

end

end LeanQbe.T.Examples.BRep.Ref
