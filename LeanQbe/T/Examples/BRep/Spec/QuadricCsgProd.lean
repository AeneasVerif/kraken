/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.QuadricCsgProd

/-!
# Arch-Free `Spec.XFree` Contracts for Track `T2a` (`P6-5`) `QuadricCsgProd`
  (`BRep/Spec/QuadricCsgProd.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `24` (`13` exported + `11`
internal) pure-GPR dual-arch (`Amd64` + `Arm64`) functions in `BRep/Src/QuadricCsgProd.lean`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-subsystem
`Spec` imports, `0` blanket `public section`, `100%` explicit `@[expose] public def`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range & Heap Layout Predicates (Read-Only + Mutable Separation Logic) -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def qcsgInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact read-only layout of 128-byte `BrepQcsgSurf` at `p`. -/
@[expose] public def QcsgSurfRoAt (p : BitVec 64) (s : QcsgSurfModel) (m : Mem 64) : Prop :=
  s.surfId < 2 ^ 64 ∧ s.kind < 2 ^ 64 ∧ s.solidId < 2 ^ 64 ∧ s.inward < 2 ^ 64 ∧
  qcsgInI64Range s.cx ∧ qcsgInI64Range s.cy ∧ qcsgInI64Range s.cz ∧
  qcsgInI64Range s.ax ∧ qcsgInI64Range s.ay ∧ qcsgInI64Range s.az ∧
  qcsgInI64Range s.param1 ∧ qcsgInI64Range s.param2 ∧
  qcsgInI64Range s.zLo ∧ qcsgInI64Range s.zHi ∧
  s.denom < 2 ^ 64 ∧ s.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.surfId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.solidId) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.inward) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.cz) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.ax) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 s.ay) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 s.az) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 s.param1) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.param2) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.zLo) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.zHi) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 s.denom) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 s.flags)

/-- Contiguous read-only array of `BrepQcsgSurf` records (stride `128`). -/
@[expose] public def QcsgSurfRoArrayAt (base : BitVec 64) (surfs : List QcsgSurfModel)
    (m : Mem 64) : Prop :=
  surfs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < surfs.length),
    QcsgSurfRoAt (base + BitVec.ofNat 64 (128 * i)) (surfs[i]'hi) m

/-- Writable 32-byte slot for `BrepQcsgGradOut`. -/
@[expose] public def QcsgGradOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Exact written 32-byte `BrepQcsgGradOut` at `p`. -/
@[expose] public def QcsgGradOutAt (p : BitVec 64) (g : QcsgGradOutModel) : Mem 64 → Prop :=
  fun m =>
    qcsgInI64Range g.gx ∧ qcsgInI64Range g.gy ∧ qcsgInI64Range g.gz ∧ qcsgInI64Range g.sign ∧
    array64 p
      [BitVec.ofInt 64 g.gx, BitVec.ofInt 64 g.gy, BitVec.ofInt 64 g.gz,
       BitVec.ofInt 64 g.sign] m

/-- Writable 128-byte slot for `BrepQcsgSsiResult`. -/
@[expose] public def QcsgSsiResultSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Exact written 128-byte `BrepQcsgSsiResult` at `p`. -/
@[expose] public def QcsgSsiResultAt (p : BitVec 64) (r : QcsgSsiResultModel) : Mem 64 → Prop :=
  fun m =>
    r.ssiKind < 2 ^ 64 ∧ qcsgInI64Range r.sameSense ∧ qcsgInI64Range r.algDeg ∧
    qcsgInI64Range r.disc ∧ qcsgInI64Range r.cA ∧ qcsgInI64Range r.cB ∧
    qcsgInI64Range r.cC ∧ qcsgInI64Range r.cD ∧ qcsgInI64Range r.cE ∧ qcsgInI64Range r.cF ∧
    r.surfA < 2 ^ 64 ∧ r.surfB < 2 ^ 64 ∧ qcsgInI64Range r.aux0 ∧ qcsgInI64Range r.aux1 ∧
    r.isTangent < 2 ^ 64 ∧ r.pad < 2 ^ 64 ∧
    array64 p
      [BitVec.ofNat 64 r.ssiKind, BitVec.ofInt 64 r.sameSense, BitVec.ofInt 64 r.algDeg,
       BitVec.ofInt 64 r.disc, BitVec.ofInt 64 r.cA, BitVec.ofInt 64 r.cB,
       BitVec.ofInt 64 r.cC, BitVec.ofInt 64 r.cD, BitVec.ofInt 64 r.cE,
       BitVec.ofInt 64 r.cF, BitVec.ofNat 64 r.surfA, BitVec.ofNat 64 r.surfB,
       BitVec.ofInt 64 r.aux0, BitVec.ofInt 64 r.aux1, BitVec.ofNat 64 r.isTangent,
       BitVec.ofNat 64 r.pad] m

/-- Exact read-only layout of 64-byte `BrepQcsgSector` at `p`. -/
@[expose] public def QcsgSectorRoAt (p : BitVec 64) (s : QcsgSectorModel) (m : Mem 64) : Prop :=
  s.branchId < 2 ^ 64 ∧ s.faceId < 2 ^ 64 ∧ s.cellCw < 2 ^ 64 ∧ s.cellCcw < 2 ^ 64 ∧
  s.orientBit < 2 ^ 64 ∧ qcsgInI64Range s.tx ∧ qcsgInI64Range s.ty ∧ qcsgInI64Range s.kappa ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.branchId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.faceId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 s.cellCw) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 s.cellCcw) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 s.orientBit) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.ty) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 s.kappa)

/-- Contiguous read-only array of `BrepQcsgSector` records (stride `64`). -/
@[expose] public def QcsgSectorRoArrayAt (base : BitVec 64) (sectors : List QcsgSectorModel)
    (m : Mem 64) : Prop :=
  sectors.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < sectors.length),
    QcsgSectorRoAt (base + BitVec.ofNat 64 (64 * i)) (sectors[i]'hi) m

/-- Owned separation-logic layout of 64-byte `BrepQcsgSector` at `p`. -/
@[expose] public def QcsgSectorAt (p : BitVec 64) (s : QcsgSectorModel) : Mem 64 → Prop :=
  fun m =>
    s.branchId < 2 ^ 64 ∧ s.faceId < 2 ^ 64 ∧ s.cellCw < 2 ^ 64 ∧ s.cellCcw < 2 ^ 64 ∧
    s.orientBit < 2 ^ 64 ∧ qcsgInI64Range s.tx ∧ qcsgInI64Range s.ty ∧ qcsgInI64Range s.kappa ∧
    array64 p
      [BitVec.ofNat 64 s.branchId, BitVec.ofNat 64 s.faceId, BitVec.ofNat 64 s.cellCw,
       BitVec.ofNat 64 s.cellCcw, BitVec.ofNat 64 s.orientBit, BitVec.ofInt 64 s.tx,
       BitVec.ofInt 64 s.ty, BitVec.ofInt 64 s.kappa] m

/-- Contiguous owned array of `BrepQcsgSector` records (stride `64`). -/
@[expose] public def QcsgSectorArrayAt (base : BitVec 64) :
    List QcsgSectorModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => QcsgSectorAt base s ⋆ QcsgSectorArrayAt (base + 64#64) rest

/-- Exact read-only layout of 64-byte `BrepQcsgCell` at `p`. -/
@[expose] public def QcsgCellRoAt (p : BitVec 64) (c : QcsgCellModel) (m : Mem 64) : Prop :=
  c.cellId < 2 ^ 64 ∧ c.inA < 2 ^ 64 ∧ c.inB < 2 ^ 64 ∧ c.kept < 2 ^ 64 ∧
  c.isUnbounded < 2 ^ 64 ∧ c.compId < 2 ^ 64 ∧ c.flags < 2 ^ 64 ∧ c.pad < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 c.cellId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 c.inA) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 c.inB) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 c.kept) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 c.isUnbounded) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 c.compId) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 c.flags) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 c.pad)

/-- Contiguous read-only array of `BrepQcsgCell` records (stride `64`). -/
@[expose] public def QcsgCellRoArrayAt (base : BitVec 64) (cells : List QcsgCellModel)
    (m : Mem 64) : Prop :=
  cells.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < cells.length),
    QcsgCellRoAt (base + BitVec.ofNat 64 (64 * i)) (cells[i]'hi) m

/-- Owned separation-logic layout of 64-byte `BrepQcsgCell` at `p`. -/
@[expose] public def QcsgCellAt (p : BitVec 64) (c : QcsgCellModel) : Mem 64 → Prop :=
  fun m =>
    c.cellId < 2 ^ 64 ∧ c.inA < 2 ^ 64 ∧ c.inB < 2 ^ 64 ∧ c.kept < 2 ^ 64 ∧
    c.isUnbounded < 2 ^ 64 ∧ c.compId < 2 ^ 64 ∧ c.flags < 2 ^ 64 ∧ c.pad < 2 ^ 64 ∧
    array64 p
      [BitVec.ofNat 64 c.cellId, BitVec.ofNat 64 c.inA, BitVec.ofNat 64 c.inB,
       BitVec.ofNat 64 c.kept, BitVec.ofNat 64 c.isUnbounded, BitVec.ofNat 64 c.compId,
       BitVec.ofNat 64 c.flags, BitVec.ofNat 64 c.pad] m

/-- Contiguous owned array of `BrepQcsgCell` records (stride `64`). -/
@[expose] public def QcsgCellArrayAt (base : BitVec 64) :
    List QcsgCellModel → Mem 64 → Prop
  | [] => emp
  | c :: rest => QcsgCellAt base c ⋆ QcsgCellArrayAt (base + 64#64) rest

/-- Exact read-only layout of 64-byte `BrepQcsgFacePatch` at `p`. -/
@[expose] public def QcsgFacePatchRoAt (p : BitVec 64) (f : QcsgFacePatchModel)
    (m : Mem 64) : Prop :=
  f.faceId < 2 ^ 64 ∧ f.surfId < 2 ^ 64 ∧ f.cellPos < 2 ^ 64 ∧ f.cellNeg < 2 ^ 64 ∧
  f.origShell < 2 ^ 64 ∧ f.uvLoopId < 2 ^ 64 ∧ f.onBoundary < 2 ^ 64 ∧
  qcsgInI64Range f.outOrient ∧
  loadVal m i64 p = some (BitVec.ofNat 64 f.faceId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 f.surfId) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 f.cellPos) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 f.cellNeg) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 f.origShell) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 f.uvLoopId) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 f.onBoundary) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 f.outOrient)

/-- Contiguous read-only array of `BrepQcsgFacePatch` records (stride `64`). -/
@[expose] public def QcsgFacePatchRoArrayAt (base : BitVec 64) (patches : List QcsgFacePatchModel)
    (m : Mem 64) : Prop :=
  patches.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < patches.length),
    QcsgFacePatchRoAt (base + BitVec.ofNat 64 (64 * i)) (patches[i]'hi) m

/-- Owned separation-logic layout of 64-byte `BrepQcsgFacePatch` at `p`. -/
@[expose] public def QcsgFacePatchAt (p : BitVec 64) (f : QcsgFacePatchModel) : Mem 64 → Prop :=
  fun m =>
    f.faceId < 2 ^ 64 ∧ f.surfId < 2 ^ 64 ∧ f.cellPos < 2 ^ 64 ∧ f.cellNeg < 2 ^ 64 ∧
    f.origShell < 2 ^ 64 ∧ f.uvLoopId < 2 ^ 64 ∧ f.onBoundary < 2 ^ 64 ∧
    qcsgInI64Range f.outOrient ∧
    array64 p
      [BitVec.ofNat 64 f.faceId, BitVec.ofNat 64 f.surfId, BitVec.ofNat 64 f.cellPos,
       BitVec.ofNat 64 f.cellNeg, BitVec.ofNat 64 f.origShell, BitVec.ofNat 64 f.uvLoopId,
       BitVec.ofNat 64 f.onBoundary, BitVec.ofInt 64 f.outOrient] m

/-- Contiguous owned array of `BrepQcsgFacePatch` records (stride `64`). -/
@[expose] public def QcsgFacePatchArrayAt (base : BitVec 64) :
    List QcsgFacePatchModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => QcsgFacePatchAt base f ⋆ QcsgFacePatchArrayAt (base + 64#64) rest

/-- Owned separation-logic layout of 64-byte `BrepQcsgOutFace` at `p`. -/
@[expose] public def QcsgOutFaceAt (p : BitVec 64) (f : QcsgOutFaceModel) : Mem 64 → Prop :=
  fun m =>
    f.outIdx < 2 ^ 64 ∧ f.srcFaceId < 2 ^ 64 ∧ f.surfId < 2 ^ 64 ∧ f.origShell < 2 ^ 64 ∧
    f.cellIn < 2 ^ 64 ∧ f.cellOut < 2 ^ 64 ∧ qcsgInI64Range f.orient ∧ f.uvLoopId < 2 ^ 64 ∧
    array64 p
      [BitVec.ofNat 64 f.outIdx, BitVec.ofNat 64 f.srcFaceId, BitVec.ofNat 64 f.surfId,
       BitVec.ofNat 64 f.origShell, BitVec.ofNat 64 f.cellIn, BitVec.ofNat 64 f.cellOut,
       BitVec.ofInt 64 f.orient, BitVec.ofNat 64 f.uvLoopId] m

/-- Contiguous owned array of `BrepQcsgOutFace` records (stride `64`). -/
@[expose] public def QcsgOutFaceArrayAt (base : BitVec 64) :
    List QcsgOutFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => QcsgOutFaceAt base f ⋆ QcsgOutFaceArrayAt (base + 64#64) rest

/-- `n` uninitialized writable 64-byte slots for `BrepQcsgOutFace`. -/
@[expose] public def QcsgOutFaceSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 base ws m) ⋆
      QcsgOutFaceSlots (base + 64#64) n

/-- Owned separation-logic layout of 32-byte `BrepQcsgFaceOutBuf` at `p`. -/
@[expose] public def QcsgFaceOutBufAt (p facesPtr : BitVec 64)
    (cap count dropped : Nat) : Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ dropped < 2 ^ 64 ∧
    array64 p
      [facesPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 dropped] m

/-- Owned separation-logic layout of 32-byte `BrepQcsgTwinPair` at `p`. -/
@[expose] public def QcsgTwinPairAt (p : BitVec 64) (t : QcsgTwinPairModel) : Mem 64 → Prop :=
  fun m =>
    t.branchId < 2 ^ 64 ∧ t.secA < 2 ^ 64 ∧ t.secB < 2 ^ 64 ∧ t.sharedCell < 2 ^ 64 ∧
    array64 p
      [BitVec.ofNat 64 t.branchId, BitVec.ofNat 64 t.secA,
       BitVec.ofNat 64 t.secB, BitVec.ofNat 64 t.sharedCell] m

/-- Contiguous owned array of `BrepQcsgTwinPair` records (stride `32`). -/
@[expose] public def QcsgTwinPairArrayAt (base : BitVec 64) :
    List QcsgTwinPairModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => QcsgTwinPairAt base t ⋆ QcsgTwinPairArrayAt (base + 32#64) rest

/-- `n` uninitialized writable 32-byte slots for `BrepQcsgTwinPair`. -/
@[expose] public def QcsgTwinPairSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    (fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 base ws m) ⋆
      QcsgTwinPairSlots (base + 32#64) n

/-- Owned separation-logic layout of 64-byte `BrepQcsgTwinBuf` at `p`. -/
@[expose] public def QcsgTwinBufAt (p pairsPtr : BitVec 64)
    (cap count branchId nCells nFaces nBnd pad : Nat) : Mem 64 → Prop :=
  fun m =>
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ branchId < 2 ^ 64 ∧ nCells < 2 ^ 64 ∧
    nFaces < 2 ^ 64 ∧ nBnd < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    array64 p
      [pairsPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count, BitVec.ofNat 64 branchId,
       BitVec.ofNat 64 nCells, BitVec.ofNat 64 nFaces, BitVec.ofNat 64 nBnd,
       BitVec.ofNat 64 pad] m

/-- Exact read-only layout of 64-byte `BrepQcsgBranch` at `p`. -/
@[expose] public def QcsgBranchRoAt (p : BitVec 64) (b : QcsgBranchModel) (m : Mem 64) : Prop :=
  b.branchId < 2 ^ 64 ∧ b.surfA < 2 ^ 64 ∧ b.surfB < 2 ^ 64 ∧
  b.sectorFirst < 2 ^ 64 ∧ b.sectorDeg < 2 ^ 64 ∧ b.isTangent < 2 ^ 64 ∧
  b.pad0 < 2 ^ 64 ∧ b.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 b.branchId) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 b.surfA) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 b.surfB) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.sectorFirst) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 b.sectorDeg) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 b.isTangent) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 b.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 b.pad1)

/-- Contiguous read-only array of `BrepQcsgBranch` records (stride `64`). -/
@[expose] public def QcsgBranchRoArrayAt (base : BitVec 64) (branches : List QcsgBranchModel)
    (m : Mem 64) : Prop :=
  branches.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < branches.length),
    QcsgBranchRoAt (base + BitVec.ofNat 64 (64 * i)) (branches[i]'hi) m

/-- Exact read-only layout of 128-byte `BrepQcsgGraph` pointing to all 5 tables. -/
@[expose] public def QcsgGraphRoAt (p : BitVec 64) (meta_ : QcsgGraphMetaModel)
    (surfs : List QcsgSurfModel) (branches : List QcsgBranchModel)
    (sectors : List QcsgSectorModel) (cells : List QcsgCellModel)
    (patches : List QcsgFacePatchModel) (m : Mem 64) : Prop :=
  ∃ (pSurfs pBranches pSectors pCells pPatches : BitVec 64),
    meta_.nSurfs < 2 ^ 64 ∧ meta_.nBranches < 2 ^ 64 ∧ meta_.nSectors < 2 ^ 64 ∧
    meta_.nCells < 2 ^ 64 ∧ meta_.nFaces < 2 ^ 64 ∧
    meta_.op < 2 ^ 64 ∧ meta_.flags < 2 ^ 64 ∧
    meta_.pad0 < 2 ^ 64 ∧ meta_.pad1 < 2 ^ 64 ∧ meta_.pad2 < 2 ^ 64 ∧ meta_.pad3 < 2 ^ 64 ∧
    meta_.nSurfs = surfs.length ∧ meta_.nBranches = branches.length ∧
    meta_.nSectors = sectors.length ∧ meta_.nCells = cells.length ∧
    meta_.nFaces = patches.length ∧
    loadVal m i64 p = some pSurfs ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 meta_.nSurfs) ∧
    loadVal m i64 (p + 16#64) = some pBranches ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 meta_.nBranches) ∧
    loadVal m i64 (p + 32#64) = some pSectors ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 meta_.nSectors) ∧
    loadVal m i64 (p + 48#64) = some pCells ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 meta_.nCells) ∧
    loadVal m i64 (p + 64#64) = some pPatches ∧
    loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 meta_.nFaces) ∧
    loadVal m i64 (p + 80#64) = some (BitVec.ofNat 64 meta_.op) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 meta_.flags) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofNat 64 meta_.pad0) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 meta_.pad1) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 meta_.pad2) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 meta_.pad3) ∧
    QcsgSurfRoArrayAt pSurfs surfs m ∧
    QcsgBranchRoArrayAt pBranches branches m ∧
    QcsgSectorRoArrayAt pSectors sectors m ∧
    QcsgCellRoArrayAt pCells cells m ∧
    QcsgFacePatchRoArrayAt pPatches patches m

/-! ## 2. Track `T2a` `QuadricCsgProd` `Spec.XFree` Contracts (`13` Functions) -/

/-- 1. `brep_qcsg_check_surf(s) -> {1, 6}` certifies `QcsgSurfOk s`. -/
@[expose] public def brepQcsgCheckSurfSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (s : QcsgSurfModel),
      QcsgSurfRoAt sPtr s m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgSurfOk s) →
        Q (rc, ()) m

/-- 2. `brep_qcsg_eval_surf_sign(s, x, y, z) -> {-1, 0, +1, 2}` evaluates exact surface sign. -/
@[expose] public def brepQcsgEvalSurfSignSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, xBv, yBv, zBv, ()) m Q _ =>
    ∃ (s : QcsgSurfModel),
      QcsgSurfRoAt sPtr s m ∧
      ∀ (rc : BitVec 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        (rc ≠ 2#64 ↔
          (QcsgSurfOk s ∧ qcsgInEvalBound xBv.toInt ∧ qcsgInEvalBound yBv.toInt ∧
            qcsgInEvalBound zBv.toInt)) →
        (rc ≠ 2#64 → rc = BitVec.ofInt 64 (qcsgEvalSurfSign s xBv.toInt yBv.toInt zBv.toInt)) →
        Q (rc, ()) m

/-- 3. `brep_qcsg_eval_surf_grad(s, x, y, z, out) -> {1, 6}` computes sign + outward gradient. -/
@[expose] public def brepQcsgEvalSurfGradSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (sPtr, xBv, yBv, zBv, outPtr, ()) m Q _ =>
    ∃ (s : QcsgSurfModel) (R : Mem 64 → Prop),
      (QcsgGradOutSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt sPtr s mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (QcsgSurfOk s ∧ qcsgInEvalBound xBv.toInt ∧ qcsgInEvalBound yBv.toInt ∧
            qcsgInEvalBound zBv.toInt)) →
        (rc = 1#64 →
          (QcsgGradOutAt outPtr (qcsgEvalSurfGrad s xBv.toInt yBv.toInt zBv.toInt) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 4. `brep_qcsg_point_in_analytic_solid(surfs, n_surfs, x, y, z) -> {-1, 0, +1, 2}`. -/
@[expose] public def brepQcsgPointInAnalyticSolidSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (surfsPtr, nSurfsBv, xBv, yBv, zBv, ()) m Q _ =>
    ∃ (surfs : List QcsgSurfModel),
      QcsgSurfRoArrayAt surfsPtr surfs m ∧ nSurfsBv.toNat = surfs.length ∧
      ∀ (rc : BitVec 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        (rc ≠ 2#64 ↔
          (1 ≤ surfs.length ∧ surfs.length ≤ qcsgMaxSurfs ∧
            qcsgInEvalBound xBv.toInt ∧ qcsgInEvalBound yBv.toInt ∧ qcsgInEvalBound zBv.toInt ∧
            ∀ (i : Nat) (hi : i < surfs.length), QcsgSurfOk (surfs[i]'hi))) →
        (rc ≠ 2#64 →
          rc = BitVec.ofInt 64 (qcsgPointInAnalyticSolid surfs xBv.toInt yBv.toInt zBv.toInt)) →
        Q (rc, ()) m

/-- Internal 5a. `brep_qcsg_pq_plane_cyl(pl, q, out) -> 1` (valid `pl` plane, `q.kind ≤ 1`). -/
@[expose] public def brepQcsgPqPlaneCylSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, qPtr, outPtr, ()) m Q _ =>
    ∃ (pl q : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk pl ∧ QcsgSurfOk q ∧ pl.kind = qssiSurfPlane ∧ q.kind ≤ qssiSurfCylinder ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt plPtr pl mR ∧ QcsgSurfRoAt qPtr q mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyPlaneQuadric pl q) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Internal 5b. `brep_qcsg_pq_cone(pl, q, out) -> 1` (valid `pl` plane, `q.kind = CONE`). -/
@[expose] public def brepQcsgPqConeSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, qPtr, outPtr, ()) m Q _ =>
    ∃ (pl q : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk pl ∧ QcsgSurfOk q ∧ pl.kind = qssiSurfPlane ∧ q.kind = qssiSurfCone ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt plPtr pl mR ∧ QcsgSurfRoAt qPtr q mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyPlaneQuadric pl q) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Internal 5c. `brep_qcsg_pq_sph_tor(pl, q, out) -> 1` (valid `pl` plane, `3 ≤ q.kind`). -/
@[expose] public def brepQcsgPqSphTorSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, qPtr, outPtr, ()) m Q _ =>
    ∃ (pl q : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk pl ∧ QcsgSurfOk q ∧ pl.kind = qssiSurfPlane ∧ qssiSurfSphere ≤ q.kind ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt plPtr pl mR ∧ QcsgSurfRoAt qPtr q mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyPlaneQuadric pl q) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 5. `brep_qcsg_classify_plane_quadric(pl, q, out) -> {1, 6}`. -/
@[expose] public def brepQcsgClassifyPlaneQuadricSpec : Spec [i64, i64, i64] [i64] :=
  fun (plPtr, qPtr, outPtr, ()) m Q _ =>
    ∃ (pl q : QcsgSurfModel) (R : Mem 64 → Prop),
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt plPtr pl mR ∧ QcsgSurfRoAt qPtr q mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (QcsgSurfOk pl ∧ QcsgSurfOk q ∧ pl.kind = qssiSurfPlane)) →
        (rc = 1#64 → (QcsgSsiResultAt outPtr (qcsgClassifyPlaneQuadric pl q) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- Internal 6a. `brep_qcsg_cc_cyl(p1, p2, origA, origB, out) -> 1` (`p1.kind = 1 ≤ p2.kind`). -/
@[expose] public def brepQcsgCcCylSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, origABv, origBBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk p1 ∧ QcsgSurfOk p2 ∧ p1.kind = qssiSurfCylinder ∧ p1.kind ≤ p2.kind ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt p1Ptr p1 mR ∧ QcsgSurfRoAt p2Ptr p2 mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyCurvedPair p1 p2 origABv.toNat origBBv.toNat) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Internal 6b. `brep_qcsg_cc_sph(p1, p2, origA, origB, out) -> 1` (`p1.kind = 3 ≤ p2.kind`). -/
@[expose] public def brepQcsgCcSphSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, origABv, origBBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk p1 ∧ QcsgSurfOk p2 ∧ p1.kind = qssiSurfSphere ∧ p1.kind ≤ p2.kind ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt p1Ptr p1 mR ∧ QcsgSurfRoAt p2Ptr p2 mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyCurvedPair p1 p2 origABv.toNat origBBv.toNat) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Internal 6c. `brep_qcsg_cc_tor_cone(p1, p2, origA, origB, out) -> 1` (`p1.kind ∈ {2,4}`). -/
@[expose] public def brepQcsgCcTorConeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (p1Ptr, p2Ptr, origABv, origBBv, outPtr, ()) m Q _ =>
    ∃ (p1 p2 : QcsgSurfModel) (R : Mem 64 → Prop),
      QcsgSurfOk p1 ∧ QcsgSurfOk p2 ∧
      (p1.kind = qssiSurfCone ∨ p1.kind = qssiSurfTorus) ∧ p1.kind ≤ p2.kind ∧
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt p1Ptr p1 mR ∧ QcsgSurfRoAt p2Ptr p2 mR) ∧
      ∀ (m' : Mem 64),
        (QcsgSsiResultAt outPtr (qcsgClassifyCurvedPair p1 p2 origABv.toNat origBBv.toNat) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 6. `brep_qcsg_classify_ssi_pair(sa, sb, out) -> {1, 6}` classifies all 15 surface pairs. -/
@[expose] public def brepQcsgClassifySsiPairSpec : Spec [i64, i64, i64] [i64] :=
  fun (saPtr, sbPtr, outPtr, ()) m Q _ =>
    ∃ (sa sb : QcsgSurfModel) (R : Mem 64 → Prop),
      (QcsgSsiResultSlot outPtr ⋆ R) m ∧
      (∀ mR, R mR → QcsgSurfRoAt saPtr sa mR ∧ QcsgSurfRoAt sbPtr sb mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (QcsgSurfOk sa ∧ QcsgSurfOk sb)) →
        (rc = 1#64 → (QcsgSsiResultAt outPtr (qcsgClassifySsiPair sa sb) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 7. `brep_qcsg_sector_jet_cmp(a, b) -> {-1, 0, +1, 2}` exact 3-way sector jet comparator. -/
@[expose] public def brepQcsgSectorJetCmpSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : QcsgSectorModel),
      QcsgSectorRoAt aPtr a m ∧ QcsgSectorRoAt bPtr b m ∧
      ∀ (rc : BitVec 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        (rc ≠ 2#64 ↔ (qcsgSectorJetValid a ∧ qcsgSectorJetValid b)) →
        (rc ≠ 2#64 → rc = BitVec.ofInt 64 (qcsgSectorJetCmp a b)) →
        Q (rc, ()) m

/-- 8. `brep_qcsg_sort_branch_sectors(sectors, sec_first, sec_deg, branch_id) -> {1, 6}`. -/
@[expose] public def brepQcsgSortBranchSectorsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (secPtr, secFirstBv, secDegBv, brIdBv, ()) m Q _ =>
    ∃ (slice : List QcsgSectorModel) (R : Mem 64 → Prop),
      secDegBv.toNat = slice.length ∧
      secFirstBv.toNat + slice.length < 2 ^ 57 ∧
      (QcsgSectorArrayAt (secPtr + BitVec.ofNat 64 (64 * secFirstBv.toNat)) slice ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgSortBranchInputOk secFirstBv.toNat brIdBv.toNat slice) →
        (rc = 1#64 →
          ∃ sorted : List QcsgSectorModel,
            List.Perm slice sorted ∧ qcsgSectorSliceSorted sorted ∧
            (∀ (k : Nat) (hk : k < sorted.length),
              qcsgSectorEntryInputOk brIdBv.toNat (sorted[k]'hk)) ∧
            (QcsgSectorArrayAt
              (secPtr + BitVec.ofNat 64 (64 * secFirstBv.toNat)) sorted ⋆ R) m') →
        (rc = 6#64 →
          ∃ cur : List QcsgSectorModel,
            List.Perm slice cur ∧
            (QcsgSectorArrayAt
              (secPtr + BitVec.ofNat 64 (64 * secFirstBv.toNat)) cur ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. `brep_qcsg_produce_bool_3cells(cells, n_cells, op) -> {1, 6}`. -/
@[expose] public def brepQcsgProduceBool3CellsSpec : Spec [i64, i64, i64] [i64] :=
  fun (cellsPtr, nCellsBv, opBv, ()) m Q _ =>
    ∃ (cells : List QcsgCellModel) (R : Mem 64 → Prop),
      nCellsBv.toNat = cells.length ∧ cells.length < 2 ^ 57 ∧
      (QcsgCellArrayAt cellsPtr cells ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgCellsInputOk cells opBv.toNat) →
        (rc = 1#64 → (QcsgCellArrayAt cellsPtr (qcsgProduceCells opBv.toNat cells) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 10. `brep_qcsg_extract_bool_faces(cells, n_cells, patches, n_faces, n_surfs, out)`. -/
@[expose] public def brepQcsgExtractBoolFacesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cellsPtr, nCellsBv, patchesPtr, nFacesBv, nSurfsBv, outPtr, ()) m Q _ =>
    ∃ (cells : List QcsgCellModel) (patches : List QcsgFacePatchModel)
      (dstPtr : BitVec 64) (cap initCnt initDrop : Nat) (R : Mem 64 → Prop),
      nCellsBv.toNat = cells.length ∧ nFacesBv.toNat = patches.length ∧
      patches.length < 2 ^ 57 ∧ cap < 2 ^ 57 ∧
      (QcsgFacePatchArrayAt patchesPtr patches ⋆
        QcsgOutFaceSlots dstPtr cap ⋆
        QcsgFaceOutBufAt outPtr dstPtr cap initCnt initDrop ⋆ R) m ∧
      (∀ mR, R mR → QcsgCellRoArrayAt cellsPtr cells mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let outFaces := qcsgExtractOutFaces cells patches
        let updPatches := patches.map (qcsgUpdateFacePatch cells)
        let dropped := qcsgDroppedWallsCount cells patches
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (QcsgFacePatchesInputOk cells patches nSurfsBv.toNat ∧ outFaces.length ≤ cap)) →
        (rc = 5#64 ↔
          (QcsgFacePatchesInputOk cells patches nSurfsBv.toNat ∧ cap < outFaces.length)) →
        (rc = 1#64 →
          (QcsgFacePatchArrayAt patchesPtr updPatches ⋆
            QcsgOutFaceArrayAt dstPtr outFaces ⋆
            QcsgOutFaceSlots (dstPtr + BitVec.ofNat 64 (64 * outFaces.length))
              (cap - outFaces.length) ⋆
            QcsgFaceOutBufAt outPtr dstPtr cap outFaces.length dropped ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Internal 11a0. `brep_qcsg_check_sec_entry(s, branch_id, n_faces, n_cells) -> {1, 6}`. -/
@[expose] public def brepQcsgCheckSecEntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (sPtr, brIdBv, nFBv, nCBv, ()) m Q _ =>
    ∃ (s : QcsgSectorModel),
      QcsgSectorRoAt sPtr s m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (s.branchId = brIdBv.toNat ∧ s.faceId < nFBv.toNat ∧
           s.cellCw < nCBv.toNat ∧ s.cellCcw < nCBv.toNat ∧ s.cellCw ≠ s.cellCcw ∧
           s.orientBit ≤ 1 ∧ qcsgSectorJetValid s)) →
        Q (rc, ()) m

/-- Internal 11a. `brep_qcsg_check_ring_adj(sectors, prv, cur) -> {1, 6}`. -/
@[expose] public def brepQcsgCheckRingAdjSpec : Spec [i64, i64, i64] [i64] :=
  fun (secPtr, prvBv, curBv, ()) m Q _ =>
    ∃ (sPrv sCur : QcsgSectorModel),
      QcsgSectorRoAt (secPtr + prvBv * (64 : BitVec 64)) sPrv m ∧
      QcsgSectorRoAt (secPtr + curBv * (64 : BitVec 64)) sCur m ∧
      qcsgSectorJetValid sPrv ∧ qcsgSectorJetValid sCur ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (qcsgSectorJetLt sPrv sCur ∧ sPrv.cellCcw = sCur.cellCw)) →
        Q (rc, ()) m

/-- Internal 11b. Pure read-only ring validator + first-enter finder (`16390` fail, `16389` cap). -/
@[expose] public def brepQcsgDecompCheckRingSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (secPtr, secFirstBv, secDegBv, cellsPtr, patchesPtr, outPtr, ()) m Q _ =>
    ∃ (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
      (patches : List QcsgFacePatchModel)
      (pairsPtr : BitVec 64) (cap initCnt branchId nCells nFaces initBnd pad : Nat)
      (R : Mem 64 → Prop),
      secDegBv.toNat = slice.length ∧ secFirstBv.toNat + slice.length < 2 ^ 57 ∧
      cap < 2 ^ 58 ∧ nCells = cells.length ∧ nFaces = patches.length ∧
      (QcsgTwinBufAt outPtr pairsPtr cap initCnt branchId nCells nFaces initBnd pad ⋆ R) m ∧
      QcsgSectorRoArrayAt (secPtr + BitVec.ofNat 64 (64 * secFirstBv.toNat)) slice m ∧
      QcsgCellRoArrayAt cellsPtr cells m ∧
      QcsgFacePatchRoArrayAt patchesPtr patches m ∧
      ∀ (rc : BitVec 64),
        let pairs := qcsgPairBoundarySectors branchId secFirstBv.toNat slice cells
        let ok := QcsgDecomposeRingInputOk branchId secFirstBv.toNat nCells nFaces slice cells
          patches
        (rc = 16390#64 ↔ ¬ ok) →
        (rc = 16389#64 ↔ (ok ∧ cap < pairs.length)) →
        (rc ≠ 16390#64 ∧ rc ≠ 16389#64 →
          ok ∧ pairs.length ≤ cap ∧
          rc = BitVec.ofNat 64 (qcsgFindFirstEnter slice cells slice.length)) →
        Q (rc, ()) m

/-- 11. `brep_qcsg_decompose_cellular_shells(sectors, sec_first, sec_deg, cells, patches, out)`. -/
@[expose] public def brepQcsgDecomposeCellularShellsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (secPtr, secFirstBv, secDegBv, cellsPtr, patchesPtr, outPtr, ()) m Q _ =>
    ∃ (slice : List QcsgSectorModel) (cells : List QcsgCellModel)
      (patches : List QcsgFacePatchModel)
      (pairsPtr : BitVec 64) (cap initCnt branchId nCells nFaces initBnd pad : Nat)
      (R : Mem 64 → Prop),
      secDegBv.toNat = slice.length ∧ secFirstBv.toNat + slice.length < 2 ^ 57 ∧
      cap < 2 ^ 58 ∧ nCells = cells.length ∧ nFaces = patches.length ∧
      (QcsgTwinPairSlots pairsPtr cap ⋆
        QcsgTwinBufAt outPtr pairsPtr cap initCnt branchId nCells nFaces initBnd pad ⋆ R) m ∧
      (∀ mR, R mR →
        QcsgSectorRoArrayAt (secPtr + BitVec.ofNat 64 (64 * secFirstBv.toNat)) slice mR ∧
        QcsgCellRoArrayAt cellsPtr cells mR ∧
        QcsgFacePatchRoArrayAt patchesPtr patches mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        let pairs := qcsgPairBoundarySectors branchId secFirstBv.toNat slice cells
        let nBnd := qcsgSliceBndCount slice cells
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (QcsgDecomposeRingInputOk branchId secFirstBv.toNat nCells nFaces slice cells patches ∧
            pairs.length ≤ cap)) →
        (rc = 5#64 ↔
          (QcsgDecomposeRingInputOk branchId secFirstBv.toNat nCells nFaces slice cells patches ∧
            cap < pairs.length)) →
        (rc = 1#64 →
          (QcsgTwinPairArrayAt pairsPtr pairs ⋆
            QcsgTwinPairSlots (pairsPtr + BitVec.ofNat 64 (32 * pairs.length))
              (cap - pairs.length) ⋆
            QcsgTwinBufAt outPtr pairsPtr cap pairs.length branchId nCells nFaces nBnd pad ⋆
            R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 12. `brep_qcsg_verify_branch_ring(br, sectors, n_sectors, patches, n_faces, n_cells)`. -/
@[expose] public def brepQcsgVerifyBranchRingSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (brPtr, secPtr, nSecBv, patchesPtr, nFacesBv, nCellsBv, ()) m Q _ =>
    ∃ (br : QcsgBranchModel) (sectors : List QcsgSectorModel)
      (patches : List QcsgFacePatchModel),
      QcsgBranchRoAt brPtr br m ∧
      QcsgSectorRoArrayAt secPtr sectors m ∧ nSecBv.toNat = sectors.length ∧
      QcsgFacePatchRoArrayAt patchesPtr patches m ∧ nFacesBv.toNat = patches.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgBranchRingProducedOk br sectors patches nCellsBv.toNat) →
        Q (rc, ()) m

/-- Internal 13a. `brep_qcsg_check_graph_cells(cells, n_cells, op) -> {1, 6}`. -/
@[expose] public def brepQcsgCheckGraphCellsSpec : Spec [i64, i64, i64] [i64] :=
  fun (cellsPtr, nCellsBv, opBv, ()) m Q _ =>
    ∃ (cells : List QcsgCellModel),
      QcsgCellRoArrayAt cellsPtr cells m ∧ nCellsBv.toNat = cells.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgCellsProducedOk cells opBv.toNat) →
        Q (rc, ()) m

/-- Internal 13b. `brep_qcsg_check_graph_patches(cells, n_cells, patches, n_faces, n_surfs)`. -/
@[expose] public def brepQcsgCheckGraphPatchesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cellsPtr, nCellsBv, patchesPtr, nFacesBv, nSurfsBv, ()) m Q _ =>
    ∃ (cells : List QcsgCellModel) (patches : List QcsgFacePatchModel),
      QcsgCellRoArrayAt cellsPtr cells m ∧ nCellsBv.toNat = cells.length ∧
      QcsgFacePatchRoArrayAt patchesPtr patches m ∧ nFacesBv.toNat = patches.length ∧
      (∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).kept ≤ 1) ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          ∀ (f : Nat) (hf : f < patches.length),
            QcsgFacePatchProducedOk cells nSurfsBv.toNat f (patches[f]'hf)) →
        Q (rc, ()) m

/-- 13. `brep_qcsg_verify_produced_graph(g) -> {1, 6}` self-certifies produced curve-graph. -/
@[expose] public def brepQcsgVerifyProducedGraphSpec : Spec [i64] [i64] :=
  fun (gPtr, ()) m Q _ =>
    ∃ (meta_ : QcsgGraphMetaModel)
      (surfs : List QcsgSurfModel) (branches : List QcsgBranchModel)
      (sectors : List QcsgSectorModel) (cells : List QcsgCellModel)
      (patches : List QcsgFacePatchModel),
      QcsgGraphRoAt gPtr meta_ surfs branches sectors cells patches m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ QcsgProducedGraphOk meta_ surfs branches sectors cells patches) →
        Q (rc, ()) m

/-- Canonical `List SpecEntry` table for all `24` (`13` exported + `11` internal) pure-GPR
functions of `brepQuadricCsgProdMod`. -/
@[expose] public def brepQuadricCsgProdSpecs : List SpecEntry :=
  [ { name := "brep_qcsg_check_surf", as := [i64], rs := [i64],
      spec := brepQcsgCheckSurfSpec }
  , { name := "brep_qcsg_eval_surf_sign", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgEvalSurfSignSpec }
  , { name := "brep_qcsg_eval_surf_grad", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgEvalSurfGradSpec }
  , { name := "brep_qcsg_point_in_analytic_solid", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgPointInAnalyticSolidSpec }
  , { name := "brep_qcsg_pq_plane_cyl", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgPqPlaneCylSpec }
  , { name := "brep_qcsg_pq_cone", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgPqConeSpec }
  , { name := "brep_qcsg_pq_sph_tor", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgPqSphTorSpec }
  , { name := "brep_qcsg_classify_plane_quadric", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgClassifyPlaneQuadricSpec }
  , { name := "brep_qcsg_cc_cyl", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgCcCylSpec }
  , { name := "brep_qcsg_cc_sph", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgCcSphSpec }
  , { name := "brep_qcsg_cc_tor_cone", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgCcTorConeSpec }
  , { name := "brep_qcsg_classify_ssi_pair", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgClassifySsiPairSpec }
  , { name := "brep_qcsg_sector_jet_cmp", as := [i64, i64], rs := [i64],
      spec := brepQcsgSectorJetCmpSpec }
  , { name := "brep_qcsg_sort_branch_sectors", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgSortBranchSectorsSpec }
  , { name := "brep_qcsg_produce_bool_3cells", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgProduceBool3CellsSpec }
  , { name := "brep_qcsg_extract_bool_faces", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgExtractBoolFacesSpec }
  , { name := "brep_qcsg_check_sec_entry", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgCheckSecEntrySpec }
  , { name := "brep_qcsg_check_ring_adj", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgCheckRingAdjSpec }
  , { name := "brep_qcsg_decomp_check_ring", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgDecompCheckRingSpec }
  , { name := "brep_qcsg_decompose_cellular_shells", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepQcsgDecomposeCellularShellsSpec }
  , { name := "brep_qcsg_verify_branch_ring", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgVerifyBranchRingSpec }
  , { name := "brep_qcsg_check_graph_cells", as := [i64, i64, i64], rs := [i64],
      spec := brepQcsgCheckGraphCellsSpec }
  , { name := "brep_qcsg_check_graph_patches", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepQcsgCheckGraphPatchesSpec }
  , { name := "brep_qcsg_verify_produced_graph", as := [i64], rs := [i64],
      spec := brepQcsgVerifyProducedGraphSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
