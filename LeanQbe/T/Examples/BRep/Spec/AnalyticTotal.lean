/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Track `T2b` `AnalyticTotal`
  (`BRep/Spec/AnalyticTotal.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `16` pure-GPR dual-arch
(`Amd64` + `Arm64`) functions in `BRep/Src/AnalyticTotal.lean`:
1. `brep_atotal_jet_valid`: returns `1` iff `atotalJetValid s`, else `0`.
2. `brep_atotal_jet_lt`: returns `1` iff `atotalJetLt a b`, else `0`.
3. `brep_atotal_swap_sectors`: swaps two disjoint `BrepAtotalJetSector`s in place, returns `1`.
4. `brep_atotal_sort_jet_sectors`: in-place strict order-8 contact-jet insertion sort.
5. `brep_atotal_check_one_stack` & `brep_atotal_check_cad3d_wf`: 3D Collins CAD stack WF.
6. `brep_atotal_classify_open_cells_3d`, `brep_atotal_propagate_closure_3d`, &
   `brep_atotal_regularize_bool_3d`: total Requicha `cl(int(RawOp))` 3D Boolean classifier.
7. `brep_atotal_extract_reg_boundary`: total oriented 2-chain boundary sheet extractor.
8. `brep_atotal_sort_all_branches`, `brep_atotal_decompose_branch_pinch`, &
   `brep_atotal_decompose_cellular_pinches`: `2k`-sheet manifold twin-involution decomposer.
9. `brep_atotal_check_one_vertex_star` & `brep_atotal_check_triple_vertex_star`: triple/high-
   valence (`d >= 3`) singular vertex link-sphere balance checker.
10. `brep_atotal_run_boolean_pipeline`: end-to-end verified analytic total Boolean orchestrator.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` cross-subsystem `Spec` imports, `0` blanket `public section`, `100%` `@[expose]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range Predicates & Read-Only Struct/Array Layouts -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def atotalInI64Range (v : Int) : Prop :=
  -2 ^ 63 ≤ v ∧ v < 2 ^ 63

/-- Exact signed 32-bit two's-complement representability (`[-2^31, 2^31 - 1]`). -/
@[expose] public def atotalInI32Range (v : Int) : Prop :=
  -2 ^ 31 ≤ v ∧ v < 2 ^ 31

/-- Field-range invariant for `AtotalJetSectorModel`. -/
@[expose] public def AtotalJetSectorInRange (s : AtotalJetSectorModel) : Prop :=
  atotalInI64Range s.tx ∧ atotalInI64Range s.ty ∧
  s.jetC.length = 8 ∧ (∀ k : Nat, k < 8 → atotalInI64Range (s.jetC.getD k 0)) ∧
  s.jetOrd < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧ s.sideFlag < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.faceId < 2 ^ 32 ∧
  s.orientBit < 2 ^ 32 ∧ s.branchId < 2 ^ 32 ∧ s.pad < 2 ^ 64

/-- Read-only layout of one 128-byte `BrepAtotalJetSector` at `p`. -/
@[expose] public def AtotalJetSectorRoAt (p : BitVec 64) (s : AtotalJetSectorModel)
    (m : Mem 64) : Prop :=
  AtotalJetSectorInRange s ∧
  loadVal m i64 p = some (BitVec.ofInt 64 s.tx) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.ty) ∧
  (∀ k : Nat, k < 8 →
    loadVal m i64 (p + 16#64 + BitVec.ofNat 64 (8 * k)) =
      some (BitVec.ofInt 64 (s.jetC.getD k 0))) ∧
  loadVal m i32 (p + 80#64) = some (BitVec.ofNat 32 s.jetOrd) ∧
  loadVal m i32 (p + 84#64) = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 88#64) = some (BitVec.ofNat 32 s.sideFlag) ∧
  loadVal m i32 (p + 92#64) = some (BitVec.ofNat 32 s.cellBelow) ∧
  loadVal m i32 (p + 96#64) = some (BitVec.ofNat 32 s.cellAbove) ∧
  loadVal m i32 (p + 100#64) = some (BitVec.ofNat 32 s.faceId) ∧
  loadVal m i32 (p + 104#64) = some (BitVec.ofNat 32 s.orientBit) ∧
  loadVal m i32 (p + 108#64) = some s.flags ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofNat 64 s.branchId) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 s.pad)

/-- Read-only contiguous array of 128-byte `BrepAtotalJetSector`s. -/
@[expose] public def AtotalJetSectorRoArrayAt (base : BitVec 64)
    (xs : List AtotalJetSectorModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalJetSectorRoAt (base + BitVec.ofNat 64 (128 * i)) (xs[i]'hi) m

/-- Owned mutable 128-byte `BrepAtotalJetSector` at `p`. -/
@[expose] public def AtotalJetSectorAt (p : BitVec 64) (s : AtotalJetSectorModel)
    (m : Mem 64) : Prop :=
  AtotalJetSectorInRange s ∧
  (cell64 p (BitVec.ofInt 64 s.tx) ⋆
   cell64 (p + 8#64) (BitVec.ofInt 64 s.ty) ⋆
   array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆
   array (t := i32) (p + 80#64)
     [ BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
       BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
       BitVec.ofNat 32 s.orientBit, s.flags ] ⋆
   cell64 (p + 112#64) (BitVec.ofNat 64 s.branchId) ⋆
   cell64 (p + 120#64) (BitVec.ofNat 64 s.pad)) m

/-- Owned mutable contiguous array of 128-byte `BrepAtotalJetSector`s. -/
@[expose] public def AtotalJetSectorArrayAt (base : BitVec 64) :
    List AtotalJetSectorModel → Mem 64 → Prop
  | [] => emp
  | s :: rest => AtotalJetSectorAt base s ⋆ AtotalJetSectorArrayAt (base + 128#64) rest

/-- Read-only 32-byte `BrepAtotalBaseCell2D` at `p`. -/
@[expose] public def AtotalBaseCell2DRoAt (p : BitVec 64) (b : AtotalBaseCell2DModel)
    (m : Mem 64) : Prop :=
  b.baseId < 2 ^ 32 ∧ b.dim2 < 2 ^ 32 ∧ b.stackFirst < 2 ^ 32 ∧ b.stackLen < 2 ^ 32 ∧
  b.cad2dCell < 2 ^ 32 ∧ b.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.baseId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.dim2) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.stackFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.stackLen) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 b.cad2dCell) ∧
  loadVal m i32 (p + 20#64) = some b.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.pad)

/-- Read-only contiguous array of 32-byte `BrepAtotalBaseCell2D`s. -/
@[expose] public def AtotalBaseCell2DRoArrayAt (base : BitVec 64)
    (xs : List AtotalBaseCell2DModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalBaseCell2DRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Field-range invariant for `AtotalCadCell3Model`. -/
@[expose] public def AtotalCadCell3InRange (c : AtotalCadCell3Model) : Prop :=
  c.cellId < 2 ^ 32 ∧ c.baseId < 2 ^ 32 ∧ c.stackPos < 2 ^ 32 ∧ c.isSection < 2 ^ 32 ∧
  atotalInI32Range c.sigmaA ∧ atotalInI32Range c.sigmaB ∧
  c.inA < 2 ^ 32 ∧ c.inB < 2 ^ 32 ∧
  atotalInI64Range c.zLo ∧ atotalInI64Range c.zHi ∧
  c.surfId < 2 ^ 32 ∧ c.keep3d < 2 ^ 32 ∧ c.inClosure < 2 ^ 32

/-- Read-only 64-byte `BrepAtotalCadCell3` at `p`. -/
@[expose] public def AtotalCadCell3RoAt (p : BitVec 64) (c : AtotalCadCell3Model)
    (m : Mem 64) : Prop :=
  AtotalCadCell3InRange c ∧
  loadVal m i32 p = some (BitVec.ofNat 32 c.cellId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 c.baseId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 c.stackPos) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 c.isSection) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofInt 32 c.sigmaA) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofInt 32 c.sigmaB) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 c.inA) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 c.inB) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 c.zLo) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 c.zHi) ∧
  loadVal m i32 (p + 48#64) = some (BitVec.ofNat 32 c.surfId) ∧
  loadVal m i32 (p + 52#64) = some (BitVec.ofNat 32 c.keep3d) ∧
  loadVal m i32 (p + 56#64) = some (BitVec.ofNat 32 c.inClosure) ∧
  loadVal m i32 (p + 60#64) = some c.flags

/-- Read-only contiguous array of 64-byte `BrepAtotalCadCell3`s. -/
@[expose] public def AtotalCadCell3RoArrayAt (base : BitVec 64)
    (xs : List AtotalCadCell3Model) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalCadCell3RoAt (base + BitVec.ofNat 64 (64 * i)) (xs[i]'hi) m

/-- Owned mutable 64-byte `BrepAtotalCadCell3` at `p`. -/
@[expose] public def AtotalCadCell3At (p : BitVec 64) (c : AtotalCadCell3Model)
    (m : Mem 64) : Prop :=
  AtotalCadCell3InRange c ∧
  (array (t := i32) p
     [ BitVec.ofNat 32 c.cellId, BitVec.ofNat 32 c.baseId, BitVec.ofNat 32 c.stackPos,
       BitVec.ofNat 32 c.isSection, BitVec.ofInt 32 c.sigmaA, BitVec.ofInt 32 c.sigmaB,
       BitVec.ofNat 32 c.inA, BitVec.ofNat 32 c.inB ] ⋆
   cell64 (p + 32#64) (BitVec.ofInt 64 c.zLo) ⋆
   cell64 (p + 40#64) (BitVec.ofInt 64 c.zHi) ⋆
   array (t := i32) (p + 48#64)
     [ BitVec.ofNat 32 c.surfId, BitVec.ofNat 32 c.keep3d,
       BitVec.ofNat 32 c.inClosure, c.flags ]) m

/-- Owned mutable contiguous array of 64-byte `BrepAtotalCadCell3`s. -/
@[expose] public def AtotalCadCell3ArrayAt (base : BitVec 64) :
    List AtotalCadCell3Model → Mem 64 → Prop
  | [] => emp
  | c :: rest => AtotalCadCell3At base c ⋆ AtotalCadCell3ArrayAt (base + 64#64) rest

/-- Read-only 32-byte `BrepAtotalCadAdj` at `p`. -/
@[expose] public def AtotalCadAdjRoAt (p : BitVec 64) (a : AtotalCadAdjModel)
    (m : Mem 64) : Prop :=
  a.lowCell < 2 ^ 32 ∧ a.openCell < 2 ^ 32 ∧ a.adjKind < 2 ^ 32 ∧
  a.pad0 < 2 ^ 64 ∧ a.pad1 < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 a.lowCell) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 a.openCell) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 a.adjKind) ∧
  loadVal m i32 (p + 12#64) = some a.flags ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 a.pad0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 a.pad1)

/-- Read-only contiguous array of 32-byte `BrepAtotalCadAdj`s. -/
@[expose] public def AtotalCadAdjRoArrayAt (base : BitVec 64)
    (xs : List AtotalCadAdjModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalCadAdjRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Read-only 32-byte `BrepAtotalSheet` at `p`. -/
@[expose] public def AtotalSheetRoAt (p : BitVec 64) (s : AtotalSheetModel)
    (m : Mem 64) : Prop :=
  s.sheetId < 2 ^ 32 ∧ s.cellId < 2 ^ 32 ∧ s.surfId < 2 ^ 32 ∧
  s.cellBelow < 2 ^ 32 ∧ s.cellAbove < 2 ^ 32 ∧ s.uvLoopId < 2 ^ 32 ∧ s.pad < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 s.sheetId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.cellId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 s.surfId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 s.cellBelow) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 s.cellAbove) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 s.uvLoopId) ∧
  loadVal m i32 (p + 24#64) = some s.flags ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 s.pad)

/-- Read-only contiguous array of 32-byte `BrepAtotalSheet`s. -/
@[expose] public def AtotalSheetRoArrayAt (base : BitVec 64)
    (xs : List AtotalSheetModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalSheetRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Owned 32-byte `BrepAtotalBndFace` at `p`. -/
@[expose] public def AtotalBndFaceAt (p : BitVec 64) (f : AtotalBndFaceModel)
    (m : Mem 64) : Prop :=
  f.outId < 2 ^ 32 ∧ f.sheetId < 2 ^ 32 ∧ f.surfId < 2 ^ 32 ∧
  f.cellIn < 2 ^ 32 ∧ f.cellOut < 2 ^ 32 ∧ atotalInI32Range f.orient ∧
  f.uvLoopId < 2 ^ 32 ∧
  array (t := i32) p
    [ BitVec.ofNat 32 f.outId, BitVec.ofNat 32 f.sheetId, BitVec.ofNat 32 f.surfId,
      BitVec.ofNat 32 f.cellIn, BitVec.ofNat 32 f.cellOut, BitVec.ofInt 32 f.orient,
      BitVec.ofNat 32 f.uvLoopId, f.flags ] m

/-- Owned contiguous array of 32-byte `BrepAtotalBndFace`s. -/
@[expose] public def AtotalBndFaceArrayAt (base : BitVec 64) :
    List AtotalBndFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => AtotalBndFaceAt base f ⋆ AtotalBndFaceArrayAt (base + 32#64) rest

/-- Uninitialized 32-byte `BrepAtotalBndFace` slot at `p`. -/
@[expose] public def AtotalBndFaceSlot (p : BitVec 64) (m : Mem 64) : Prop :=
  ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) p ws m

/-- Contiguous `n` uninitialized 32-byte `BrepAtotalBndFace` slots. -/
@[expose] public def AtotalBndFaceSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => AtotalBndFaceSlot base ⋆ AtotalBndFaceSlots (base + 32#64) n

/-- Owned 32-byte `BrepAtotalBndBuf` header at `p`. -/
@[expose] public def AtotalBndBufAt (p facesPtr : BitVec 64) (cap count pad : Nat)
    (m : Mem 64) : Prop :=
  cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p facesPtr ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 pad)) m

/-- Read-only 32-byte `BrepAtotalBranch` at `p`. -/
@[expose] public def AtotalBranchRoAt (p : BitVec 64) (b : AtotalBranchModel)
    (m : Mem 64) : Prop :=
  b.branchId < 2 ^ 32 ∧ b.sectorFirst < 2 ^ 32 ∧ b.sectorDeg < 2 ^ 32 ∧
  b.v0 < 2 ^ 32 ∧ b.v1 < 2 ^ 32 ∧ b.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 b.branchId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 b.sectorFirst) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 b.sectorDeg) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 b.v0) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 b.v1) ∧
  loadVal m i32 (p + 20#64) = some b.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 b.pad)

/-- Read-only contiguous array of 32-byte `BrepAtotalBranch`s. -/
@[expose] public def AtotalBranchRoArrayAt (base : BitVec 64)
    (xs : List AtotalBranchModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalBranchRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Owned 32-byte `BrepAtotalPinchTwin` at `p`. -/
@[expose] public def AtotalPinchTwinAt (p : BitVec 64) (t : AtotalPinchTwinModel)
    (m : Mem 64) : Prop :=
  t.branchId < 2 ^ 32 ∧ t.slotIdx < 2 ^ 32 ∧ t.sectorIdx < 2 ^ 32 ∧
  t.faceId < 2 ^ 32 ∧ t.twinSlot < 2 ^ 32 ∧ t.twinSec < 2 ^ 32 ∧
  t.shellPair < 2 ^ 32 ∧ atotalInI32Range t.orient ∧
  array (t := i32) p
    [ BitVec.ofNat 32 t.branchId, BitVec.ofNat 32 t.slotIdx, BitVec.ofNat 32 t.sectorIdx,
      BitVec.ofNat 32 t.faceId, BitVec.ofNat 32 t.twinSlot, BitVec.ofNat 32 t.twinSec,
      BitVec.ofNat 32 t.shellPair, BitVec.ofInt 32 t.orient ] m

/-- Owned contiguous array of 32-byte `BrepAtotalPinchTwin`s. -/
@[expose] public def AtotalPinchTwinArrayAt (base : BitVec 64) :
    List AtotalPinchTwinModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => AtotalPinchTwinAt base t ⋆ AtotalPinchTwinArrayAt (base + 32#64) rest

/-- Uninitialized 32-byte `BrepAtotalPinchTwin` slot at `p`. -/
@[expose] public def AtotalPinchTwinSlot (p : BitVec 64) (m : Mem 64) : Prop :=
  ∃ ws : List (BitVec 32), ws.length = 8 ∧ array (t := i32) p ws m

/-- Contiguous `n` uninitialized 32-byte `BrepAtotalPinchTwin` slots. -/
@[expose] public def AtotalPinchTwinSlots (base : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => AtotalPinchTwinSlot base ⋆ AtotalPinchTwinSlots (base + 32#64) n

/-- Owned 32-byte `BrepAtotalTwinBuf` header at `p`. -/
@[expose] public def AtotalTwinBufAt (p twinsPtr : BitVec 64) (cap count pad : Nat)
    (m : Mem 64) : Prop :=
  cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
  (cell64 p twinsPtr ⋆
   cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
   cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆
   cell64 (p + 24#64) (BitVec.ofNat 64 pad)) m

/-- Read-only 32-byte `BrepAtotalVertStar` at `p`. -/
@[expose] public def AtotalVertStarRoAt (p : BitVec 64) (v : AtotalVertStarModel)
    (m : Mem 64) : Prop :=
  v.vertId < 2 ^ 32 ∧ v.surfValence < 2 ^ 32 ∧ v.incFirst < 2 ^ 32 ∧
  v.incCount < 2 ^ 32 ∧ v.vertKind < 2 ^ 32 ∧ v.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 v.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 v.surfValence) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 v.incFirst) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 v.incCount) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 v.vertKind) ∧
  loadVal m i32 (p + 20#64) = some v.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 v.pad)

/-- Read-only contiguous array of 32-byte `BrepAtotalVertStar`s. -/
@[expose] public def AtotalVertStarRoArrayAt (base : BitVec 64)
    (xs : List AtotalVertStarModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalVertStarRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Read-only 32-byte `BrepAtotalVertIncid` at `p`. -/
@[expose] public def AtotalVertIncidRoAt (p : BitVec 64) (inc : AtotalVertIncidModel)
    (m : Mem 64) : Prop :=
  inc.vertId < 2 ^ 32 ∧ inc.branchId < 2 ^ 32 ∧ inc.sheetId < 2 ^ 32 ∧
  inc.dirIn < 2 ^ 32 ∧ inc.pairIdx < 2 ^ 32 ∧ inc.pad < 2 ^ 64 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 inc.vertId) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 inc.branchId) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 inc.sheetId) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 inc.dirIn) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 inc.pairIdx) ∧
  loadVal m i32 (p + 20#64) = some inc.flags ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 inc.pad)

/-- Read-only contiguous array of 32-byte `BrepAtotalVertIncid`s. -/
@[expose] public def AtotalVertIncidRoArrayAt (base : BitVec 64)
    (xs : List AtotalVertIncidModel) (m : Mem 64) : Prop :=
  xs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < xs.length),
    AtotalVertIncidRoAt (base + BitVec.ofNat 64 (32 * i)) (xs[i]'hi) m

/-- Read-only pointer & metadata header of 224-byte `BrepAtotalPipelineCtx` (excluding the
mutable `bnd_out` at `+128..+159` and `twin_out` at `+160..+191`). -/
@[expose] public def AtotalCtxRoHdr (p : BitVec 64)
    (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids : BitVec 64)
    (nBase nCells nAdjs nSheets nBranches nSectors nVerts nIncids op flags : Nat)
    (m : Mem 64) : Prop :=
  nBase < 2 ^ 64 ∧ nCells < 2 ^ 64 ∧ nAdjs < 2 ^ 64 ∧ nSheets < 2 ^ 64 ∧
  nBranches < 2 ^ 64 ∧ nSectors < 2 ^ 64 ∧ nVerts < 2 ^ 64 ∧ nIncids < 2 ^ 64 ∧
  op < 2 ^ 64 ∧ flags < 2 ^ 64 ∧
  loadVal m i64 p = some pBase ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 nBase) ∧
  loadVal m i64 (p + 16#64) = some pCells ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 nCells) ∧
  loadVal m i64 (p + 32#64) = some pAdjs ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 nAdjs) ∧
  loadVal m i64 (p + 48#64) = some pSheets ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 nSheets) ∧
  loadVal m i64 (p + 64#64) = some pBranches ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofNat 64 nBranches) ∧
  loadVal m i64 (p + 80#64) = some pSectors ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofNat 64 nSectors) ∧
  loadVal m i64 (p + 96#64) = some pVerts ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofNat 64 nVerts) ∧
  loadVal m i64 (p + 112#64) = some pIncids ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofNat 64 nIncids) ∧
  loadVal m i64 (p + 192#64) = some (BitVec.ofNat 64 op) ∧
  loadVal m i64 (p + 200#64) = some (BitVec.ofNat 64 flags)

/-! ## 2. Track `T2b` `AnalyticTotal` `Spec.XFree` Contracts (`16` Functions) -/

/-- 1. `brep_atotal_jet_valid(s) -> {0, 1}` certifies `atotalJetValid s`. -/
@[expose] public def brepAtotalJetValidSpec : Spec [i64] [i64] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (s : AtotalJetSectorModel),
      AtotalJetSectorRoAt sPtr s m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ atotalJetValid s) →
        Q (rc, ()) m

/-- 2. `brep_atotal_jet_lt(a, b) -> {0, 1}` certifies `atotalJetLt a b`. -/
@[expose] public def brepAtotalJetLtSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : AtotalJetSectorModel),
      AtotalJetSectorRoAt aPtr a m ∧ AtotalJetSectorRoAt bPtr b m ∧
      atotalJetValid a ∧ atotalJetValid b ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ atotalJetLt a b) →
        Q (rc, ()) m

/-- 3. `brep_atotal_swap_sectors(a, b) -> 1` swaps two disjoint sectors in place. -/
@[expose] public def brepAtotalSwapSectorsSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : AtotalJetSectorModel) (R : Mem 64 → Prop),
      (AtotalJetSectorAt aPtr a ⋆ AtotalJetSectorAt bPtr b ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (AtotalJetSectorAt aPtr b ⋆ AtotalJetSectorAt bPtr a ⋆ R) m' →
        Q (1#64, ()) m'

/-- 4. `brep_atotal_sort_jet_sectors(sectors, n) -> {1, 6}` sorts `sectors[0..n-1]` in place. -/
@[expose] public def brepAtotalSortJetSectorsSpec : Spec [i64, i64] [i64] :=
  fun (secPtr, nBv, ()) m Q _ =>
    ∃ (sectors : List AtotalJetSectorModel) (R : Mem 64 → Prop),
      nBv.toNat = sectors.length ∧ sectors.length < 2 ^ 56 ∧
      (AtotalJetSectorArrayAt secPtr sectors ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          2 ≤ sectors.length ∧ sectors.length ≤ atotalMaxSectors ∧
          (∀ (i : Nat) (hi : i < sectors.length), atotalJetValid (sectors[i]'hi)) ∧
          (atotalSortJetSectors sectors).isSome) →
        (rc = 1#64 →
          ∃ out, atotalSortJetSectors sectors = some out ∧
            (AtotalJetSectorArrayAt secPtr out ⋆ R) m') →
        (rc = 6#64 →
          ∃ out, out.length = sectors.length ∧
            (AtotalJetSectorArrayAt secPtr out ⋆ R) m') →
        Q (rc, ()) m'

/-- 5a. `brep_atotal_check_cell_signs(fl, sa, sb, ia, ib, mode) -> {1, 6}`. -/
@[expose] public def brepAtotalCheckCellSignsSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (flBv, saBv, sbBv, iaBv, ibBv, modeBv, ()) m Q _ =>
    ∃ (sa sb : Int),
      atotalInI64Range sa ∧ atotalInI64Range sb ∧
      saBv = BitVec.ofInt 64 sa ∧ sbBv = BitVec.ofInt 64 sb ∧
      (modeBv = 0#64 ∨ modeBv = 1#64 ∨ modeBv = 2#64) ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          AtotalCellSignsOk flBv.toNat sa sb iaBv.toNat ibBv.toNat modeBv.toNat) →
        Q (rc, ()) m

/-- 5. `brep_atotal_check_one_stack(cells3, sf, sl, base_id, n_cells) -> {1, 6}`. -/
@[expose] public def brepAtotalCheckOneStackSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, sfBv, slBv, bidBv, nCBv, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model),
      AtotalCadCell3RoArrayAt cPtr cells m ∧ nCBv.toNat = cells.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          1 ≤ cells.length ∧ AtotalOneStackWf cells sfBv.toNat slBv.toNat bidBv.toNat) →
        Q (rc, ()) m

/-- 6. `brep_atotal_check_cad3d_wf(base, n_base, cells3, n_cells, adjs, n_adjs) -> {1, 6}`. -/
@[expose] public def brepAtotalCheckCad3dWfSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (bPtr, nBBv, cPtr, nCBv, aPtr, nABv, ()) m Q _ =>
    ∃ (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (adjs : List AtotalCadAdjModel),
      AtotalBaseCell2DRoArrayAt bPtr base m ∧
      AtotalCadCell3RoArrayAt cPtr cells m ∧
      AtotalCadAdjRoArrayAt aPtr adjs m ∧
      nBBv.toNat = base.length ∧ nCBv.toNat = cells.length ∧ nABv.toNat = adjs.length ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalCadWf base cells adjs) →
        Q (rc, ()) m

/-- Input validity prerequisite for `brep_atotal_classify_open_cells_3d`. -/
@[expose] public def AtotalClassifyInputOk (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op : Nat) : Prop :=
  1 ≤ base.length ∧ base.length ≤ atotalMaxBase ∧
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧ op ≤ 2 ∧
  ∀ (c : Nat) (hc : c < cells.length),
    let cl := cells[c]'hc
    cl.baseId < base.length ∧ cl.inA ≤ 1 ∧ cl.inB ≤ 1

/-- 7. `brep_atotal_classify_open_cells_3d(base, n_base, cells3, n_cells, op) -> {1, 6}`. -/
@[expose] public def brepAtotalClassifyOpenCells3dSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (bPtr, nBBv, cPtr, nCBv, opBv, ()) m Q _ =>
    ∃ (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (R : Mem 64 → Prop),
      nBBv.toNat = base.length ∧ nCBv.toNat = cells.length ∧ cells.length < 2 ^ 57 ∧
      (AtotalCadCell3ArrayAt cPtr cells ⋆ R) m ∧
      (∀ m1, (AtotalCadCell3ArrayAt cPtr cells ⋆ R) m1 →
        AtotalBaseCell2DRoArrayAt bPtr base m1) ∧
      (∀ (cs : List AtotalCadCell3Model) (m1 : Mem 64),
        cs.length = cells.length →
        (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m1 →
        AtotalBaseCell2DRoArrayAt bPtr base m1) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalClassifyInputOk base cells opBv.toNat) →
        (rc = 1#64 →
          (AtotalCadCell3ArrayAt cPtr (atotalClassifyOpenCells base cells opBv.toNat) ⋆ R) m') →
        (rc = 6#64 →
          ∃ cs, cs.length = cells.length ∧ (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m') →
        Q (rc, ()) m'

/-- Input validity prerequisite for `brep_atotal_propagate_closure_3d`. -/
@[expose] public def AtotalPropAdjInputOk (nCells : Nat)
    (adjs : List AtotalCadAdjModel) : Prop :=
  1 ≤ nCells ∧ nCells ≤ atotalMaxCells ∧ adjs.length ≤ atotalMaxAdjs ∧
  ∀ (a : Nat) (ha : a < adjs.length),
    (adjs[a]'ha).lowCell < nCells ∧ (adjs[a]'ha).openCell < nCells

/-- 8. `brep_atotal_propagate_closure_3d(cells3, n_cells, adjs, n_adjs) -> {1, 6}`. -/
@[expose] public def brepAtotalPropagateClosure3dSpec :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCBv, aPtr, nABv, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel)
        (R : Mem 64 → Prop),
      nCBv.toNat = cells.length ∧ nABv.toNat = adjs.length ∧ cells.length < 2 ^ 57 ∧
      (AtotalCadCell3ArrayAt cPtr cells ⋆ R) m ∧
      (∀ (cs : List AtotalCadCell3Model) (m1 : Mem 64),
        cs.length = cells.length →
        (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m1 →
        AtotalCadAdjRoArrayAt aPtr adjs m1) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalPropAdjInputOk cells.length adjs) →
        (rc = 1#64 →
          (AtotalCadCell3ArrayAt cPtr (atotalPropagateClosure cells adjs) ⋆ R) m') →
        (rc = 6#64 →
          ∃ cs, cs.length = cells.length ∧ (AtotalCadCell3ArrayAt cPtr cs ⋆ R) m') →
        Q (rc, ()) m'

/-- 9. `brep_atotal_regularize_bool_3d(ctx) -> {1, 6}`. -/
@[expose] public def brepAtotalRegularizeBool3dSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    ∃ (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids : BitVec 64)
        (nSheets nBranches nSectors nVerts nIncids op flags : Nat)
        (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (adjs : List AtotalCadAdjModel) (R : Mem 64 → Prop),
      cells.length < 2 ^ 57 ∧
      (AtotalCadCell3ArrayAt pCells cells ⋆ R) m ∧
      (∀ (cs : List AtotalCadCell3Model) (m1 : Mem 64),
        cs.length = cells.length →
        (AtotalCadCell3ArrayAt pCells cs ⋆ R) m1 →
        AtotalCtxRoHdr ctxPtr pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids
          base.length cells.length adjs.length nSheets nBranches nSectors nVerts nIncids
          op flags m1 ∧
        AtotalBaseCell2DRoArrayAt pBase base m1 ∧
        AtotalCadAdjRoArrayAt pAdjs adjs m1) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          AtotalClassifyInputOk base cells op ∧ AtotalPropAdjInputOk cells.length adjs) →
        (rc = 1#64 →
          (AtotalCadCell3ArrayAt pCells (atotalRegularizeBool3D base cells adjs op) ⋆ R) m') →
        (rc = 6#64 →
          ∃ cs, cs.length = cells.length ∧ (AtotalCadCell3ArrayAt pCells cs ⋆ R) m') →
        Q (rc, ()) m'

/-- 10. `brep_atotal_extract_reg_boundary(cells3, n_cells, sheets, n_sheets, out) -> {1, 5, 6}`. -/
@[expose] public def brepAtotalExtractRegBoundarySpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCBv, shPtr, nShBv, outPtr, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
        (facesPtr : BitVec 64) (cap initCnt pad : Nat) (R : Mem 64 → Prop),
      nCBv.toNat = cells.length ∧ nShBv.toNat = sheets.length ∧ cap < 2 ^ 58 ∧
      (AtotalBndBufAt outPtr facesPtr cap initCnt pad ⋆
       AtotalBndFaceSlots facesPtr cap ⋆ R) m ∧
      (∀ (m1 : Mem 64) (P : Mem 64 → Prop), (P ⋆ R) m1 →
        AtotalCadCell3RoArrayAt cPtr cells m1 ∧ AtotalSheetRoArrayAt shPtr sheets m1) ∧
      let res := atotalExtractRegBoundary cells sheets
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalSheetsWf cells sheets ∧ cap ≤ atotalMaxSheets ∧ res.length ≤ cap) →
        (rc = 5#64 ↔ AtotalSheetsWf cells sheets ∧ cap ≤ atotalMaxSheets ∧ cap < res.length) →
        (rc = 1#64 →
          (AtotalBndBufAt outPtr facesPtr cap res.length pad ⋆
           AtotalBndFaceArrayAt facesPtr res ⋆
           AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * res.length)) (cap - res.length) ⋆
           R) m') →
        (rc ≠ 1#64 →
          ∃ cnt',
            (AtotalBndBufAt outPtr facesPtr cap cnt' pad ⋆
             AtotalBndFaceSlots facesPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- Validity of all sectors across every branch slice (prerequisite for `sort_all_branches`). -/
@[expose] public def AtotalAllBranchesSortable (branches : List AtotalBranchModel)
    (sectors : List AtotalJetSectorModel) (nVerts : Nat) : Prop :=
  AtotalBranchesWf branches sectors.length nVerts ∧
  (∀ (i : Nat) (hi : i < sectors.length), atotalJetValid (sectors[i]'hi)) ∧
  (atotalSortAllBranchesAux sectors branches).isSome

/-- 11. `brep_atotal_sort_all_branches(branches, n_branches, sectors, n_sectors, n_verts)`. -/
@[expose] public def brepAtotalSortAllBranchesSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (brPtr, nBrBv, secPtr, nSecBv, nVBv, ()) m Q _ =>
    ∃ (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
        (R : Mem 64 → Prop),
      nBrBv.toNat = branches.length ∧ nSecBv.toNat = sectors.length ∧
      sectors.length < 2 ^ 56 ∧
      (AtotalJetSectorArrayAt secPtr sectors ⋆ R) m ∧
      (∀ (m1 : Mem 64) (P : Mem 64 → Prop), (P ⋆ R) m1 →
        AtotalBranchRoArrayAt brPtr branches m1) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalAllBranchesSortable branches sectors nVBv.toNat) →
        (rc = 1#64 →
          ∃ out, atotalSortAllBranchesAux sectors branches = some out ∧
            out.length = sectors.length ∧
            (AtotalJetSectorArrayAt secPtr out ⋆ R) m') →
        (rc = 6#64 →
          ∃ out, out.length = sectors.length ∧
            (AtotalJetSectorArrayAt secPtr out ⋆ R) m') →
        Q (rc, ()) m'

/-- 12. `brep_atotal_decompose_branch_pinch(cells3, n_cells, sectors, sf, sd, out) -> {1, 5, 6}`. -/
@[expose] public def brepAtotalDecomposeBranchPinchSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cPtr, nCBv, secPtr, sfBv, sdBv, outPtr, ()) m Q _ =>
    ∃ (cells : List AtotalCadCell3Model) (sectors : List AtotalJetSectorModel)
        (twinsPtr : BitVec 64) (cap baseOut pad : Nat) (R : Mem 64 → Prop),
      nCBv.toNat = cells.length ∧
      sectors.length ≤ atotalMaxSectors ∧
      sfBv.toNat + sdBv.toNat ≤ sectors.length ∧
      cap < 2 ^ 58 ∧ baseOut ≤ cap ∧
      (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆
       AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) (cap - baseOut) ⋆ R) m ∧
      (∀ (m1 : Mem 64) (P : Mem 64 → Prop), (P ⋆ R) m1 →
        AtotalCadCell3RoArrayAt cPtr cells m1 ∧ AtotalJetSectorRoArrayAt secPtr sectors m1) ∧
      let res := atotalDecomposeBranchPinch cells sectors sfBv.toNat sdBv.toNat
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          AtotalBranchRingWf cells sectors sfBv.toNat sdBv.toNat ∧
          cap ≤ atotalMaxSectors ∧ res.length % 2 = 0 ∧ baseOut + res.length ≤ cap) →
        (rc = 5#64 ↔
          AtotalBranchRingWf cells sectors sfBv.toNat sdBv.toNat ∧
          cap ≤ atotalMaxSectors ∧ res.length % 2 = 0 ∧ cap < baseOut + res.length) →
        (rc = 1#64 →
          (AtotalTwinBufAt outPtr twinsPtr cap (baseOut + res.length) pad ⋆
           AtotalPinchTwinArrayAt (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) res ⋆
           AtotalPinchTwinSlots
             (twinsPtr + BitVec.ofNat 64 (32 * (baseOut + res.length)))
             (cap - (baseOut + res.length)) ⋆ R) m') →
        (rc ≠ 1#64 →
          (AtotalTwinBufAt outPtr twinsPtr cap baseOut pad ⋆
           AtotalPinchTwinSlots
             (twinsPtr + BitVec.ofNat 64 (32 * baseOut)) (cap - baseOut) ⋆ R) m') →
        Q (rc, ()) m'

/-- Composite ring-partition validity across all branches (prerequisite for cellular pinch
decomposition). -/
@[expose] public def AtotalAllBranchRingsWf (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) : Prop :=
  1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
  branches.length ≤ atotalMaxBranches ∧ sectors.length ≤ atotalMaxSectors ∧
  (∀ (b : Nat) (hb : b < branches.length),
    let br := branches[b]'hb
    br.sectorFirst = atotalBranchSecPrefix branches b ∧
    2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ sectors.length ∧
    AtotalBranchRingWf cells sectors br.sectorFirst br.sectorDeg) ∧
  atotalBranchSecPrefix branches branches.length = sectors.length

/-- 13. `brep_atotal_decompose_cellular_pinches(ctx) -> {1, 5, 6}`. -/
@[expose] public def brepAtotalDecomposeCellularPinchesSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    ∃ (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids twinsPtr : BitVec 64)
        (nBase nAdjs nSheets nVerts nIncids op flags cap initCnt pad : Nat)
        (cells : List AtotalCadCell3Model) (branches : List AtotalBranchModel)
        (sectors : List AtotalJetSectorModel) (R : Mem 64 → Prop),
      cap < 2 ^ 58 ∧
      (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap initCnt pad ⋆
       AtotalPinchTwinSlots twinsPtr cap ⋆ R) m ∧
      (∀ (m1 : Mem 64) (P : Mem 64 → Prop), (P ⋆ R) m1 →
        AtotalCtxRoHdr ctxPtr pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids
          nBase cells.length nAdjs nSheets branches.length sectors.length nVerts nIncids
          op flags m1 ∧
        AtotalCadCell3RoArrayAt pCells cells m1 ∧
        AtotalBranchRoArrayAt pBranches branches m1 ∧
        AtotalJetSectorRoArrayAt pSectors sectors m1) ∧
      let res := atotalDecomposeAllPinches cells branches sectors
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          AtotalAllBranchRingsWf cells branches sectors ∧ cap ≤ atotalMaxSectors ∧
          res.length ≤ cap) →
        (rc = 1#64 →
          (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap res.length pad ⋆
           AtotalPinchTwinArrayAt twinsPtr res ⋆
           AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * res.length))
             (cap - res.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ cnt',
            (AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr cap cnt' pad ⋆
             AtotalPinchTwinSlots twinsPtr cap ⋆ R) m') →
        Q (rc, ()) m'

/-- 14. `brep_atotal_check_one_vertex_star(ctx, v_idx) -> {1, 6}`. -/
@[expose] public def brepAtotalCheckOneVertexStarSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, vIdxBv, ()) m Q _ =>
    ∃ (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids : BitVec 64)
        (nBase nAdjs nBranches nSectors op flags : Nat)
        (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
        (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel),
      AtotalCtxRoHdr ctxPtr pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids
        nBase cells.length nAdjs sheets.length nBranches nSectors verts.length incids.length
        op flags m ∧
      AtotalCadCell3RoArrayAt pCells cells m ∧
      AtotalSheetRoArrayAt pSheets sheets m ∧
      AtotalVertStarRoArrayAt pVerts verts m ∧
      AtotalVertIncidRoArrayAt pIncids incids m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
          sheets.length ≤ atotalMaxSheets ∧ nBranches ≤ atotalMaxBranches ∧
          verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
          ∃ (hv : vIdxBv.toNat < verts.length),
            AtotalOneVertStarOk cells sheets nBranches (verts[vIdxBv.toNat]'hv)
              incids vIdxBv.toNat) →
        Q (rc, ()) m

/-- 15. `brep_atotal_check_triple_vertex_star(ctx) -> {1, 6}`. -/
@[expose] public def brepAtotalCheckTripleVertexStarSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    ∃ (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids : BitVec 64)
        (nBase nAdjs nBranches nSectors op flags : Nat)
        (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
        (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel),
      AtotalCtxRoHdr ctxPtr pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids
        nBase cells.length nAdjs sheets.length nBranches nSectors verts.length incids.length
        op flags m ∧
      AtotalCadCell3RoArrayAt pCells cells m ∧
      AtotalSheetRoArrayAt pSheets sheets m ∧
      AtotalVertStarRoArrayAt pVerts verts m ∧
      AtotalVertIncidRoArrayAt pIncids incids m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ AtotalVertStarsOk cells sheets nBranches verts incids) →
        Q (rc, ()) m

/-- Composite well-formedness & buffer-capacity condition under which
`brep_atotal_run_boolean_pipeline` is guaranteed to return `BREP_OK` (`1`). -/
@[expose] public def AtotalPipelineAllOk
    (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
    (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel)
    (op flags capFaces capTwins : Nat) : Prop :=
  op ≤ 2 ∧ flags = atotalCtxActive ∧
  AtotalCadWf base cells adjs ∧
  let cells' := atotalRegularizeBool3D base cells adjs op
  AtotalSheetsWf cells' sheets ∧
  capFaces ≤ atotalMaxSheets ∧
  (atotalExtractRegBoundary cells' sheets).length ≤ capFaces ∧
  AtotalAllBranchesSortable branches sectors verts.length ∧
  ∃ sectors', atotalSortAllBranchesAux sectors branches = some sectors' ∧
    AtotalAllBranchRingsWf cells' branches sectors' ∧
    capTwins ≤ atotalMaxSectors ∧
    (atotalDecomposeAllPinches cells' branches sectors').length ≤ capTwins ∧
    AtotalVertStarsOk cells' sheets branches.length verts incids

/-- 16. `brep_atotal_run_boolean_pipeline(ctx) -> {1, 5, 6}`: top-level end-to-end verified
Analytic Total Boolean orchestrator. -/
@[expose] public def brepAtotalRunBooleanPipelineSpec : Spec [i64] [i64] :=
  fun (ctxPtr, ()) m Q _ =>
    ∃ (pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids facesPtr twinsPtr : BitVec 64)
        (op flags capFaces initFCnt padF capTwins initTCnt padT : Nat)
        (base : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model)
        (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
        (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel)
        (verts : List AtotalVertStarModel) (incids : List AtotalVertIncidModel)
        (R : Mem 64 → Prop),
      cells.length < 2 ^ 57 ∧ sectors.length < 2 ^ 56 ∧
      capFaces < 2 ^ 58 ∧ capTwins < 2 ^ 58 ∧
      (AtotalCadCell3ArrayAt pCells cells ⋆
       AtotalJetSectorArrayAt pSectors sectors ⋆
       AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces initFCnt padF ⋆
       AtotalBndFaceSlots facesPtr capFaces ⋆
       AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr capTwins initTCnt padT ⋆
       AtotalPinchTwinSlots twinsPtr capTwins ⋆ R) m ∧
      (∀ (m1 : Mem 64) (P : Mem 64 → Prop), (P ⋆ R) m1 →
        AtotalCtxRoHdr ctxPtr pBase pCells pAdjs pSheets pBranches pSectors pVerts pIncids
          base.length cells.length adjs.length sheets.length branches.length sectors.length
          verts.length incids.length op flags m1 ∧
        AtotalBaseCell2DRoArrayAt pBase base m1 ∧
        AtotalCadAdjRoArrayAt pAdjs adjs m1 ∧
        AtotalSheetRoArrayAt pSheets sheets m1 ∧
        AtotalBranchRoArrayAt pBranches branches m1 ∧
        AtotalVertStarRoArrayAt pVerts verts m1 ∧
        AtotalVertIncidRoArrayAt pIncids incids m1) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          AtotalPipelineAllOk base cells adjs sheets branches sectors verts incids
            op flags capFaces capTwins) →
        (rc = 1#64 →
          ∃ res : AtotalPipelineResult,
            atotalRunPipeline base cells adjs sheets branches sectors op = some res ∧
            (AtotalCadCell3ArrayAt pCells res.cells3 ⋆
             AtotalJetSectorArrayAt pSectors res.sectors ⋆
             AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces res.bndFaces.length padF ⋆
             AtotalBndFaceArrayAt facesPtr res.bndFaces ⋆
             AtotalBndFaceSlots (facesPtr + BitVec.ofNat 64 (32 * res.bndFaces.length))
               (capFaces - res.bndFaces.length) ⋆
             AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr capTwins res.twins.length padT ⋆
             AtotalPinchTwinArrayAt twinsPtr res.twins ⋆
             AtotalPinchTwinSlots (twinsPtr + BitVec.ofNat 64 (32 * res.twins.length))
               (capTwins - res.twins.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          ∃ (cs : List AtotalCadCell3Model) (ss : List AtotalJetSectorModel)
            (fc' tc' : Nat),
            cs.length = cells.length ∧ ss.length = sectors.length ∧
            (AtotalCadCell3ArrayAt pCells cs ⋆
             AtotalJetSectorArrayAt pSectors ss ⋆
             AtotalBndBufAt (ctxPtr + 128#64) facesPtr capFaces fc' padF ⋆
             AtotalBndFaceSlots facesPtr capFaces ⋆
             AtotalTwinBufAt (ctxPtr + 160#64) twinsPtr capTwins tc' padT ⋆
             AtotalPinchTwinSlots twinsPtr capTwins ⋆ R) m') →
        Q (rc, ()) m'

/-- Canonical `List SpecEntry` table for all `17` pure-GPR functions of `brepAnalyticTotalMod`. -/
@[expose] public def brepAnalyticTotalSpecs : List SpecEntry :=
  [ { name := "brep_atotal_jet_valid", as := [i64], rs := [i64],
      spec := brepAtotalJetValidSpec }
  , { name := "brep_atotal_jet_lt", as := [i64, i64], rs := [i64],
      spec := brepAtotalJetLtSpec }
  , { name := "brep_atotal_swap_sectors", as := [i64, i64], rs := [i64],
      spec := brepAtotalSwapSectorsSpec }
  , { name := "brep_atotal_sort_jet_sectors", as := [i64, i64], rs := [i64],
      spec := brepAtotalSortJetSectorsSpec }
  , { name := "brep_atotal_check_cell_signs", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalCheckCellSignsSpec }
  , { name := "brep_atotal_check_one_stack", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalCheckOneStackSpec }
  , { name := "brep_atotal_check_cad3d_wf", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalCheckCad3dWfSpec }
  , { name := "brep_atotal_classify_open_cells_3d", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalClassifyOpenCells3dSpec }
  , { name := "brep_atotal_propagate_closure_3d", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalPropagateClosure3dSpec }
  , { name := "brep_atotal_regularize_bool_3d", as := [i64], rs := [i64],
      spec := brepAtotalRegularizeBool3dSpec }
  , { name := "brep_atotal_extract_reg_boundary", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalExtractRegBoundarySpec }
  , { name := "brep_atotal_sort_all_branches", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepAtotalSortAllBranchesSpec }
  , { name := "brep_atotal_decompose_branch_pinch", as := [i64, i64, i64, i64, i64, i64],
      rs := [i64], spec := brepAtotalDecomposeBranchPinchSpec }
  , { name := "brep_atotal_decompose_cellular_pinches", as := [i64], rs := [i64],
      spec := brepAtotalDecomposeCellularPinchesSpec }
  , { name := "brep_atotal_check_one_vertex_star", as := [i64, i64], rs := [i64],
      spec := brepAtotalCheckOneVertexStarSpec }
  , { name := "brep_atotal_check_triple_vertex_star", as := [i64], rs := [i64],
      spec := brepAtotalCheckTripleVertexStarSpec }
  , { name := "brep_atotal_run_boolean_pipeline", as := [i64], rs := [i64],
      spec := brepAtotalRunBooleanPipelineSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
