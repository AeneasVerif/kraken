/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes

/-!
# Arch-Free `Spec.XFree` Contracts for `#validMap2D` Certificate Verifier
  (`BRep/Query/Spec/ValidMap2DCert.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `3` pure-GPR dual-arch
verifiers in `BRep/Query/Src/ValidMap2DCert.lean`:
* `bq_check_vm2d_cell_bounds`: single 2D cell strict bounds, interior sample, status bit,
  and barrier non-vanishing check (`Vm2dCellOk`).
* `bq_check_vm2d_fiber_partition`: strict contiguous ascending `u`-slab partition check
  over `[domULo, domUHi]` (`Vm2dFiberPartitionOk`).
* `bq_check_vm2d_cover_all`: full 2D cylindrical cell-cover check aligning every cell to
  its vertical fiber and verifying strict contiguous ascending `v` partitions across every
  fiber (`Vm2dCoverAllOk`).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Spec

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. LP64 Struct Heap Models (`Vm2dFiberModel`, `Vm2dCellModel`) -/

/-- Logical descriptor of one 32-byte `Vm2dFiberRec`. -/
public structure Vm2dFiberModel where
  uLo         : Nat
  uHi         : Nat
  uSample     : Nat
  projNonzero : Nat
  pad0        : BitVec 32
  pad1        : BitVec 32
  pad2        : BitVec 32
  pad3        : BitVec 32

/-- Heap footprint of a single 32-byte `Vm2dFiberRec` at address `p`. -/
@[expose] public def Vm2dFiberAt (p : BitVec 64) (f : Vm2dFiberModel) : Mem 64 → Prop :=
  fun m =>
    f.uLo < 2 ^ 32 ∧ f.uHi < 2 ^ 32 ∧ f.uSample < 2 ^ 32 ∧ f.projNonzero < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 f.uLo, BitVec.ofNat 32 f.uHi
      , BitVec.ofNat 32 f.uSample, BitVec.ofNat 32 f.projNonzero
      , f.pad0, f.pad1, f.pad2, f.pad3 ]) m

/-- Heap footprint of a contiguous `Vm2dFiberRec` array at address `p` (32-byte stride). -/
@[expose] public def Vm2dFiberArrayAt (p : BitVec 64) : List Vm2dFiberModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => Vm2dFiberAt p f ⋆ Vm2dFiberArrayAt (p + 32#64) rest

/-- Logical descriptor of one 48-byte `Vm2dCellRec`. -/
public structure Vm2dCellModel where
  uLo             : Nat
  uHi             : Nat
  vLo             : Nat
  vHi             : Nat
  uSample         : Nat
  vSample         : Nat
  fiberIdx        : Nat
  status          : Nat
  sampleValid     : Nat
  barriersNonzero : Nat
  pad0            : BitVec 32
  pad1            : BitVec 32

/-- Heap footprint of a single 48-byte `Vm2dCellRec` at address `p`. -/
@[expose] public def Vm2dCellAt (p : BitVec 64) (c : Vm2dCellModel) : Mem 64 → Prop :=
  fun m =>
    c.uLo < 2 ^ 32 ∧ c.uHi < 2 ^ 32 ∧ c.vLo < 2 ^ 32 ∧ c.vHi < 2 ^ 32 ∧
    c.uSample < 2 ^ 32 ∧ c.vSample < 2 ^ 32 ∧ c.fiberIdx < 2 ^ 32 ∧
    c.status < 2 ^ 32 ∧ c.sampleValid < 2 ^ 32 ∧ c.barriersNonzero < 2 ^ 32 ∧
    (array (t := i32) p
      [ BitVec.ofNat 32 c.uLo, BitVec.ofNat 32 c.uHi
      , BitVec.ofNat 32 c.vLo, BitVec.ofNat 32 c.vHi
      , BitVec.ofNat 32 c.uSample, BitVec.ofNat 32 c.vSample
      , BitVec.ofNat 32 c.fiberIdx, BitVec.ofNat 32 c.status
      , BitVec.ofNat 32 c.sampleValid, BitVec.ofNat 32 c.barriersNonzero
      , c.pad0, c.pad1 ]) m

/-- Heap footprint of a contiguous `Vm2dCellRec` array at address `p` (48-byte stride). -/
@[expose] public def Vm2dCellArrayAt (p : BitVec 64) : List Vm2dCellModel → Mem 64 → Prop
  | [] => emp
  | c :: rest => Vm2dCellAt p c ⋆ Vm2dCellArrayAt (p + 48#64) rest

/-! ## 2. Pure Mathematical Validity Predicates -/

/-- Single 2D cell validity invariant: strict box bounds, interior sample, valid Boolean
status matching `sampleValid`, and certified `barriersNonzero = 1`. -/
@[expose] public def Vm2dCellOk (c : Vm2dCellModel) : Prop :=
  c.uLo < c.uHi ∧ c.vLo < c.vHi ∧
  c.uLo < c.uSample ∧ c.uSample < c.uHi ∧
  c.vLo < c.vSample ∧ c.vSample < c.vHi ∧
  c.status ≤ 1 ∧ c.sampleValid = c.status ∧ c.barriersNonzero = 1

/-- Strict contiguous ascending vertical-slab partition of `[domULo, domUHi]` with certified
projection non-vanishing on every slab. -/
@[expose] public def Vm2dFiberPartitionOk
    (fibers : List Vm2dFiberModel) (domULo domUHi : Nat) : Prop :=
  0 < fibers.length ∧ domULo < domUHi ∧
  (∀ (h0 : 0 < fibers.length), (fibers[0]'h0).uLo = domULo) ∧
  (∀ (h0 : 0 < fibers.length),
    (fibers[fibers.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)).uHi = domUHi) ∧
  (∀ (i : Nat) (hi : i < fibers.length),
    let f := fibers[i]'hi
    f.uLo < f.uHi ∧ f.uLo < f.uSample ∧ f.uSample < f.uHi ∧ f.projNonzero = 1) ∧
  (∀ (i : Nat) (hi0 : i < fibers.length) (hi1 : i + 1 < fibers.length),
    (fibers[i]'hi0).uHi = (fibers[i + 1]'hi1).uLo)

/-- Full 2D cylindrical cell-cover invariant over `fibers` and `cells` covering `[domVLo, domVHi]`
in every vertical fiber `0 .. fibers.length - 1`. -/
@[expose] public def Vm2dCoverAllOk
    (fibers : List Vm2dFiberModel) (cells : List Vm2dCellModel)
    (domVLo domVHi : Nat) : Prop :=
  0 < fibers.length ∧ 0 < cells.length ∧ domVLo < domVHi ∧
  (∀ c ∈ cells, Vm2dCellOk c) ∧
  (∀ c ∈ cells,
    ∃ hf : c.fiberIdx < fibers.length,
      c.uLo = (fibers[c.fiberIdx]'hf).uLo ∧ c.uHi = (fibers[c.fiberIdx]'hf).uHi) ∧
  (∀ (h0 : 0 < cells.length),
    (cells[0]'h0).fiberIdx = 0 ∧ (cells[0]'h0).vLo = domVLo) ∧
  (∀ (h0 : 0 < cells.length),
    let last := cells[cells.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)
    last.fiberIdx + 1 = fibers.length ∧ last.vHi = domVHi) ∧
  (∀ (i : Nat) (hi0 : i < cells.length) (hi1 : i + 1 < cells.length),
    let c0 := cells[i]'hi0
    let c1 := cells[i + 1]'hi1
    (c1.fiberIdx = c0.fiberIdx ∧ c1.vLo = c0.vHi) ∨
    (c1.fiberIdx = c0.fiberIdx + 1 ∧ c0.vHi = domVHi ∧ c1.vLo = domVLo))

/-! ## 3. Separation-Logic Contracts & Specification Table -/

@[expose] public def bqCheckVm2dCellBoundsSpec : Spec [i64] [i64] :=
  fun (cellPtr, ()) m Q _ =>
    ∃ (c : Vm2dCellModel) (R : Mem 64 → Prop),
      (Vm2dCellAt cellPtr c ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 ↔ Vm2dCellOk c) →
        Q (rc, ()) m

@[expose] public def bqCheckVm2dFiberPartitionSpec :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (fibersPtr, nFibers, domULo, domUHi, ()) m Q _ =>
    ∃ (fibers : List Vm2dFiberModel) (R : Mem 64 → Prop),
      fibers.length = nFibers.toNat ∧ fibers.length < 2 ^ 56 ∧
      (Vm2dFiberArrayAt fibersPtr fibers ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 → Vm2dFiberPartitionOk fibers domULo.toNat domUHi.toNat) →
        Q (rc, ()) m

@[expose] public def bqCheckVm2dCoverAllSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (fibersPtr, nFibers, cellsPtr, nCells, domVLo, domVHi, ()) m Q _ =>
    ∃ (fibers : List Vm2dFiberModel) (cells : List Vm2dCellModel) (R : Mem 64 → Prop),
      fibers.length = nFibers.toNat ∧ fibers.length < 2 ^ 56 ∧
      cells.length = nCells.toNat ∧ cells.length < 2 ^ 56 ∧
      (Vm2dFiberArrayAt fibersPtr fibers ⋆ Vm2dCellArrayAt cellsPtr cells ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = 0#64) →
        (rc = 1#64 → Vm2dCoverAllOk fibers cells domVLo.toNat domVHi.toNat) →
        Q (rc, ()) m

@[expose] public def validMap2DCertSpecs : List SpecEntry :=
  [ { name := "bq_check_vm2d_cell_bounds", as := [i64], rs := [i64],
      spec := bqCheckVm2dCellBoundsSpec }
  , { name := "bq_check_vm2d_fiber_partition", as := [i64, i64, i64, i64], rs := [i64],
      spec := bqCheckVm2dFiberPartitionSpec }
  , { name := "bq_check_vm2d_cover_all", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqCheckVm2dCoverAllSpec }
  ]

end LeanQbe.T.Examples.BRep.Query.Spec
