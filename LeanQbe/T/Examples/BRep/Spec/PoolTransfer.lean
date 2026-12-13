/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.Qqbar

/-!
# Arch-Free `Spec.XFree` Contracts for Cross-Pool Deep Transfer (`BRep/Spec/PoolTransfer.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `10` functions in
`BRep/Src/PoolTransfer.lean`, proving safe cross-pool migration of `BigInt`, `BigRat`, `arf_t`,
`arb_t`, `acb_t`, `fmpz_poly_t`, `fmpq_poly_t`, `fmpz_mpoly_t`, and `qqbar_t` (`QqbarIsoAt`)
between strictly separated `BiPool`s + `brep_scr_reset` conservation.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Scalar & Ball Cross-Pool Transfer Specs (`1`–`5`) -/

/-- `brep_bi_transfer(dst, src, h) -> h'`:
on `h' ≠ 0#64`, `BigInt.Denotes stDst' h' z` with immutable `stSrc` framed via `⋆`! -/
@[expose] public def brepBiTransferSpec : Spec [i64, i64, i64] [i64] :=
  fun (dstPtr, srcPtr, h, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (z : Int) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧ BigInt.Denotes stSrc h z ∧
      (BiPool.At dstPtr stDst ⋆ BiPool.At srcPtr stSrc ⋆ R) m ∧
      ∀ (h' : BitVec 64) (stDst' : PoolState) (m' : Mem 64),
        stDst'.Wf → stDst.Extends stDst' →
        (h' ≠ 0#64 → BigInt.Denotes stDst' h' z) →
        (BiPool.At dstPtr stDst' ⋆ BiPool.At srcPtr stSrc ⋆ R) m' →
        Q (h', ()) m'

/-- `brep_br_transfer(dstR, dstP, srcR, srcP) -> {0, 1}`. -/
@[expose] public def brepBrTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstR, dstP, srcR, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (q : BigRat) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧
      (BigRat.Slot dstR ⋆ BiPool.At dstP stDst ⋆
       BigRat.At stSrc srcR q ⋆ BiPool.At srcP stSrc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        (rc = 1#64 →
          (BigRat.At stDst' dstR q ⋆ BiPool.At dstP stDst' ⋆
           BigRat.At stSrc srcR q ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BigRat.Slot dstR ⋆ BiPool.At dstP stDst' ⋆
           BigRat.At stSrc srcR q ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_arf_transfer(dstA, dstP, srcA, srcP) -> {0, 1}`. -/
@[expose] public def brepArfTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstA, dstP, srcA, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (v : ArfVal) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧
      (ArfSlot dstA ⋆ BiPool.At dstP stDst ⋆
       ArfAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        (rc = 1#64 →
          (ArfAt stDst' dstA v ⋆ BiPool.At dstP stDst' ⋆
           ArfAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArfSlot dstA ⋆ BiPool.At dstP stDst' ⋆
           ArfAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_arb_transfer(dstA, dstP, srcA, srcP) -> {0, 1}`. -/
@[expose] public def brepArbTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstA, dstP, srcA, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (v : ArbVal) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧
      (ArbSlot dstA ⋆ BiPool.At dstP stDst ⋆
       ArbAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        (rc = 1#64 →
          (ArbAt stDst' dstA v ⋆ BiPool.At dstP stDst' ⋆
           ArbAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbSlot dstA ⋆ BiPool.At dstP stDst' ⋆
           ArbAt stSrc srcA v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_acb_transfer(dstC, dstP, srcC, srcP) -> {0, 1}`. -/
@[expose] public def brepAcbTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstC, dstP, srcC, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (v : AcbVal) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧
      (AcbSlot dstC ⋆ BiPool.At dstP stDst ⋆
       AcbAt stSrc srcC v ⋆ BiPool.At srcP stSrc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        (rc = 1#64 →
          (AcbAt stDst' dstC v ⋆ BiPool.At dstP stDst' ⋆
           AcbAt stSrc srcC v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbSlot dstC ⋆ BiPool.At dstP stDst' ⋆
           AcbAt stSrc srcC v ⋆ BiPool.At srcP stSrc ⋆ R) m' → Q (0#64, ()) m')

/-! ## 2. Polynomial, Multivariate, `qqbar_t`, & Scratch-Reset Specs (`6`–`10`) -/

/-- `brep_zpoly_transfer(dstCtx, dstP, srcPool, srcP) -> {0, 1}`. -/
@[expose] public def brepZpolyTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstCtx, dstP, srcPool, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (arDst : ArenaState) (P : FmpzPoly) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧ arDst.Wf ∧
      (FlintPolyCtxAt dstCtx stDst arDst ⋆ FmpzPolyEmptySlot dstP ⋆
       BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcP P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (arDst' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        arDst'.Wf → arDst.Extends arDst' →
        (rc = 1#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpzPolyAt stDst' dstP P ⋆
           BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcP P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpzPolyEmptySlot dstP ⋆
           BiPool.At srcPool stSrc ⋆ FmpzPolyAt stSrc srcP P ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qpoly_transfer(dstCtx, dstP, srcPool, srcP) -> {0, 1}`. -/
@[expose] public def brepQpolyTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstCtx, dstP, srcPool, srcP, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (arDst : ArenaState) (P : FmpqPoly) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧ arDst.Wf ∧
      (FlintPolyCtxAt dstCtx stDst arDst ⋆ FmpqPolyEmptySlot dstP ⋆
       BiPool.At srcPool stSrc ⋆ FmpqPolyAt stSrc srcP P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (arDst' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        arDst'.Wf → arDst.Extends arDst' →
        (rc = 1#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpqPolyAt stDst' dstP P ⋆
           BiPool.At srcPool stSrc ⋆ FmpqPolyAt stSrc srcP P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpqPolyEmptySlot dstP ⋆
           BiPool.At srcPool stSrc ⋆ FmpqPolyAt stSrc srcP P ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_mpoly_transfer(dstCtx, dstM, srcPool, srcM) -> {0, 1}`. -/
@[expose] public def brepMpolyTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstCtx, dstM, srcPool, srcM, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (arDst : ArenaState) (P : FmpzMpoly) (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧ arDst.Wf ∧
      (FlintPolyCtxAt dstCtx stDst arDst ⋆ FmpzMpolyEmptySlot dstM ⋆
       BiPool.At srcPool stSrc ⋆ FmpzMpolyAt stSrc srcM P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (arDst' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        arDst'.Wf → arDst.Extends arDst' →
        (rc = 1#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpzMpolyAt stDst' dstM P ⋆
           BiPool.At srcPool stSrc ⋆ FmpzMpolyAt stSrc srcM P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ FmpzMpolyEmptySlot dstM ⋆
           BiPool.At srcPool stSrc ⋆ FmpzMpolyAt stSrc srcM P ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_qqbar_transfer(dstCtx, dstQ, srcPool, srcQ) -> {0, 1}`:
preserves the full `QqbarIsoAt` isolated-root invariant verbatim across `BiPool`s! -/
@[expose] public def brepQqbarTransferSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (dstCtx, dstQ, srcPool, srcQ, ()) m Q _ =>
    ∃ (stDst stSrc : PoolState) (arDst : ArenaState) (P : FmpzPoly) (z : CComplex)
      (R : Mem 64 → Prop),
      stDst.Wf ∧ stSrc.Wf ∧ arDst.Wf ∧
      (FlintPolyCtxAt dstCtx stDst arDst ⋆ QqbarEmptySlot dstQ ⋆
       BiPool.At srcPool stSrc ⋆ QqbarIsoAt stSrc srcQ P z ⋆ R) m ∧
      ∀ (rc : BitVec 64) (stDst' : PoolState) (arDst' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → stDst'.Wf → stDst.Extends stDst' →
        arDst'.Wf → arDst.Extends arDst' →
        (rc = 1#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ QqbarIsoAt stDst' dstQ P z ⋆
           BiPool.At srcPool stSrc ⋆ QqbarIsoAt stSrc srcQ P z ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt dstCtx stDst' arDst' ⋆ QqbarSlot dstQ ⋆
           BiPool.At srcPool stSrc ⋆ QqbarIsoAt stSrc srcQ P z ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_scr_reset(scrPool, scrArena)`:
O(1) scratch pool + arena reset reclaiming all retired bytes back into `ArenaState.empty`. -/
@[expose] public def brepScrResetSpec : Spec [i64, i64] [] :=
  fun (scrPool, scrArena, ()) m Q _ =>
    ∃ (stScr : PoolState) (arScr : ArenaState) (R : Mem 64 → Prop),
      stScr.Wf ∧ arScr.Wf ∧
      (∀ k : BitVec 64, arScr.retired k ↔ inRange arScr.bufPtr arScr.top k) ∧
      (BiPool.At scrPool stScr ⋆ FlintArenaAt scrArena arScr ⋆ R) m ∧
      ∀ m',
        (BiPool.At scrPool { stScr with len := 0 } ⋆
         FlintArenaAt scrArena (ArenaState.empty arScr.bufPtr arScr.cap) ⋆ R) m' →
        Q () m'

/-! ## 3. Canonical Spec Table (`10` Functions) -/

@[expose] public def brepPoolTransferSpecs : List SpecEntry :=
  [ { name := "brep_bi_transfer", as := [i64, i64, i64], rs := [i64], spec := brepBiTransferSpec }
  , { name := "brep_br_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBrTransferSpec }
  , { name := "brep_arf_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepArfTransferSpec }
  , { name := "brep_arb_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepArbTransferSpec }
  , { name := "brep_acb_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepAcbTransferSpec }
  , { name := "brep_zpoly_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepZpolyTransferSpec }
  , { name := "brep_qpoly_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQpolyTransferSpec }
  , { name := "brep_mpoly_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepMpolyTransferSpec }
  , { name := "brep_qqbar_transfer", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepQqbarTransferSpec }
  , { name := "brep_scr_reset", as := [i64, i64], rs := [], spec := brepScrResetSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
