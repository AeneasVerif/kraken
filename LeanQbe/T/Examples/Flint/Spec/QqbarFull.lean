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
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Ca
public import LeanQbe.T.Examples.Flint.Spec.Qqbar

/-!
# Full FrameCalc WP Specifications for All 75 FLINT `qqbar` Functions (`Spec/QqbarFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`/`ar.Wf`-only) separation-logic
contracts for all `75` functions in `Flint/Src/Qqbar.lean` in exact `flintQqbar_fns` order,
extending `Flint/Spec/Qqbar.lean` without modifying it:
* `QqbarCtxPtrs`: explicit-pointer `QqbarCtx` bundling `polyPtr, arbPtr, poolPtr, arenaPtr` plus
  `ArbCtx` scratch non-wraparound bounds (`scrCap < 2^58`, `0 < scrPtr`, `scrPtr + scrCap < 2^64`).
* Domain-preserving aliasing bundles (`QqbarUnaryDom*`, `QqbarBinDom*`, `QqbarCmpPairDom`) so
  mark/release arena frames (`qqbar_derived_binop`, `qqbar_part_equal_exact`,
  `qqbar_select_sqfree_factor`) reclaim every temporary polynomial and `qqbar_t` cleanly.
* `QqbarDeps`: minimal strengthened dependency contracts (`br_{add,mul}` OOM, `arb_mul_2exp_si`
  point-ball preservation, exact `acb_{neg,conj}`, and `FlintPolyCtxPtrs`+`Cap` for the `7`
  `fmpz_poly_*` ops called inside `QqbarCtx` frames).
* Full `QqbarIsoAt` unique-root correctness across all `75/75` functions in `flintQqbarFullSpecs`
  plus `has_qqbar_*` capability accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `QqbarCtxPtrs`, `QqbarIsoAt` Aliasing/Domain Bundles, & Pure Helpers -/

/-- Explicit-pointer form of `QqbarCtxAt` preserving `polyPtr`, `arbPtr`, `poolPtr`, `arenaPtr`
and bundling `ArbCtx` scratch non-wraparound bounds required by `arb_ctx_alloc`. -/
def QqbarCtxPtrs (ctxPtr polyPtr arbPtr poolPtr arenaPtr : BitVec 64)
    (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 ctxPtr polyPtr ⋆
     cell64 (ctxPtr + 8#64) arbPtr ⋆
     cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆
     cell64 arbPtr poolPtr ⋆
     cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar ⋆
     region scrPtr scrCap) m

/-- Exact-domain-preserving read-only operand of a unary `qqbar` op (`res ≠ x`). -/
def QqbarUnaryDomRest (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex)
    (dX : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = xPtr then emp else WithDom (QqbarIsoAt st xPtr Px zx) dX

/-- Exact-domain-preserving aliasing-safe unary `qqbar` precondition bundle. -/
def QqbarUnaryDomPre (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex)
    (dRes dX : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = xPtr then WithDom (QqbarIsoAt st resPtr Px zx) dRes
  else WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX

/-- Exact-domain-preserving aliasing-safe unary `qqbar` success postcondition bundle. -/
def QqbarUnaryDomPost (st : PoolState) (resPtr xPtr : BitVec 64) (Px Pr : FmpzPoly)
    (zx zr : CComplex) (dRes dX : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarIsoAt st resPtr Pr zr) dRes ⋆ QqbarUnaryDomRest st resPtr xPtr Px zx dX

/-- Exact-domain-preserving aliasing-safe unary `qqbar` failure postcondition bundle. -/
def QqbarUnaryDomFail (st : PoolState) (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex)
    (dRes dX : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarSlot resPtr) dRes ⋆ QqbarUnaryDomRest st resPtr xPtr Px zx dX

/-- Exact-domain-preserving read-only operand(s) of a binary `qqbar` op. -/
def QqbarBinDomRest (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = xPtr then
    if resPtr = yPtr then emp else WithDom (QqbarIsoAt st yPtr Py zy) dY
  else if resPtr = yPtr then WithDom (QqbarIsoAt st xPtr Px zx) dX
  else if xPtr = yPtr then WithDom (QqbarIsoAt st xPtr Px zx) dX
  else WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY

/-- Exact-domain-preserving aliasing-safe binary `qqbar` precondition bundle covering all 5
pointer-aliasing modes (`res=x=y`, `res=x`, `res=y`, `x=y`, pairwise distinct). -/
def QqbarBinDomPre (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  if resPtr = xPtr then
    if resPtr = yPtr then
      fun m => Px = Py ∧ zx = zy ∧ WithDom (QqbarIsoAt st resPtr Px zx) dRes m
    else WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY
  else if resPtr = yPtr then
    WithDom (QqbarIsoAt st resPtr Py zy) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX
  else if xPtr = yPtr then
    fun m => Px = Py ∧ zx = zy ∧
      (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX) m
  else
    WithDom (QqbarSlot resPtr) dRes ⋆
    WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
    WithDom (QqbarIsoAt st yPtr Py zy) dY

/-- Exact-domain-preserving aliasing-safe binary `qqbar` success postcondition bundle. -/
def QqbarBinDomPost (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (Px Py Pr : FmpzPoly)
    (zx zy zr : CComplex) (dRes dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarIsoAt st resPtr Pr zr) dRes ⋆
  QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY

/-- Exact-domain-preserving aliasing-safe binary `qqbar` failure postcondition bundle. -/
def QqbarBinDomFail (st : PoolState) (resPtr xPtr yPtr : BitVec 64) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  WithDom (QqbarSlot resPtr) dRes ⋆
  QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY

/-- Aliasing-safe pair of read-only `qqbar_t` operands preserving exact domains (`x = y` or
disjoint), used by `qqbar_equal`, `qqbar_part_equal_exact`, `qqbar_cmp_{part,re,im}`. -/
def QqbarCmpPairDom (st : PoolState) (xPtr yPtr : BitVec 64) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dX dY : BitVec 64 → Prop) : Mem 64 → Prop :=
  if xPtr = yPtr then fun m => Px = Py ∧ zx = zy ∧ WithDom (QqbarIsoAt st xPtr Px zx) dX m
  else WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY

/-- Exact negation of an `AcbVal`. -/
def AcbVal.negVal (v : AcbVal) : AcbVal := (v.1.neg, v.2.neg)

/-- Exact complex conjugation of an `AcbVal`. -/
def AcbVal.conjVal (v : AcbVal) : AcbVal := (v.1, v.2.neg)

/-! ## 2. Decoupled Upstream Dependency Contracts (`QqbarDeps`) -/

namespace QqbarDeps

/-- Unbudgeted OOM-tolerant `br_add(pool, out, a, b) -> {0, 1}`. -/
def brAddOomSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆
          BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
          BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted OOM-tolerant `br_mul(pool, out, a, b) -> {0, 1}`. -/
def brMulOomSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆
          BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRat.Slot out ⋆
          BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (0#64, ()) m')

/-- Alias for `arbMul2ExpSiFullSpec` from `Spec/ArbFull.lean` (includes exact midpoint scaling). -/
abbrev arbMul2ExpSiPointSpec : Spec [i64, i64, i64] [] := arbMul2ExpSiFullSpec

/-- Alias for `acbNegFullSpec` from `Spec/AcbFull.lean` (exact negated ball output). -/
abbrev acbNegExactSpec : Spec [i64, i64, i64] [i64] := acbNegFullSpec

/-- Alias for `acbConjFullSpec` from `Spec/AcbFull.lean` (exact conjugated ball output). -/
abbrev acbConjExactSpec : Spec [i64, i64, i64] [i64] := acbConjFullSpec

/-- `fmpz_poly_add(ctx, res, a, b)` with `FlintPolyCtxPtrs` and `FmpzPolyBinCapPre`. -/
def fmpzPolyAddCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (max A.length B.length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapPost st' resPtr aPtr bPtr A B (zPolyAdd A B)
             alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
             alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_mul(ctx, res, a, b)` with `FlintPolyCtxPtrs` and `FmpzPolyBinCapPre`. -/
def fmpzPolyMulCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        ((zPolyMul A B).length ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapPost st' resPtr aPtr bPtr A B (zPolyMul A B)
             alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
             alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_derivative(ctx, res, p)` with `FlintPolyCtxPtrs` and `FmpzPolyUnaryCapPre`. -/
def fmpzPolyDerivativeCapSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
      (alloc allocP : Nat) (dRes dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st resPtr pPtr P alloc allocP dRes dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (P.length - 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapPost st' resPtr pPtr P (zPolyDeriv P)
             alloc' allocP dRes' dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' resPtr pPtr P
             alloc' allocP dRes' dP ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_gcd(ctx, res, a, b)` with `FlintPolyCtxPtrs` and `FmpzPolyBinCapPre`. -/
def fmpzPolyGcdCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      let need := if A = [] then B.length else if B = [] then A.length else min A.length B.length
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ G : FmpzPoly, zPolyIsGcd G A B →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzPolyBinCapPost st' resPtr aPtr bPtr A B G
               alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
             alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_cyclotomic(ctx, res, n)` with `FlintPolyCtxPtrs`. -/
def fmpzPolyCyclotomicPtrsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, n, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (alloc : Nat)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (n.toNat + 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ Phi : FmpzPoly, IsCyclotomic n.toNat Phi →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpzPolyAtCap st' resPtr Phi alloc') dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzPolySlotCap resPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_composed_pow_monic(ctx, rz, monic, e)` with `FlintPolyCtxPtrs` and `WithDom`. -/
def fmpzPolyComposedPowMonicPtrsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rzPtr, monicPtr, e, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M : FmpzPoly)
      (cap allocM : Nat) (dRz dM : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
       WithDom (FmpzPolyAtCap st monicPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Rz : FmpzPoly,
            1 ≤ e.toNat → Rz.length = M.length → zPolyLead Rz = 1 →
            (Rz.map fun c : Int => (c : Rat)) =
              charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e.toNat) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
             WithDom (FmpzPolyAtCap st' rzPtr Rz cap) dRz ⋆
             WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
           WithDom (FmpzPolyAtCap st' monicPtr M allocM) dM ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_composed_op_monic(ctx, rz, pa, pb, is_mul)` with `FlintPolyCtxPtrs` and `WithDom`. -/
def fmpzPolyComposedOpMonicPtrsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rzPtr, paPtr, pbPtr, isMul, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (PA PB : FmpzPoly)
      (cap allocA allocB : Nat) (dRz dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      2 ≤ PA.length ∧ 2 ≤ PB.length ∧ zPolyLead PA = 1 ∧ zPolyLead PB = 1 ∧
      (PA.length - 1) * (PB.length - 1) < 2 ^ 56 ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
       WithDom (FmpzPolyAtCap st paPtr PA allocA) dA ⋆
       WithDom (FmpzPolyAtCap st pbPtr PB allocB) dB ⋆ R) m ∧
      let cA := companionMatSpec (PA.map fun c : Int => (c : Rat))
      let cB := companionMatSpec (PB.map fun c : Int => (c : Rat))
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Rz : FmpzPoly,
            Rz.length = (PA.length - 1) * (PB.length - 1) + 1 → zPolyLead Rz = 1 →
            (Rz.map fun c : Int => (c : Rat)) =
              charpoly (if isMul = 0#64 then kroneckerSumSpec cA cB
                        else kroneckerProdSpec cA cB) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
             WithDom (FmpzPolyAtCap st' rzPtr Rz cap) dRz ⋆
             WithDom (FmpzPolyAtCap st' paPtr PA allocA) dA ⋆
             WithDom (FmpzPolyAtCap st' pbPtr PB allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpzPolySlotCap rzPtr cap) dRz ⋆
           WithDom (FmpzPolyAtCap st' paPtr PA allocA) dA ⋆
           WithDom (FmpzPolyAtCap st' pbPtr PB allocB) dB ⋆ R) m' → Q (0#64, ()) m')

end QqbarDeps

/-! ## 3. Layer 1 Core Helpers, Arena Allocators, & Ball-Geometry Contracts (Fns 1–14) -/

/-- Fn 1: `qqbar_clamp_prec(wp) -> min(wp, ARB_PREC_MAX)`. -/
def qqbarClampPrecSpec : Spec [i64] [i64] := fun (wp, ()) m Q _ =>
  Q (if arbPrecMax < wp.toNat then BitVec.ofNat 64 arbPrecMax else wp, ()) m

/-- Fn 2: `qqbar_set_mid_point(dst, src, is_real)`: extracts exact midpoint point-ball. -/
def qqbarSetMidPointSpec : Spec [i64, i64, i64] [] := fun (dstPtr, srcPtr, isReal, ()) m Q _ =>
  ∃ (st : PoolState) (vSrc : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot dstPtr ⋆ AcbAt st srcPtr vSrc ⋆ R) m ∧
    ∀ (vDst : AcbVal) (m' : Mem 64),
      (∀ br bi : RatBall, vSrc = (.ball br, .ball bi) →
        vDst = (.ball (RatBall.point br.mid),
          if isReal = 0#64 then .ball (RatBall.point bi.mid) else .ball (RatBall.point 0))) →
      (AcbAt st dstPtr vDst ⋆ AcbAt st srcPtr vSrc ⋆ R) m' → Q () m'

/-- Fn 3: `qqbar_u64_gcd(a, b) -> gcd(a, b)`. -/
def qqbarU64GcdSpec : Spec [i64, i64] [i64] := fun (a, b, ()) m Q _ =>
  Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m

/-- Fn 4: `qqbar_u64_isqrt(n) -> floor(sqrt(n))`. -/
def qqbarU64IsqrtSpec : Spec [i64] [i64] := fun (n, ()) m Q _ =>
  ∀ s : BitVec 64,
    s.toNat * s.toNat ≤ n.toNat → n.toNat < (s.toNat + 1) * (s.toNat + 1) →
    s.toNat < 2 ^ 32 → Q (s, ()) m

/-- Fn 6: `qqbar_alloc_qp(arena, cap) -> ptr`: allocates `fmpq_poly_t` + `max 1 cap` words. -/
def qqbarAllocQpSpec : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ cap.toNat < 2 ^ 54 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (32 + 8 * c) ∧
        (FlintArenaAt arenaPtr ar' ⋆
         WithDom (FmpqPolySlotCap ret c) (inRange ret (32 + 8 * c)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- Fn 7: `qqbar_poly_commit(ctx, dst, src, saved_top) -> {0, 1}` with `QqbarCtxPtrs`:
Branch 1 has `src` inside `[saved_top, ar.top)`; Branch 2 has `src` outside the frame (covering
both `dst = src` and `dst ≠ src` with `src` framed in `R`) via `FmpzPolyReads`. -/
def qqbarPolyCommitFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, dstPtr, srcPtr, savedTop, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpzPoly) (allocDst : Nat) (dDst dFrame : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ savedTop.toNat ≤ ar.top ∧ savedTop.toNat % 8 = 0 ∧
      let arSaved : ArenaState := ⟨ar.bufPtr, savedTop.toNat, ar.cap, fun _ => False⟩
      let frameRange := inRange (ar.bufPtr + BitVec.ofNat 64 savedTop.toNat)
                          (ar.top - savedTop.toNat)
      ((∃ dSrc : BitVec 64 → Prop,
          (∀ k, (dSrc k ∨ dFrame k ∨ ar.retired k) ↔ frameRange k) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
           WithDom (FmpzPolySlotCap dstPtr allocDst) dDst ⋆
           WithDom (FmpzPolyAt st srcPtr P) dSrc ⋆ MemDom dFrame ⋆ R) m)
       ∨
       ((∀ k, (dFrame k ∨ ar.retired k) ↔ frameRange k) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
         fun mRest => FmpzPolyReads st mRest srcPtr P ∧
           (WithDom (FmpzPolySlotCap dstPtr allocDst) dDst ⋆ MemDom dFrame ⋆ R) mRest) m)) ∧
      (∀ (rc : BitVec 64) (ar' : ArenaState) (allocDst' : Nat) (dDst' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → arSaved.Extends ar' →
        arSaved.Conserves ar' dDst dDst' →
        (P.length ≤ allocDst → ar' = arSaved ∧ dDst' = dDst ∧ allocDst' = allocDst) →
        (rc = 1#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar' scrPtr scrCap ⋆
           WithDom (FmpzPolyAtCap st dstPtr P allocDst') dDst' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → ar' = arSaved → dDst' = dDst →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arSaved scrPtr scrCap ⋆
           WithDom (FmpzPolySlotCap dstPtr allocDst) dDst ⋆ R) m' → Q (0#64, ()) m'))

/-- Fn 8: `qqbar_arf_set_mag(pool, res, m) -> {0, 1}`: exact finite `mag_t` to `arf_t`. -/
def qqbarArfSetMagSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, mPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vm : Option Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArfSlot resPtr ⋆ MagAt mPtr vm ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ r : Rat, vm = some r →
        (BiPool.At poolPtr st' ⋆ ArfAt st' resPtr (.finite r) ⋆ MagAt mPtr vm ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArfSlot resPtr ⋆ MagAt mPtr vm ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 9: `qqbar_arb_contains(ctx, outer, inner) -> {0, 1}`: certified real ball inclusion. -/
def qqbarArbContainsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, outerPtr, innerPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vOut vIn : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆
        ArbCmpPair st outerPtr innerPtr vOut vIn ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ r : CReal, vIn.contains r → vOut.contains r) →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
          ArbCmpPair st' outerPtr innerPtr vOut vIn ⋆ R) m' → Q (rc, ()) m'

/-- Fn 10: `qqbar_acb_contains(ctx, outer, inner) -> {0, 1}`: certified complex box inclusion. -/
def qqbarAcbContainsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, outerPtr, innerPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vOut vIn : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆
        AcbAt st outerPtr vOut ⋆ AcbAt st innerPtr vIn ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ w : CComplex, vIn.contains w → vOut.contains w) →
        (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
          AcbAt st' outerPtr vOut ⋆ AcbAt st' innerPtr vIn ⋆ R) m' → Q (rc, ()) m'

/-- Fn 11: `qqbar_arb_hull(ctx, res, x, y, prec) -> {0, 1}`: convex hull enclosing `x ∪ y`. -/
def qqbarArbHullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vres.contains r) →
          (∀ r : CReal, vy.contains r → vres.contains r) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 12: `qqbar_acb_hull(ctx, res, x, y, prec) -> {0, 1}`: complex box hull enclosing `x ∪ y`. -/
def qqbarAcbHullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vx.contains w → vres.contains w) →
          (∀ w : CComplex, vy.contains w → vres.contains w) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 13: `qqbar_arb_intersect(ctx, res, x, y, prec) -> {0, 1}`: encloses `x ∩ y`. -/
def qqbarArbIntersectSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → vy.contains r → vres.contains r) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 14: `qqbar_acb_intersect(ctx, res, x, y, prec) -> {0, 1}`: encloses `x ∩ y`. -/
def qqbarAcbIntersectSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vx.contains w → vy.contains w → vres.contains w) →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Layer 2 Evaluation, Krawczyk, & Certified Refinement Contracts (Fns 15–21) -/

/-- Fn 15: `qqbar_eval_poly_core(ctx, res, p, z, prec, is_deriv) -> {0, 1}`
(`is_deriv ∈ {0, 1}`). -/
def qqbarEvalPolyCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, isDeriv, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (isDeriv = 0#64 ∨ isDeriv = 1#64) ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      let target := if isDeriv = 0#64 then P else zPolyDeriv P
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (evalZPolyC target w)) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (0#64, ()) m')

/-- Fn 16: `qqbar_eval_poly_acb(ac, res, p, z, prec) -> {0, 1}` (`ArbCtxPtrs` + `WithDom`). -/
def qqbarEvalPolyAcbFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (evalZPolyC P w)) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (0#64, ()) m')

/-- Fn 17: `qqbar_eval_poly_deriv_acb(ac, res, p, z, prec) -> {0, 1}` (`ArbCtxPtrs` + `WithDom`). -/
def qqbarEvalPolyDerivAcbFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (evalZPolyC (zPolyDeriv P) w)) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (0#64, ()) m')

/-- Fn 18: `qqbar_poly_max_bits(pool, p) -> u64` (read-only precision hint). -/
def qqbarPolyMaxBitsSpec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
    ∀ rc : BitVec 64, Q (rc, ()) m

/-- Fn 19: `qqbar_krawczyk_cert(ctx, box_out, p, pt, prec) -> {0, 1}`:
Banach-certified root existence AND uniqueness (`∃! z0 ∈ box_out, P(z0) = 0`)! -/
def qqbarKrawczykCertSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, boxPtr, pPtr, ptPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vPt : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbSlot boxPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st ptPtr vPt ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vBox : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∃ z0 : CComplex, vBox.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
            ∀ w : CComplex, vBox.contains w → evalZPolyC P w = (0, 0) → w = z0) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' boxPtr vBox ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' ptPtr vPt ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot boxPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' ptPtr vPt ⋆ R) m' →
              Q (0#64, ()) m')

/-- Fn 20: `qqbar_point_newton_to_box(ctx, res, p, z, prec) -> {0, 1}`:
heuristic point Newton + certified Krawczyk sub-box (`res ⊆ z` containing a unique root of `P`). -/
def qqbarPointNewtonToBoxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vres.contains w → vz.contains w) →
          (∃ z0 : CComplex, vres.contains z0 ∧ evalZPolyC P z0 = (0, 0) ∧
            ∀ w : CComplex, vres.contains w → evalZPolyC P w = (0, 0) → w = z0) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ AcbAt st' zPtr vz ⋆ R) m' →
              Q (0#64, ()) m')

/-- Fn 21: `qqbar_refine_enclosure(ac, z, p, prec) -> {0, 1}`:
strictly preserves full unique-root isolation `z0 ∈ vz' ∧ ∀ w ∈ vz', P(w)=0 → w=z0`! -/
def qqbarRefineEnclosureFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (acPtr, zPtr, pPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr vz ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC P w = (0, 0) → w = z0) →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. Layer 3 Constructors, Predicates, Getters, & Realness Contracts (Fns 22–40) -/

/-- Fn 23: `qqbar_set_lin_poly(arena, p, c0, c1) -> {0, 1}` (`z1 ≠ 0` -> normalized `[z0, z1]`). -/
def qqbarSetLinPolySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, c0, c1, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (z0 z1 : Int) (alloc : Nat) (dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st c0 z0 ∧ BigInt.Denotes st c1 z1 ∧ z1 ≠ 0 ∧
      (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap pPtr alloc) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (alloc' : Nat) (dP' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
        (2 ≤ alloc → ar' = ar ∧ dP' = dP ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyAtCap st pPtr [z0, z1] alloc') dP' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolySlotCap pPtr alloc') dP' ⋆ R) m' → Q (0#64, ()) m')

/-- Generic constant constructor spec with `QqbarCtxPtrs`. -/
def qqbarConstFullSpec (z : CComplex) : Spec [i64, i64] [i64] :=
  fun (ctxPtr, resPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr P z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 24: `qqbar_zero(ctx, res) -> {0, 1}`. -/
def qqbarZeroFullSpec : Spec [i64, i64] [i64] := qqbarConstFullSpec (0, 0)

/-- Fn 25: `qqbar_one(ctx, res) -> {0, 1}`. -/
def qqbarOneFullSpec : Spec [i64, i64] [i64] := qqbarConstFullSpec (1, 0)

/-- Fn 26: `qqbar_i(ctx, res) -> {0, 1}` (produces `x^2 + 1` with exact point `i`). -/
def qqbarIFullSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, resPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (FmpzPolyAt st' resPtr [1, 0, 1] ⋆
             AcbAt st' (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1)))
             dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 27: `qqbar_set(ctx, res, x) -> {0, 1}` (aliasing-safe, domain-preserving). -/
def qqbarSetFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dRes dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryDomPost st' resPtr xPtr Px Px zx zx dRes' dX ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 28: `qqbar_set_si(ctx, res, v) -> {0, 1}`. -/
def qqbarSetSiFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, v, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat (v.toInt : Rat), 0)) dRes' ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 29: `qqbar_set_fmpz(ctx, res, z) -> {0, 1}`. -/
def qqbarSetFmpzFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zH, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (n : Int) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st zH n ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat (n : Rat), 0)) dRes' ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 30: `qqbar_set_fmpq(ctx, res, q) -> {0, 1}`. -/
def qqbarSetFmpqFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (q : Rat) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ P : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr P (CReal.ofRat q, 0)) dRes' ⋆
             BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 32: `qqbar_is_rational(x) -> {0, 1}` (`1` iff `Px.length = 2`, implying rational `zx`). -/
def qqbarIsRationalSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (Px : FmpzPoly) (zx : CComplex) (R : Mem 64 → Prop),
    (QqbarIsoAt st xPtr Px zx ⋆ R) m ∧
    Q (if Px.length = 2 then 1#64 else 0#64, ()) m

/-- Fn 35: `qqbar_get_fmpq(ctx, res, x) -> {0, 1}` (`QqbarCtxPtrs` + `WithDom`). -/
def qqbarGetFmpqFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       BigRat.Slot resPtr ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ q : Rat, zx = (CReal.ofRat q, 0) →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
             BigRat.AtRat st' resPtr q ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           BigRat.Slot resPtr ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 36: `qqbar_get_acb(ctx, res, x, prec) -> {0, 1}`: certified `acb_t` enclosure of `zx`. -/
def qqbarGetAcbSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       AcbSlot resPtr ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres.contains zx →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           AcbAt st' resPtr vres ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           AcbSlot resPtr ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 37: `qqbar_get_arb_re(ctx, res, x, prec) -> {0, 1}`: certified enclosure of `zx.1`. -/
def qqbarGetArbReSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       ArbSlot resPtr ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres.contains zx.1 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           ArbAt st' resPtr vres ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           ArbSlot resPtr ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 38: `qqbar_get_arb_im(ctx, res, x, prec) -> {0, 1}`: certified enclosure of `zx.2`. -/
def qqbarGetArbImSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       ArbSlot resPtr ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres.contains zx.2 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           ArbAt st' resPtr vres ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           ArbSlot resPtr ⋆ WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 39: `qqbar_poly_cert_real(ac, z, p) -> {0, 1}`:
preserves `QqbarIsoAt` isolation and certifies `rc = 1 → z0.2 = 0 ∧ vz'.isReal = true`! -/
def qqbarPolyCertRealSpec : Spec [i64, i64, i64] [i64] :=
  fun (acPtr, zPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vz : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr vz ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        vz'.contains z0 →
        (∀ w : CComplex, vz'.contains w → evalZPolyC P w = (0, 0) → w = z0) →
        (rc = 1#64 → z0.2 = 0 ∧ vz'.isReal = true) →
        (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zPtr vz' ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (rc, ()) m'

/-- Fn 40: `qqbar_is_real(ctx, x) -> {0, 1}` (`QqbarCtxPtrs` + `WithDom`). -/
def qqbarIsRealFullSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → zx.2 = 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' → Q (rc, ()) m'

/-! ## 6. Layer 4 Factor Selection, Simplification, & Equality Contracts (Fns 41–48) -/

/-- Fn 41: `qqbar_select_sqfree_factor(ctx, out, z, p) -> {0, 1}`:
aliasing-safe (`out = p` or disjoint), preserves `QqbarIsoAt` unique-root isolation and certifies
every root of `Out` is a root of `P`! -/
def qqbarSelectSqfreeFactorSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, zPtr, pPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpzPoly) (allocOut allocP : Nat) (dOut dP : BitVec 64 → Prop)
      (vz : AcbVal) (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       FmpzPolyUnaryCapPre st outPtr pPtr P allocOut allocP dOut dP ⋆
       AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (rc = 1#64 →
          ∀ Out : FmpzPoly,
            Out ≠ [] → evalZPolyC Out z0 = (0, 0) →
            (∀ w : CComplex, evalZPolyC Out w = (0, 0) → evalZPolyC P w = (0, 0)) →
            vz'.contains z0 →
            (∀ w : CComplex, vz'.contains w → evalZPolyC Out w = (0, 0) → w = z0) →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             FmpzPolyUnaryCapPost st' outPtr pPtr P Out allocOut' allocP dOut' dP ⋆
             AcbAt st' zPtr vz' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           FmpzPolyUnaryCapFail st' outPtr pPtr P allocOut' allocP dOut' dP ⋆
           AcbSlot zPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 42: `qqbar_verify_factor_div(ctx, p, fac, z, wp) -> {0, 1}`:
full soundness (`rc = 1 → Fac ≠ [] ∧ ∃ Cof, zPolyMul Cof Fac = P ∧ ∀ w ∈ z, Cof(w) ≠ 0`). -/
def qqbarVerifyFactorDivSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, pPtr, facPtr, zPtr, _wp, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P Fac : FmpzPoly) (allocP allocF : Nat) (dP dF : BitVec 64 → Prop)
      (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
       WithDom (FmpzPolyAtCap st facPtr Fac allocF) dF ⋆
       AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → Fac ≠ [] ∧ ∃ Cof : FmpzPoly, zPolyMul Cof Fac = P ∧
          ∀ w : CComplex, vz.contains w → evalZPolyC Cof w ≠ (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆
         WithDom (FmpzPolyAtCap st' facPtr Fac allocF) dF ⋆
         AcbAt st' zPtr vz ⋆ R) m' → Q (rc, ()) m'

/-- Fn 43: `qqbar_find_exact_rat_root(ac, r_out, p, x, wp) -> {0, 1}`:
memory-safety/framing + certified `evalZPoly P q = 0` when `rc = 1`. -/
def qqbarFindExactRatRootSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acPtr, rPtr, pPtr, xPtr, _wp, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ 1 ≤ P.length ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆ BigRat.Slot rPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (q : Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → evalZPoly P q = 0 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ BigRat.AtRat st' rPtr q ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ ArbAt st' xPtr vx ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st' scrPtr scrCap ⋆ BigRat.Slot rPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ ArbAt st' xPtr vx ⋆ R) m' →
              Q (0#64, ()) m')

/-- Shared spec shape for heuristic in-place factor reducers (`qqbar_try_rat_root`,
`qqbar_try_even_quad_factor`, `qqbar_try_complex_quad_factor`): preserves `QqbarIsoAt`! -/
def qqbarTryFactorSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, pPtr, zPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (vz : AcbVal)
      (z0 : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P ≠ [] ∧ evalZPolyC P z0 = (0, 0) ∧ vz.contains z0 ∧
      (∀ w : CComplex, vz.contains w → evalZPolyC P w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocP' : Nat)
        (dP' : BitVec 64 → Prop) (P' : FmpzPoly) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
        (rc = 1#64 →
          P' ≠ [] → evalZPolyC P' z0 = (0, 0) → vz'.contains z0 →
          (∀ w : CComplex, vz'.contains w → evalZPolyC P' w = (0, 0) → w = z0) →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (FmpzPolyAtCap st' pPtr P' allocP') dP' ⋆ AcbAt st' zPtr vz' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (FmpzPolySlotCap pPtr allocP') dP' ⋆ AcbSlot zPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 47: `qqbar_simplify_poly(ctx, x) -> {0, 1}` (`QqbarCtxPtrs`, preserves `QqbarIsoAt`). -/
def qqbarSimplifyPolyFullSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dX' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
        (rc = 1#64 →
          ∀ Px' : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' xPtr Px' zx) dX' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot xPtr) dX' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 48: `qqbar_equal(ctx, x, y) -> {0, 1}`: unconditionally sound algebraic equality
(`QqbarCtxPtrs`, aliasing-safe `QqbarCmpPairDom`). -/
def qqbarEqualFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → zx = zy) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-! ## 7. Layer 5–6 Unary, Scaling, & Composed-Op Helpers (Fns 49–59) -/

/-- Generic aliasing-safe, domain-preserving unary `qqbar` contract (`QqbarCtxPtrs`). -/
def qqbarUnaryFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dRes dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P zx ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarUnaryDomPost st' resPtr xPtr Px Pr zx (f zx) dRes' dX ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 49: `qqbar_root_of_unity(ctx, res, p, q) -> {0, 1}`: certified `q`-th root of unity. -/
def qqbarRootOfUnityFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, _p, q, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ q.toNat > 0 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ (Pr : FmpzPoly) (z : CComplex), cComplexPow z q.toNat = (1, 0) →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr Pr z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 50: `qqbar_sqrt_ui(ctx, res, n) -> {0, 1}`: exact nonnegative real `(√n, 0)`. -/
def qqbarSqrtUiFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, n, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarSlot resPtr) dRes ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoAt st' resPtr Pr (cSqrt (CReal.ofRat (n.toNat : Rat)), 0))
               dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 51: `qqbar_neg`. -/
def qqbarNegFullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun _ => True) (fun z => (-z.1, -z.2))

/-- Fn 52: `qqbar_conj`. -/
def qqbarConjFullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun _ => True) (fun z => (z.1, -z.2))

/-- Fn 53: `qqbar_inv`. -/
def qqbarInvFullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun z => z ≠ (0, 0)) caComplexInv

/-- Fn 54: `qqbar_sqrt`. -/
def qqbarSqrtFullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun _ => True) caComplexSqrt

/-- Fn 55: `qqbar_bi_strip(pool, rem_slot, x, qh) -> (rx, e)`:
strips factors of `zq ≥ 2` from `zx` (`zx = rx * zq^e` and `¬ zq ∣ rx`). -/
def qqbarBiStripSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (poolPtr, remPtr, xH, qH, ()) m Q _ =>
    ∃ (st : PoolState) (zx zq : Int) (oldRem : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ remPtr ≠ 0#64 ∧ 2 ≤ zq ∧ 1 ≤ zx ∧
      BigInt.Denotes st xH zx ∧ BigInt.Denotes st qH zq ∧
      (BiPool.At poolPtr st ⋆ cell64 remPtr oldRem ⋆ R) m ∧
      ∀ (rxH eBv newRem : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rxH = biOom ∨
          ∃ zrx : Int, 1 ≤ zrx ∧ BigInt.Denotes st' rxH zrx ∧
            zx = zrx * polyIntPow zq eBv.toNat ∧ ¬ (zq ∣ zrx)) →
        (BiPool.At poolPtr st' ⋆ cell64 remPtr newRem ⋆ R) m' → Q (rxH, eBv, ()) m'

/-- Fn 56: `qqbar_poly_smart_scale(ctx, p) -> scale`:
returns `BI_OOM` or `scale ≠ 0` such that `lc(P) ∣ P[d - k] * scale^k` for all `1 ≤ k ≤ d`. -/
def qqbarPolySmartScaleSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
      (allocP : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ P.length ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (scH : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (scH = biOom ∨
          ∃ sc : Int, sc ≠ 0 ∧ BigInt.Denotes st' scH sc ∧
            ∀ k : Nat, 1 ≤ k → k ≤ P.length - 1 →
              P.getD (P.length - 1) 0 ∣ P.getD (P.length - 1 - k) 0 * polyIntPow sc k) →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (scH, ()) m'

/-- Fn 57: `qqbar_poly_make_monic_scaled(ctx, out, p, scale) -> {0, 1}`:
produces monic `Out` of length `P.length` with `Out(scale * z) = 0 ↔ P(z) = 0`! -/
def qqbarPolyMakeMonicScaledSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, pPtr, scH, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (sc : Int)
      (allocOut allocP : Nat) (dOut dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ P.length ∧ sc ≠ 0 ∧ BigInt.Denotes st scH sc ∧
      (∀ k : Nat, 1 ≤ k → k ≤ P.length - 1 →
        P.getD (P.length - 1) 0 ∣ P.getD (P.length - 1 - k) 0 * polyIntPow sc k) ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (P.length ≤ allocOut → ar' = ar ∧ dOut' = dOut ∧ allocOut' = allocOut) →
        (rc = 1#64 →
          ∀ Out : FmpzPoly,
            Out.length = P.length → zPolyLead Out = 1 →
            (∀ z : CComplex, evalZPolyC Out (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0) ↔
              evalZPolyC P z = (0, 0)) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpzPolyAtCap st' outPtr Out allocOut') dOut' ⋆
             WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzPolySlotCap outPtr allocOut') dOut' ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 58: `qqbar_poly_unscale(ctx, out, f, scale) -> {0, 1}` (aliasing-safe `out = f` or disj):
produces `Out = prim(F(scale * z))` satisfying `Out(z) = 0 ↔ F(scale * z) = 0`! -/
def qqbarPolyUnscaleSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, fPtr, scH, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (F : FmpzPoly) (sc : Int)
      (allocOut allocF : Nat) (dOut dF : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ sc ≠ 0 ∧ BigInt.Denotes st scH sc ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st outPtr fPtr F allocOut allocF dOut dF ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (F.length ≤ allocOut → ar' = ar ∧ dOut' = dOut ∧ allocOut' = allocOut) →
        (rc = 1#64 →
          ∀ Out : FmpzPoly,
            (F ≠ [] → Out ≠ []) →
            (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔
              evalZPolyC F (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0)) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzPolyUnaryCapPost st' outPtr fPtr F Out allocOut' allocF dOut' dF ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' outPtr fPtr F allocOut' allocF dOut' dF ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 59: `qqbar_rz_to_rad(ctx, rad, rz) -> {0, 1}`:
computes squarefree radical `Rad` with `Rad(z) = 0 ↔ Rz(z) = 0`
(`ar' = ar` when `Rz.length ≤ cap`)! -/
def qqbarRzToRadSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, radPtr, rzPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (Rz : FmpzPoly)
      (allocRad allocRz : Nat) (dRad dRz : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ Rz ≠ [] ∧ Rz.length ≤ allocRad ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
       WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ Rad : FmpzPoly,
            Rad ≠ [] →
            (∀ z : CComplex, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0)) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
             WithDom (FmpzPolyAtCap st' radPtr Rad allocRad) dRad ⋆
             WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
           WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
           WithDom (FmpzPolyAtCap st' rzPtr Rz allocRz) dRz ⋆ R) m' → Q (0#64, ()) m')

/-! ## 8. Layer 6–7 Power, Binary Arithmetic, Modulus, & Order Contracts (Fns 60–75) -/

/-- Generic aliasing-safe, domain-preserving binary `qqbar` contract (`QqbarCtxPtrs`). -/
def qqbarBinaryFullSpec (P : CComplex → CComplex → Prop) (f : CComplex → CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P zx zy ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy (f zx zy) dRes' dX dY ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 60: `qqbar_pow_ui(ctx, res, x, e) -> {0, 1}`. -/
def qqbarPowUiFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, e, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dRes dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarUnaryDomPost st' resPtr xPtr Px Pr zx (cComplexPow zx e.toNat) dRes' dX ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')

/-- Shared spec shape for `qqbar_add_rat` and `qqbar_mul_rat` (aliasing-safe `res = alg` or
disjoint). -/
def qqbarRatBinSpec (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, algPtr, rPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Palg : FmpzPoly) (zalg : CComplex) (q : Rat)
      (dRes dAlg : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarUnaryDomPre st resPtr algPtr Palg zalg dRes dAlg ⋆
       BigRat.AtRat st rPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarUnaryDomPost st' resPtr algPtr Palg Pr zalg
               (f zalg (CReal.ofRat q, 0)) dRes' dAlg ⋆
             BigRat.AtRat st' rPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarUnaryDomFail st' resPtr algPtr Palg zalg dRes' dAlg ⋆
           BigRat.AtRat st' rPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 61: `qqbar_add_rat`. -/
def qqbarAddRatSpec : Spec [i64, i64, i64, i64] [i64] := qqbarRatBinSpec CComplex.cAdd

/-- Fn 62: `qqbar_mul_rat`. -/
def qqbarMulRatSpec : Spec [i64, i64, i64, i64] [i64] := qqbarRatBinSpec CComplex.cMul

/-- Shared spec shape for `qqbar_composed_op` and `qqbar_binop` (`is_mul = 0` add, `≠ 0` mul). -/
def qqbarBinopTagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, isMul, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m ∧
      let zr := if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 65: `qqbar_add`. -/
def qqbarAddFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinaryFullSpec (fun _ _ => True) CComplex.cAdd

/-- Fn 66: `qqbar_mul`. -/
def qqbarMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinaryFullSpec (fun _ _ => True) CComplex.cMul

/-- Fn 67: `qqbar_derived_binop(ctx, res, x, y, op_tag)`:
`0`: `x - y`, `1`: `x / y` (`zy ≠ 0`), `else`: `(|x|^2, 0)`. -/
def qqbarDerivedBinopSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, opTag, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (opTag = 1#64 → zy ≠ (0, 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m ∧
      let zr := if opTag = 0#64 then CComplex.cSub zx zy
                else if opTag = 1#64 then caComplexDiv zx zy
                else (zx.1 * zx.1 + zx.2 * zx.2, 0)
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 →
          ∀ Pr : FmpzPoly,
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zr dRes' dX dY ⋆ R) m' →
              Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 68: `qqbar_sub`. -/
def qqbarSubFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinaryFullSpec (fun _ _ => True) CComplex.cSub

/-- Fn 69: `qqbar_div`. -/
def qqbarDivFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  qqbarBinaryFullSpec (fun _ zy => zy ≠ (0, 0)) caComplexDiv

/-- Fn 70: `qqbar_abs2`. -/
def qqbarAbs2FullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun _ => True) (fun z => (z.1 * z.1 + z.2 * z.2, 0))

/-- Fn 71: `qqbar_abs`. -/
def qqbarAbsFullSpec : Spec [i64, i64, i64] [i64] :=
  qqbarUnaryFullSpec (fun _ => True) (fun z => (cSqrt (z.1 * z.1 + z.2 * z.2), 0))

/-- Fn 72: `qqbar_part_equal_exact(ctx, x, y, is_im) -> {0, 1}`:
sound exact equality of real (`is_im = 0`) or imaginary (`is_im ≠ 0`) parts. -/
def qqbarPartEqualExactSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, isIm, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → (if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 73: `qqbar_cmp_part(ctx, x, y, is_im) -> {-1, 0, +1}`:
sound real (`is_im = 0`) or imaginary (`is_im ≠ 0`) part ordering. -/
def qqbarCmpPartSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, isIm, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      let px := if isIm = 0#64 then zx.1 else zx.2
      let py := if isIm = 0#64 then zy.1 else zy.2
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → px < py) →
        (rc = 1#64 → py < px) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 74: `qqbar_cmp_re(ctx, x, y) -> {-1, 0, +1}`. -/
def qqbarCmpReFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → zx.1 < zy.1) →
        (rc = 1#64 → zy.1 < zx.1) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 75: `qqbar_cmp_im(ctx, x, y) -> {-1, 0, +1}`. -/
def qqbarCmpImFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → zx.2 < zy.2) →
        (rc = 1#64 → zy.2 < zx.2) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-! ## 9. Closed 75-Row `flintQqbarFullSpecs` Table & Capability Accessors -/

/-- Full `75`-row `SpecEntry` table matching `flintQqbar_fns` declaration order verbatim. -/
def flintQqbarFullSpecs : List SpecEntry :=
  [ ⟨"qqbar_clamp_prec", [i64], [i64], qqbarClampPrecSpec, false⟩
  , ⟨"qqbar_set_mid_point", [i64, i64, i64], [], qqbarSetMidPointSpec, false⟩
  , ⟨"qqbar_u64_gcd", [i64, i64], [i64], qqbarU64GcdSpec, false⟩
  , ⟨"qqbar_u64_isqrt", [i64], [i64], qqbarU64IsqrtSpec, false⟩
  , ⟨"qqbar_alloc_zp", [i64, i64], [i64], qqbarAllocZpSpec, false⟩
  , ⟨"qqbar_alloc_qp", [i64, i64], [i64], qqbarAllocQpSpec, false⟩
  , ⟨"qqbar_poly_commit", [i64, i64, i64, i64], [i64], qqbarPolyCommitFullSpec, false⟩
  , ⟨"qqbar_arf_set_mag", [i64, i64, i64], [i64], qqbarArfSetMagSpec, false⟩
  , ⟨"qqbar_arb_contains", [i64, i64, i64], [i64], qqbarArbContainsSpec, false⟩
  , ⟨"qqbar_acb_contains", [i64, i64, i64], [i64], qqbarAcbContainsSpec, false⟩
  , ⟨"qqbar_arb_hull", [i64, i64, i64, i64, i64], [i64], qqbarArbHullSpec, false⟩
  , ⟨"qqbar_acb_hull", [i64, i64, i64, i64, i64], [i64], qqbarAcbHullSpec, false⟩
  , ⟨"qqbar_arb_intersect", [i64, i64, i64, i64, i64], [i64], qqbarArbIntersectSpec, false⟩
  , ⟨"qqbar_acb_intersect", [i64, i64, i64, i64, i64], [i64], qqbarAcbIntersectSpec, false⟩
  , ⟨"qqbar_eval_poly_core", [i64, i64, i64, i64, i64, i64], [i64], qqbarEvalPolyCoreSpec, false⟩
  , ⟨"qqbar_eval_poly_acb", [i64, i64, i64, i64, i64], [i64], qqbarEvalPolyAcbFullSpec, false⟩
  , ⟨"qqbar_eval_poly_deriv_acb", [i64, i64, i64, i64, i64], [i64],
      qqbarEvalPolyDerivAcbFullSpec, false⟩
  , ⟨"qqbar_poly_max_bits", [i64, i64], [i64], qqbarPolyMaxBitsSpec, false⟩
  , ⟨"qqbar_krawczyk_cert", [i64, i64, i64, i64, i64], [i64], qqbarKrawczykCertSpec, false⟩
  , ⟨"qqbar_point_newton_to_box", [i64, i64, i64, i64, i64], [i64],
      qqbarPointNewtonToBoxSpec, false⟩
  , ⟨"qqbar_refine_enclosure", [i64, i64, i64, i64], [i64], qqbarRefineEnclosureFullSpec, false⟩
  , ⟨"qqbar_init", [i64], [], qqbarInitSpec, false⟩
  , ⟨"qqbar_set_lin_poly", [i64, i64, i64, i64], [i64], qqbarSetLinPolySpec, false⟩
  , ⟨"qqbar_zero", [i64, i64], [i64], qqbarZeroFullSpec, false⟩
  , ⟨"qqbar_one", [i64, i64], [i64], qqbarOneFullSpec, false⟩
  , ⟨"qqbar_i", [i64, i64], [i64], qqbarIFullSpec, false⟩
  , ⟨"qqbar_set", [i64, i64, i64], [i64], qqbarSetFullSpec, false⟩
  , ⟨"qqbar_set_si", [i64, i64, i64], [i64], qqbarSetSiFullSpec, false⟩
  , ⟨"qqbar_set_fmpz", [i64, i64, i64], [i64], qqbarSetFmpzFullSpec, false⟩
  , ⟨"qqbar_set_fmpq", [i64, i64, i64], [i64], qqbarSetFmpqFullSpec, false⟩
  , ⟨"qqbar_degree", [i64], [i64], qqbarDegreeSpec, false⟩
  , ⟨"qqbar_is_rational", [i64], [i64], qqbarIsRationalSpec, false⟩
  , ⟨"qqbar_is_zero", [i64], [i64], qqbarIsZeroSpec, false⟩
  , ⟨"qqbar_is_one", [i64], [i64], qqbarIsOneSpec, false⟩
  , ⟨"qqbar_get_fmpq", [i64, i64, i64], [i64], qqbarGetFmpqFullSpec, false⟩
  , ⟨"qqbar_get_acb", [i64, i64, i64, i64], [i64], qqbarGetAcbSpec, false⟩
  , ⟨"qqbar_get_arb_re", [i64, i64, i64, i64], [i64], qqbarGetArbReSpec, false⟩
  , ⟨"qqbar_get_arb_im", [i64, i64, i64, i64], [i64], qqbarGetArbImSpec, false⟩
  , ⟨"qqbar_poly_cert_real", [i64, i64, i64], [i64], qqbarPolyCertRealSpec, false⟩
  , ⟨"qqbar_is_real", [i64, i64], [i64], qqbarIsRealFullSpec, false⟩
  , ⟨"qqbar_select_sqfree_factor", [i64, i64, i64, i64], [i64],
      qqbarSelectSqfreeFactorSpec, false⟩
  , ⟨"qqbar_verify_factor_div", [i64, i64, i64, i64, i64], [i64], qqbarVerifyFactorDivSpec, false⟩
  , ⟨"qqbar_find_exact_rat_root", [i64, i64, i64, i64, i64], [i64],
      qqbarFindExactRatRootSpec, false⟩
  , ⟨"qqbar_try_rat_root", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_try_even_quad_factor", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_try_complex_quad_factor", [i64, i64, i64], [i64], qqbarTryFactorSpec, false⟩
  , ⟨"qqbar_simplify_poly", [i64, i64], [i64], qqbarSimplifyPolyFullSpec, false⟩
  , ⟨"qqbar_equal", [i64, i64, i64], [i64], qqbarEqualFullSpec, false⟩
  , ⟨"qqbar_root_of_unity", [i64, i64, i64, i64], [i64], qqbarRootOfUnityFullSpec, false⟩
  , ⟨"qqbar_sqrt_ui", [i64, i64, i64], [i64], qqbarSqrtUiFullSpec, false⟩
  , ⟨"qqbar_neg", [i64, i64, i64], [i64], qqbarNegFullSpec, false⟩
  , ⟨"qqbar_conj", [i64, i64, i64], [i64], qqbarConjFullSpec, false⟩
  , ⟨"qqbar_inv", [i64, i64, i64], [i64], qqbarInvFullSpec, false⟩
  , ⟨"qqbar_sqrt", [i64, i64, i64], [i64], qqbarSqrtFullSpec, false⟩
  , ⟨"qqbar_bi_strip", [i64, i64, i64, i64], [i64, i64], qqbarBiStripSpec, false⟩
  , ⟨"qqbar_poly_smart_scale", [i64, i64], [i64], qqbarPolySmartScaleSpec, false⟩
  , ⟨"qqbar_poly_make_monic_scaled", [i64, i64, i64, i64], [i64],
      qqbarPolyMakeMonicScaledSpec, false⟩
  , ⟨"qqbar_poly_unscale", [i64, i64, i64, i64], [i64], qqbarPolyUnscaleSpec, false⟩
  , ⟨"qqbar_rz_to_rad", [i64, i64, i64], [i64], qqbarRzToRadSpec, false⟩
  , ⟨"qqbar_pow_ui", [i64, i64, i64, i64], [i64], qqbarPowUiFullSpec, false⟩
  , ⟨"qqbar_add_rat", [i64, i64, i64, i64], [i64], qqbarAddRatSpec, false⟩
  , ⟨"qqbar_mul_rat", [i64, i64, i64, i64], [i64], qqbarMulRatSpec, false⟩
  , ⟨"qqbar_composed_op", [i64, i64, i64, i64, i64], [i64], qqbarBinopTagSpec, false⟩
  , ⟨"qqbar_binop", [i64, i64, i64, i64, i64], [i64], qqbarBinopTagSpec, false⟩
  , ⟨"qqbar_add", [i64, i64, i64, i64], [i64], qqbarAddFullSpec, false⟩
  , ⟨"qqbar_mul", [i64, i64, i64, i64], [i64], qqbarMulFullSpec, false⟩
  , ⟨"qqbar_derived_binop", [i64, i64, i64, i64, i64], [i64], qqbarDerivedBinopSpec, false⟩
  , ⟨"qqbar_sub", [i64, i64, i64, i64], [i64], qqbarSubFullSpec, false⟩
  , ⟨"qqbar_div", [i64, i64, i64, i64], [i64], qqbarDivFullSpec, false⟩
  , ⟨"qqbar_abs2", [i64, i64, i64], [i64], qqbarAbs2FullSpec, false⟩
  , ⟨"qqbar_abs", [i64, i64, i64], [i64], qqbarAbsFullSpec, false⟩
  , ⟨"qqbar_part_equal_exact", [i64, i64, i64, i64], [i64], qqbarPartEqualExactSpec, false⟩
  , ⟨"qqbar_cmp_part", [i64, i64, i64, i64], [i64], qqbarCmpPartSpec, false⟩
  , ⟨"qqbar_cmp_re", [i64, i64, i64], [i64], qqbarCmpReFullSpec, false⟩
  , ⟨"qqbar_cmp_im", [i64, i64, i64], [i64], qqbarCmpImFullSpec, false⟩
  ]

end

public section

private theorem has_of_mem_qqbar {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs)
    {name : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨name, as, rs, S, false⟩ ∈ flintQqbarFullSpecs) : Γ.Has name S :=
  h.has_of_noExit_false he rfl

theorem has_qqbar_clamp_prec {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set_mid_point {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set_mid_point" qqbarSetMidPointSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_u64_gcd {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_u64_gcd" qqbarU64GcdSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_u64_isqrt {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_u64_isqrt" qqbarU64IsqrtSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_alloc_zp {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_alloc_qp {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_alloc_qp" qqbarAllocQpSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_commit {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_arf_set_mag {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_arf_set_mag" qqbarArfSetMagSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_arb_contains {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_arb_contains" qqbarArbContainsSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_acb_contains {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_acb_contains" qqbarAcbContainsSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_arb_hull {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_arb_hull" qqbarArbHullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_acb_hull {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_acb_hull" qqbarAcbHullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_arb_intersect {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_arb_intersect" qqbarArbIntersectSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_acb_intersect {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_acb_intersect" qqbarAcbIntersectSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_eval_poly_core {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_eval_poly_core" qqbarEvalPolyCoreSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_eval_poly_acb {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_eval_poly_deriv_acb {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_max_bits {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_krawczyk_cert {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_krawczyk_cert" qqbarKrawczykCertSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_point_newton_to_box {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_point_newton_to_box" qqbarPointNewtonToBoxSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_refine_enclosure {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_init {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_init" qqbarInitSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set_lin_poly {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_zero {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_zero" qqbarZeroFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_one {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_one" qqbarOneFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_i {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_i" qqbarIFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set" qqbarSetFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set_si {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set_si" qqbarSetSiFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set_fmpz {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set_fmpz" qqbarSetFmpzFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_set_fmpq {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_is_zero {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_is_zero" qqbarIsZeroSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_is_one {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_is_one" qqbarIsOneSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_get_fmpq {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_get_fmpq" qqbarGetFmpqFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_get_acb {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_get_acb" qqbarGetAcbSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_cert_real {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_is_real {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_is_real" qqbarIsRealFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_select_sqfree_factor {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_verify_factor_div {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_find_exact_rat_root {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_find_exact_rat_root" qqbarFindExactRatRootSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_try_rat_root {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_try_rat_root" qqbarTryFactorSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_try_even_quad_factor {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_try_even_quad_factor" qqbarTryFactorSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_try_complex_quad_factor {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_try_complex_quad_factor" qqbarTryFactorSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_simplify_poly {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_equal {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_equal" qqbarEqualFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_neg {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_neg" qqbarNegFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_conj {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_conj" qqbarConjFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_inv {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_inv" qqbarInvFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_sqrt {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_sqrt" qqbarSqrtFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_bi_strip {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_bi_strip" qqbarBiStripSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_smart_scale {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_make_monic_scaled {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_poly_unscale {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_poly_unscale" qqbarPolyUnscaleSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_rz_to_rad {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_rz_to_rad" qqbarRzToRadSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_pow_ui {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_pow_ui" qqbarPowUiFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_add_rat {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_add_rat" qqbarAddRatSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_mul_rat {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_mul_rat" qqbarMulRatSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_composed_op {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_composed_op" qqbarBinopTagSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_binop {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_binop" qqbarBinopTagSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_add {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_add" qqbarAddFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_mul {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_mul" qqbarMulFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_derived_binop {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_derived_binop" qqbarDerivedBinopSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_sub {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_sub" qqbarSubFullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_abs2 {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_abs2" qqbarAbs2FullSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_part_equal_exact {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

theorem has_qqbar_cmp_part {Γ : Env} (h : Γ.Sat flintQqbarFullSpecs) :
    Γ.Has "qqbar_cmp_part" qqbarCmpPartSpec :=
  has_of_mem_qqbar h (by simp [flintQqbarFullSpecs])

end

end LeanQbe.T.Examples.Flint.Spec
