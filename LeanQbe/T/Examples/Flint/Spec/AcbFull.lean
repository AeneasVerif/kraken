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
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.ArbFull

/-!
# Full Aliasing-Safe FrameCalc WP Specs for All 32 FLINT / Arb `acb` Functions (`Spec/AcbFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`-only) separation-logic contracts
for all `32` functions in `Flint/Src/Acb.lean` in exact `flintAcb_fns` order:
* Reuses `Spec/Arb.lean`'s `ArbCtxAt`, `ArbVal`, `ArbAt`, `ArbSlot`, `AcbVal`, `AcbAt`, `AcbSlot`,
  `AcbVal.contains`, and `cComplex{Inv,Div,Pow,Abs,Exp,Sin,Cos,Arg,Log,Sqrt,Atan,Atanh}`.
* Provides `AcbCtxPtrs` (explicit-`poolPtr` form of `ArbCtxAt`, preserving `ctx->pool` across
  `ctx` callees as required by `acb_arg` and `acb_sqrt`, together with
  `0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64` for `arb_ctx_alloc`).
* Covers all `Spec.or` aliasing modes used inside `Acb.lean`, `Qqbar.lean`, `QqbarRoots.lean`,
  `CaField.lean`, and `Ca.lean` (`disj`, `inplace`, `inplaceL`, `inplaceR`, `eqArgs`, `sq`).
* Lists exact assumed `arb_*` dependency contracts in `AcbArbDeps` so `AcbCore`/`AcbArith`/
  `AcbTrans` stay cleanly decoupled from `Spec/ArbFull.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `AcbCtxPtrs` & Pure Value Predicates -/

/-- Explicit-`poolPtr` form of `ArbCtxAt` preserving `ctx->pool` across `ctx` callees
(required whenever callers cache `BiPool *pool = ctx->pool`, e.g., `acb_arg`, `acb_sqrt`). -/
def AcbCtxPtrs (ctxPtr poolPtr : BitVec 64) (st : PoolState)
    (scrPtr : BitVec 64) (scrCap : Nat) : Mem 64 → Prop :=
  cell64 ctxPtr poolPtr ⋆
  cell64 (ctxPtr + 8#64) scrPtr ⋆
  cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
  BiPool.At poolPtr st ⋆
  region scrPtr scrCap

/-- Decidable exact-zero predicate `[0 ± 0]` on `ArbVal`. -/
def ArbVal.isExactZero : ArbVal → Bool
  | .ball b => decide (b.mid = 0 ∧ b.rad = 0)
  | .indet => false

/-- Exact strict-positivity predicate `0 < mid - rad` on `ArbVal`. -/
def ArbVal.isStrictlyPos : ArbVal → Bool
  | .ball b => decide ((0 : Rat) < b.mid - b.rad)
  | .indet => false

/-- Exact strict-negativity predicate `mid + rad < 0` on `ArbVal`. -/
def ArbVal.isStrictlyNeg : ArbVal → Bool
  | .ball b => decide (b.mid + b.rad < (0 : Rat))
  | .indet => false

/-- Finite predicate on `AcbVal` (both real and imaginary balls finite). -/
def AcbVal.isFinite (v : AcbVal) : Bool :=
  v.1.isFinite && v.2.isFinite

/-- Exact-zero predicate `([0 ± 0], [0 ± 0])` on `AcbVal`. -/
def AcbVal.isExactZero (v : AcbVal) : Bool :=
  v.1.isExactZero && v.2.isExactZero

/-- Exact-real predicate (`imag = [0 ± 0]`) on `AcbVal`. -/
def AcbVal.isReal (v : AcbVal) : Bool :=
  v.2.isExactZero

/-! ## 2. Exact Assumed `arb_*` Contracts (`AcbArbDeps`, Unbudgeted & `AcbCtxPtrs`-Preserving) -/

namespace AcbArbDeps

/-- `arb_is_finite(x) -> {0, 1}`: returns `1` iff `vx.isFinite`. -/
def arbIsFiniteSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbAt st xPtr vx ⋆ R) m ∧
    Q (if vx.isFinite then 1#64 else 0#64, ()) m

/-- `arb_is_zero(x) -> {0, 1}`: returns `1` iff `vx = [0 ± 0]`. -/
def arbIsZeroSpec : Spec [i64] [i64] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbAt st xPtr vx ⋆ R) m ∧
    Q (if vx.isExactZero then 1#64 else 0#64, ()) m

/-- Deterministic exact `arb_is_positive(pool, x) -> {0, 1}` (`1` iff `0 < mid - rad`). -/
def arbIsPositiveFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    Q (if vx.isStrictlyPos then 1#64 else 0#64, ()) m

/-- Deterministic exact `arb_is_negative(pool, x) -> {0, 1}` (`1` iff `mid + rad < 0`). -/
def arbIsNegativeFullSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    Q (if vx.isStrictlyNeg then 1#64 else 0#64, ()) m

/-- `arb_set(res, x)` (disjoint mode). -/
def arbSetDisjSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ m', (ArbAt st resPtr vx ⋆ ArbAt st xPtr vx ⋆ R) m' → Q () m'

/-- `arb_set(res, res)` (in-place mode). -/
def arbSetInplaceSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    resPtr = xPtr ∧ st.Wf ∧ (ArbAt st resPtr vx ⋆ R) m ∧
    ∀ m', (ArbAt st resPtr vx ⋆ R) m' → Q () m'

/-- Aliasing-safe `arb_set(res, x)`. -/
def arbSetSpec : Spec [i64, i64] [] :=
  arbSetDisjSpec.or arbSetInplaceSpec

/-- Unbudgeted `arb_set_si(pool, res, v) -> {0, 1}`. -/
def arbSetSiSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr (.ball (RatBall.point (v.toInt : Rat))) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted `arb_set_fmpq(ctx, res, q, prec) -> {0, 1}` preserving `poolPtr`. -/
def arbSetFmpqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (q : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres.contains (CReal.ofRat q) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted `arb_neg(pool, res, x) -> {0, 1}` (disjoint mode, exact ball negation). -/
def arbNegDisjSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (vres = vx.neg ∧ ∀ r : CReal, vx.contains r → vres.contains (-r)) →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr vres ⋆ ArbAt st' xPtr vx ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆ ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted `arb_neg(pool, res, res) -> {0, 1}` (in-place mode, exact ball negation). -/
def arbNegInplaceSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    resPtr = xPtr ∧ st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st resPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (vres = vx.neg ∧ ∀ r : CReal, vx.contains r → vres.contains (-r)) →
        (BiPool.At poolPtr st' ⋆ ArbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ ArbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe unbudgeted `arb_neg(pool, res, x) -> {0, 1}`. -/
def arbNegSpec : Spec [i64, i64, i64] [i64] :=
  arbNegDisjSpec.or arbNegInplaceSpec

/-- `arb_overlaps(ctx, x, y) -> {0, 1}` (disjoint mode, preserving `poolPtr`). -/
def arbOverlapsDisjSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
    (R : Mem 64 → Prop),
    st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ r : CReal, ¬ (vx.contains r ∧ vy.contains r)) →
      (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆
        ArbAt st' yPtr vy ⋆ R) m' → Q (rc, ()) m'

/-- `arb_overlaps(ctx, x, x) -> {0, 1}` (aliased-args mode, preserving `poolPtr`). -/
def arbOverlapsEqSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
    (R : Mem 64 → Prop),
    xPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ r : CReal, ¬ vx.contains r) →
      (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆ R) m' → Q (rc, ()) m'

/-- Aliasing-safe `arb_overlaps(ctx, x, y) -> {0, 1}`. -/
def arbOverlapsSpec : Spec [i64, i64, i64] [i64] :=
  arbOverlapsDisjSpec.or arbOverlapsEqSpec

/-- `arb_mul_2exp_si(res, x, e)` (disjoint mode). -/
def arbMul2ExpSiDisjSpec : Spec [i64, i64, i64] [] := fun (resPtr, xPtr, e, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ (vres : ArbVal) (m' : Mem 64),
      (∀ r : CReal, vx.contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) →
      (ArbAt st resPtr vres ⋆ ArbAt st xPtr vx ⋆ R) m' → Q () m'

/-- `arb_mul_2exp_si(res, res, e)` (in-place mode). -/
def arbMul2ExpSiInplaceSpec : Spec [i64, i64, i64] [] := fun (resPtr, xPtr, e, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    resPtr = xPtr ∧ st.Wf ∧ (ArbAt st resPtr vx ⋆ R) m ∧
    ∀ (vres : ArbVal) (m' : Mem 64),
      (∀ r : CReal, vx.contains r → vres.contains (r * CReal.ofRat (dyadicVal 1 e.toInt))) →
      (ArbAt st resPtr vres ⋆ R) m' → Q () m'

/-- Aliasing-safe `arb_mul_2exp_si(res, x, e)`. -/
def arbMul2ExpSiSpec : Spec [i64, i64, i64] [] :=
  arbMul2ExpSiDisjSpec.or arbMul2ExpSiInplaceSpec

/-- Generic `AcbCtxPtrs`-preserving unary `arb` contract (disjoint mode). -/
def arbUnaryDisjSpec (P : CReal → Prop) (f : CReal → CReal) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → P r → vres.contains (f r)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving unary `arb` contract (in-place mode `res = x`). -/
def arbUnaryInplaceSpec (P : CReal → Prop) (f : CReal → CReal) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st resPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → P r → vres.contains (f r)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Aliasing-safe unary `arb` contract (`disj.or inplace`). -/
def arbUnaryFullSpec (P : CReal → Prop) (f : CReal → CReal) :
    Spec [i64, i64, i64, i64] [i64] :=
  (arbUnaryDisjSpec P f).or (arbUnaryInplaceSpec P f)

/-- Generic `AcbCtxPtrs`-preserving binary `arb` contract (disjoint mode). -/
def arbBinaryDisjSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `arb` contract (`res = x`, distinct `y`). -/
def arbBinaryInplaceLSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st resPtr vx ⋆
        ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `arb` contract (`res = y`, distinct `x`). -/
def arbBinaryInplaceRSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : ArbVal)
      (R : Mem 64 → Prop),
      resPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st xPtr vx ⋆
        ArbAt st resPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆
            ArbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' xPtr vx ⋆
            ArbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `arb` contract (`x = y`, distinct `res`). -/
def arbBinaryEqArgsSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      xPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vx.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `arb` contract (`res = x = y`). -/
def arbBinarySqSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ resPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st resPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vx.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Combined 5-mode aliasing-safe binary `arb` contract. -/
def arbBinaryFullSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  (arbBinaryDisjSpec P f).or
    ((arbBinaryInplaceLSpec P f).or
      ((arbBinaryInplaceRSpec P f).or
        ((arbBinaryEqArgsSpec P f).or (arbBinarySqSpec P f))))

def arbSetRoundSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (fun _ => True) id

def arbAddFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· + ·)

def arbSubFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· - ·)

def arbMulFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryFullSpec (fun _ _ => True) (· * ·)

def arbSqrSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryDisjSpec (fun _ => True) (fun r => r * r)

def arbDivFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  (arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)).or
    (arbBinaryInplaceLSpec (fun _ ry => ry ≠ 0) (· / ·))

def arbInvSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (fun r => r ≠ 0) (fun r => 1 / r)

def arbSqrtFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnaryFullSpec (fun r => 0 ≤ r) cSqrt

def arbHypotSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinaryDisjSpec (fun _ _ => True) (fun rx ry => cSqrt (rx * rx + ry * ry))

def arbAtanFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 27 ∧
    arbUnaryFullSpec (fun _ => True) cAtan (ctxPtr, resPtr, xPtr, prec, ()) m Q X

def arbExpFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 28 ∧
    arbUnaryFullSpec (fun _ => True) cExp (ctxPtr, resPtr, xPtr, prec, ()) m Q X

def arbLogFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 26 ∧
    arbUnaryFullSpec (fun r => (0 : CReal) < r) cLog (ctxPtr, resPtr, xPtr, prec, ()) m Q X

/-- `arb_const_pi(ctx, res, prec) -> {0, 1}` preserving `poolPtr` (`prec ≤ 2^27`). -/
def arbConstPiFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, prec, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ prec.toNat ≤ 2 ^ 27 ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧
    scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vres.contains cPi →
        (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')

/-- `arb_sin_cos(ctx, s, c, x, prec)` with both `s, c` non-NULL and disjoint from `x`. -/
def arbSinCosBothSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ cPtr ≠ 0#64 ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbSlot cPtr ⋆
        ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vs.contains (cSin rx) ∧ vc.contains (cCos rx)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' sPtr vs ⋆ ArbAt st' cPtr vc ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbSlot cPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_sin_cos(ctx, s, NULL, x, prec)` (disjoint sine-only mode). -/
def arbSinOnlyDisjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ cPtr = 0#64 ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vs : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vs.contains (cSin rx)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' sPtr vs ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot sPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_sin_cos(ctx, x, NULL, x, prec)` (in-place sine-only mode). -/
def arbSinOnlyInplaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      sPtr ≠ 0#64 ∧ cPtr = 0#64 ∧ sPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st sPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vs : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vs.contains (cSin rx)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' sPtr vs ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot sPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- `arb_sin_cos(ctx, NULL, c, x, prec)` (disjoint cosine-only mode). -/
def arbCosOnlyDisjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      sPtr = 0#64 ∧ cPtr ≠ 0#64 ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot cPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vc.contains (cCos rx)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' cPtr vc ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot cPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_sin_cos(ctx, NULL, x, x, prec)` (in-place cosine-only mode). -/
def arbCosOnlyInplaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      sPtr = 0#64 ∧ cPtr ≠ 0#64 ∧ cPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbAt st cPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vc.contains (cCos rx)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' cPtr vc ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot cPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Combined 5-mode contract for `arb_sin_cos(ctx, s_out, c_out, x, prec)` (`prec ≤ 2^28`). -/
def arbSinCosFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 28 ∧
    (arbSinCosBothSpec.or
      (arbSinOnlyDisjSpec.or
        (arbSinOnlyInplaceSpec.or
          (arbCosOnlyDisjSpec.or arbCosOnlyInplaceSpec))))
      (ctxPtr, sPtr, cPtr, xPtr, prec, ()) m Q X

/-- `arb_atanh(ctx, res, x, prec) -> {0, 1}` (`prec ≤ 2^25`) with finite-output domain soundness
(`vres.isFinite = true → ∀ r ∈ vx, -1 < r ∧ r < 1`, needed by `acb_atanh` real fast path). -/
def arbAtanhFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ prec.toNat ≤ 2 ^ 25 ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧
      scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → -(1 : CReal) < r → r < 1 → vres.contains (cAtanh r)) →
          (vres.isFinite = true → ∀ r : CReal, vx.contains r → -(1 : CReal) < r ∧ r < 1) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

end AcbArbDeps

/-! ## 3. Core & Predicate `acb_*` Contracts (`1`–`16`) -/

/-- `acb_is_finite(z) -> {0, 1}`: returns `1` iff both real and imag are finite. -/
def acbIsFiniteFullSpec : Spec [i64] [i64] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbAt st zPtr vz ⋆ R) m ∧
    Q (if vz.isFinite then 1#64 else 0#64, ()) m

/-- `acb_zero(z)`: sets `*z = ([0 ± 0], [0 ± 0])`. -/
def acbZeroFullSpec : Spec [i64] [] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot zPtr ⋆ R) m ∧
    ∀ m', (AcbAt st zPtr (.ball (RatBall.point 0), .ball (RatBall.point 0)) ⋆ R) m' → Q () m'

/-- `acb_one(z)`: sets `*z = ([1 ± 0], [0 ± 0])`. -/
def acbOneFullSpec : Spec [i64] [] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot zPtr ⋆ R) m ∧
    ∀ m', (AcbAt st zPtr (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆ R) m' → Q () m'

/-- `acb_onei(z)`: sets `*z = ([0 ± 0], [1 ± 0])`. -/
def acbOneiFullSpec : Spec [i64] [] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot zPtr ⋆ R) m ∧
    ∀ m', (AcbAt st zPtr (.ball (RatBall.point 0), .ball (RatBall.point 1)) ⋆ R) m' → Q () m'

/-- `acb_indeterminate(z)`: sets `*z = (indet, indet)`. -/
def acbIndeterminateFullSpec : Spec [i64] [] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot zPtr ⋆ R) m ∧
    ∀ m', (AcbAt st zPtr (.indet, .indet) ⋆ R) m' → Q () m'

/-- `acb_set(res, z)` (disjoint mode). -/
def acbSetDisjSpec : Spec [i64, i64] [] := fun (resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
    ∀ m', (AcbAt st resPtr vz ⋆ AcbAt st zPtr vz ⋆ R) m' → Q () m'

/-- `acb_set(res, res)` (in-place mode). -/
def acbSetInplaceSpec : Spec [i64, i64] [] := fun (resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    resPtr = zPtr ∧ st.Wf ∧ (AcbAt st resPtr vz ⋆ R) m ∧
    ∀ m', (AcbAt st resPtr vz ⋆ R) m' → Q () m'

/-- Aliasing-safe `acb_set(res, z)`. -/
def acbSetFullSpec : Spec [i64, i64] [] :=
  acbSetDisjSpec.or acbSetInplaceSpec

/-- `acb_set_arb(res, x)`: sets `*res = (*x, [0 ± 0])`. -/
def acbSetArbFullSpec : Spec [i64, i64] [] := fun (resPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ m', (AcbAt st resPtr (vx, .ball (RatBall.point 0)) ⋆ ArbAt st xPtr vx ⋆ R) m' → Q () m'

/-- `acb_set_si(pool, res, v) -> {0, 1}`: sets `*res = ([v ± 0], [0 ± 0])`. -/
def acbSetSiFullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At poolPtr st' ⋆
          AcbAt st' resPtr (.ball (RatBall.point (v.toInt : Rat)), .ball (RatBall.point 0)) ⋆
          R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_set_fmpq(ctx, res, q, prec) -> {0, 1}`: certified real-embedded enclosure of `q`. -/
def acbSetFmpqFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, qPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (q : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        BigRat.AtRat st qPtr q ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vres.contains (CReal.ofRat q, 0) → vres.isReal = true →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            BigRat.AtRat st' qPtr q ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving unary `acb` contract (disjoint mode). -/
def acbUnaryDisjFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → P w → vres.contains (f w)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving unary `acb` contract (in-place mode `res = z`). -/
def acbUnaryInplaceFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vz : AcbVal)
      (R : Mem 64 → Prop),
      resPtr = zPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st resPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → P w → vres.contains (f w)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Aliasing-safe unary `acb` contract (`disj.or inplace`). -/
def acbUnaryFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  (acbUnaryDisjFullSpec P f).or (acbUnaryInplaceFullSpec P f)

/-- `acb_set_round(ctx, res, z, prec) -> {0, 1}` (aliasing-safe). -/
def acbSetRoundFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnaryFullSpec (fun _ => True) id

/-- `acb_neg(pool, res, z) -> {0, 1}` (disjoint mode, exact negated ball output). -/
def acbNegDisjSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vres = (vz.1.neg, vz.2.neg) →
        (∀ w : CComplex, vz.contains w → vres.contains (-w.1, -w.2)) →
        (BiPool.At poolPtr st' ⋆ AcbAt st' resPtr vres ⋆ AcbAt st' zPtr vz ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ AcbSlot resPtr ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_neg(pool, res, res) -> {0, 1}` (in-place mode, exact negated ball output). -/
def acbNegInplaceSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    resPtr = zPtr ∧ st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbAt st resPtr vz ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vres = (vz.1.neg, vz.2.neg) →
        (∀ w : CComplex, vz.contains w → vres.contains (-w.1, -w.2)) →
        (BiPool.At poolPtr st' ⋆ AcbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe `acb_neg(pool, res, z) -> {0, 1}`. -/
def acbNegFullSpec : Spec [i64, i64, i64] [i64] :=
  acbNegDisjSpec.or acbNegInplaceSpec

/-- `acb_conj(pool, res, z) -> {0, 1}` (disjoint mode, exact conjugated ball output). -/
def acbConjDisjSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vres = (vz.1, vz.2.neg) →
        (∀ w : CComplex, vz.contains w → vres.contains (CComplex.cConj w)) →
        (BiPool.At poolPtr st' ⋆ AcbAt st' resPtr vres ⋆ AcbAt st' zPtr vz ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ AcbSlot resPtr ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_conj(pool, res, res) -> {0, 1}` (in-place mode, exact conjugated ball output). -/
def acbConjInplaceSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, resPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    resPtr = zPtr ∧ st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbAt st resPtr vz ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vres = (vz.1, vz.2.neg) →
        (∀ w : CComplex, vz.contains w → vres.contains (CComplex.cConj w)) →
        (BiPool.At poolPtr st' ⋆ AcbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At poolPtr st' ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe `acb_conj(pool, res, z) -> {0, 1}`. -/
def acbConjFullSpec : Spec [i64, i64, i64] [i64] :=
  acbConjDisjSpec.or acbConjInplaceSpec

/-- `acb_contains_zero(pool, z) -> {0, 1}` (reuses `Spec/Arb.lean`'s `acbContainsZeroSpec`). -/
abbrev acbContainsZeroFullSpec : Spec [i64, i64] [i64] := acbContainsZeroSpec

/-- `acb_is_zero(z) -> {0, 1}`: returns `1` iff `vz = ([0 ± 0], [0 ± 0])`. -/
def acbIsZeroFullSpec : Spec [i64] [i64] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbAt st zPtr vz ⋆ R) m ∧
    Q (if vz.isExactZero then 1#64 else 0#64, ()) m

/-- `acb_overlaps(ctx, x, y) -> {0, 1}` (disjoint mode). -/
def acbOverlapsDisjSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
    (R : Mem 64 → Prop),
    st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ w : CComplex, ¬ (vx.contains w ∧ vy.contains w)) →
      (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vx ⋆
        AcbAt st' yPtr vy ⋆ R) m' → Q (rc, ()) m'

/-- `acb_overlaps(ctx, x, x) -> {0, 1}` (aliased-args mode). -/
def acbOverlapsEqSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : AcbVal)
    (R : Mem 64 → Prop),
    xPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st xPtr vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 0#64 → ∀ w : CComplex, ¬ vx.contains w) →
      (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vx ⋆ R) m' → Q (rc, ()) m'

/-- Aliasing-safe `acb_overlaps(ctx, x, y) -> {0, 1}`. -/
def acbOverlapsFullSpec : Spec [i64, i64, i64] [i64] :=
  acbOverlapsDisjSpec.or acbOverlapsEqSpec

/-- `acb_is_real(z) -> {0, 1}`: returns `1` iff `z.imag = [0 ± 0]`. -/
def acbIsRealFullSpec : Spec [i64] [i64] := fun (zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbAt st zPtr vz ⋆ R) m ∧
    Q (if vz.isReal then 1#64 else 0#64, ()) m

/-! ## 4. Complex Ball Arithmetic Contracts (`17`–`23`) -/

/-- Generic `AcbCtxPtrs`-preserving binary `acb` contract (disjoint mode). -/
def acbBinaryDisjFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vy.contains v → P u v → vres.contains (f u v)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `acb` contract (`res = x`, distinct `y`). -/
def acbBinaryInplaceLFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st resPtr vx ⋆
        AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vy.contains v → P u v → vres.contains (f u v)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `acb` contract (`res = y`, distinct `x`). -/
def acbBinaryInplaceRFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx vy : AcbVal)
      (R : Mem 64 → Prop),
      resPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st xPtr vx ⋆
        AcbAt st resPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vy.contains v → P u v → vres.contains (f u v)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vx ⋆
            AcbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' xPtr vx ⋆
            AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `acb` contract (`x = y`, distinct `res`). -/
def acbBinaryEqArgsFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : AcbVal)
      (R : Mem 64 → Prop),
      xPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆ AcbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vx.contains v → P u v → vres.contains (f u v)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Generic `AcbCtxPtrs`-preserving binary `acb` contract (`res = x = y`). -/
def acbBinarySqFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : AcbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ resPtr = yPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧
      0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st resPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vx.contains v → P u v → vres.contains (f u v)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Combined 5-mode aliasing-safe binary `acb` contract. -/
def acbBinaryFullSpec (P : CComplex → CComplex → Prop)
    (f : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64, i64] [i64] :=
  (acbBinaryDisjFullSpec P f).or
    ((acbBinaryInplaceLFullSpec P f).or
      ((acbBinaryInplaceRFullSpec P f).or
        ((acbBinaryEqArgsFullSpec P f).or (acbBinarySqFullSpec P f))))

def acbAddFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinaryFullSpec (fun _ _ => True) CComplex.cAdd

def acbSubFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinaryFullSpec (fun _ _ => True) CComplex.cSub

def acbMulFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinaryFullSpec (fun _ _ => True) CComplex.cMul

/-- `acb_mul_arb(ctx, res, x, c, prec) -> {0, 1}` (disjoint mode). -/
def acbMulArbDisjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, cPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : AcbVal) (vc : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ ArbAt st cPtr vc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ (u : CComplex) (r : CReal), vx.contains u → vc.contains r →
            vres.contains (u.1 * r, u.2 * r)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ ArbAt st' cPtr vc ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_mul_arb(ctx, res, res, c, prec) -> {0, 1}` (in-place `res = x` mode). -/
def acbMulArbInplaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, cPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vx : AcbVal) (vc : ArbVal)
      (R : Mem 64 → Prop),
      resPtr = xPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st resPtr vx ⋆
        ArbAt st cPtr vc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ (u : CComplex) (r : CReal), vx.contains u → vc.contains r →
            vres.contains (u.1 * r, u.2 * r)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            ArbAt st' cPtr vc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            ArbAt st' cPtr vc ⋆ R) m' → Q (0#64, ()) m')

/-- Aliasing-safe `acb_mul_arb(ctx, res, x, c, prec) -> {0, 1}`. -/
def acbMulArbFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbMulArbDisjSpec.or acbMulArbInplaceSpec

def acbInvFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnaryFullSpec (fun w => w ≠ (0, 0)) cComplexInv

def acbDivFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinaryFullSpec (fun _ v => v ≠ (0, 0)) cComplexDiv

/-- `acb_pow_ui(ctx, res, z, e, prec) -> {0, 1}` (disjoint mode). -/
def acbPowUiDisjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, e, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (cComplexPow w e.toNat)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_pow_ui(ctx, res, res, e, prec) -> {0, 1}` (in-place mode). -/
def acbPowUiInplaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, e, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vz : AcbVal)
      (R : Mem 64 → Prop),
      resPtr = zPtr ∧ st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ AcbAt st resPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (cComplexPow w e.toNat)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆ R) m' →
            Q (0#64, ()) m')

/-- Aliasing-safe `acb_pow_ui(ctx, res, z, e, prec) -> {0, 1}`. -/
def acbPowUiFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbPowUiDisjSpec.or acbPowUiInplaceSpec

/-! ## 5. Modulus, Argument, & Principal Elementary Transcendentals (`24`–`32`) -/

/-- Generic `AcbCtxPtrs`-preserving `acb -> arb` unary contract (`acb_abs`, `acb_arg`). -/
def acbToArbUnaryFullSpec (f : CComplex → CReal) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → vres.contains (f w)) →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (AcbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

def acbAbsFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbToArbUnaryFullSpec cComplexAbs

def acbArgFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 26 ∧ acbToArbUnaryFullSpec cComplexArg (ctxPtr, resPtr, zPtr, prec, ()) m Q X

def acbSqrtFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnaryFullSpec (fun _ => True) cComplexSqrt

def acbExpFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 27 ∧
    acbUnaryFullSpec (fun _ => True) cComplexExp (ctxPtr, resPtr, zPtr, prec, ()) m Q X

def acbLogFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 25 ∧
    acbUnaryFullSpec (fun w => w ≠ (0, 0)) cComplexLog (ctxPtr, resPtr, zPtr, prec, ()) m Q X

/-- Generic `AcbCtxPtrs`-preserving unary `acb` contract with non-NULL `resPtr`
(required for `acb_sin` / `acb_cos`, which pass `&res->real` to NULL-checked `arb_sin_cos`). -/
def acbUnaryNzDisjFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    resPtr ≠ 0#64 ∧ acbUnaryDisjFullSpec P f (ctxPtr, resPtr, zPtr, prec, ()) m Q X

/-- In-place variant of `acbUnaryNzDisjFullSpec`. -/
def acbUnaryNzInplaceFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    resPtr ≠ 0#64 ∧ acbUnaryInplaceFullSpec P f (ctxPtr, resPtr, zPtr, prec, ()) m Q X

/-- Aliasing-safe unary `acb` contract with `resPtr ≠ 0#64` (`disj.or inplace`). -/
def acbUnaryNzFullSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  (acbUnaryNzDisjFullSpec P f).or (acbUnaryNzInplaceFullSpec P f)

def acbSinFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 27 ∧
    acbUnaryNzFullSpec (fun _ => True) cComplexSin (ctxPtr, resPtr, zPtr, prec, ()) m Q X

def acbCosFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 27 ∧
    acbUnaryNzFullSpec (fun _ => True) cComplexCos (ctxPtr, resPtr, zPtr, prec, ()) m Q X

def acbAtanFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 24 ∧
    acbUnaryFullSpec (fun w => w ≠ (0, 1) ∧ w ≠ (0, -1)) cComplexAtan
      (ctxPtr, resPtr, zPtr, prec, ()) m Q X

def acbAtanhFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, prec, ()) m Q X =>
    prec.toNat ≤ 2 ^ 24 ∧
    acbUnaryFullSpec (fun w => w ≠ (1, 0) ∧ w ≠ (-1, 0)) cComplexAtanh
      (ctxPtr, resPtr, zPtr, prec, ()) m Q X

/-! ## 6. Closed 32-Row `flintAcbFullSpecs` Table & Capability Accessors -/

/-- Exact 32-function `SpecEntry` table aligned 1-to-1 with `flintAcb_fns` order verbatim. -/
def flintAcbFullSpecs : List SpecEntry :=
  [ ⟨"acb_is_finite", [i64], [i64], acbIsFiniteFullSpec, false⟩
  , ⟨"acb_zero", [i64], [], acbZeroFullSpec, false⟩
  , ⟨"acb_one", [i64], [], acbOneFullSpec, false⟩
  , ⟨"acb_onei", [i64], [], acbOneiFullSpec, false⟩
  , ⟨"acb_indeterminate", [i64], [], acbIndeterminateFullSpec, false⟩
  , ⟨"acb_set", [i64, i64], [], acbSetFullSpec, false⟩
  , ⟨"acb_set_arb", [i64, i64], [], acbSetArbFullSpec, false⟩
  , ⟨"acb_set_si", [i64, i64, i64], [i64], acbSetSiFullSpec, false⟩
  , ⟨"acb_set_fmpq", [i64, i64, i64, i64], [i64], acbSetFmpqFullSpec, false⟩
  , ⟨"acb_set_round", [i64, i64, i64, i64], [i64], acbSetRoundFullSpec, false⟩
  , ⟨"acb_neg", [i64, i64, i64], [i64], acbNegFullSpec, false⟩
  , ⟨"acb_conj", [i64, i64, i64], [i64], acbConjFullSpec, false⟩
  , ⟨"acb_contains_zero", [i64, i64], [i64], acbContainsZeroFullSpec, false⟩
  , ⟨"acb_is_zero", [i64], [i64], acbIsZeroFullSpec, false⟩
  , ⟨"acb_overlaps", [i64, i64, i64], [i64], acbOverlapsFullSpec, false⟩
  , ⟨"acb_is_real", [i64], [i64], acbIsRealFullSpec, false⟩
  , ⟨"acb_add", [i64, i64, i64, i64, i64], [i64], acbAddFullSpec, false⟩
  , ⟨"acb_sub", [i64, i64, i64, i64, i64], [i64], acbSubFullSpec, false⟩
  , ⟨"acb_mul", [i64, i64, i64, i64, i64], [i64], acbMulFullSpec, false⟩
  , ⟨"acb_mul_arb", [i64, i64, i64, i64, i64], [i64], acbMulArbFullSpec, false⟩
  , ⟨"acb_inv", [i64, i64, i64, i64], [i64], acbInvFullSpec, false⟩
  , ⟨"acb_div", [i64, i64, i64, i64, i64], [i64], acbDivFullSpec, false⟩
  , ⟨"acb_pow_ui", [i64, i64, i64, i64, i64], [i64], acbPowUiFullSpec, false⟩
  , ⟨"acb_abs", [i64, i64, i64, i64], [i64], acbAbsFullSpec, false⟩
  , ⟨"acb_arg", [i64, i64, i64, i64], [i64], acbArgFullSpec, false⟩
  , ⟨"acb_sqrt", [i64, i64, i64, i64], [i64], acbSqrtFullSpec, false⟩
  , ⟨"acb_exp", [i64, i64, i64, i64], [i64], acbExpFullSpec, false⟩
  , ⟨"acb_log", [i64, i64, i64, i64], [i64], acbLogFullSpec, false⟩
  , ⟨"acb_sin", [i64, i64, i64, i64], [i64], acbSinFullSpec, false⟩
  , ⟨"acb_cos", [i64, i64, i64, i64], [i64], acbCosFullSpec, false⟩
  , ⟨"acb_atan", [i64, i64, i64, i64], [i64], acbAtanFullSpec, false⟩
  , ⟨"acb_atanh", [i64, i64, i64, i64], [i64], acbAtanhFullSpec, false⟩
  ]

end

public section

private theorem has_of_mem_acb {Γ : Env} (h : Γ.Sat flintAcbFullSpecs)
    {name : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨name, as, rs, S, false⟩ ∈ flintAcbFullSpecs) : Γ.Has name S :=
  h.has_of_noExit_false he rfl

theorem has_acb_is_finite {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_is_finite" acbIsFiniteFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_zero {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_zero" acbZeroFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_one {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_one" acbOneFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_onei {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_onei" acbOneiFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_indeterminate {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_indeterminate" acbIndeterminateFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_set {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set" acbSetFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_set_disj {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set" acbSetDisjSpec :=
  (has_acb_set h).of_le Spec.le_or_left

theorem has_acb_set_inplace {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set" acbSetInplaceSpec :=
  (has_acb_set h).of_le Spec.le_or_right

theorem has_acb_set_arb {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set_arb" acbSetArbFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_set_si {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set_si" acbSetSiFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_set_fmpq {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_set_round {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_set_round" acbSetRoundFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_neg {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_neg" acbNegFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_conj {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_conj" acbConjFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_contains_zero {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_contains_zero" acbContainsZeroFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_is_zero {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_is_zero" acbIsZeroFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_overlaps {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_overlaps" acbOverlapsFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_is_real {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_is_real" acbIsRealFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_add {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_add" acbAddFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_sub {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_sub" acbSubFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_mul {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_mul" acbMulFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_mul_arb {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_mul_arb" acbMulArbFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_inv {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_inv" acbInvFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_div {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_div" acbDivFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_pow_ui {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_pow_ui" acbPowUiFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_abs {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_abs" acbAbsFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_arg {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_arg" acbArgFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_sqrt {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_sqrt" acbSqrtFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_exp {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_exp" acbExpFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_log {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_log" acbLogFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_sin {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_sin" acbSinFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_cos {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_cos" acbCosFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_atan {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_atan" acbAtanFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

theorem has_acb_atanh {Γ : Env} (h : Γ.Sat flintAcbFullSpecs) :
    Γ.Has "acb_atanh" acbAtanhFullSpec :=
  has_of_mem_acb h (by simp [flintAcbFullSpecs])

end

end LeanQbe.T.Examples.Flint.Spec
