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
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.Ca
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull

/-!
# Full FrameCalc WP Specifications for All 15 FLINT `qqbar_roots` Functions
(`Spec/QqbarRootsFull.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`/`ar.Wf`-only) separation-logic
contracts for all `15` functions in `Flint/Src/QqbarRoots.lean` in exact `flintQqbarRoots_fns`
order, extending `Spec/Qqbar.lean` and `Spec/QqbarFull.lean` without modifying them:
* Pure mathematical predicates: `cRealAbs`, `ZPolySimpleRoots`, `IsCauchyBound`, `IsSturmChain`,
  `zPolySgnRat`, `sturmVarList`, `RealRootCert`, `ComplexRootsCert`, `RootOrderSound`.
* Optional-NULL & array heap predicates (`QqbarHdrSlotsAt`, `QqbarAnySlot`, `OptQqbar*`,
  `OptQqbarIsoInterval*`, `FmpzPolyHdrSlotsAt`, `FmpzPolyArrayCapAt`, `AcbSlotsAt`, `AcbArrayAt`,
  `BigRatBin*`).
* `QqbarRootsDeps`: minimal strengthened upstream specs (`bi_from_i64` inline no-OOM, unbudgeted
  aliasing-safe `br_{from_i64,add,sub,mul}`, and `WithDom (FmpzPolyAtCap ...)` for
  `fmpz_poly_evaluate_fmpq`).
* Full `15`-row `flintQqbarRootsFullSpecs` table and `has_qqbar_*` capability accessors.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Mathematical Root-Isolation & Sturm Predicates -/

/-- Exact absolute value `|x|` on `CReal`. -/
noncomputable def cRealAbs (x : CReal) : CReal :=
  haveI := Classical.propDecidable
  if 0 ≤ x then x else -x

/-- Exact sign `(-1, 0, +1)` of `evalZPoly P x`. -/
def zPolySgnRat (P : FmpzPoly) (x : Rat) : Int :=
  let v := evalZPoly P x
  if v < 0 then -1 else if 0 < v then 1 else 0

/-- Sign-variation counter across a list of signs `{-1, 0, 1}` given prior nonzero sign `last`. -/
def sturmVarAux (last : Int) : List Int → Nat
  | [] => 0
  | s :: rest =>
    if s = 0 then sturmVarAux last rest
    else (if last ≠ 0 ∧ s ≠ last then 1 else 0) + sturmVarAux s rest

/-- Sturm sign variation count `V(x)` of polynomial chain `S` at rational `x`. -/
def sturmVarList (S : List FmpzPoly) (x : Rat) : Nat :=
  sturmVarAux 0 (S.map fun P => zPolySgnRat P x)

/-- Simple-root (squarefree) property: `P` and `P'` share no complex root. -/
def ZPolySimpleRoots (P : FmpzPoly) : Prop :=
  ∀ z : CComplex, evalZPolyC P z = (0, 0) → evalZPolyC (zPolyDeriv P) z ≠ (0, 0)

/-- Strict Cauchy real-root bound: `0 < B` and every real root of `P` lies in `(-B, B)`. -/
def IsCauchyBound (P : FmpzPoly) (B : Int) : Prop :=
  0 < B ∧
  ∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) →
    CReal.ofRat ((-B : Int) : Rat) < r ∧ r < CReal.ofRat (B : Rat)

/-- Valid Sturm polynomial chain `S = [s_0, ..., s_{m-1}]` for `P`:
`s_0 = P`, `s_1 = P'`, every `s_k` is normalized and nonzero, consecutive triples satisfy
`s_k = Q * s_{k+1} - c * s_{k+2}` (`c > 0`), and termination guarantees either `s_{m-1}` is
a nonzero constant or `s_{m-1} ∣ s_{m-2}` in `Q[x]`. -/
def IsSturmChain (S : List FmpzPoly) (P : FmpzPoly) : Prop :=
  2 ≤ S.length ∧
  S[0]? = some P ∧
  S[1]? = some (zPolyDeriv P) ∧
  (∀ s ∈ S, zPolyIsNormal s ∧ s ≠ []) ∧
  (∀ (k : Nat) (hk : k + 2 < S.length),
    ∃ (Q : FmpqPoly) (c : Rat), 0 < c ∧
      qPolyOfZPoly (S[k]'(by omega)) 1 =
        qPolySub (qPolyMul Q (qPolyOfZPoly (S[k + 1]'(by omega)) 1))
          (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1))) ∧
  (∀ (hLast : S.length - 1 < S.length) (hPrev : S.length - 2 < S.length),
    (S[S.length - 1]'hLast).length = 1 ∨
    qPolyDivides (qPolyOfZPoly (S[S.length - 1]'hLast) 1)
      (qPolyOfZPoly (S[S.length - 2]'hPrev) 1))

/-- Sound root-order comparison relation for `qqbar_cmp_root_order`. -/
def RootOrderSound (rc : BitVec 64) (zx zy : CComplex) : Prop :=
  (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) ∧
  (rc = BitVec.ofInt 64 (-1) →
    zx.2 = 0 ∨ zy.1 < zx.1 ∨ cRealAbs zx.2 < cRealAbs zy.2 ∨ zy.2 < zx.2) ∧
  (rc = 1#64 →
    zy.2 = 0 ∨ zx.1 < zy.1 ∨ cRealAbs zy.2 < cRealAbs zx.2 ∨ zx.2 < zy.2)

/-- Full certified real-root isolation postcondition for `qqbar_roots_fmpq_poly_real_cert`:
* `Psf` is a squarefree integer part of `P` with exact same roots (`evalZPolyC Psf z = 0 ↔
  evalQPolyC P z = 0`),
* `ivals` and `roots` have equal length `cnt ≤ deg P`,
* every `(lo_i, hi_i)` satisfies `lo_i < hi_i`, exact IVT sign change
  `evalZPoly Psf lo_i * evalZPoly Psf hi_i < 0`, contains the unique real root `r_i` of `P` in
  `[lo_i, hi_i]`,
* intervals are strictly ascending and pairwise disjoint (`i < j → hi_i < lo_j`, implying pairwise
  distinct roots), and
* every real root of `P` appears in `roots`. -/
def RealRootCert (P : FmpqPoly) (ivals : List (Rat × Rat))
    (roots : List (FmpzPoly × CComplex)) : Prop :=
  ∃ Psf : FmpzPoly,
    Psf ≠ [] ∧ zPolyIsNormal Psf ∧ Psf.length ≤ P.length ∧ ZPolySimpleRoots Psf ∧
    (∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0)) ∧
    ivals.length = roots.length ∧
    roots.length ≤ P.length - 1 ∧
    (∀ (i : Nat) (hr : i < roots.length) (hi : i < ivals.length),
      let iv := ivals[i]'hi
      let z := (roots[i]'hr).2
      iv.1 < iv.2 ∧
      evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      evalQPolyC P z = (0, 0) ∧
      z.2 = 0 ∧
      CReal.ofRat iv.1 < z.1 ∧ z.1 < CReal.ofRat iv.2 ∧
      (∀ r : CReal, CReal.ofRat iv.1 ≤ r → r ≤ CReal.ofRat iv.2 →
        evalQPolyC P (r, 0) = (0, 0) → r = z.1)) ∧
    (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1) ∧
    (∀ (i j : Nat) (hi : i < roots.length) (hj : j < roots.length),
      i ≠ j → (roots[i]'hi).2 ≠ (roots[j]'hj).2) ∧
    (∀ r : CReal, evalQPolyC P (r, 0) = (0, 0) →
      ∃ (i : Nat) (hi : i < roots.length), (roots[i]'hi).2 = (r, 0))

/-- Full certified all-roots postcondition for `qqbar_roots_fmpq_poly`:
pairwise-distinct certified complex roots of `P` exhausting all complex roots of `P`. -/
def ComplexRootsCert (P : FmpqPoly) (roots : List (FmpzPoly × CComplex)) : Prop :=
  roots.length ≤ P.length - 1 ∧
  (∀ r ∈ roots, evalQPolyC P r.2 = (0, 0)) ∧
  (∀ (i j : Nat) (hi : i < roots.length) (hj : j < roots.length),
    i ≠ j → (roots[i]'hi).2 ≠ (roots[j]'hj).2) ∧
  (∀ z : CComplex, evalQPolyC P z = (0, 0) →
    ∃ (i : Nat) (hi : i < roots.length), (roots[i]'hi).2 = z)

/-! ## 2. Array, Optional-NULL, & Aliasing-Safe `BigRat` Heap Predicates -/

/-- Writable 32-byte `QqbarIsoInterval` slot (`lo@0, hi@16`). -/
def QqbarIsoIntervalSlot (p : BitVec 64) : Mem 64 → Prop :=
  BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)

/-- General writable 104-byte `qqbar_t` slot covering both initialized `QqbarSlot` and raw
uninitialized `QqbarHdrSlot` (used in failure postconditions after partial initialization). -/
def QqbarAnySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => QqbarSlot p m ∨ QqbarHdrSlot p m

/-- Contiguous array of `n` raw uninitialized 104-byte `qqbar_t` header slots (`104` B stride). -/
def QqbarHdrSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => QqbarHdrSlot p ⋆ QqbarHdrSlotsAt (p + 104#64) n

/-- Contiguous array of `n` `QqbarAnySlot` entries (`104` B stride). -/
def QqbarAnySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => QqbarAnySlot p ⋆ QqbarAnySlotsAt (p + 104#64) n

/-- Optional `WithDom (QqbarHdrSlotsAt p cap) d` (`emp` when `p = 0#64`). -/
def OptQqbarHdrSlotsAt (p : BitVec 64) (cap : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then emp else WithDom (QqbarHdrSlotsAt p cap) d

/-- Optional `WithDom (QqbarIsoArrayAt st p roots ⋆ QqbarHdrSlotsAt (p + 104*k) (cap - k)) d`
(`emp` when `p = 0#64`). -/
def OptQqbarIsoTailAt (st : PoolState) (p : BitVec 64) (roots : List (FmpzPoly × CComplex))
    (cap : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then emp
  else WithDom (QqbarIsoArrayAt st p roots ⋆
    QqbarHdrSlotsAt (p + BitVec.ofNat 64 (104 * roots.length)) (cap - roots.length)) d

/-- Optional `WithDom (QqbarAnySlotsAt p cap) d` (`emp` when `p = 0#64`). -/
def OptQqbarAnySlotsAt (p : BitVec 64) (cap : Nat) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then emp else WithDom (QqbarAnySlotsAt p cap) d

/-- Optional `QqbarIsoIntervalSlotsAt p cap` (`emp` when `p = 0#64`). -/
def OptQqbarIsoIntervalSlotsAt (p : BitVec 64) (cap : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else QqbarIsoIntervalSlotsAt p cap

/-- Optional `QqbarIsoIntervalArrayAt st p ivals ⋆ QqbarIsoIntervalSlotsAt (p + 32*k) (cap - k)`
(`emp` when `p = 0#64`). -/
def OptQqbarIsoIntervalTailAt (st : PoolState) (p : BitVec 64) (ivals : List (Rat × Rat))
    (cap : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp
  else QqbarIsoIntervalArrayAt st p ivals ⋆
    QqbarIsoIntervalSlotsAt (p + BitVec.ofNat 64 (32 * ivals.length)) (cap - ivals.length)

/-- Contiguous array of `n` raw uninitialized 24-byte `fmpz_poly_t` header slots (`24` B stride). -/
def FmpzPolyHdrSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) n

/-- Contiguous array of canonical normalized `fmpz_poly_t` entries (`24` B stride), each owning
its own backing array (`FmpzPolyAt`). -/
def FmpzPolyArrayAt (st : PoolState) (p : BitVec 64) : List FmpzPoly → Mem 64 → Prop
  | [] => emp
  | P :: rest => FmpzPolyAt st p P ⋆ FmpzPolyArrayAt st (p + 24#64) rest

/-- Contiguous array of `n` writable 80-byte `acb_t` slots (`80` B stride). -/
def AcbSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => AcbSlot p ⋆ AcbSlotsAt (p + 80#64) n

/-- Contiguous array of `acb_t` values (`80` B stride). -/
def AcbArrayAt (st : PoolState) (p : BitVec 64) : List AcbVal → Mem 64 → Prop
  | [] => emp
  | v :: rest => AcbAt st p v ⋆ AcbArrayAt st (p + 80#64) rest

/-- Non-aliased read-only operand(s) of a binary `BigRat` op (`out`, `a`, `b`). -/
def RootsBigRatBinRest (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  if outPtr = aPtr then
    if outPtr = bPtr then emp else BigRat.AtRat st bPtr qb
  else if outPtr = bPtr then BigRat.AtRat st aPtr qa
  else if aPtr = bPtr then BigRat.AtRat st aPtr qa
  else BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb

/-- Aliasing-safe binary `BigRat` precondition bundle covering all 5 aliasing modes. -/
def RootsBigRatBinPre (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  if outPtr = aPtr then
    if outPtr = bPtr then fun m => qa = qb ∧ BigRat.AtRat st outPtr qa m
    else BigRat.AtRat st outPtr qa ⋆ BigRat.AtRat st bPtr qb
  else if outPtr = bPtr then
    BigRat.AtRat st outPtr qb ⋆ BigRat.AtRat st aPtr qa
  else if aPtr = bPtr then
    fun m => qa = qb ∧ (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa) m
  else
    BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb

/-- Aliasing-safe binary `BigRat` success postcondition bundle. -/
def RootsBigRatBinPost (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb qr : Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st outPtr qr ⋆ RootsBigRatBinRest st outPtr aPtr bPtr qa qb

/-- Aliasing-safe binary `BigRat` failure postcondition bundle. -/
def RootsBigRatBinFail (st : PoolState) (outPtr aPtr bPtr : BitVec 64) (qa qb : Rat) :
    Mem 64 → Prop :=
  BigRat.Slot outPtr ⋆ RootsBigRatBinRest st outPtr aPtr bPtr qa qb

/-! ## 3. Decoupled Upstream Dependency Contracts (`QqbarRootsDeps`) -/

namespace QqbarRootsDeps

/-- Unbudgeted `bi_from_i64(pool, x) -> h` guaranteeing zero OOM on inline integers
(`isInlineInt x.toInt`, e.g., `x = 2`). -/
def biFromI64InlineOomSpec : Spec [i64, i64] [i64] := fun (pool, x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ R) m ∧
    ∀ res st' m',
      st'.Wf → st.Extends st' →
      (isInlineInt x.toInt → res ≠ 0#64 ∧ BigInt.Denotes st' res x.toInt) →
      (res = 0#64 ∨ BigInt.Denotes st' res x.toInt) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'

/-- Unbudgeted OOM-tolerant `br_from_i64(pool, out, x) -> {0, 1}`. -/
def brFromI64OomSpec : Spec [i64, i64, i64] [i64] := fun (pool, out, x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ BigRat.AtRat st' out (x.toInt : Rat) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_add(pool, out, a, b) -> {0, 1}`. -/
def brAddOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (qa + qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_sub(pool, out, a, b) -> {0, 1}`. -/
def brSubOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (qa - qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- Unbudgeted aliasing-safe OOM-tolerant `br_mul(pool, out, a, b) -> {0, 1}`. -/
def brMulOomAliasSpec : Spec [i64, i64, i64, i64] [i64] := fun (pool, out, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (qa * qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')

/-- `fmpz_poly_evaluate_fmpq(pool, res, p, x) -> {0, 1}` preserving `WithDom (FmpzPolyAtCap ...)`
so callers inside mark/release arena frames retain exact byte domains. -/
def fmpzPolyEvaluateFmpqCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot resPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' resPtr (evalZPoly P x) ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot resPtr ⋆
            WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (0#64, ()) m')

end QqbarRootsDeps

/-! ## 4. Full WP Contracts for All 15 `qqbar_roots_*` Functions -/

/-- Fn 1: `qqbar_cmp_root_order(ctx, x, y) -> {-1, 0, +1}`:
sound canonical FLINT root order (real first descending; non-real Re desc, `|Im|` asc, Im desc). -/
def qqbarCmpRootOrderSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        RootOrderSound rc zx zy →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 2: `qqbar_fmpq_poly_to_sqfree_z(ctx, out, p) -> {0, 1}`:
converts nonzero `fmpq_poly_t` `P` into its primitive squarefree integer part `Out` (`lc > 0` for
`deg ≥ 1`), preserving exact complex roots (`evalZPolyC Out z = 0 ↔ evalQPolyC P z = 0`) and
certifying `ZPolySimpleRoots Out`. -/
def qqbarFmpqPolyToSqfreeZSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpqPoly)
      (allocOut : Nat) (dOut : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length < 2 ^ 54 ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
       FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocOut' : Nat)
        (dOut' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dOut dOut' →
        (P.length ≤ allocOut → ar' = ar ∧ dOut' = dOut ∧ allocOut' = allocOut) →
        (rc = 1#64 →
          ∀ Out : FmpzPoly,
            P ≠ [] → Out ≠ [] → Out.length ≤ P.length →
            (P.length = 1 → Out.length = 1) →
            (2 ≤ P.length → 2 ≤ Out.length ∧ zPolyContent Out = 1 ∧ 0 < zPolyLead Out) →
            ZPolySimpleRoots Out →
            (∀ z : CComplex, evalZPolyC Out z = (0, 0) ↔ evalQPolyC P z = (0, 0)) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpzPolyAtCap st' outPtr Out allocOut') dOut' ⋆
             FmpqPolyAt st' pPtr P ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzPolySlotCap outPtr allocOut') dOut' ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 3: `qqbar_cauchy_bound_pow2(pool, p) -> h`:
returns `BI_OOM` or a strictly positive integer handle `b > 0` that is a certified Cauchy root
bound (`IsCauchyBound P b`) whenever `2 ≤ P.length` and `0 < zPolyLead P`. -/
def qqbarCauchyBoundPow2Spec : Spec [i64, i64] [i64] := fun (poolPtr, pPtr, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ P ≠ [] ∧
    (BiPool.At poolPtr st ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨
        ∃ b : Int, 0 < b ∧ BigInt.Denotes st' res b ∧
          (2 ≤ P.length → 0 < zPolyLead P → IsCauchyBound P b)) →
      (BiPool.At poolPtr st' ⋆ WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' →
        Q (res, ()) m'

/-- Fn 4: `qqbar_eval_zpoly_sgn(pool, tmp, p, x) -> {-2, -1, 0, +1}`:
exact rational sign of `evalZPoly P x` (`-2` on OOM). -/
def qqbarEvalZpolySgnSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, tmpPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot tmpPtr ⋆
        WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (zPolySgnRat P x)) →
        (BiPool.At poolPtr st' ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
          Q (rc, ()) m'

/-- Fn 5: `qqbar_sturm_build(ctx, sturm, p_sf) -> cnt`:
builds a certified Sturm chain `sturm[0..cnt)` (`IsSturmChain sturmPolys P`) from `P`
(`2 ≤ P.length`) while conserving arena domains (`ar.Conserves ar' dSturm dSturm'`). -/
def qqbarSturmBuildSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, sturmPtr, pSfPtr, ()) m Q _ =>
  ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
    (allocP : Nat) (dSturm dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ 2 ≤ P.length ∧ P.length < 2 ^ 54 ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
     WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm ⋆
     WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m ∧
    ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dSturm' : BitVec 64 → Prop)
      (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
         WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 →
        ∀ sturmPolys : List FmpzPoly,
          sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length →
          IsSturmChain sturmPolys P →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
             FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
               (P.length + 1 - cnt.toNat)) dSturm' ⋆
           WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')

/-- Fn 6: `qqbar_sturm_var(pool, tmp, sturm, cnt, x) -> V(x)` (or `QQBAR_ERR_COUNT` on OOM):
exact Sturm sign-variation count `sturmVarList sturmPolys x`. -/
def qqbarSturmVarSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, tmpPtr, sturmPtr, cnt, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (sturmPolys : List FmpzPoly) (dSturm : BitVec 64 → Prop) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧ cnt.toNat = sturmPolys.length ∧ sturmPolys.length < 2 ^ 54 ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot tmpPtr ⋆
        WithDom (FmpzPolyArrayAt st sturmPtr sturmPolys) dSturm ⋆
        BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (res = qqbarErrCount ∨ res = BitVec.ofNat 64 (sturmVarList sturmPolys x)) →
        (BiPool.At poolPtr st' ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys) dSturm ⋆
          BigRat.AtRat st' xPtr x ⋆ R) m' → Q (res, ()) m'

/-- Fn 7: `qqbar_br_mid(pool, out, a, b) -> {0, 1}`:
aliasing-safe exact rational midpoint `(qa + qb) / 2`. -/
def qqbarBrMidSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ (BiPool.At poolPtr st ⋆ RootsBigRatBinPre st outPtr aPtr bPtr qa qb ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆
           RootsBigRatBinPost st' outPtr aPtr bPtr qa qb ((qa + qb) / 2) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ RootsBigRatBinFail st' outPtr aPtr bPtr qa qb ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 8: `qqbar_pull_endpoint(pool, endp, other, p_sf, sgn_end) -> {0, 1}`:
pulls `endp` strictly toward `other` while certifying `zPolySgnRat P endp' = sgn_end`. -/
def qqbarPullEndpointSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, endpPtr, otherPtr, pSfPtr, sgnEnd, ()) m Q _ =>
    ∃ (st : PoolState) (qe qo : Rat) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ (sgnEnd = BitVec.ofInt 64 (-1) ∨ sgnEnd = 1#64) ∧
      (BiPool.At poolPtr st ⋆ BigRat.AtRat st endpPtr qe ⋆ BigRat.AtRat st otherPtr qo ⋆
        BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
        WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (qe' : Rat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (qe < qo → qe < qe' ∧ qe' < qo) →
          (qo < qe → qo < qe' ∧ qe' < qe) →
          BitVec.ofInt 64 (zPolySgnRat P qe') = sgnEnd →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' endpPtr qe' ⋆ BigRat.AtRat st' otherPtr qo ⋆
            BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
            WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' endpPtr qe ⋆ BigRat.AtRat st' otherPtr qo ⋆
            BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
            WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 9: `qqbar_bisect_refine_real(ctx, enc_out, lo, hi, p_sf) -> {0, 1}`:
strictly shrinks `(lo0, hi0)` inward to `(lo', hi')` (`lo0 < lo' < hi' < hi0`), certifies exact IVT
sign change `evalZPoly P lo' * evalZPoly P hi' < 0`, unique real root `r ∈ (lo', hi')` in
`[lo', hi']`, and refined `AcbAt` isolating `(r, 0)` uniquely for `P`. -/
def qqbarBisectRefineRealSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, encOutPtr, loPtr, hiPtr, pSfPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (lo0 hi0 : Rat) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ lo0 < hi0 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat st loPtr lo0 ⋆ BigRat.AtRat st hiPtr hi0 ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (lo' hi' : Rat) (enc : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          P ≠ [] → lo0 < lo' → lo' < hi' → hi' < hi0 →
          evalZPoly P lo' * evalZPoly P hi' < 0 →
          (∃ r : CReal,
            CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧
            evalZPolyC P (r, 0) = (0, 0) ∧
            (∀ r2 : CReal, CReal.ofRat lo' ≤ r2 → r2 ≤ CReal.ofRat hi' →
              evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
            enc.contains (r, 0) ∧
            (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           AcbAt st' encOutPtr enc ⋆ BigRat.AtRat st' loPtr lo' ⋆ BigRat.AtRat st' hiPtr hi' ⋆
           WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           AcbSlot encOutPtr ⋆ BigRat.Slot loPtr ⋆ BigRat.Slot hiPtr ⋆
           WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 10: `qqbar_sturm_push(iv_st, v_st, sp, lo, hi)`:
writes `(lo, hi)` into `iv_st[sp]` and zeroes `v_st[2*sp], v_st[2*sp + 1]`. -/
def qqbarSturmPushSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (ivStPtr, vStPtr, sp, loPtr, hiPtr, ()) m Q _ =>
    ∃ (st : PoolState) (qLo qHi : Rat) (v0 v1 : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ sp.toNat < 2 ^ 56 ∧
      (QqbarIsoIntervalSlot (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ⋆
       cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat)) v0 ⋆
       cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 8)) v1 ⋆
       BigRat.AtRat st loPtr qLo ⋆ BigRat.AtRat st hiPtr qHi ⋆ R) m ∧
      ∀ m' : Mem 64,
        (QqbarIsoIntervalAt st (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) qLo qHi ⋆
         cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat)) 0#64 ⋆
         cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 8)) 0#64 ⋆
         BigRat.AtRat st loPtr qLo ⋆ BigRat.AtRat st hiPtr qHi ⋆ R) m' → Q () m'

/-- Fn 11: `qqbar_sturm_isolate_dfs(ctx, tmp_iv, tmp_enc, sturm, scnt) -> found`:
isolates all real roots of squarefree `P` (`2 ≤ P.length`, `0 < zPolyLead P`, `ZPolySimpleRoots P`)
into strictly ascending disjoint IVT intervals `tmp_iv[0..found)` and uniquely isolating
enclosures `tmp_enc[0..found)`, reclaiming all internal arena/scratch frames. -/
def qqbarSturmIsolateDfsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, tmpIvPtr, tmpEncPtr, sturmPtr, scnt, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpzPoly) (sturmPolys : List FmpzPoly) (dSturm : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      2 ≤ P.length ∧ P.length < 2 ^ 54 ∧ 0 < zPolyLead P ∧ ZPolySimpleRoots P ∧
      scnt.toNat = sturmPolys.length ∧ sturmPolys.length < 2 ^ 54 ∧
      IsSturmChain sturmPolys P ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr (P.length - 1) ⋆
       AcbSlotsAt tmpEncPtr (P.length - 1) ⋆
       WithDom (FmpzPolyArrayAt st sturmPtr sturmPolys) dSturm ⋆ R) m ∧
      ∀ (found : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (found = qqbarErrCount →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
           QqbarIsoIntervalSlotsAt tmpIvPtr (P.length - 1) ⋆
           AcbSlotsAt tmpEncPtr (P.length - 1) ⋆
           WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys) dSturm ⋆ R) m' →
            Q (qqbarErrCount, ()) m') ∧
        (found ≠ qqbarErrCount →
          ∀ (ivals : List (Rat × Rat)) (encs : List AcbVal) (rs : List CReal),
            (hIvLen : ivals.length = found.toNat) → (hEncLen : encs.length = found.toNat) →
            (hRsLen : rs.length = found.toNat) → found.toNat ≤ P.length - 1 →
            (∀ (i : Nat) (hi : i < found.toNat),
              let iv := ivals[i]'(by omega)
              let r := rs[i]'(by omega)
              let enc := encs[i]'(by omega)
              iv.1 < iv.2 ∧
              evalZPoly P iv.1 * evalZPoly P iv.2 < 0 ∧
              CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧
              evalZPolyC P (r, 0) = (0, 0) ∧
              (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
                evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
              enc.contains (r, 0) ∧
              (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) →
            (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
              i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1) →
            (∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) →
              ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
             QqbarIsoIntervalArrayAt st' tmpIvPtr ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat))
               (P.length - 1 - found.toNat) ⋆
             AcbArrayAt st' tmpEncPtr encs ⋆
             AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat))
               (P.length - 1 - found.toNat) ⋆
             WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys) dSturm ⋆ R) m' →
              Q (found, ()) m')

/-- Fn 12: `qqbar_roots_fmpq_poly_real_cert(ctx, roots_out, ivals_out, p) -> cnt`:
optional-NULL (`roots_out` and/or `ivals_out` may be `NULL = 0#64`), full `RealRootCert`
mathematical soundness (strictly ascending disjoint IVT intervals + certified `QqbarIsoAt`
unique real roots exhausting all real roots of `P`). -/
def qqbarRootsFmpqPolyRealCertFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpqPoly) (cap : Nat) (dRoots : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length < 2 ^ 54 ∧ P.length - 1 ≤ cap ∧ cap < 2 ^ 54 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
       OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
        (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (optDom rootsPtr dRoots) (optDom rootsPtr dRoots') →
        (cnt ≠ qqbarErrCount →
          ∀ (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
            P ≠ [] →
            roots.length = cnt.toNat → ivals.length = cnt.toNat → cnt.toNat ≤ cap →
            RealRootCert P ivals roots →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
             OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
             FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
        (cnt = qqbarErrCount →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

/-- Fn 13: `qqbar_aberth_isolate_all(ctx, boxes_out, p_sf) -> {0, 1}`:
heuristic Aberth-Ehrlich loop + Krawczyk/pairwise-disjoint certification producing `deg(P)`
pairwise-disjoint boxes each isolating a unique complex root of `P`. -/
def qqbarAberthIsolateAllSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, boxesPtr, pSfPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (P : FmpzPoly) (allocP : Nat)
      (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ P ≠ [] ∧
      (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆
       AcbSlotsAt boxesPtr (P.length - 1) ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∀ (boxes : List AcbVal) (zs : List CComplex),
            (hBoxLen : boxes.length = P.length - 1) → (hZsLen : zs.length = P.length - 1) →
            2 ≤ P.length →
            (∀ (i : Nat) (hi : i < boxes.length),
              let b := boxes[i]'hi
              let z := zs[i]'(by omega)
              b.contains z ∧ evalZPolyC P z = (0, 0) ∧
              (∀ w : CComplex, b.contains w → evalZPolyC P w = (0, 0) → w = z)) →
            (∀ (i j : Nat) (hi : i < boxes.length) (hj : j < boxes.length),
              i ≠ j → ∀ w : CComplex, ¬ ((boxes[i]'hi).contains w ∧ (boxes[j]'hj).contains w)) →
            (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
             AcbArrayAt st' boxesPtr boxes ⋆
             WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆
           AcbSlotsAt boxesPtr (P.length - 1) ⋆
           WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m')

/-- Fn 14: `qqbar_swap_elem(ac, a, b) -> {0, 1}`:
swaps two disjoint `QqbarIsoAt` elements in place, preserving their exact combined byte domain. -/
def qqbarSwapElemSpec : Spec [i64, i64, i64] [i64] :=
  fun (acPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState) (Pa Pb : FmpzPoly)
      (za zb : CComplex) (dPair : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
       WithDom (QqbarIsoAt st aPtr Pa za ⋆ QqbarIsoAt st bPtr Pb zb) dPair ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
           WithDom (QqbarIsoAt st aPtr Pb zb ⋆ QqbarIsoAt st bPtr Pa za) dPair ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxPtrs acPtr poolPtr st scrPtr scrCap ⋆
           WithDom (QqbarIsoAt st aPtr Pa za ⋆ QqbarIsoAt st bPtr Pb zb) dPair ⋆ R) m' →
            Q (0#64, ()) m')

/-- Fn 15: `qqbar_roots_fmpq_poly(ctx, roots_out, p) -> cnt`:
full certified isolation of all real and complex roots of nonzero `P : FmpqPoly`, producing
pairwise-distinct `QqbarIsoAt` roots exhausting all complex roots of `P` and reclaiming all
temporary arena/scratch buffers. -/
def qqbarRootsFmpqPolyFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, rootsPtr, pPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpqPoly) (cap : Nat) (dRoots : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ rootsPtr ≠ 0#64 ∧ P.length < 2 ^ 54 ∧ P.length - 1 ≤ cap ∧ cap < 2 ^ 54 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
       FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
        (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRoots dRoots' →
        (cnt ≠ qqbarErrCount →
          ∀ roots : List (FmpzPoly × CComplex),
            P ≠ [] → roots.length = cnt.toNat → cnt.toNat ≤ cap →
            ComplexRootsCert P roots →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             WithDom (QqbarIsoArrayAt st' rootsPtr roots ⋆
               QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * cnt.toNat)) (cap - cnt.toNat))
               dRoots' ⋆
             FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
        (cnt = qqbarErrCount →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRoots' ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

/-! ## 5. Exact 15-Row `flintQqbarRootsFullSpecs` Table & Capability Accessors -/

/-- Exact `15`-row `SpecEntry` table matching `flintQqbarRoots_fns` order verbatim. -/
def flintQqbarRootsFullSpecs : List SpecEntry :=
  [ ⟨"qqbar_cmp_root_order", [i64, i64, i64], [i64], qqbarCmpRootOrderSpec, false⟩
  , ⟨"qqbar_fmpq_poly_to_sqfree_z", [i64, i64, i64], [i64], qqbarFmpqPolyToSqfreeZSpec, false⟩
  , ⟨"qqbar_cauchy_bound_pow2", [i64, i64], [i64], qqbarCauchyBoundPow2Spec, false⟩
  , ⟨"qqbar_eval_zpoly_sgn", [i64, i64, i64, i64], [i64], qqbarEvalZpolySgnSpec, false⟩
  , ⟨"qqbar_sturm_build", [i64, i64, i64], [i64], qqbarSturmBuildSpec, false⟩
  , ⟨"qqbar_sturm_var", [i64, i64, i64, i64, i64], [i64], qqbarSturmVarSpec, false⟩
  , ⟨"qqbar_br_mid", [i64, i64, i64, i64], [i64], qqbarBrMidSpec, false⟩
  , ⟨"qqbar_pull_endpoint", [i64, i64, i64, i64, i64], [i64], qqbarPullEndpointSpec, false⟩
  , ⟨"qqbar_bisect_refine_real", [i64, i64, i64, i64, i64], [i64],
      qqbarBisectRefineRealSpec, false⟩
  , ⟨"qqbar_sturm_push", [i64, i64, i64, i64, i64], [], qqbarSturmPushSpec, false⟩
  , ⟨"qqbar_sturm_isolate_dfs", [i64, i64, i64, i64, i64], [i64],
      qqbarSturmIsolateDfsSpec, false⟩
  , ⟨"qqbar_roots_fmpq_poly_real_cert", [i64, i64, i64, i64], [i64],
      qqbarRootsFmpqPolyRealCertFullSpec, false⟩
  , ⟨"qqbar_aberth_isolate_all", [i64, i64, i64], [i64], qqbarAberthIsolateAllSpec, false⟩
  , ⟨"qqbar_swap_elem", [i64, i64, i64], [i64], qqbarSwapElemSpec, false⟩
  , ⟨"qqbar_roots_fmpq_poly", [i64, i64, i64], [i64], qqbarRootsFmpqPolyFullSpec, false⟩
  ]

end

public section

theorem flintQqbarRootsFullSpecs_nodup :
    (flintQqbarRootsFullSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_; decide

private theorem has_of_mem_qqbarRoots {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs)
    {name : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨name, as, rs, S, false⟩ ∈ flintQqbarRootsFullSpecs) : Γ.Has name S :=
  h.has_of_noExit_false he rfl

theorem has_qqbar_cmp_root_order {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_cmp_root_order" qqbarCmpRootOrderSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_fmpq_poly_to_sqfree_z {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_fmpq_poly_to_sqfree_z" qqbarFmpqPolyToSqfreeZSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_cauchy_bound_pow2 {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_cauchy_bound_pow2" qqbarCauchyBoundPow2Spec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_eval_zpoly_sgn {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_sturm_build {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_sturm_var {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_br_mid {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_br_mid" qqbarBrMidSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_pull_endpoint {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_pull_endpoint" qqbarPullEndpointSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_bisect_refine_real {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_bisect_refine_real" qqbarBisectRefineRealSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_sturm_push {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_sturm_isolate_dfs {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_sturm_isolate_dfs" qqbarSturmIsolateDfsSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_roots_fmpq_poly_real_cert_full {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_roots_fmpq_poly_real_cert" qqbarRootsFmpqPolyRealCertFullSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_aberth_isolate_all {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_aberth_isolate_all" qqbarAberthIsolateAllSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_swap_elem {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_swap_elem" qqbarSwapElemSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

theorem has_qqbar_roots_fmpq_poly_full {Γ : Env} (h : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Has "qqbar_roots_fmpq_poly" qqbarRootsFmpqPolyFullSpec :=
  has_of_mem_qqbarRoots h (by simp [flintQqbarRootsFullSpecs])

end

end LeanQbe.T.Examples.Flint.Spec
