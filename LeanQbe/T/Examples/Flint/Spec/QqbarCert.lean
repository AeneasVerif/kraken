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
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull

/-!
# Full FrameCalc WP Specifications for Error-Distinguished `QqbarCert` (`7` Fns)
(`Flint/Spec/QqbarCert.lean`)

Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted separation-logic contracts for all `7`
functions in `Flint/Src/QqbarCert.lean`, distinguishing OOM/uncertified failure (`-2` /
`QQBAR_ERR_COUNT`) from exact mathematical equality (`0` / `1`) and providing non-vacuous strict
root ordering (`RootOrderCertSound`) and direct `ℤ[x]` strictly-sorted real-root isolation
(`RealRootCertZ`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Non-Vacuous Strict Root-Order & `ℤ[x]` Real-Root Isolation Predicates -/

/-- Exact strict upstream FLINT root-order relation `zx <_{root} zy`:
real roots precede non-real roots; ties break by `Re` descending, then `|Im|` ascending,
then `Im` descending. -/
def RootOrderLt (zx zy : CComplex) : Prop :=
  (zx.2 = 0 ∧ zy.2 ≠ 0) ∨
  ((zx.2 = 0 ↔ zy.2 = 0) ∧
    (zy.1 < zx.1 ∨
      (zx.1 = zy.1 ∧
        (cRealAbs zx.2 < cRealAbs zy.2 ∨
          (cRealAbs zx.2 = cRealAbs zy.2 ∧ zy.2 < zx.2)))))

/-- Non-vacuous error-distinguished soundness contract for `qqbar_cmp_root_order_cert`:
* `-2` indicates OOM or max-precision exhaustion
* `-1` certifies strict `RootOrderLt zx zy`
* `0` certifies exact equality `zx = zy`
* `+1` certifies strict `RootOrderLt zy zx`. -/
def RootOrderCertSound (rc : BitVec 64) (zx zy : CComplex) : Prop :=
  (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) ∧
  (rc = BitVec.ofInt 64 (-1) → RootOrderLt zx zy) ∧
  (rc = 0#64 → zx = zy) ∧
  (rc = 1#64 → RootOrderLt zy zx)

/-- Certified strictly-ascending real-root isolation over `ℤ[x]` (`P ≠ []`):
wraps `RealRootCert (qPolyOfZPoly P 1) ivals roots` (guaranteeing strictly ascending real roots
`i < j → (roots[i]).2.1 < (roots[j]).2.1`, disjoint IVT sign-change intervals, and exhaustiveness
over all real roots of `P`). -/
def RealRootCertZ (P : FmpzPoly) (ivals : List (Rat × Rat))
    (roots : List (FmpzPoly × CComplex)) : Prop :=
  RealRootCert (qPolyOfZPoly P 1) ivals roots

/-! ## 2. Function Contracts (`1`–`7`, Exact `flintQqbarCert_fns` Order) -/

/-- Fn 1: `qqbar_is_real_cert(ctx, x) -> {-2, 0, 1}`:
`1 → zx.2 = 0`, `0 → zx.2 ≠ 0`, `-2` on OOM/uncertified. -/
def qqbarIsRealCertSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, xPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-2) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → zx.2 = 0) →
        (rc = 0#64 → zx.2 ≠ 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' → Q (rc, ()) m'

/-- Fn 2: `qqbar_equal_cert(ctx, x, y) -> {-2, 0, 1}`:
`1 → zx = zy`, `0 → zx ≠ zy`, `-2` on OOM/uncertified. -/
def qqbarEqualCertSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-2) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 → zx = zy) →
        (rc = 0#64 → zx ≠ zy) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 3: `qqbar_cmp_part_cert(ctx, x, y, is_im) -> {-2, -1, 0, +1}`:
certifies `<`, `=`, `>` on `Re` (`is_im = 0`) or `Im` (`is_im ≠ 0`), returning `-2` on OOM. -/
def qqbarCmpPartCertSpec : Spec [i64, i64, i64, i64] [i64] :=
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
        (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → px < py) →
        (rc = 0#64 → px = py) →
        (rc = 1#64 → py < px) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 4: `qqbar_cmp_re_cert(ctx, x, y) -> {-2, -1, 0, +1}`:
certifies real-part order (`-1: Re x < Re y`, `0: Re x = Re y`, `1: Re y < Re x`, `-2` OOM). -/
def qqbarCmpReCertSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → zx.1 < zy.1) →
        (rc = 0#64 → zx.1 = zy.1) →
        (rc = 1#64 → zy.1 < zx.1) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 5: `qqbar_cmp_im_cert(ctx, x, y) -> {-2, -1, 0, +1}`:
certifies imag-part order (`-1: Im x < Im y`, `0: Im x = Im y`, `1: Im y < Im x`, `-2` OOM). -/
def qqbarCmpImCertSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = BitVec.ofInt 64 (-1) → zx.2 < zy.2) →
        (rc = 0#64 → zx.2 = zy.2) →
        (rc = 1#64 → zy.2 < zx.2) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 6: `qqbar_cmp_root_order_cert(ctx, x, y) -> {-2, -1, 0, +1}`:
certifies non-vacuous strict root order (`RootOrderCertSound rc zx zy`). -/
def qqbarCmpRootOrderCertSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (Px Py : FmpzPoly) (zx zy : CComplex) (dX dY : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        RootOrderCertSound rc zx zy →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' → Q (rc, ()) m'

/-- Fn 7: `qqbar_roots_fmpz_poly_real_cert(ctx, roots_out, ivals_out, p) -> cnt | QQBAR_ERR_COUNT`:
direct `ℤ[x]` real-root isolation in strictly ascending real order with disjoint IVT intervals
(`RealRootCertZ P ivals roots`). -/
def qqbarRootsFmpzPolyRealCertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m Q _ =>
    ∃ (polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat) (st : PoolState)
      (ar : ArenaState) (P : FmpzPoly) (allocP cap : Nat) (dRoots dP : BitVec 64 → Prop)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length < 2 ^ 54 ∧ P.length - 1 ≤ cap ∧ cap < 2 ^ 54 ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
       OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
        (m' : Mem 64),
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (optDom rootsPtr dRoots) (optDom rootsPtr dRoots') →
        (cnt ≠ qqbarErrCount →
          ∀ (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
            P ≠ [] →
            roots.length = cnt.toNat → ivals.length = cnt.toNat → cnt.toNat ≤ cap →
            RealRootCertZ P ivals roots →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
             OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
             WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m') ∧
        (cnt = qqbarErrCount →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m' →
            Q (qqbarErrCount, ()) m')

/-! ## 3. Exact `7`-Row `flintQqbarCertFullSpecs` Table -/

def flintQqbarCertFullSpecs : List SpecEntry :=
  [ ⟨"qqbar_is_real_cert", [i64, i64], [i64], qqbarIsRealCertSpec, false⟩
  , ⟨"qqbar_equal_cert", [i64, i64, i64], [i64], qqbarEqualCertSpec, false⟩
  , ⟨"qqbar_cmp_part_cert", [i64, i64, i64, i64], [i64], qqbarCmpPartCertSpec, false⟩
  , ⟨"qqbar_cmp_re_cert", [i64, i64, i64], [i64], qqbarCmpReCertSpec, false⟩
  , ⟨"qqbar_cmp_im_cert", [i64, i64, i64], [i64], qqbarCmpImCertSpec, false⟩
  , ⟨"qqbar_cmp_root_order_cert", [i64, i64, i64], [i64], qqbarCmpRootOrderCertSpec, false⟩
  , ⟨"qqbar_roots_fmpz_poly_real_cert", [i64, i64, i64, i64], [i64],
      qqbarRootsFmpzPolyRealCertSpec, false⟩
  ]

end

end LeanQbe.T.Examples.Flint.Spec
