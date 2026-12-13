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
public import LeanQbe.T.Examples.BRep.Ref.Geom

/-!
# Arch-Free `Spec.XFree` Contracts for Canonical Primitive Field `ℚ(θ)` (`BRep/Spec/NumField.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `8` functions in
`BRep/Src/NumField.lean`, certifying exact zero/equality/arithmetic/inversion/sign on elements of
`ℚ(θ) = ℚ[z] / (M_θ(z))` (with `brep_nf_sgn` returning `rc = 2` (`BREP_ERR_BUDGET`) if `max_prec`
is exhausted before separating the sign).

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
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. `BrepNumField` Heap Predicate -/

/-- Irreducibility of `M ∈ ℚ[z]` at real root `θ`: any nonzero polynomial of degree `< deg M`
does not vanish at `θ`. -/
@[expose] public def NumFieldIrred (F : NumFieldRef) : Prop :=
  qPolyIsMonic F.minPoly ∧
  2 ≤ F.minPoly.length ∧
  evalRatPolyCReal F.minPoly F.theta = (0 : CReal) ∧
  (∀ A : FmpqPoly, qPolyIsNormal A → A ≠ [] → A.length < F.minPoly.length →
    evalNumFieldElem F A ≠ (0 : CReal))

/-- 144-byte `BrepNumField { min_poly@0, theta@32, deg@136 }` denoting `F : NumFieldRef`. -/
@[expose] public def NumFieldAt (st : PoolState) (p : BitVec 64) (F : NumFieldRef) :
    Mem 64 → Prop :=
  fun m => ∃ (Pz : FmpzPoly),
    NumFieldIrred F ∧
    F.minPoly.length - 1 < 2 ^ 56 ∧
    (FmpqPolyAt st p F.minPoly ⋆
     QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
     cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) m

/-- Canonical reduced element `A ∈ ℚ[z]` of `F` (`deg A < deg M_θ`). -/
@[expose] public def NumFieldElemWf (F : NumFieldRef) (A : FmpqPoly) : Prop :=
  qPolyIsNormal A ∧ A.length < F.minPoly.length

/-! ## 2. Exact Field Operation Contracts (`1`–`8`) -/

/-- `brep_nf_is_zero(a) -> {0, 1}`: returns `1` iff `evalNumFieldElem F A = 0` (exact!). -/
@[expose] public def brepNfIsZeroSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ NumFieldIrred F ∧ NumFieldElemWf F A ∧
      (FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ evalNumFieldElem F A = (0 : CReal)) →
        Q (rc, ()) m

/-- `brep_nf_equal(pool, a, b) -> {0, 1}`:
returns `1` iff `evalNumFieldElem F A = evalNumFieldElem F B`. -/
@[expose] public def brepNfEqualSpec : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ NumFieldIrred F ∧ NumFieldElemWf F A ∧ NumFieldElemWf F B ∧
      (BiPool.At poolPtr st ⋆ FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ evalNumFieldElem F A = evalNumFieldElem F B) →
        Q (rc, ()) m

/-- `brep_nf_add(ctx, res, a, b) -> {0, 1}`: exact field sum `a(θ) + b(θ)`. -/
@[expose] public def brepNfAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldIrred F ∧ NumFieldElemWf F A ∧ NumFieldElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A + evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nf_sub(ctx, res, a, b) -> {0, 1}`: exact field difference `a(θ) - b(θ)`. -/
@[expose] public def brepNfSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldIrred F ∧ NumFieldElemWf F A ∧ NumFieldElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A - evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nf_neg(ctx, res, a) -> {0, 1}`: exact field negation `-a(θ)`. -/
@[expose] public def brepNfNegSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldIrred F ∧ NumFieldElemWf F A ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldElemWf F C →
          evalNumFieldElem F C = -evalNumFieldElem F A →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nf_mul(ctx, nf, res, a, b) -> {0, 1}`:
exact field product `a(θ) * b(θ)` reduced mod `M_θ`. -/
@[expose] public def brepNfMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, nfPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ NumFieldElemWf F A ∧ NumFieldElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ NumFieldAt st nfPtr F ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A * evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldAt st' nfPtr F ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldAt st' nfPtr F ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nf_inv(ctx, nf, res, a) -> {0, 1, 3}`: exact inverse `a(θ)⁻¹` (returns `3` on `a = 0`). -/
@[expose] public def brepNfInvSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, nfPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ NumFieldElemWf F A ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ NumFieldAt st nfPtr F ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 3#64 → evalNumFieldElem F A = (0 : CReal)) →
        (rc = 1#64 →
          NumFieldElemWf F C →
          evalNumFieldElem F A * evalNumFieldElem F C = (1 : CReal) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldAt st' nfPtr F ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldAt st' nfPtr F ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ R) m' → Q (rc, ()) m')

/-- `brep_nf_sgn(qctx, nf, sgnOut, a, maxPrec) -> {0, 1, 2}`:
on `rc = 1`, `*sgnOut ∈ {-1, 0, +1}` is the EXACT sign of `a(θ)` over `CReal`! -/
@[expose] public def brepNfSgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, sgnPtr, aPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : NumFieldRef) (A : FmpqPoly) (oldSgn : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ NumFieldElemWf F A ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ NumFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (sgn = 0#64 ↔ evalNumFieldElem F A = (0 : CReal)) ∧
          (sgn = 1#64 ↔ (0 : CReal) < evalNumFieldElem F A) ∧
          (sgn = BitVec.ofInt 64 (-1) ↔ evalNumFieldElem F A < (0 : CReal))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldAt st' nfPtr F ⋆
         cell64 sgnPtr sgn ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def brepNumFieldSpecs : List SpecEntry :=
  [ { name := "brep_nf_is_zero", as := [i64], rs := [i64], spec := brepNfIsZeroSpec }
  , { name := "brep_nf_equal", as := [i64, i64, i64], rs := [i64], spec := brepNfEqualSpec }
  , { name := "brep_nf_add", as := [i64, i64, i64, i64], rs := [i64], spec := brepNfAddSpec }
  , { name := "brep_nf_sub", as := [i64, i64, i64, i64], rs := [i64], spec := brepNfSubSpec }
  , { name := "brep_nf_neg", as := [i64, i64, i64], rs := [i64], spec := brepNfNegSpec }
  , { name := "brep_nf_mul", as := [i64, i64, i64, i64, i64], rs := [i64], spec := brepNfMulSpec }
  , { name := "brep_nf_inv", as := [i64, i64, i64, i64], rs := [i64], spec := brepNfInvSpec }
  , { name := "brep_nf_sgn", as := [i64, i64, i64, i64, i64], rs := [i64], spec := brepNfSgnSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
