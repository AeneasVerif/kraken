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
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.BRep.Ref.Geom

/-!
# Arch-Free `Spec.XFree` Contracts for RUR Root & D5 Sign Verifier
  (`BRep/Query/Spec/RurCheck.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `13` pure-GPR dual-arch
functions in `BRep/Query/Src/RurCheck.lean`:
* Pure mathematical RUR models (`RurFieldModel`, `RurVarPowModel`, `RurTermModel`,
  `RurPolyModel`, `RurIneqModel`, `RurBracketOk`, `rurComposePoly`, `RurSatisfiesSemiAlg`).
* LP64 heap predicates matching `brep_rur_check_types.h` byte-for-byte (`BrepRurFieldAt`,
  `RurVarPowAt`, `RurTermAt`, `RurPolyAt`, `RurIneqAt`, `FmpqPolyArrayAt`, `BrepRurCertAt`).
* Contracts culminating in `brepRurCheckRootSpec`, whose `rc = 1` postcondition directly certifies
  existence of an exact real root `θ ∈ [lo, hi]` with `M(θ) = 0` whose RUR coordinate
  parameterization `x_i = h_i(θ)` satisfies every equation `F_j` and every inequality `(Q_m, kind)`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems/lemmas, `0` `Proof.*` imports, `0` `meta import`,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Pure Mathematical RUR Models & Evaluation Semantics -/

/-- Exact natural-number power `x ^ k` on `CReal` (pure spec definition). -/
@[expose] public def rurCRealPow (x : CReal) : Nat → CReal
  | 0 => 1
  | k + 1 => x * rurCRealPow x k

/-- Exact natural-number power `p ^ k` in `ℚ[t]`. -/
@[expose] public def rurPolyPow (p : FmpqPoly) : Nat → FmpqPoly
  | 0 => qPolyOne
  | k + 1 => qPolyMul p (rurPolyPow p k)

/-- Squarefree predicate over `ℚ[z]`: no non-constant polynomial `D` has `D² ∣ M`. -/
@[expose] public def rurSquarefree (M : FmpqPoly) : Prop :=
  ∀ D : FmpqPoly, qPolyIsNormal D → 2 ≤ D.length → ¬ qPolyDivides (qPolyMul D D) M

/-- Logical descriptor of `BrepRurField`: monic squarefree `minPoly`, distinguished real root
`theta`, and rational IVT bracket `[lo, hi]`. -/
public structure RurFieldModel where
  minPoly : FmpqPoly
  theta   : CReal
  lo      : Rat
  hi      : Rat

/-- Algebraic well-formedness of a squarefree (possibly reducible) real primitive number field
`ℚ(θ) = ℚ[z] / (M(z))` (`deg M ≥ 1`, monic, squarefree, `M(θ) = 0`). -/
@[expose] public def RurFieldAlgebraWf (F : RurFieldModel) : Prop :=
  qPolyIsMonic F.minPoly ∧
  2 ≤ F.minPoly.length ∧
  F.minPoly.length < 2 ^ 56 ∧
  rurSquarefree F.minPoly ∧
  evalRatPolyCReal F.minPoly F.theta = (0 : CReal)

/-- Isolating-bracket uniqueness: any real root of `F.minPoly` in `[F.lo, F.hi]` equals `F.theta`.
Does NOT assume `[F.lo, F.hi]` contains a root — `brep_rur_check_ivt` certifies existence. -/
@[expose] public def RurFieldIsolates (F : RurFieldModel) : Prop :=
  ∀ w : CReal, CReal.ofRat F.lo ≤ w → w ≤ CReal.ofRat F.hi →
    evalRatPolyCReal F.minPoly w = (0 : CReal) → w = F.theta

/-- Certified rational IVT root bracket for `M ∈ ℚ[t]`: either a strict sign change
`lo < hi ∧ M(lo) * M(hi) < 0` or an exact rational root `lo = hi ∧ M(lo) = 0`. -/
@[expose] public def RurBracketOk (M : FmpqPoly) (lo hi : Rat) : Prop :=
  (lo < hi ∧ evalQPoly M lo * evalQPoly M hi < 0) ∨
  (lo = hi ∧ evalQPoly M lo = 0)

/-- Logical descriptor of one 16-byte `BrepRurVarPow { var_idx, exp }`. -/
public structure RurVarPowModel where
  varIdx : Nat
  exp    : Nat
  deriving DecidableEq

/-- Logical descriptor of one 32-byte `BrepRurTerm { coeff, exps, n_exps }`. -/
public structure RurTermModel where
  coeff : Rat
  exps  : List RurVarPowModel
  deriving DecidableEq

/-- Sparse multivariate rational polynomial matching `BrepRurPoly`. -/
public abbrev RurPolyModel := List RurTermModel

/-- Semi-algebraic inequality constraint matching `BrepRurIneq { poly, kind }`
(`0=GT, 1=GE, 2=NE`). -/
public structure RurIneqModel where
  poly : RurPolyModel
  kind : Nat
  deriving DecidableEq

/-- Exact real satisfaction of inequality kind `kind ∈ {0=GT, 1=GE, 2=NE}` by `v : CReal`. -/
@[expose] public def rurIneqKindHolds (kind : Nat) (v : CReal) : Prop :=
  (kind = 0 ∧ (0 : CReal) < v) ∨
  (kind = 1 ∧ (0 : CReal) ≤ v) ∨
  (kind = 2 ∧ v ≠ (0 : CReal))

/-- Variable-index bounds check for a sparse term (`∀ (v, e) ∈ t.exps, v < nvars`). -/
@[expose] public def rurTermVarsOk (nvars : Nat) (t : RurTermModel) : Prop :=
  ∀ vp ∈ t.exps, vp.varIdx < nvars

/-- Variable-index bounds check for a sparse multivariate polynomial. -/
@[expose] public def rurPolyVarsOk (nvars : Nat) (p : RurPolyModel) : Prop :=
  ∀ t ∈ p, rurTermVarsOk nvars t

/-- Evaluate a monomial exponent list `∏_{(v, e) ∈ exps} (x v) ^ e` over `CReal`. -/
@[expose] public def rurEvalExps : List RurVarPowModel → (Nat → CReal) → CReal
  | [], _ => 1
  | vp :: rest, x => rurCRealPow (x vp.varIdx) vp.exp * rurEvalExps rest x

/-- Exact real evaluation `P(x) ∈ CReal` of a sparse multivariate polynomial `p : RurPolyModel`. -/
@[expose] public def rurMpolyEval : RurPolyModel → (Nat → CReal) → CReal
  | [], _ => 0
  | t :: ts, x => CReal.ofRat t.coeff * rurEvalExps t.exps x + rurMpolyEval ts x

/-- Substitute univariate parameterizations `h : List FmpqPoly` into a monomial exponent list. -/
@[expose] public def rurComposeExps : List RurVarPowModel → List FmpqPoly → FmpqPoly
  | [], _ => qPolyOne
  | vp :: rest, h =>
    qPolyMul (rurPolyPow (h.getD vp.varIdx qPolyZero) vp.exp) (rurComposeExps rest h)

/-- Substitute univariate parameterizations `h : List FmpqPoly` into a single sparse term. -/
@[expose] public def rurComposeTerm (t : RurTermModel) (h : List FmpqPoly) : FmpqPoly :=
  qPolyScale t.coeff (rurComposeExps t.exps h)

/-- Substitute univariate parameterizations `h : List FmpqPoly` into `p : RurPolyModel`. -/
@[expose] public def rurComposePoly : RurPolyModel → List FmpqPoly → FmpqPoly
  | [], _ => qPolyZero
  | t :: ts, h => qPolyAdd (rurComposeTerm t h) (rurComposePoly ts h)

/-- Full real semi-algebraic satisfaction of equations `eqs` and inequalities `ineqs` at `x`. -/
@[expose] public def RurSatisfiesSemiAlg
    (eqs : List RurPolyModel) (ineqs : List RurIneqModel) (x : Nat → CReal) : Prop :=
  (∀ fj ∈ eqs, rurMpolyEval fj x = (0 : CReal)) ∧
  (∀ iq ∈ ineqs, rurIneqKindHolds iq.kind (rurMpolyEval iq.poly x))

/-! ## 2. LP64 Struct Heap Predicates (`brep_rur_check_types.h`) -/

/-- 176-byte `BrepRurField { min_poly@0, theta@32, lo@136, hi@152, deg@168 }`. -/
@[expose] public def BrepRurFieldAt (st : PoolState) (p : BitVec 64) (F : RurFieldModel) :
    Mem 64 → Prop :=
  fun m => ∃ (Pz : FmpzPoly),
    RurFieldAlgebraWf F ∧
    (FmpqPolyAt st p F.minPoly ⋆
     QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
     BigRat.AtRat st (p + 136#64) F.lo ⋆
     BigRat.AtRat st (p + 152#64) F.hi ⋆
     cell64 (p + 168#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) m

/-- 16-byte `BrepRurVarPow { var_idx@0, exp@8 }`. -/
@[expose] public def RurVarPowAt (p : BitVec 64) (vp : RurVarPowModel) : Mem 64 → Prop :=
  fun m =>
    vp.varIdx < 2 ^ 64 ∧ vp.exp < 2 ^ 64 ∧
    (cell64 p (BitVec.ofNat 64 vp.varIdx) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 vp.exp)) m

/-- Contiguous `BrepRurVarPow` array (16-byte stride). -/
@[expose] public def RurVarPowArrayAt (p : BitVec 64) : List RurVarPowModel → Mem 64 → Prop
  | [] => emp
  | vp :: rest => RurVarPowAt p vp ⋆ RurVarPowArrayAt (p + 16#64) rest

/-- 32-byte `BrepRurTerm { coeff@0, exps@16, n_exps@24 }` plus owned exponent array. -/
@[expose] public def RurTermAt (st : PoolState) (p : BitVec 64) (t : RurTermModel) :
    Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    t.exps.length < 2 ^ 56 ∧
    (BigRat.AtRat st p t.coeff ⋆
     cell64 (p + 16#64) ePtr ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 t.exps.length) ⋆
     RurVarPowArrayAt ePtr t.exps) m

/-- Contiguous `BrepRurTerm` array (32-byte stride). -/
@[expose] public def RurTermArrayAt (st : PoolState) (p : BitVec 64) :
    List RurTermModel → Mem 64 → Prop
  | [] => emp
  | t :: rest => RurTermAt st p t ⋆ RurTermArrayAt st (p + 32#64) rest

/-- 16-byte `BrepRurPoly { terms@0, n_terms@8 }` plus owned term array. -/
@[expose] public def RurPolyAt (st : PoolState) (p : BitVec 64) (P : RurPolyModel) :
    Mem 64 → Prop :=
  fun m => ∃ tPtr : BitVec 64,
    P.length < 2 ^ 56 ∧
    (cell64 p tPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
     RurTermArrayAt st tPtr P) m

/-- Contiguous `BrepRurPoly` array (16-byte stride). -/
@[expose] public def RurPolyArrayAt (st : PoolState) (p : BitVec 64) :
    List RurPolyModel → Mem 64 → Prop
  | [] => emp
  | P :: rest => RurPolyAt st p P ⋆ RurPolyArrayAt st (p + 16#64) rest

/-- 24-byte `BrepRurIneq { poly@0, kind@16 }`. -/
@[expose] public def RurIneqAt (st : PoolState) (p : BitVec 64) (iq : RurIneqModel) :
    Mem 64 → Prop :=
  fun m =>
    iq.kind < 2 ^ 64 ∧
    (RurPolyAt st p iq.poly ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 iq.kind)) m

/-- Contiguous `BrepRurIneq` array (24-byte stride). -/
@[expose] public def RurIneqArrayAt (st : PoolState) (p : BitVec 64) :
    List RurIneqModel → Mem 64 → Prop
  | [] => emp
  | iq :: rest => RurIneqAt st p iq ⋆ RurIneqArrayAt st (p + 24#64) rest

/-- Contiguous `fmpq_poly_t` array (32-byte stride). -/
@[expose] public def FmpqPolyArrayAt (st : PoolState) (p : BitVec 64) :
    List FmpqPoly → Mem 64 → Prop
  | [] => emp
  | H :: rest => FmpqPolyAt st p H ⋆ FmpqPolyArrayAt st (p + 32#64) rest

/-- 48-byte `BrepRurCert { eqs@0, n_eqs@8, ineqs@16, n_ineqs@24, coords@32, nvars@40 }`. -/
@[expose] public def BrepRurCertAt (st : PoolState) (p : BitVec 64)
    (eqs : List RurPolyModel) (ineqs : List RurIneqModel) (coords : List FmpqPoly) :
    Mem 64 → Prop :=
  fun m => ∃ (eqPtr ineqPtr coordPtr : BitVec 64),
    eqs.length < 2 ^ 56 ∧ ineqs.length < 2 ^ 56 ∧ coords.length < 2 ^ 56 ∧
    (cell64 p eqPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 eqs.length) ⋆
     cell64 (p + 16#64) ineqPtr ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 ineqs.length) ⋆
     cell64 (p + 32#64) coordPtr ⋆
     cell64 (p + 40#64) (BitVec.ofNat 64 coords.length) ⋆
     RurPolyArrayAt st eqPtr eqs ⋆
     RurIneqArrayAt st ineqPtr ineqs ⋆
     FmpqPolyArrayAt st coordPtr coords) m

/-! ## 3. Separation-Logic Contracts (`1`–`13`) -/

/-- `1. brep_rur_br_cmp(pool, a, b) -> {0=LT, 1=EQ, 2=GT, 3=OOM}` (unbudgeted exact compare). -/
@[expose] public def brepRurBrCmpSpec : Spec [i64, i64, i64] [i64] :=
  fun (poolPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' →
        (rc = 0#64 → qa < qb) →
        (rc = 1#64 → qa = qb) →
        (rc = 2#64 → qb < qa) →
        (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        Q (rc, ()) m'

/-- `2. brep_rur_eval_fmpq_poly_rat(ctx, out, p, x) -> {0, 1}`: exact `out = evalQPoly P x`. -/
@[expose] public def brepRurEvalFmpqPolyRatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpqPoly) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ BigRat.Slot outPtr ⋆
       FmpqPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           BigRat.AtRat st' outPtr (evalQPoly P x) ⋆
           FmpqPolyAt st' pPtr P ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ BigRat.Slot outPtr ⋆
           FmpqPolyAt st' pPtr P ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' → Q (0#64, ()) m')

/-- `3. brep_rur_check_ivt(ctx, nf) -> {0=REJECT, 1=OK, 2=OOM}`:
on `rc = 1`, certifies `deg ≥ 1`, `M.length = deg + 1`, and `RurBracketOk M lo hi`. -/
@[expose] public def brepRurCheckIvtSpec : Spec [i64, i64] [i64] :=
  fun (ctxPtr, nfPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (M : FmpqPoly)
      (lo hi : Rat) (deg : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ FmpqPolyAt st nfPtr M ⋆
       BigRat.AtRat st (nfPtr + 136#64) lo ⋆ BigRat.AtRat st (nfPtr + 152#64) hi ⋆
       cell64 (nfPtr + 168#64) deg ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → 1 ≤ deg.toNat ∧ M.length = deg.toNat + 1 ∧ RurBracketOk M lo hi) →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ FmpqPolyAt st' nfPtr M ⋆
         BigRat.AtRat st' (nfPtr + 136#64) lo ⋆ BigRat.AtRat st' (nfPtr + 152#64) hi ⋆
         cell64 (nfPtr + 168#64) deg ⋆ R) m' →
        Q (rc, ()) m'

/-- `4. brep_rur_d5_decide(qctx, nf, factor, cofactor, maxPrec) -> {0, 1, 2, 3}`:
D5 dynamic-splitting factor decision on `M = cofactor * factor` (`M(θ) = 0`). -/
@[expose] public def brepRurD5DecideSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, gPtr, qPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : RurFieldModel) (G Qp : FmpqPoly) (dG dQ : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      qPolyIsNormal G ∧ qPolyIsNormal Qp ∧ qPolyMul Qp G = F.minPoly ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 0#64 →
          evalRatPolyCReal G F.theta ≠ (0 : CReal) ∧
          evalRatPolyCReal Qp F.theta = (0 : CReal)) →
        (rc = 1#64 →
          evalRatPolyCReal Qp F.theta ≠ (0 : CReal) ∧
          evalRatPolyCReal G F.theta = (0 : CReal)) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
         WithDom (FmpqPolyAt st' gPtr G) dG ⋆ WithDom (FmpqPolyAt st' qPtr Qp) dQ ⋆ R) m' →
        Q (rc, ()) m'

/-- `5. brep_rur_eval_sgn(qctx, nf, sgnOut, a, maxPrec) -> {0=OOM, 1=OK, 2=BUDGET}`:
certified adaptive Arb/Acb sign evaluator for `a(θ) ∈ {-1, 0, +1}`. -/
@[expose] public def brepRurEvalSgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, sgnPtr, aPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : RurFieldModel) (A : FmpqPoly) (dA : BitVec 64 → Prop) (oldSgn : BitVec 64)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ qPolyIsNormal A ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt st aPtr A) dA ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (sgn = 0#64 ↔ evalRatPolyCReal A F.theta = (0 : CReal)) ∧
          (sgn = 1#64 ↔ (0 : CReal) < evalRatPolyCReal A F.theta) ∧
          (sgn = BitVec.ofInt 64 (-1) ↔ evalRatPolyCReal A F.theta < (0 : CReal))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
         cell64 sgnPtr sgn ⋆ WithDom (FmpqPolyAt st' aPtr A) dA ⋆ R) m' →
        Q (rc, ()) m'

/-- `6. brep_nf_prim_sgn(qctx, nf, sgnOut, g, maxPrec) -> {0=OOM, 1=OK, 2=BUDGET}`:
exact `ℚ(θ)` sign with modular reduction and D5 dynamic splitting over squarefree (possibly
reducible) `M(z)` for arbitrary normalized `G ∈ ℚ[z]`. -/
@[expose] public def brepNfPrimSgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, sgnPtr, gPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : RurFieldModel) (G : FmpqPoly) (dG : BitVec 64 → Prop) (oldSgn : BitVec 64)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ qPolyIsNormal G ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ WithDom (FmpqPolyAt st gPtr G) dG ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (sgn = 0#64 ↔ evalRatPolyCReal G F.theta = (0 : CReal)) ∧
          (sgn = 1#64 ↔ (0 : CReal) < evalRatPolyCReal G F.theta) ∧
          (sgn = BitVec.ofInt 64 (-1) ↔ evalRatPolyCReal G F.theta < (0 : CReal))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
         cell64 sgnPtr sgn ⋆ WithDom (FmpqPolyAt st' gPtr G) dG ⋆ R) m' →
        Q (rc, ()) m'

/-- `7. brep_rur_mul_mod(ctx, res, a, b, mod) -> {0, 1}`: exact `(a * b) mod mod`. -/
@[expose] public def brepRurMulModSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, modPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
      (A B M : FmpqPoly) (allocRes allocA allocB allocM : Nat)
      (dRes dA dB dM : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ qPolyIsNormal M ∧ 2 ≤ M.length ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
       WithDom (FmpqPolyAtCap st aPtr A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st bPtr B allocB) dB ⋆
       WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Rp : FmpqPoly, (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp (qPolyMul A B) M) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpqPolyAtCap st' resPtr Rp allocRes') dRes' ⋆
             WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆
             WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆
           WithDom (FmpqPolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st' bPtr B allocB) dB ⋆
           WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (0#64, ()) m')

/-- `8. brep_rur_pow_mod(ctx, res, base, exp, mod) -> {0, 1}`: exact `base^exp mod mod`. -/
@[expose] public def brepRurPowModSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, basePtr, exp, modPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
      (Base M : FmpqPoly) (allocRes allocM : Nat)
      (dRes dM : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ qPolyIsNormal M ∧ 2 ≤ M.length ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
       FmpqPolyAt st basePtr Base ⋆
       WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ Rp : FmpqPoly,
            (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp (rurPolyPow Base exp.toNat) M) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpqPolyAtCap st' resPtr Rp allocRes') dRes' ⋆
             FmpqPolyAt st' basePtr Base ⋆
             WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆
           FmpqPolyAt st' basePtr Base ⋆
           WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (0#64, ()) m')

/-- `9. brep_rur_compose_term_mod(ctx, res, term, coords, nvars, mod)`
returning `{0=OOM, 1=OK, 2=BADVAR}`. -/
@[expose] public def brepRurComposeTermModSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, termPtr, coordsPtr, nvars, modPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
      (t : RurTermModel) (coords : List FmpqPoly) (M : FmpqPoly)
      (allocRes allocM : Nat) (dRes dM : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧
      coords.length = nvars.toNat ∧ coords.length < 2 ^ 56 ∧
      qPolyIsNormal M ∧ 2 ≤ M.length ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlotCap resPtr allocRes) dRes ⋆
       RurTermAt st termPtr t ⋆
       FmpqPolyArrayAt st coordsPtr coords ⋆
       WithDom (FmpqPolyAtCap st modPtr M allocM) dM ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          rurTermVarsOk coords.length t →
          ∀ Rp : FmpqPoly,
            (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp (rurComposeTerm t coords) M) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpqPolyAtCap st' resPtr Rp allocRes') dRes' ⋆
             RurTermAt st' termPtr t ⋆
             FmpqPolyArrayAt st' coordsPtr coords ⋆
             WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlotCap resPtr allocRes') dRes' ⋆
           RurTermAt st' termPtr t ⋆
           FmpqPolyArrayAt st' coordsPtr coords ⋆
           WithDom (FmpqPolyAtCap st' modPtr M allocM) dM ⋆ R) m' → Q (rc, ()) m')

/-- `10. brep_rur_compose_poly_mod(ctx, res, poly, coords, nvars, mod) -> {0=OOM, 1=OK, 2=BADVAR}`:
on `rc = 1`, certifies `rurPolyVarsOk coords.length P` and exact modular composition
`qPolyDivremSpec Qp Rp (rurComposePoly P coords) M`. -/
@[expose] public def brepRurComposePolyModSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, polyPtr, coordsPtr, nvars, modPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : RurPolyModel)
      (coords : List FmpqPoly) (M : FmpqPoly) (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧
      coords.length = nvars.toNat ∧ coords.length < 2 ^ 56 ∧
      qPolyIsNormal M ∧ 2 ≤ M.length ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       WithDom (FmpqPolySlot resPtr) dRes ⋆
       RurPolyAt st polyPtr P ⋆
       FmpqPolyArrayAt st coordsPtr coords ⋆
       FmpqPolyAt st modPtr M ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          rurPolyVarsOk coords.length P →
          ∀ Rp : FmpqPoly,
            (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp (rurComposePoly P coords) M) →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             WithDom (FmpqPolyAt st' resPtr Rp) dRes' ⋆
             RurPolyAt st' polyPtr P ⋆
             FmpqPolyArrayAt st' coordsPtr coords ⋆
             FmpqPolyAt st' modPtr M ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           WithDom (FmpqPolySlot resPtr) dRes' ⋆
           RurPolyAt st' polyPtr P ⋆
           FmpqPolyArrayAt st' coordsPtr coords ⋆
           FmpqPolyAt st' modPtr M ⋆ R) m' → Q (rc, ()) m')

/-- `11. brep_rur_check_eqs(ctx, nf, cert) -> {0=REJECT, 1=OK, 2=OOM}`:
on `rc = 1`, certifies every `fj ∈ eqs` has valid var indices and zero remainder mod `F.minPoly`. -/
@[expose] public def brepRurCheckEqsSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, nfPtr, certPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (F : RurFieldModel)
      (eqs : List RurPolyModel) (ineqs : List RurIneqModel) (coords : List FmpqPoly)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ BrepRurFieldAt st nfPtr F ⋆
       BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ fj ∈ eqs, rurPolyVarsOk coords.length fj ∧
            ∃ q : FmpqPoly, qPolyDivremSpec q [] (rurComposePoly fj coords) F.minPoly) →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ BrepRurFieldAt st' nfPtr F ⋆
         BrepRurCertAt st' certPtr eqs ineqs coords ⋆ R) m' →
        Q (rc, ()) m'

/-- `12. brep_rur_check_ineqs(qctx, nf, cert, maxPrec) -> {0=REJECT, 1=OK, 2=OOM, 3=BUDGET}`:
on `rc = 1`, certifies every `iq ∈ ineqs` satisfies `iq.kind` on its remainder at `F.theta`. -/
@[expose] public def brepRurCheckIneqsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, certPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : RurFieldModel) (eqs : List RurPolyModel) (ineqs : List RurIneqModel)
      (coords : List FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          ∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly ∧
            ∃ q r : FmpqPoly,
              qPolyDivremSpec q r (rurComposePoly iq.poly coords) F.minPoly ∧
              rurIneqKindHolds iq.kind (evalRatPolyCReal r F.theta)) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
         BrepRurCertAt st' certPtr eqs ineqs coords ⋆ R) m' →
        Q (rc, ()) m'

/-- `13. brep_rur_check_root(qctx, nf, cert, maxPrec) -> {0=REJECT, 1=OK, 2=OOM, 3=BUDGET}`:
top-level proof-carrying RUR root verifier! On `rc = 1`, directly certifies existence of an exact
real root `θ ∈ [F.lo, F.hi]` with `F.minPoly(θ) = 0` whose coordinate parameterization
`x_i := h_i(θ)` satisfies EVERY equation in `eqs` and EVERY semi-algebraic inequality in `ineqs`. -/
@[expose] public def brepRurCheckRootSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, certPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : RurFieldModel) (eqs : List RurPolyModel) (ineqs : List RurIneqModel)
      (coords : List FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      RurFieldIsolates F ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
       BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (∃ θ : CReal,
            CReal.ofRat F.lo ≤ θ ∧ θ ≤ CReal.ofRat F.hi ∧
            evalRatPolyCReal F.minPoly θ = (0 : CReal) ∧
            RurSatisfiesSemiAlg eqs ineqs
              (fun i => evalRatPolyCReal (coords.getD i qPolyZero) θ)) ∧
          RurBracketOk F.minPoly F.lo F.hi ∧
          (∀ fj ∈ eqs, rurPolyVarsOk coords.length fj ∧
            ∃ q : FmpqPoly, qPolyDivremSpec q [] (rurComposePoly fj coords) F.minPoly) ∧
          (∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly ∧
            ∃ q r : FmpqPoly,
              qPolyDivremSpec q r (rurComposePoly iq.poly coords) F.minPoly ∧
              rurIneqKindHolds iq.kind (evalRatPolyCReal r F.theta))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
         BrepRurCertAt st' certPtr eqs ineqs coords ⋆ R) m' →
        Q (rc, ()) m'

/-! ## 4. Exact `13`-Row Specification Table Aligned 1-to-1 with `brepRurCheck_fns` -/

@[expose] public def brepRurCheckSpecs : List SpecEntry :=
  [ { name := "brep_rur_br_cmp", as := [i64, i64, i64], rs := [i64],
      spec := brepRurBrCmpSpec }
  , { name := "brep_rur_eval_fmpq_poly_rat", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepRurEvalFmpqPolyRatSpec }
  , { name := "brep_rur_check_ivt", as := [i64, i64], rs := [i64],
      spec := brepRurCheckIvtSpec }
  , { name := "brep_rur_d5_decide", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurD5DecideSpec }
  , { name := "brep_rur_eval_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurEvalSgnSpec }
  , { name := "brep_nf_prim_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfPrimSgnSpec }
  , { name := "brep_rur_mul_mod", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurMulModSpec }
  , { name := "brep_rur_pow_mod", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurPowModSpec }
  , { name := "brep_rur_compose_term_mod", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurComposeTermModSpec }
  , { name := "brep_rur_compose_poly_mod", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepRurComposePolyModSpec }
  , { name := "brep_rur_check_eqs", as := [i64, i64, i64], rs := [i64],
      spec := brepRurCheckEqsSpec }
  , { name := "brep_rur_check_ineqs", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepRurCheckIneqsSpec }
  , { name := "brep_rur_check_root", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepRurCheckRootSpec }
  ]

end LeanQbe.T.Examples.BRep.Query.Spec
