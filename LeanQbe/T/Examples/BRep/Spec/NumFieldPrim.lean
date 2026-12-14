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
# Arch-Free `Spec.XFree` Contracts for `BREP_NF_PRIMITIVE` + D5 Dynamic Splitting
  (`BRep/Spec/NumFieldPrim.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `10` functions in
`BRep/Src/NumFieldPrim.lean`, certifying arbitrary-degree (`1 ≤ deg ≤ 16`) squarefree possibly
reducible primitive number fields `ℚ(θ) = ℚ[z] / (M(z))` with D5 dynamic splitting:
* `brep_nfp_check_deg`: exact validation of `1 ≤ deg ≤ 16` and `min_poly.length = deg + 1`.
* `brep_nfp_reduce`, `add`, `sub`, `neg`, `mul`: exact modular arithmetic preserving
  `evalNumFieldElem F` without assuming irreducibility.
* `brep_nfp_d5_decide_factor`: certified Arb/Acb adaptive factor decision on `M = G * Q`
  (`rc = 0 → Q(θ) = 0`, `rc = 1 → G(θ) = 0`, `rc = 2` budget, `rc = 3` OOM).
* `brep_nfp_eval_sgn`: certified adaptive Arb/Acb sign evaluator.
* `brep_nfp_d5_inv`: D5 dynamic-splitting exact inverse (`rc = 1` exact inverse with
  `a(θ) * c(θ) = 1`, `rc = 3` certified zero divisor `a(θ) = 0`, `rc = 2` budget, `rc = 0` OOM).
* `brep_nfp_d5_sgn`: D5 dynamic-splitting exact sign certifying `a(θ) = 0` even when
  `a ≠ 0 mod M` and separating exact `±1` when `a(θ) ≠ 0`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems/tactics, `0` `Proof.*` imports, `0` `meta import`,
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

/-! ## 1. Squarefree Primitive Number Field Predicate & `BrepNumFieldPrim` Heap Layout -/

/-- Maximum supported degree for `BREP_NF_PRIMITIVE` (`v0.2`). -/
@[expose] public def brepNfPrimMaxDeg : Nat := 16

/-- Squarefree predicate over `ℚ[z]`: no non-constant polynomial `D` has `D² ∣ M`. -/
@[expose] public def qPolySquarefree (M : FmpqPoly) : Prop :=
  ∀ D : FmpqPoly, qPolyIsNormal D → 2 ≤ D.length → ¬ qPolyDivides (qPolyMul D D) M

/-- Well-formedness of a generalized real primitive number field `F = (M, θ)` (`1 ≤ deg M ≤ 16`,
monic, squarefree — possibly reducible — with `M(θ) = 0`). -/
@[expose] public def NumFieldPrimWf (F : NumFieldRef) : Prop :=
  qPolyIsMonic F.minPoly ∧
  2 ≤ F.minPoly.length ∧
  F.minPoly.length ≤ brepNfPrimMaxDeg + 1 ∧
  qPolySquarefree F.minPoly ∧
  evalRatPolyCReal F.minPoly F.theta = (0 : CReal)

/-- 144-byte `BrepNumFieldPrim { min_poly@0, theta@32, deg@136 }` denoting `F : NumFieldRef`. -/
@[expose] public def NumFieldPrimAt (st : PoolState) (p : BitVec 64) (F : NumFieldRef) :
    Mem 64 → Prop :=
  fun m => ∃ (Pz : FmpzPoly),
    NumFieldPrimWf F ∧
    (FmpqPolyAt st p F.minPoly ⋆
     QqbarIsoAt st (p + 32#64) Pz (F.theta, (0 : CReal)) ⋆
     cell64 (p + 136#64) (BitVec.ofNat 64 (F.minPoly.length - 1))) m

/-- Reduced polynomial representative `A ∈ ℚ[z]` of an element of `F` (`deg A < deg M`). -/
@[expose] public def NumFieldPrimElemWf (F : NumFieldRef) (A : FmpqPoly) : Prop :=
  qPolyIsNormal A ∧ A.length < F.minPoly.length

/-! ## 2. Validation & Arbitrary-Degree Ring Operation Contracts (`1`–`6`) -/

/-- `brep_nfp_check_deg(nf) -> {0, 1}`: returns `1` iff `1 ≤ deg ≤ 16` and `M.length = deg + 1`. -/
@[expose] public def brepNfpCheckDegSpec : Spec [i64] [i64] :=
  fun (nfPtr, ()) m Q _ =>
    ∃ (st : PoolState) (M : FmpqPoly) (d : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧
      (FmpqPolyAt st nfPtr M ⋆ cell64 (nfPtr + 136#64) d ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ 1 ≤ d.toNat ∧ d.toNat ≤ brepNfPrimMaxDeg ∧ M.length = d.toNat + 1) →
        Q (rc, ()) m

/-- `brep_nfp_reduce(ctx, res, a, nf) -> {0, 1}`: exact reduction `a mod M` preserving `a(θ)`. -/
@[expose] public def brepNfpReduceSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, nfPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ qPolyIsNormal A ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ NumFieldPrimAt st nfPtr F ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldPrimAt st' nfPtr F ⋆
           FmpqPolyAt st' resPtr C ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldPrimAt st' nfPtr F ⋆
           FmpqPolySlot resPtr ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nfp_add(ctx, res, a, b) -> {0, 1}`: exact sum `a(θ) + b(θ)` over squarefree `F`. -/
@[expose] public def brepNfpAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldPrimWf F ∧ NumFieldPrimElemWf F A ∧ NumFieldPrimElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A + evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nfp_sub(ctx, res, a, b) -> {0, 1}`: exact difference `a(θ) - b(θ)` over squarefree `F`. -/
@[expose] public def brepNfpSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldPrimWf F ∧ NumFieldPrimElemWf F A ∧ NumFieldPrimElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A - evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nfp_neg(ctx, res, a) -> {0, 1}`: exact negation `-a(θ)` over squarefree `F`. -/
@[expose] public def brepNfpNegSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ NumFieldPrimWf F ∧ NumFieldPrimElemWf F A ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpqPolySlot resPtr ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F C = -evalNumFieldElem F A →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolyAt st' resPtr C ⋆
            FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ R) m' → Q (0#64, ()) m')

/-- `brep_nfp_mul(ctx, nf, res, a, b) -> {0, 1}`:
exact product `a(θ) * b(θ)` reduced mod `M` (`1 ≤ deg M ≤ 16`, possibly reducible). -/
@[expose] public def brepNfpMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, nfPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : NumFieldRef) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ resPtr ≠ 0#64 ∧ NumFieldPrimElemWf F A ∧ NumFieldPrimElemWf F B ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ NumFieldPrimAt st nfPtr F ⋆ FmpqPolySlot resPtr ⋆
       FmpqPolyAt st aPtr A ⋆ FmpqPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F C = evalNumFieldElem F A * evalNumFieldElem F B →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldPrimAt st' nfPtr F ⋆
            FmpqPolyAt st' resPtr C ⋆ FmpqPolyAt st' aPtr A ⋆
            FmpqPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ NumFieldPrimAt st' nfPtr F ⋆ FmpqPolySlot resPtr ⋆
           FmpqPolyAt st' aPtr A ⋆ FmpqPolyAt st' bPtr B ⋆ R) m' → Q (0#64, ()) m')

/-! ## 3. D5 Dynamic-Splitting Factor Decision, Sign, & Inverse Contracts (`7`–`10`) -/

/-- `brep_nfp_d5_decide_factor(qctx, nf, factor, cofactor, maxPrec) -> {0, 1, 2, 3}`:
given `M = cofactor * factor` (`M(θ) = 0`), certifies BOTH D5 branches:
* `rc = 0` (`BREP_D5_COFACTOR_ZERO`): `factor(θ) ≠ 0` and `cofactor(θ) = 0`.
* `rc = 1` (`BREP_D5_FACTOR_ZERO`): `cofactor(θ) ≠ 0` and `factor(θ) = 0`.
* `rc = 2` (`BREP_D5_BUDGET`): `maxPrec` exhausted.
* `rc = 3` (`BREP_D5_OOM`): arena or `BiPool` OOM. -/
@[expose] public def brepNfpD5DecideFactorSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, gPtr, qPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : NumFieldRef) (G Qp : FmpqPoly) (dG dQ : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      qPolyIsNormal G ∧ qPolyIsNormal Qp ∧ qPolyMul Qp G = F.minPoly ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       WithDom (FmpqPolyAt st gPtr G) dG ⋆ WithDom (FmpqPolyAt st qPtr Qp) dQ ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 0#64 → evalNumFieldElem F G ≠ (0 : CReal) ∧ evalNumFieldElem F Qp = (0 : CReal)) →
        (rc = 1#64 → evalNumFieldElem F Qp ≠ (0 : CReal) ∧ evalNumFieldElem F G = (0 : CReal)) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
         WithDom (FmpqPolyAt st' gPtr G) dG ⋆ WithDom (FmpqPolyAt st' qPtr Qp) dQ ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_nfp_eval_sgn(qctx, nf, sgnOut, a, maxPrec) -> {0, 1, 2}`:
certified adaptive Arb/Acb sign evaluator (`rc = 1` certifies exact sign of `a(θ)` over `CReal`). -/
@[expose] public def brepNfpEvalSgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, sgnPtr, aPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : NumFieldRef) (A : FmpqPoly) (oldSgn : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ qPolyIsNormal A ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (sgn = 0#64 ↔ evalNumFieldElem F A = (0 : CReal)) ∧
          (sgn = 1#64 ↔ (0 : CReal) < evalNumFieldElem F A) ∧
          (sgn = BitVec.ofInt 64 (-1) ↔ evalNumFieldElem F A < (0 : CReal))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
         cell64 sgnPtr sgn ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_nfp_d5_inv(qctx, nf, res, a, maxPrec) -> {0, 1, 2, 3}`:
D5 dynamic-splitting exact inverse for squarefree possibly reducible `M(z)`:
* `rc = 1`: exact inverse `C` (`NumFieldPrimElemWf F C` and `a(θ) * c(θ) = 1`).
* `rc = 3` (`BREP_ERR_ZERO_DIV`): certified zero divisor (`a(θ) = 0`).
* `rc = 2` (`BREP_ERR_BUDGET`): precision budget exhausted during D5 split.
* `rc = 0` (`BREP_ERR_OOM`): arena or `BiPool` OOM. -/
@[expose] public def brepNfpD5InvSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, resPtr, aPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : NumFieldRef) (A : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      resPtr ≠ 0#64 ∧ qPolyIsNormal A ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       FmpqPolySlot resPtr ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpqPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 3#64 → evalNumFieldElem F A = (0 : CReal)) →
        (rc = 1#64 →
          NumFieldPrimElemWf F C →
          evalNumFieldElem F A * evalNumFieldElem F C = (1 : CReal) →
          (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
           FmpqPolyAt st' resPtr C ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
           FmpqPolySlot resPtr ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' → Q (rc, ()) m')

/-- `brep_nfp_d5_sgn(qctx, nf, sgnOut, a, maxPrec) -> {0, 1, 2}`:
D5 dynamic-splitting exact sign for squarefree possibly reducible `M(z)`:
on `rc = 1`, `*sgnOut ∈ {-1, 0, +1}` is the EXACT sign of `a(θ)` over `CReal` (certifying `0` via
`gcd(a, M)` + D5 split even when `a ≠ 0 mod M`). -/
@[expose] public def brepNfpD5SgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nfPtr, sgnPtr, aPtr, _maxPrec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (F : NumFieldRef) (A : FmpqPoly) (oldSgn : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧ qPolyIsNormal A ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ NumFieldPrimAt st nfPtr F ⋆
       cell64 sgnPtr oldSgn ⋆ FmpqPolyAt st aPtr A ⋆ R) m ∧
      ∀ (rc sgn : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (sgn = 0#64 ↔ evalNumFieldElem F A = (0 : CReal)) ∧
          (sgn = 1#64 ↔ (0 : CReal) < evalNumFieldElem F A) ∧
          (sgn = BitVec.ofInt 64 (-1) ↔ evalNumFieldElem F A < (0 : CReal))) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ NumFieldPrimAt st' nfPtr F ⋆
         cell64 sgnPtr sgn ⋆ FmpqPolyAt st' aPtr A ⋆ R) m' →
        Q (rc, ()) m'

/-- Exact `10`-row specification table aligned 1-to-1 with `brepNumFieldPrim_fns`. -/
@[expose] public def brepNumFieldPrimSpecs : List SpecEntry :=
  [ { name := "brep_nfp_check_deg", as := [i64], rs := [i64], spec := brepNfpCheckDegSpec }
  , { name := "brep_nfp_reduce", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepNfpReduceSpec }
  , { name := "brep_nfp_add", as := [i64, i64, i64, i64], rs := [i64], spec := brepNfpAddSpec }
  , { name := "brep_nfp_sub", as := [i64, i64, i64, i64], rs := [i64], spec := brepNfpSubSpec }
  , { name := "brep_nfp_neg", as := [i64, i64, i64], rs := [i64], spec := brepNfpNegSpec }
  , { name := "brep_nfp_mul", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfpMulSpec }
  , { name := "brep_nfp_d5_decide_factor", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfpD5DecideFactorSpec }
  , { name := "brep_nfp_eval_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfpEvalSgnSpec }
  , { name := "brep_nfp_d5_inv", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfpD5InvSpec }
  , { name := "brep_nfp_d5_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepNfpD5SgnSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
