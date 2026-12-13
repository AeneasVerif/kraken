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
public import LeanQbe.T.Examples.BRep.Ref.BivPoly

/-!
# Arch-Free `Spec.XFree` Contracts for Bivariate Polynomials `ℤ[s][t]`, Subresultant PRS, & BKS
  (`BRep/Spec/BivPoly.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `12` functions in
`BRep/Src/BivPoly.lean`:
* `brep_biv_{init,normalise,is_zero,set}` (dynamic arena-backed `BrepBivPoly`, zero fixed deg cap!)
* `brep_biv_{content_s,primitive_part_s}` (Step-0 exact vertical content & primitivity!)
* `brep_biv_{deriv_t,eval_t_rat,eval_s_rat}` (derivative + BKS walls + midpoint fibers!)
* `brep_biv_{pseudo_rem_t,subresultant_res_t}` (exact Sylvester resultant + projection soundness!)
* `brep_biv_bks_wall_nonzero` (certified BKS box-wall non-vanishing!)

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

/-! ## 1. Heap Predicates (`BivPolyAt`, `BivPolyRawAt`, `BivPolyEmptySlot`) -/

@[expose] public def FmpzPolyArrayAt (st : PoolState) (p : BitVec 64) :
    List FmpzPoly → Mem 64 → Prop
  | [] => emp
  | c :: cs => FmpzPolyAt st p c ⋆ FmpzPolyArrayAt st (p + 24#64) cs

@[expose] public def FmpzPolyEmptySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FmpzPolyEmptySlot p ⋆ FmpzPolyEmptySlotsAt (p + 24#64) n

@[expose] public def FmpzPolySlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => FmpzPolySlot p ⋆ FmpzPolySlotsAt (p + 24#64) n

/-- Unnormalized `BrepBivPoly` with `F.length` active `FmpzPoly` entries +
`alloc - F.length` writable slots. -/
@[expose] public def BivPolyRawAt (st : PoolState) (p : BitVec 64) (F : BivZPoly) :
    Mem 64 → Prop :=
  fun m => ∃ (cPtr : BitVec 64) (alloc : Nat),
    F.length ≤ alloc ∧ alloc < 2 ^ 56 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
     FmpzPolyArrayAt st cPtr F ⋆
     FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length)) m

/-- Normalized `BrepBivPoly` denoting `F ∈ ℤ[s][t]`. -/
@[expose] public def BivPolyAt (st : PoolState) (p : BitVec 64) (F : BivZPoly) :
    Mem 64 → Prop :=
  fun m => bivIsNormal F ∧ BivPolyRawAt st p F m

/-- Uninitialized 24-byte `BrepBivPoly` descriptor slot (owns no backing array). -/
@[expose] public def BivPolyEmptySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr l a : BitVec 64),
    (cell64 p cPtr ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a) m

/-- Convert `BigRat` (`Std.BigNum`) to `CReal` via `Rat`. -/
@[expose] public def bigRatToCReal (q : BigRat) : CReal :=
  CReal.ofRat (Rat.ofInt q.num / Rat.ofInt (Int.ofNat q.den))

/-! ## 2. Core Operations (`1`–`4`) -/

@[expose] public def brepBivInitSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, pPtr, allocT, ()) m Q _ =>
    ∃ (ar : ArenaState) (R : Mem 64 → Prop),
      ar.Wf ∧
      (FlintArenaAt arenaPtr ar ⋆ BivPolyEmptySlot pPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 5#64) → (allocT = 0#64 → rc = 1#64) →
        ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆
           (fun m0 => ∃ cPtr, (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆
             cell64 (pPtr + 16#64) allocT ⋆ FmpzPolyEmptySlotsAt cPtr allocT.toNat) m0) ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆ BivPolyEmptySlot pPtr ⋆ R) m' → Q (rc, ()) m')

@[expose] public def brepBivNormaliseSpec : Spec [i64] [] :=
  fun (pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (F : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ (BivPolyRawAt st pPtr F ⋆ R) m ∧
      ∀ m', (BivPolyAt st pPtr (bivNormalise F) ⋆ R) m' → Q () m'

@[expose] public def brepBivIsZeroSpec : Spec [i64] [i64] :=
  fun (pPtr, ()) m Q _ =>
    ∃ (st : PoolState) (F : BivZPoly) (R : Mem 64 → Prop),
      (BivPolyAt st pPtr F ⋆ R) m ∧
      Q (if F = [] then 1#64 else 0#64, ()) m

@[expose] public def brepBivSetSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, dstPtr, srcPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintArenaAt arenaPtr ar ⋆ BivPolyEmptySlot dstPtr ⋆ BivPolyAt st srcPtr F ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintArenaAt arenaPtr ar' ⋆ BivPolyAt st dstPtr F ⋆ BivPolyAt st srcPtr F ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintArenaAt arenaPtr ar' ⋆ BivPolyEmptySlot dstPtr ⋆ BivPolyAt st srcPtr F ⋆ R) m' →
          Q (0#64, ()) m')

/-! ## 3. Vertical Content, Primitive Part, & Derivative (`5`–`7`) -/

@[expose] public def brepBivContentSSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, contPtr, fPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot contPtr ⋆ BivPolyAt st fPtr F ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (C : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          bivIsContentS F C →
          (∀ c ∈ F, ∀ s : CReal,
            evalZPolyCReal C s = (0 : CReal) → evalZPolyCReal c s = (0 : CReal)) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' contPtr C ⋆
            BivPolyAt st' fPtr F ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot contPtr ⋆
           BivPolyAt st' fPtr F ⋆ R) m' → Q (0#64, ()) m')

@[expose] public def brepBivPrimitivePartSSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, primPtr, contPtr, fPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot primPtr ⋆
       FmpzPolyEmptySlot contPtr ⋆ BivPolyAt st fPtr F ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (Prim : BivZPoly) (C : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          bivIsContentS F C →
          (F = [] → Prim = []) →
          (F ≠ [] → Prim ≠ [] ∧ bivIsPrimitiveS Prim) →
          (∀ s t : CReal,
            evalBivZPolyCReal F s t = evalZPolyCReal C s * evalBivZPolyCReal Prim s t) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyAt st' primPtr Prim ⋆
            FmpzPolyAt st' contPtr C ⋆ BivPolyAt st' fPtr F ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyEmptySlot primPtr ⋆
           FmpzPolySlot contPtr ⋆ BivPolyAt st' fPtr F ⋆ R) m' → Q (0#64, ()) m')

@[expose] public def brepBivDerivTSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, dfPtr, fPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot dfPtr ⋆ BivPolyAt st fPtr F ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyAt st' dfPtr (bivDerivT F) ⋆
           BivPolyAt st' fPtr F ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyEmptySlot dfPtr ⋆
           BivPolyAt st' fPtr F ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Exact Rational Specializations (`8`–`9`) -/

@[expose] public def brepBivEvalTRatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, fPtr, t0Ptr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (t0 : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot outPtr ⋆
       BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Out : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (∀ s : CReal,
            evalZPolyCReal Out s =
              crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) (F.length - 1) *
                evalBivZPolyCReal F s (bigRatToCReal t0)) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' outPtr Out ⋆
            BivPolyAt st' fPtr F ⋆ BigRat.At st' t0Ptr t0 ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot outPtr ⋆
           BivPolyAt st' fPtr F ⋆ BigRat.At st' t0Ptr t0 ⋆ R) m' → Q (0#64, ()) m')

@[expose] public def brepBivEvalSRatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, fPtr, s0Ptr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F : BivZPoly) (s0 : BigRat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot outPtr ⋆
       BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Out : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          (∀ t : CReal,
            evalZPolyCReal Out t =
              crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (bivMaxDegS F) *
                evalBivZPolyCReal F (bigRatToCReal s0) t) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' outPtr Out ⋆
            BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot outPtr ⋆
           BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. Pseudo-Remainder, Subresultant PRS, & Certified BKS Wall (`10`–`12`) -/

@[expose] public def brepBivPseudoRemTSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, rPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (A B : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot rPtr ⋆
       BivPolyAt st aPtr A ⋆ BivPolyAt st bPtr B ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Rem : BivZPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 3#64 → B = []) →
        (rc = 1#64 →
          B ≠ [] → Rem.length < B.length →
          (∃ Q : BivZPoly, ∀ s t : CReal,
            crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
              (if A.length < B.length then 0 else A.length - B.length + 1) *
              evalBivZPolyCReal A s t =
            evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rem s t) →
          (∀ s t : CReal, evalBivZPolyCReal A s t = (0 : CReal) →
            evalBivZPolyCReal B s t = (0 : CReal) → evalBivZPolyCReal Rem s t = (0 : CReal)) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyAt st' rPtr Rem ⋆
            BivPolyAt st' aPtr A ⋆ BivPolyAt st' bPtr B ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ BivPolyEmptySlot rPtr ⋆
           BivPolyAt st' aPtr A ⋆ BivPolyAt st' bPtr B ⋆ R) m' → Q (rc, ()) m')

@[expose] public def brepBivSubresultantResTSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, fPtr, gPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (F G : BivZPoly) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot resPtr ⋆
       BivPolyAt st fPtr F ⋆ BivPolyAt st gPtr G ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Res : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 →
          bivIsResultantT F G Res →
          ((F.length ≠ 1 ∨ G.length ≠ 1) →
            ∀ s t : CReal, evalBivZPolyCReal F s t = (0 : CReal) →
              evalBivZPolyCReal G s t = (0 : CReal) → evalZPolyCReal Res s = (0 : CReal)) →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr Res ⋆
            BivPolyAt st' fPtr F ⋆ BivPolyAt st' gPtr G ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
           BivPolyAt st' fPtr F ⋆ BivPolyAt st' gPtr G ⋆ R) m' → Q (rc, ()) m')

/-- `brep_biv_bks_wall_nonzero(qctx, nzOut, pS, sBox, prec) -> {0, 1}`:
returning `1` with `*nzOut = 1` unconditionally certifies `∀ s ∈ sBox, pS(s) ≠ 0`! -/
@[expose] public def brepBivBksWallNonzeroSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (qctxPtr, nzPtr, pPtr, sBoxPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
      (oldNz : BitVec 64) (P : FmpzPoly) (sBox : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
      (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ cell64 nzPtr oldNz ⋆
       FmpzPolyAt st pPtr P ⋆ ArbAt st sBoxPtr sBox ⋆ R) m ∧
      ∀ (rc nz : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → (nz = 0#64 ∨ nz = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → nz = 1#64 →
          ∀ s : CReal, ArbVal.contains s sBox → evalZPolyCReal P s ≠ (0 : CReal)) →
        (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ cell64 nzPtr nz ⋆
         FmpzPolyAt st' pPtr P ⋆ ArbAt st' sBoxPtr sBox ⋆ R) m' →
        Q (rc, ()) m'

@[expose] public def brepBivPolySpecs : List SpecEntry :=
  [ { name := "brep_biv_init", as := [i64, i64, i64], rs := [i64], spec := brepBivInitSpec }
  , { name := "brep_biv_normalise", as := [i64], rs := [], spec := brepBivNormaliseSpec }
  , { name := "brep_biv_is_zero", as := [i64], rs := [i64], spec := brepBivIsZeroSpec }
  , { name := "brep_biv_set", as := [i64, i64, i64], rs := [i64], spec := brepBivSetSpec }
  , { name := "brep_biv_content_s", as := [i64, i64, i64], rs := [i64],
      spec := brepBivContentSSpec }
  , { name := "brep_biv_primitive_part_s", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBivPrimitivePartSSpec }
  , { name := "brep_biv_deriv_t", as := [i64, i64, i64], rs := [i64], spec := brepBivDerivTSpec }
  , { name := "brep_biv_eval_t_rat", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBivEvalTRatSpec }
  , { name := "brep_biv_eval_s_rat", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBivEvalSRatSpec }
  , { name := "brep_biv_pseudo_rem_t", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBivPseudoRemTSpec }
  , { name := "brep_biv_subresultant_res_t", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepBivSubresultantResTSpec }
  , { name := "brep_biv_bks_wall_nonzero", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := brepBivBksWallNonzeroSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
